import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetNecessity

namespace IdTheory.Discovered.Shape44

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b) P(b | t) (sum_{t} P(t | a) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {3}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 {2}) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ (((({T} ⊥ {B} | {A} in G) ∨ ({T} ⊥ {Y} | {A, B} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {B} | {} in G))) ∨ (({Y} ⊥ {B} | {T, A} in G) ∧ (({Y} ⊥ {A} | {} in G) ∨ ({A} ⊥ {B} | {} in G) ∨ ({T} ⊥ {B} | {} in G))))) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {B} in G) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ (({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G[bar T; under B]) ∧ ({T} ⊥ {Y} | {B} in G[bar T,B]) ∧ (({A} ⊥ {B} | {} in G) ∨ ({A} ⊥ {Y} | {B} in G[bar B])) ∧ ({B} ⊥ {T, A} | {} in G[bar B]) ∧ ({B} ⊥ {Y} | {T, A} in G[under B]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.and (.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [0] [1] [2, 3])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [1] [3] []))) (.and (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.or (.dsep ⟨[], []⟩ [1] [2] []) (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [0] [3] [])))))) (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.and (.dsep ⟨[], []⟩ [0] [1] [3]) (.dsep ⟨[], []⟩ [0] [1] [2, 3]))) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.and (.dsep ⟨[0], [3]⟩ [3] [1] [0]) (.and (.dsep ⟨[0, 3], []⟩ [0] [1] [3]) (.and (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[3], []⟩ [2] [1] [3])) (.and (.dsep ⟨[3], []⟩ [3] [0, 2] []) (.dsep ⟨[], [3]⟩ [3] [1] [0, 2]))))))))

/-- When a variable `C` may be removed, from A: ((({B} ⊥ {C} | {A} in G) ∧ ({B} ⊥ {C} | {T, A} in G)) ∨ (({B} ⊥ {C} | {A} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T, Y, B} ⊥ {C} | {A} in G))); from B: ((({A} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({A} ⊥ {C} | {B} in G) ∧ ({T} ⊥ {C} | {B} in G) ∧ ({T, A} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({T, A} ⊥ {C} | {B} in G) ∧ ({T, Y, A} ⊥ {C} | {B} in G))). -/
def D : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [3] [4] [0, 2])) (.or (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0, 1, 3] [4] [2])))))), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [0, 2] [4] [3]))) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.and (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [0, 1, 2] [4] [3])))))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b | t) [Σ_{t'} P(t') P(y | a, b, t')]: (({T} ⊥ {A} | {} in G) ∧ ({A} ⊥ {T} | {B} in G)). -/
def W_1 : Crit 4 := (.and (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [2] [0] [3]))

/-- Its criterion: ((({T} ⊥ {Y} | {A, B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({T} ⊥ {A, B} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T]))). -/
def C_1 : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [2, 3] []) (.dsep ⟨[0], []⟩ [0] [1] [2, 3])))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to P(y | a, d, do(b)) averaged over P(a | B) P(B | t): (({Y} ⊥ {C} | {A, B, D, T} in G) ∧ ({Y} ⊥ {B} | {A, D, T} in G[under B]) ∧ ({B} ⊥ {A, T} | {} in G[bar B]) ∧ ({T} ⊥ {B, D} | {A} in G[bar B])). -/
def W_2 : Crit 6 := (.and (.dsep ⟨[], []⟩ [1] [4] [2, 3, 5, 0]) (.and (.dsep ⟨[], [3]⟩ [1] [3] [2, 5, 0]) (.and (.dsep ⟨[3], []⟩ [3] [2, 0] []) (.dsep ⟨[3], []⟩ [0] [3, 5] [2]))))

/-- Its criterion: false. -/
def C_2 : Crit 6 := .ff

/-- Its removals: (({Y} ⊥ {E} | {A, B, C} in G[bar B]) ∨ (({E} ⊥ {D} | {A, B, C} in G) ∧ ({E} ⊥ {B} | {A, C} in G[under B]))); (({Y} ⊥ {E} | {A, B, C} in G[bar B]) ∨ ((¬(E ∈ An(A) in G) ∧ ¬(E ∈ An(C) in G)) ∧ ({Y} ⊥ {E} | {A, B, C} in G[bar B,E]))); (({Y} ⊥ {E} | {A, B, C} in G[bar B]) ∨ (¬(A ∈ An(A) in G) ∧ ({E} ⊥ {T} | {B, C} in G) ∧ ({E} ⊥ {B} | {C} in G[under B]))); false. -/
def D_2 : Fin 4 → Crit 7 := ![(.or (.dsep ⟨[3], []⟩ [1] [6] [2, 3, 4]) (.and (.dsep ⟨[], []⟩ [6] [5] [2, 3, 4]) (.dsep ⟨[], [3]⟩ [6] [3] [2, 4]))), (.or (.dsep ⟨[3], []⟩ [1] [6] [2, 3, 4]) (.and (.and (.not (.anc ⟨[], []⟩ 6 2)) (.not (.anc ⟨[], []⟩ 6 4))) (.dsep ⟨[3, 6], []⟩ [1] [6] [2, 3, 4]))), (.or (.dsep ⟨[3], []⟩ [1] [6] [2, 3, 4]) (.and (.not (.anc ⟨[], []⟩ 2 2)) (.and (.dsep ⟨[], []⟩ [6] [0] [3, 4]) (.dsep ⟨[], [3]⟩ [6] [3] [4])))), .ff]

/-- A step to the effect: P(y | b, d, do(t)) averaged over P(b, d | t): (¬(A ∈ An(A) in G) ∧ ¬(T ∈ An(C) in G[bar B]) ∧ ({Y} ⊥ {B} | {C, T} in G[bar T; under B]) ∧ ({T} ⊥ {Y} | {B, C} in G[bar T,B])). -/
def W_2_1 : Crit 6 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.and (.not (.anc ⟨[3], []⟩ 0 4)) (.and (.dsep ⟨[0], [3]⟩ [1] [3] [4, 0]) (.dsep ⟨[0, 3], []⟩ [0] [1] [3, 4]))))

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_2_1 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3)))

/-- Its removals: (({Y} ⊥ {C} | {A, B, T} in G[bar T]) ∨ ({C} ⊥ {T} | {A, B} in G[under T])); (({Y} ⊥ {C} | {A, B, T} in G[bar T]) ∨ ({C} ⊥ {T} | {A, B} in G[under T])). -/
def D_2_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[0], []⟩ [1] [4] [2, 3, 0]) (.dsep ⟨[], [0]⟩ [4] [0] [2, 3])), (.or (.dsep ⟨[0], []⟩ [1] [4] [2, 3, 0]) (.dsep ⟨[], [0]⟩ [4] [0] [2, 3]))]

/-- After removals, the criterion or one of the steps holds. -/
def H_2 : GraphCond 6 := GraphCond.Pruned
  (GraphCond.or C_2.sets
    (GraphCond.viaWhole W_2_1 ![[0], [1], [3], [4]] (C_2_1.pruned D_2_1))) D_2

/-- A step to P(y | a, b) averaged over P(a | B) P(B | t): (({Y} ⊥ {C} | {A, B, T} in G) ∧ (({T} ⊥ {B} | {A} in G) ∨ ({T} ⊥ {Y} | {A, B} in G))). -/
def W_3 : Crit 5 := (.and (.dsep ⟨[], []⟩ [1] [4] [2, 3, 0]) (.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [0] [1] [2, 3])))

/-- Its criterion: false. -/
def C_3 : Crit 5 := .ff

/-- Its removals: (({Y} ⊥ {D} | {A, B} in G) ∨ ({D} ⊥ {C} | {A, B} in G)); (({Y} ⊥ {D} | {A, B} in G) ∨ (({A} ⊥ {C, D} | {B} in G) ∧ ({D} ⊥ {T} | {B} in G))); false. -/
def D_3 : Fin 3 → Crit 6 := ![(.or (.dsep ⟨[], []⟩ [1] [5] [2, 3]) (.dsep ⟨[], []⟩ [5] [4] [2, 3])), (.or (.dsep ⟨[], []⟩ [1] [5] [2, 3]) (.and (.dsep ⟨[], []⟩ [2] [4, 5] [3]) (.dsep ⟨[], []⟩ [5] [0] [3]))), .ff]

/-- A step to Σ_{a} P(a | t) P(y | a): ({A} ⊥ {T} | {C} in G). -/
def W_3_1 : Crit 5 := (.dsep ⟨[], []⟩ [2] [0] [4])

/-- Its criterion: ((({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {A} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G))). -/
def C_3_1 : Crit 3 := (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [2] [])) (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))))

/-- Its removals: (({T} ⊥ {B} | {A} in G) ∨ ({Y} ⊥ {B} | {A} in G)). -/
def D_3_1 : Fin 1 → Crit 4 := ![(.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [3] [2]))]

/-- After removals, the criterion or one of the steps holds. -/
def H_3 : GraphCond 5 := GraphCond.Pruned
  (GraphCond.or C_3.sets
    (GraphCond.viaWhole W_3_1 ![[0], [1], [2, 3]] (C_3_1.pruned D_3_1))) D_3

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1))
    (GraphCond.or (GraphCond.viaTwo 1 1 W_2 ![[0], [1], [2], [3], [5], [3, 4, 5]] H_2)
    (GraphCond.via 1 W_3 ![[0], [1], [2], [3], [3, 4]] H_3)))) D
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

namespace Short
/-- The shape: (sum_{a} P(a | t) P(y | a)). -/
def F : Formula (Fin 3) := (.sum {2} (.mul (.prob 2 {0}) (.prob 1 {2})))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {A} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G))). -/
def C : Crit 3 := (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [2] [])) (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))))

/-- When a variable `B` may be removed, from A: (({T} ⊥ {B} | {A} in G) ∨ ({Y} ⊥ {B} | {A} in G)). -/
def D : Fin 1 → Crit 4 := ![(.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [3] [2]))]
-- The reachability, Markov and witness arguments below are adapted from
-- SetShape06. Here every sum and removal acts on a single set A.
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
    {t y : Fin n} {A : Finset (Fin n)}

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
    (A : Finset (Fin n)) (x : ∀ i, Fin (card i)) : ℝ :=
  ∑ z ∈ off A x, cond P A {t} z * cond P {y} A z

private theorem eval_score {R : Fin 3 → Finset (Fin n)} (hr : Binding R t y)
    (P : (∀ i, Fin (card i)) → ℝ) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval P x = score P t y (R 2) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, singleton_biUnion,
    hr.treatment, hr.outcome, score]
  rfl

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

-- Sum out v either by dropping it from the conditioning of Y or
-- by factoring out its conditional given the rest of A.
private theorem delA (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (ht : v ≠ t) (hy : v ≠ y)
    (hd : DSep G {t} {v} A ∨ DSep G {y} {v} A)
    (x : ∀ i, Fin (card i)) :
    score M.joint t y (insert v A) x = score M.joint t y A x := by
  have hvt : v ∉ ({t} : Finset (Fin n)) := by simp [ht]
  have hyv : v ∉ ({y} : Finset (Fin n)) := by simp [hy]
  unfold score
  rw [sum_off_insert ha]
  refine sum_congr rfl fun z _ => ?_
  rcases hd with hd | hd
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {v} (A ∪ {t}) w = cond M.joint {v} A w := by
      rw [union_comm]
      exact globalMarkov hG M hd.symm w
    simp only [chain M A {t} v, he, const_cond M.joint ha hvt]
    rw [← tot M {y} A hyv ha z, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {y} (insert v A) w = cond M.joint {y} A w :=
      globalMarkov hG M hd w
    simp only [he, const_cond M.joint hyv ha, ← sum_mul]
    rw [sum_cond_added _ _ _ ha hvt]

variable {R : Fin 3 → Finset (Fin n)}

private theorem apart (hr : Binding R t y) :
    t ≠ y ∧ t ∉ R 2 ∧ y ∉ R 2 := by
  have hh (i j : Fin 3) (h : i ≠ j) := hr.disjoint i j h
  refine ⟨?_,?_,?_⟩
  · simpa [hr.treatment,hr.outcome] using hh 0 1 (by decide)
  · simpa [hr.treatment] using hh 0 2 (by decide)
  · simpa [hr.outcome] using hh 1 2 (by decide)

private theorem removed (hr : Binding R t y) (i : Fin 1) (v : Fin n) :
    Binding (remove R i v) t y := by
  have hsub (j : Fin 3) : remove R i v j ⊆ R j := by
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
    DSep G {t} {v} (R 2 \ {v}) ∨ DSep G {y} {v} (R 2 \ {v}) := by
  have h0 : isolateRole R 0 v 0 = {t} := by
    change remove R 0 v 0 = _
    exact (removed hr 0 v).treatment
  have h1 : isolateRole R 0 v 1 = {y} := (removed hr 0 v).outcome
  have h2 : isolateRole R 0 v 2 = R 2 \ {v} := by
    change Function.update R 2 (R 2 \ {v}) 2 = _
    rw [Function.update_self]
  have h3 : isolateRole R 0 v 3 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3]

private theorem removal_preserves (hG : Acyclic G) (hr : Binding R t y)
    (v : Fin n) (hv : v ∈ R 2) (hd : (D 0).HoldsSets G (isolateRole R 0 v))
    (M : Model G (fun i => Fin (card i))) (x : ∀ j, Fin (card j)) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R 0 v)).eval M.joint x := by
  rw [eval_score hr, eval_score (removed hr 0 v)]
  obtain ⟨_,hta,hya⟩ := apart hr
  change score _ _ _ _ _ = score _ _ _ (Function.update R 2 (R 2 \ {v}) 2) _
  rw [Function.update_self]
  have hh := delA hG M (by simp : v ∉ R 2 \ {v})
    (ne_of_mem_of_not_mem hv hta) (ne_of_mem_of_not_mem hv hya) ((dropA_iff G hr v).mp hd) x
  rwa [← erase_eq, insert_erase hv, erase_eq] at hh

private def Reduced (G : Graph (Fin n)) (t y : Fin n) (A : Finset (Fin n)) : Prop :=
  ∀ v ∈ A, ¬ DSep G {t} {v} (A \ {v}) ∧ ¬ DSep G {y} {v} (A \ {v})

end Sets

-- Noisy binary copying in a subgraph, with one-point spaces on U.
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
    (3 / 4 : ℝ) < cond f S D z := by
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
    {t y : Fin n} {A : Finset (Fin n)} {R : Fin 3 → Finset (Fin n)}

private theorem score_trivial_A (hG : Acyclic G) (hr : Binding R t y)
    (hA : ∀ i ∈ R 2, card i = 1)
    (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval M.joint x = marg M.joint {y} x := by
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
  have off_eq : off (R 2) x = {x} := by
    ext z
    simp only [off,mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · intro h
      funext i
      by_cases hi : i ∈ R 2
      · exact same i hi _ _
      exact h i hi
    · rintro rfl i _
      rfl
  rw [eval_score hr, score, off_eq, sum_singleton, cond, union_comm, he,
    div_self (positive_margin M _ _).ne', one_mul, cond, he, hz, div_one]

private theorem no_directed_path_avoiding_A (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    t ∉ ancestors (under G (R 2)) {y} := by
  classical
  intro hpath
  obtain ⟨hty,hta,hya⟩ := apart hr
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
  have hvalid0 := ((hv card).anti hsub) M z
  have hvalid1 := ((hv card).anti hsub) M (x 1)
  rw [score_trivial_A hH hr W.oneCard] at hvalid0 hvalid1
  have e : marg M.joint {y} z = marg M.joint {y} (x 1) :=
    marg_congr _ _ (by simpa using hzy)
  change _ = M.effect t y z at hvalid0
  change _ = M.effect t y (x 1) at hvalid1

  linarith

-- After cutting the arrows out of t, no single source may feed all
-- three of t, y and a member of A.
private theorem no_common_source (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (s : Fin n) :
    let H := under G {t}
    ¬ (s ∈ ancestors H {t} ∧ s ∈ ancestors H (R 2) ∧ s ∈ ancestors H {y}) := by
  classical
  dsimp only
  rintro ⟨ht, ha, hy⟩
  obtain ⟨hty,_,_⟩ := apart hr
  let A := R 2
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
  have hA : (3 / 4 : ℝ) < cond M.joint A {t} (x 1) :=
    cond_large_of_two_points M.joint hf hn _ _ _ _
      (W.obsMass 1) (W.obsMass 0) (fun h => hdt (h t (by simp)))
  have hY : (3 / 4 : ℝ) < cond M.joint {y} A (x 1) :=
    cond_large_of_two_points M.joint hf hn _ _ _ _
      (W.obsMass 1) (W.obsMass 0) (fun h => hda (h a haA))
  have hformula : (9 / 16 : ℝ) < (F.bindSets R).eval M.joint (x 1) := by
    rw [eval_score hr, score]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (a := x 1) (f := fun w =>
      cond M.joint A {t} w * cond M.joint {y} A w) ?_ ?_)
    · have h := mul_lt_mul hA hY.le (by norm_num) (by linarith : 0 ≤ cond M.joint A {t} (x 1))
      linarith
    · intro w _
      have hnonneg (S D : Finset (Fin n)) : 0 ≤ cond M.joint S D w := by
        unfold cond
        exact div_nonneg (Finset.sum_nonneg fun v _ => hf v)
          (Finset.sum_nonneg fun v _ => hf v)
      exact mul_nonneg (hnonneg _ _) (hnonneg _ _)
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

-- High-weight entries have weight 1 and other entries have weight e.
-- The two assignments give at least eL mass to (A,t) and (A,y).
-- Every assignment contributing to either denominator or to the
-- interventional outcome needs a low-weight entry. Thus validity
-- would imply (eL)^2 ≤ (Ne)^3.
private abbrev State (n : ℕ) := Fin n → Fin 3

private theorem rare_obstruction (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (good : Fin n → State n → Fin 3 → Prop)
    (hlocal : ∀ i x x', (∀ j ∈ G i, x j = x' j) → good i x = good i x')
    (hd : ∀ i x, good i x 0)
    (w₁ w₂ : State n)
    (hA : ∀ i ∈ R 2, w₂ i = w₁ i)
    (p q : Fin n)
    (h₁ : ∀ i, i ≠ p → good i w₁ (w₁ i))
    (h₂ : ∀ i, i ≠ q → good i w₂ (w₂ i))
    (c₁ : ∀ x, (∀ i ∈ ({t} : Finset (Fin n)), x i = w₁ i) → (∀ i, good i x (x i)) → False)
    (c₂ : ∀ x, (∀ i ∈ R 2, x i = w₁ i) → (∀ i, good i x (x i)) → False)
    (c₃ : ∀ x, x t = w₁ t → x y = w₂ y → (∀ i, i ≠ t → good i x (x i)) → False) :
    False := by
  classical
  let N : ℝ := Fintype.card (State n)
  let L : ℝ := (1/3 : ℝ)^n
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hl : 0 < L := pow_pos (by norm_num) _
  let e := min 1 ((L*L) / (N*N*N) / 2)
  have ep : 0 < e := lt_min zero_lt_one (half_pos (div_pos
    (mul_pos hl hl) (mul_pos (mul_pos hn hn) hn)))
  have es : e ≤ 1 := min_le_left _ _
  have small : N*N*N*e < L*L := by
    rw [mul_comm, ← lt_div_iff₀ (mul_pos (mul_pos hn hn) hn)]
    exact (min_le_right _ _).trans_lt (half_lt_self (by
      exact div_pos (mul_pos hl hl) (mul_pos (mul_pos hn hn) hn)))
  let f (i : Fin n) (x : State n) (v : Fin 3) : ℝ := if good i x v then 1 else e
  have fp (i x v) : 0 < f i x v := by unfold f; split <;> first | exact zero_lt_one | exact ep
  have fle (i x v) : f i x v ≤ 1 := by unfold f; split <;> first | exact le_rfl | exact es
  let d (i : Fin n) (x : State n) := ∑ v, f i x v
  have dlo (i x) : 1 ≤ d i x := by
    have hh := single_le_sum (s := univ) (f := f i x) (fun v _ => (fp i x v).le) (mem_univ 0)
    simpa only [f, ite_eq_left (hd i x)] using hh
  have dhi (i x) : d i x ≤ 3 := by
    have hh := sum_le_sum (s := univ) (fun v _ => fle i x v)
    simpa [d] using hh
  have dp (i x) : 0 < d i x := zero_lt_one.trans_le (dlo i x)
  let M : Model G (fun _ => Fin 3) := {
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
  have low (i x) (h : good i x (x i)) : 1 / 3 ≤ M.cpt i x (x i) := by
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
    have eq : L = ∏ _i : Fin n, (1/3 : ℝ) := by simp [L]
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
  obtain ⟨hty,_,hya⟩ := apart hr
  let z := Function.update w₁ y (w₂ y)
  have hz (i : Fin n) (h : i ≠ y) : z i = w₁ i := Function.update_of_ne h _ _
  have ht : z t = w₁ t := hz t hty
  have hy : z y = w₂ y := Function.update_self _ _ _
  have zA (i) (h : i ∈ R 2) := hz i (ne_of_mem_of_not_mem h hya)
  have zT (i) (h : i ∈ ({t} : Finset (Fin n))) : z i = w₁ i := by
    obtain rfl := mem_singleton.mp h
    exact ht
  have u₁ : marg M.joint {t} z ≤ N * e :=
    up _ _ _ fun w hw => upper w univ fun h => c₁ w
      (fun i hi => (hw i hi).trans (zT _ hi)) (fun i => h i (mem_univ _))
  have u₂ : marg M.joint (R 2) z ≤ N * e :=
    up _ _ _ fun w hw => upper w univ fun h => c₂ w
      (fun i hi => (hw i hi).trans (zA _ hi)) (fun i => h i (mem_univ _))
  have u₃ : M.effect t y z ≤ N * e := by
    apply up
    intro w hw
    unfold Model.doJoint
    split
    next hh =>
      exact upper w _ fun h => c₃ w ((hh t (by simp)).trans ht)
        ((hw y (by simp)).trans hy) (fun i hi => h i (by simp [hi]))
    next => exact ep.le
  have lm (S : Finset (Fin n)) (w : State n) (h : ∀ i ∈ S, w i = z i) :
      M.joint w ≤ marg M.joint S z := by
    rw [marg_eq_agree]
    exact single_le_sum (fun w _ => (joint_pos M w).le) (mem_agree.mpr h)
  have l₁ : e * L ≤ marg M.joint (R 2 ∪ {t}) z := by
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
  have hval := hv (fun _ => 3) M z
  rw [eval_score hr,score] at hval
  have one : cond M.joint (R 2) {t} z * cond M.joint {y} (R 2) z ≤ N * e := by
    apply le_trans _ u₃
    rw [← hval]
    have nn (S H : Finset (Fin n)) (w : State n) : 0 ≤ cond M.joint S H w :=
      (div_pos (positive_margin _ _ _) (positive_margin _ _ _)).le
    exact single_le_sum (fun w _ => mul_nonneg (nn _ _ w) (nn _ _ w)) (by simp [off])
  rw [cond,cond,div_mul_div_comm,
    div_le_iff₀ (mul_pos (positive_margin M _ _) (positive_margin M _ _))] at one
  have lo := mul_le_mul l₁ l₂ (mul_pos ep hl).le (positive_margin M _ _).le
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
    exact hy _ (apart hr).2.2 .refl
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
private theorem no_color_bridge (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    {p u : Fin n} (hp : p ∈ ancestors (under G (R 2)) {t})
    (hs : p ∈ ancestors G (R 2))
    (huy : Reach (under G (R 2)) u y)
    (hu : ∀ P, P p → ClosedOn G (R 2) P → P u) : False := by
  classical
  obtain ⟨_,htA,hyA⟩ := apart hr
  let A := R 2
  let w₁ : State n := fun _ => 1
  let w₂ : State n := fun i => if i ∈ A then 1 else 2
  let fits (i : Fin n) (x w : State n) (v : Fin 3) :=
    v = w i ∧ ∀ j ∈ G i, x j = w j
  let good (i : Fin n) (x : State n) (v : Fin 3) :=
    v = 0 ∨ (i ≠ p ∧ fits i x w₁ v) ∨ (i ≠ u ∧ fits i x w₂ v)
  have h₂ (i) : w₂ i = (if i ∈ A then 1 else 2) := rfl
  have aux : ∀ i ∈ ancestors (under G A) {t}, i ∉ A := by
    apply back_prop
    · simpa using htA
    exact fun _ _ _ hj => (mem_sdiff.mp hj).2
  have pa : p ∉ A := aux p hp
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
    · have e : (2 : Fin 3) = 1 := hh.symm.trans h.2.1
      contradiction
    · exact h
  apply rare_obstruction hr hv good _ (fun _ _ => Or.inl rfl) w₁ w₂
    (fun _ h => ite_eq_left h) p u
    (fun _ h => Or.inr (Or.inl ⟨h,rfl,fun _ _ => rfl⟩))
    (fun _ h => Or.inr (Or.inr ⟨h,rfl,fun _ _ => rfl⟩))
  · intro x h hx
    apply noT x (hx p)
    have hs' : ∀ i ∈ ancestors (under G A) {t}, i ∉ A ∧ x i = 1 := by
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
    have nonzero : ∀ i ∈ ancestors G A, x i = 1 ∨ x i = 2 := by
      refine back_prop _ _ _ (fun i hi => Or.inl (h i hi)) ?_
      intro i hi j hj
      rcases hx i with hd | h1 | h2
      · rcases hi with hi|hi <;> rw [hd] at hi <;> contradiction
      · exact Or.inl (h1.2.2 j hj)
      · rw [h2.2.2 j hj,h₂]
        split <;> simp
    have xt : x p = 2 := (nonzero p hs).resolve_left (noT _ (hx p))
    have xp : ClosedOn G A (fun i => x i = 2) := by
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

-- If a remaining variable is not an ancestor of either endpoint,
-- a maximal such variable is a sink in both relevant ancestral graphs.
-- Its contacts with t and y then give a forbidden moral connection.
private theorem reduced_ancestry (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G t y (R 2)) :
    ∀ i ∈ R 2, Reach G i t ∨ Reach G i y := by
  classical
  obtain ⟨r,le⟩ := hG
  obtain ⟨_,hta,hya⟩ := apart hr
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
  obtain ⟨ht,hy⟩ := red _ ha
  obtain ⟨p,_,ph,pt,pc⟩ := sink_contact ha hta (sink t (Or.inl rfl)) ht
  obtain ⟨u,_,_,uy,uc⟩ := sink_contact ha hya (sink y (Or.inr rfl)) hy
  apply no_color_bridge hr hv ((mem_ancestors_singleton_iff _ _ _).mpr pt) ph uy
  intro P hp hc
  apply uc P hc
  intro k hk ka
  by_contra hn
  apply pc (fun j => ¬ P j) (fun c h i hi ni j hj nj => not_congr (hc c h i hi ni j hj nj)) _ hp
  exact fun j hj ja hh => hn ((hc a (seed_mem_ancestors _ _ ha) j
    (mem_insert_of_mem hj) ja k (mem_insert_of_mem hk) ka).mp hh)

end Obstacles

section GraphConclusion

variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
    {R : Fin 3 → Finset (Fin n)} {A Z : Finset (Fin n)}

-- Color the ancestors of t. For separation it suffices that each
-- remaining ancestral family has only uncolored parents.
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

private theorem no_directed_bar_sep (h : ¬ Reach G t y) :
    DSep (bar G {t}) {t} {y} ∅ := by
  apply marginal_sep
  intro i hit hiy
  have eq : i = t := by
    rcases hit.cases_tail with he | ⟨j,_,e⟩
    · exact he.symm
    · simp [bar] at e
  subst i
  have sub : (bar G {t}).Sub G := by
    intro u v hv
    by_cases e : u = t
    · simp [bar,e] at hv
    · simpa [bar,e] using hv
  exact h (reach_mono sub ((mem_ancestors_singleton_iff _ _ _).mp hiy))

private theorem sub_under (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ hi => (mem_sdiff.mp hi).1

-- When t reaches A, any common source of t and y in G[under t]
-- either also reaches A there, or reaches both endpoints avoiding A.
-- In the latter case the source itself joins the two paths inside An(A).
private theorem under_sep (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ht : t ∈ ancestors G (R 2)) : DSep (under G {t}) {t} {y} ∅ := by
  apply marginal_sep
  intro i it' iy
  have no : i ∉ ancestors (under G {t}) (R 2) :=
    fun ia => no_common_source hG hr hv i
      ⟨(mem_ancestors_singleton_iff _ _ _).mpr it',ia,iy⟩
  have ia : i ∈ ancestors G (R 2) := by
    obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp ht
    exact (mem_ancestors_iff_reaches _ _ _).mpr
      ⟨a,ha,(reach_mono (sub_under _ _) it').trans p⟩
  have avoid {v : Fin n} (p : Reach (under G {t}) i v) :
      Reach (under G (R 2)) i v := by
    have path := (reach_cut_last (Z := R 2) p).resolve_right no
    refine reach_mono ?_ path
    intro c j hj
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hj).1).1,(mem_sdiff.mp hj).2⟩
  exact no_color_bridge hr hv ((mem_ancestors_singleton_iff _ _ _).mpr (avoid it')) ia
    (avoid ((mem_ancestors_singleton_iff _ _ _).mp iy)) (fun _ h _ => h)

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

-- If t reaches no member of A, it cannot reach y either. In this
-- case the common-source obstruction applies in the original graph.
private theorem upstream_sep (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G t y (R 2))
    (ht : t ∉ ancestors G (R 2)) :
    DSep (bar G {t}) {t} {y} ∅ ∧ DSep G {t} (R 2) ∅ := by
  have ty : ¬ Reach G t y := by
    intro p
    exact no_directed_path_avoiding_A hG hr hv
      ((mem_ancestors_singleton_iff _ _ _).mpr ((reach_cut_last p).resolve_right ht))
  have no (i) (it' : Reach G i t) (ia : i ∈ ancestors G (R 2)) (iy : Reach G i y) :
      False := by
    obtain ⟨rank,le⟩ := hG
    apply no_common_source ⟨rank,le⟩ hr hv i
    refine ⟨(mem_ancestors_singleton_iff _ _ _).mpr ?_,?_,
      (mem_ancestors_singleton_iff _ _ _).mpr ?_⟩
    · exact reach_under_of_rank le _ it' (fun u hu => Or.inl (by rw [mem_singleton.mp hu]))
    · obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp ia
      refine (mem_ancestors_iff_reaches _ _ _).mpr ⟨a,ha,reach_under_of_no_through _ p ?_⟩
      rintro u hu ⟨_,q⟩
      obtain rfl := mem_singleton.mp hu
      exact ht ((mem_ancestors_iff_reaches _ _ _).mpr ⟨a,ha,q⟩)
    · apply reach_under_of_no_through _ iy
      rintro u hu ⟨_,q⟩
      obtain rfl := mem_singleton.mp hu
      exact ty q
  -- Every ancestor of A that cannot reach y must reach t. None of
  -- its parents can reach y, so a member of A outside An(y) could
  -- have been removed by the outcome clause of D.
  have ancestry := reduced_ancestry hG hr hv red
  have toY (a) (ha : a ∈ R 2) : Reach G a y := by
    by_contra hn
    apply (red a ha).2
    apply sep_by_ancestors
    · simpa using hn
    rw [← insert_eq, ← erase_eq, insert_erase ha]
    intro c hc cy i hi iy
    obtain ⟨b,hb,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    rcases ancestry b hb with q|q
    · exact no i ((p.trans q).head hi) (ancestors_parent_closed G _ hc hi) iy
    · exact cy (p.trans q)
  refine ⟨no_directed_bar_sep ty, marginal_sep ?_⟩
  intro i it' ia
  obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp ia
  exact no i it' ia (p.trans (toY a ha))

private theorem criterion_reduced (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G t y (R 2)) :
    C.HoldsSets G R := by
  simp [C, Crit.HoldsSets, Mut.graphSets, roleUnion, hr.treatment, hr.outcome]
  by_cases ht : t ∈ ancestors G (R 2)
  · refine Or.inr (Or.inr ⟨under_sep hG hr hv ht, DSep.symm ?_⟩)
    by_contra hf
    obtain ⟨u,_,huy,hu⟩ := out_bridge hr ht hf
    exact no_color_bridge hr hv (seed_mem_ancestors _ _ (mem_singleton_self t)) ht huy hu
  · exact Or.inl (upstream_sep hG hr hv red ht)


theorem noBridge (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ht : t ∈ ancestors G (R 2)) (hf : ¬ DSep G {t} {y} (R 2)) : False := by
  obtain ⟨u,_,huy,hu⟩ := out_bridge hr ht (fun s => hf s.symm)
  exact no_color_bridge hr hv (seed_mem_ancestors _ _ (mem_singleton_self t)) ht huy hu
end GraphConclusion

theorem necessary : Formula.SetNecessary F (C.pruned D) := by
  intro n G hG R t y hr hv
  change Crit.Pruned C D G R
  classical
  induction hm : (R 2).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases hd : ∃ v ∈ R 2, (D 0).HoldsSets G (isolateRole R 0 v)
    · obtain ⟨v,hin,hd⟩ := hd
      apply Crit.Pruned.step R 0 v hin hd
      have lt : (remove R 0 v 2).card < m := by
        change (Function.update R 2 (R 2 \ {v}) 2).card < m
        rw [Function.update_self, ← erase_eq]
        exact (card_erase_lt_of_mem hin).trans_eq hm
      refine ih _ lt (remove R 0 v) (removed hr 0 v) ?_ rfl
      intro card M x
      rw [← removal_preserves hG hr v hin hd, hv card M x]
    · apply Crit.Pruned.base
      apply criterion_reduced hG hr hv
      intro v h
      exact not_or.mp (fun hh => hd ⟨v,h,(dropA_iff G hr v).mpr hh⟩)


theorem sinkStep {n : ℕ} {G : Graph (Fin n)} {t y : Fin n} {R : Fin 3 → Finset (Fin n)}
    (hg : Acyclic G) (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ht : t ∉ ancestors G (R 2)) :
    DSep G {t} (R 2) ∅ ∨
    ∃ i ∈ R 2, (DSep G {t} {i} (R 2 \ {i}) ∨ DSep G {y} {i} (R 2 \ {i})) ∧
      SetFormula.ValidAll G (F.bindSets ![{t},{y},R 2 \ {i}]) t y := by
  by_cases d : ∃ i ∈ R 2, (D 0).HoldsSets G (isolateRole R 0 i)
  · obtain ⟨i,hi,u⟩ := d
    refine .inr ⟨i,hi,(dropA_iff _ hr _).mp u,?_⟩
    have e : remove R 0 i = ![{t},{y},R 2 \ {i}] := by
      funext j
      rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) j with rfl|rfl|rfl
      · exact (removed hr 0 i).treatment
      · exact (removed hr 0 i).outcome
      · rfl
    rw [← e]
    intro c N x
    rw [← removal_preserves hg hr i hi u,hv c N x]
  exact .inl (upstream_sep hg hr hv (fun i hi => not_or.mp
    (fun u => d ⟨i,hi,(dropA_iff _ hr _).mpr u⟩)) ht).2

end Short
namespace Front
/-- The shape: (sum_{a, b} P(a | b, t) P(b | t) (sum_{t} P(t) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 ∅) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((({T} ⊥ {Y} | {A, B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({T} ⊥ {A, B} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [2, 3] []) (.dsep ⟨[0], []⟩ [0] [1] [2, 3])))

/-- When a variable `C` may be removed, from A: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); from B: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

variable {n : ℕ} {G : Graph (Fin n)} {t y k : Fin n}
    {Z B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
abbrev X (n : ℕ) := Fin n → Fin 2

def score (P : Law (Fin n)) (t y : Fin n) (Z : Finset (Fin n)) (x : X n) :=
  ∑ z ∈ off Z x, cond P Z {t} z *
    ∑ u : Fin 2, cond P {t} ∅ (Function.update z t u) *
      cond P {y} (insert t Z) (Function.update z t u)

def Good (G : Graph (Fin n)) (t y : Fin n) (Z : Finset (Fin n)) :=
  ∀ (M : Net G) x, score M.joint t y Z x = M.effect t y x

theorem start (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    Good G t y (R 2 ∪ R 3) := by
  intro M x
  rw [← hv (fun _ => 2) M x]
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    hr.treatment, hr.outcome, singleton_union, SetFormula.eval_sum,
    SetFormula.eval_mul, SetFormula.eval_prob]
  unfold score
  refine sum_congr rfl fun z _ => ?_
  rw [condChain M (R 3) (R 2),union_comm (R 3) {t},singleton_union]
  have eq (f : X n → ℝ) :
      ∑ w ∈ off {t} z, f w = ∑ u, f (Function.update z t u) := by
    rw [← insert_empty_eq,sum_off_insert (notMem_empty t),off_empty,sum_singleton]
  rw [mul_comm (cond _ (R 3) _ _),mul_assoc]
  exact congrArg _ (congrArg _ (eq (fun w => cond M.joint {t} ∅ w * cond M.joint {y} (insert t (R 2 ∪ R 3)) w)).symm)

theorem total (hg : Acyclic G) (M : Net G) (x : X n) : marg M.joint ∅ x = 1 := by
  rw [marg_empty, ← M.doJoint_empty x, M.sum_doJoint hg]

theorem margT (hg : Acyclic G) (M : Net G) (i : Fin n) (x : X n) :
    cond M.joint {i} ∅ x = marg M.joint {i} x := by
  rw [cond, union_empty, total hg, div_one]

theorem drop (hg : Acyclic G) (ht : t ∉ Z) (_hy : y ∉ Z)
    (hk : k ∉ Z) (kt : k ≠ t) (ky : k ≠ y)
    (hd : DSep G {t} {k} Z ∨ DSep G {y} {k} (insert t Z))
    (hv : Good G t y (insert k Z)) : Good G t y Z := by
  intro M x
  rw [← hv M x,score,score,sum_off_insert hk]
  refine sum_congr rfl fun z _ => ?_
  simp only [mul_sum]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  let w := Function.update z t u
  have e (v : Fin 2) : Function.update (Function.update z k v) t u =
      Function.update w k v := Function.update_comm kt _ _ _
  have h₁ : k ∉ Z ∪ ({t} : Finset _) := by simp [hk,kt]
  have h₂ : k ∉ ({y} : Finset _) ∪ insert t Z := by simp [hk,kt,ky]
  have h₃ : k ∉ ({t} : Finset _) ∪ (∅ : Finset _) := by simp [kt]
  have chain (v : Fin 2) :
      cond M.joint (insert k Z) {t} (Function.update z k v) =
      cond M.joint Z {t} z * cond M.joint {k} (Z ∪ {t}) (Function.update z k v) := by
    rw [← singleton_union,condChain M,condEq _ h₁]
  simp only [e,condEq _ h₃, insert_comm t k, chain]
  rcases hd with d|d
  · have ec (v : Fin 2) : cond M.joint {k} (Z ∪ {t}) (Function.update z k v) =
        cond M.joint {k} (insert t Z) (Function.update w k v) := by
      rw [← e,union_comm,singleton_union,← singleton_union,markov hg M d.symm,markov hg M d.symm]
      exact (condEq _ (by simp [kt.symm,ht] : t ∉ ({k} : Finset _) ∪ Z) _ _).symm
    have combine (a : X n) :
        cond M.joint {k} (insert t Z) a * cond M.joint {y} (insert k (insert t Z)) a =
        cond M.joint (insert k {y}) (insert t Z) a := by
      simpa only [singleton_union, pair_comm k y] using (condChain M {k} {y} (insert t Z) a).symm
    simp only [ec, mul_assoc, mul_left_comm (cond M.joint {k} _ _) (cond M.joint {t} ∅ _),
      combine, ← mul_sum, sumCond M h₂]
    rfl
  · have ec (a : X n) : cond M.joint {y} (insert k (insert t Z)) a =
        cond M.joint {y} (insert t Z) a := by
      simpa only [singleton_union] using markov hg M d a
    simp only [ec,condEq _ h₂,← sum_mul,← chain,sumCond M h₁]
    rfl

def oneAt (t : Fin n) (x : X n) := Function.update x t 1

theorem pos (M : Net G) (S : Finset (Fin n)) (z : X n) : 0 < marg M.joint S z :=
  marg_pos (fun w => (prod_pos (fun i _ => M.pos i w (w i))).le) S (prod_pos (fun i _ => M.pos i z _))

theorem memOff {z w : X n} : z ∈ off Z w ↔ ∀ i ∉ Z, z i = w i := by simp [off]

theorem sumOne (ht : t ∉ Z) (f : X n → ℝ) :
    ∑ w ∈ off Z (oneAt t (nil _)), f w =
      ∑ z ∈ off Z (nil _), f (oneAt t z) := by
  symm
  apply sum_nbij' (oneAt t) (fun w => Function.update w t 0)
  · intro z hz
    refine memOff.mpr fun i hi => ?_
    by_cases h : i = t
    · simp [oneAt,h]
    simp only [oneAt,Function.update_of_ne h,(memOff.mp hz) _ hi]
  · intro w hw
    refine memOff.mpr fun i hi => ?_
    by_cases h : i = t
    · simp [nil,h]
    simp only [Function.update_of_ne h,(memOff.mp hw) _ hi,oneAt]
  · intro z hz
    have e : z t = 0 := (memOff.mp hz) t ht
    rw [oneAt, Function.update_idem,← e,Function.update_eq_self]
  · intro w hw
    have e : w t = 1 := ((memOff.mp hw) t ht).trans (Function.update_self _ _ _)
    rw [oneAt,Function.update_idem,← e,Function.update_eq_self]
  · exact fun _ _ => rfl

-- Clear the treatment marginal and the denominator of the diagonal term.
theorem equation (hg : Acyclic G) (ht : t ∉ Z)
    (hv : Good G t y Z) (M : Net G) :
    let x := nil (Fin n)
    let D := insert t Z
    ∑ z ∈ off Z x, (marg M.joint D (oneAt t z) * marg M.joint {t} x *
        marg M.joint (insert y D) z) / marg M.joint D z =
      marg M.joint {t} (oneAt t x) * M.effect t y (oneAt t x) -
        ∑ z ∈ off Z x, marg M.joint {t} (oneAt t x) *
          marg M.joint (insert y D) (oneAt t z) := by
  intro x D
  rw [eq_sub_iff_add_eq, ← hv,score,sumOne ht,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  have ez : z t = 0 := (memOff.mp hz) t ht
  have e₀ : Function.update (oneAt t z) t 0 = z := by
    rw [oneAt,Function.update_idem,← ez,Function.update_eq_self]
  have e₁ : Function.update (oneAt t z) t 1 = oneAt t z := Function.update_idem _ _ _
  have p₀ : marg M.joint {t} z = marg M.joint {t} x :=
    marg_congr _ _ (by simpa using ez)
  have p₁ : marg M.joint {t} (oneAt t z) = marg M.joint {t} (oneAt t x) :=
    marg_congr _ _ (by simp [oneAt])
  rw [Fin.sum_univ_two,e₀,e₁,margT hg,margT hg]
  unfold cond D
  rw [union_comm Z,singleton_union,singleton_union,p₀,p₁]
  have p := massPos M {t} (oneAt t x)
  have q := massPos M (insert t Z) (oneAt t z)
  rw [← mul_assoc,mul_div_cancel₀ _ p, mul_add, ← mul_assoc,← mul_div_assoc,
    mul_left_comm, mul_div_cancel₀ _ q]

-- Vary one conditional table along a line. Polynomial continuation lets us
-- test the equation at a zero of one of its denominators.
theorem pole (hg : Acyclic G) (ht : t ∉ Z) (hv : Good G t y Z)
    (M N : Net G) (u : ℝ)
    (hu : mass (line M N u) (insert t Z) = 0)
    (hn : ∀ z ∈ (off Z (nil (Fin n))).erase (nil _),
      marg (line M N u) (insert t Z) z ≠ 0) :
    marg (line M N u) (insert t Z) (oneAt t (nil _)) * mass (line M N u) {t} *
      mass (line M N u) (insert y (insert t Z)) = 0 := by
  let D := insert t Z
  let x := nil (Fin n)
  let w := oneAt t x
  let E (s : ℝ) := marg (fun a : X n =>
    if ∀ i ∈ ({t} : Finset _), a i = w i then
      ∏ i ∈ univ \ {t}, blend s (M.cpt i a (a i)) (N.cpt i a (a i)) else 0) {y} w
  have ep : Poly E := by
    unfold E marg
    apply sumP _ (fun a s => if ∀ i ∈ ({t} : Finset _), a i = w i then
      ∏ i ∈ univ \ {t}, blend s (M.cpt i a (a i)) (N.cpt i a (a i)) else 0)
    intro a _
    split
    · exact prodP _ (fun i s => blend s (M.cpt i a (a i)) (N.cpt i a (a i))) (fun _ _ => linear _ _)
    · exact const _
  let c (s : ℝ) := marg (line M N s) {t} w * E s -
    ∑ z ∈ off Z x, marg (line M N s) {t} w * marg (line M N s) (insert y D) (oneAt t z)
  have cp : Poly c :=
    ((margPoly M N {t} w).mul ep).sub (sumP _ (fun z s =>
      marg (line M N s) {t} w * marg (line M N s) (insert y D) (oneAt t z))
        (fun z _ => (margPoly M N _ _).mul (margPoly M N _ _)))
  have he (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 1) : E s = (along M N s hs he).effect t y w := by
    unfold E Model.effect
    congr 1
    funext z
    simp only [Model.doJoint,along,mem_singleton,forall_eq]
  exact isolateRatio (show x ∈ off Z x by simp [off])
    (fun z s => marg (line M N s) D z)
    (fun z s => marg (line M N s) D (oneAt t z) * mass (line M N s) {t} *
      marg (line M N s) (insert y D) z)
    c u cp (fun _ => margPoly M N _ _)
    (fun _ => ((margPoly M N _ _).mul (massPoly M N _)).mul (margPoly M N _ _))
    (fun s hs he' => by unfold c; rw [he s hs he']; exact equation hg ht hv (along M N s hs he'))
    (fun s hs he' i _ => massPos (along M N s hs he') _ i) hu hn

theorem margFix (M : Net G) (hk : k ∉ B) (z : X n) (u : Fin 2) :
    marg M.joint (insert k B) (Function.update z k u) =
    ∑ a ∈ univ.filter (fun a : X n => ∀ i ∈ insert k B, a i = z i),
      M.joint (Function.update a k u) := by
  unfold marg
  simp only [sum_filter,mem_insert,forall_eq_or_imp,Function.update_self]
  rw [← sum_filter, ← sum_filter]
  refine sum_nbij' (fun a => Function.update a k (z k)) (fun a => Function.update a k u)
    ?_ ?_ ?_ ?_ ?_
  · intro a ha
    refine mem_filter.mpr ⟨mem_univ _,Function.update_self _ _ _,fun i hi => ?_⟩
    have ne : i ≠ k := by rintro rfl; contradiction
    rw [Function.update_of_ne ne,(mem_filter.mp ha).2.2 i hi,Function.update_of_ne ne]
  · intro a ha
    refine mem_filter.mpr ⟨mem_univ _,Function.update_self _ _ _,fun i hi => ?_⟩
    have ne : i ≠ k := by rintro rfl; contradiction
    rw [Function.update_of_ne ne,(mem_filter.mp ha).2.2 i hi,Function.update_of_ne ne]
  · intro a ha
    rw [Function.update_idem,← (mem_filter.mp ha).2.1,Function.update_eq_self]
  · intro a ha
    rw [Function.update_idem,← (mem_filter.mp ha).2.1,Function.update_eq_self]
  · intro a ha
    rw [Function.update_idem,← (mem_filter.mp ha).2.1,Function.update_eq_self]

-- At a sink a constant shift in its table shifts each conditional
-- probability of zero by exactly the same amount.
theorem shift (M : Net G) (ho : ∀ i, k ∉ G i) (r : ℝ) :
    ∃ (N : Net G) (u : ℝ),
      (∀ S : Finset (Fin n), k ∉ S → ∀ z : X n,
        marg (line M N u) (insert k S) z = marg M.joint (insert k S) z -
          (if z k = 0 then r else -r) * marg M.joint S z) ∧
      (∀ S : Finset (Fin n), k ∉ S → ∀ z : X n,
        marg (line M N u) S z = marg M.joint S z) := by
  obtain ⟨a,_,ha⟩ := univ.exists_min_image (fun z => M.cpt k z 0) ⟨nil _,mem_univ _⟩
  let d := M.cpt k a 0 / 2
  have hd : 0 < d := half_pos (M.pos k a 0)
  have h (z) : 0 < M.cpt k z 0 - d ∧ M.cpt k z 0 - d < 1 := by
    have e := M.norm k z
    rw [Fin.sum_univ_two] at e
    unfold d
    constructor <;> linarith only [M.pos k a 0,ha z (mem_univ _),M.pos k z 1,e]
  let N := toss M k (fun z => M.cpt k z 0 - d)
    (fun z w e => by rw [M.local_ _ _ _ e]) h
  let u := r / d
  have en (z : X n) : blend u (M.cpt k z (z k)) (N.cpt k z (z k)) =
      M.cpt k z (z k) - (if z k = 0 then r else -r) := by
    have e := M.norm k z
    rw [Fin.sum_univ_two] at e
    have ud : u * d = r := div_mul_cancel₀ _ hd.ne'
    simp only [N,toss,ite_true,blend]
    rcases (show ∀ b : Fin 2, b = 0 ∨ b = 1 by decide) (z k) with h'|h'
    · rw [h',ite_eq_left rfl, ite_eq_left rfl]; linarith
    · rw [h',ite_eq_right (by decide),ite_eq_right (by decide)]
      linarith only [ud,congrArg (fun s => u*s) e]
  have ep (z : X n) : line M N u z = M.joint z -
      (if z k = 0 then r else -r) *
        (M.joint (Function.update z k 0) + M.joint (Function.update z k 1)) := by
    let q := ∏ i ∈ univ.erase k, M.cpt i z (z i)
    have f (b : Fin 2) : M.joint (Function.update z k b) = M.cpt k z b * q := by
      have e (i) : M.cpt i (Function.update z k b) = M.cpt i z :=
        M.local_ _ _ _ fun j hj => Function.update_of_ne
          (show j ≠ k by rintro rfl; exact ho _ hj) _ _
      rw [decomp M k,e,Function.update_self]
      congr 1
      exact prod_congr rfl fun i hi => by rw [e,Function.update_of_ne (ne_of_mem_erase hi)]
    have eq : (∏ i ∈ univ.erase k, blend u (M.cpt i z (z i)) (N.cpt i z (z i))) = q := by
      apply prod_congr rfl
      intro i hi
      simp [N,toss,ne_of_mem_erase hi,blend]
      ring
    have e := M.norm k z
    rw [Fin.sum_univ_two] at e
    rw [line,← mul_prod_erase _ _ (mem_univ k),eq,en,f,f,← add_mul,e,one_mul,
      decomp M k,sub_mul]
  have main (S : Finset (Fin n)) (hs : k ∉ S) (z : X n) :
      marg (line M N u) (insert k S) z = marg M.joint (insert k S) z -
          (if z k = 0 then r else -r) * marg M.joint S z := by
    rw [← sum_marg_insert M.joint hs z,Fin.sum_univ_two,margFix M hs,margFix M hs]
    unfold marg
    simp only [sum_filter,← sum_add_distrib,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun w _ => ?_
    by_cases hw : ∀ i ∈ insert k S, w i = z i
    · simp only [ite_eq_left hw,ep,hw k (mem_insert_self _ _)]
    · simp only [ite_eq_right hw,add_zero,mul_zero,sub_zero]
  refine ⟨N,u,main,?_⟩
  intro S hs z
  rw [← sum_marg_insert (line M N u) hs,Fin.sum_univ_two,main _ hs,main _ hs]
  have e := sum_marg_insert M.joint hs z
  rw [Fin.sum_univ_two] at e
  simp only [Function.update_self,ite_true,show (1 : Fin 2) ≠ 0 by decide,ite_false,
    show ∀ b : Fin 2, marg M.joint S (Function.update z k b) = marg M.joint S z from
      fun b => marg_congr _ _ fun i hi => Function.update_of_ne
        (show i ≠ k by rintro rfl; contradiction) _ _]
  linarith only [e]

-- One isolated zero contradicts the off-diagonal equation whenever
-- the outcome still depends on the selected sink.
theorem exclude (hg : Acyclic G) (ht : t ∉ Z) (hv : Good G t y Z)
    (ho : ∀ i, k ∉ G i) (ky : k ≠ y)
    (hb : k ∉ B) (he : insert t Z = insert k B)
    (M : Net G) (hc : cross M.joint B k y ≠ 0)
    (hd : ∀ z ∈ (off B (nil (Fin n))).erase (nil _), Different B k z M)
    (hm : k = t → cond M.joint {k} B (nil _) ≠ marg M.joint {k} (nil _)) : False := by
  let x := nil (Fin n)
  let r := cond M.joint {k} B x
  have er : r = marg M.joint (insert k B) x / marg M.joint B x := by
    simp only [r,cond,singleton_union]
  have hr : 0 < r := er ▸ div_pos (pos _ _ _) (pos _ _ _)
  obtain ⟨N,u,hs,hu⟩ := shift M ho r
  have zx : x k = 0 := rfl
  have h₀ : mass (line M N u) (insert t Z) = 0 := by
    change marg _ _ x = _
    rw [he,hs _ hb,ite_eq_left zx,er,div_mul_cancel₀ _ (massPos M _ _),sub_self]
  have h₁ (z : X n) (hz : z ∈ off (insert t Z) x) (hn : z ≠ x) :
      marg (line M N u) (insert t Z) z ≠ 0 := by
    rw [he] at hz ⊢
    rw [hs _ hb]
    by_cases e : z k = 0
    · rw [ite_eq_left e]
      have h : z ∈ (off B x).erase x := by
        refine mem_erase.mpr ⟨hn,memOff.mpr fun i hi => ?_⟩
        by_cases p : i = k
        · subst i; exact e
        · exact memOff.mp hz _ (by simp [hi,p])
      intro eq
      apply hd _ h
      change r = _
      rw [cond,singleton_union,eq_div_iff (massPos M _ _)]
      exact (sub_eq_zero.mp eq).symm
    · rw [ite_eq_right e,neg_mul,sub_neg_eq_add]
      exact (add_pos (pos M _ _) (mul_pos hr (pos M _ _))).ne'
  have h₂ : marg (line M N u) (insert t Z) (oneAt t x) ≠ 0 := by
    apply h₁
    · refine memOff.mpr fun i hi => Function.update_of_ne ?_ _ _
      exact fun e => hi (e.symm ▸ mem_insert_self _ _)
    · intro e
      have := congrFun e t
      simp [oneAt,x,nil] at this
  have h₃ : mass (line M N u) {t} ≠ 0 := by
    change marg _ _ x ≠ _
    by_cases e : k = t
    · subst t
      rw [← insert_empty_eq,hs _ (notMem_empty _),ite_eq_left zx,total hg,mul_one,insert_empty_eq]
      exact sub_ne_zero.mpr (Ne.symm (hm rfl))
    · rw [hu _ (by simp [e])]
      exact massPos _ _ _
  have hz := pole hg ht hv M N u h₀ (by
    intro z hz
    exact h₁ z (memOff.mpr fun i hi =>
      memOff.mp (mem_of_mem_erase hz) i (fun h => hi (mem_insert_of_mem h))) (ne_of_mem_erase hz))
  have hy := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero h₂ h₃)
  change marg _ _ x = 0 at hy
  rw [he,insert_comm y k,hs _ (by simp [ky,hb]),ite_eq_left zx,er,sub_eq_zero,div_mul_eq_mul_div,
      eq_div_iff (massPos M _ _)] at hy
  exact hc (sub_eq_zero.mpr hy)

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

theorem subGood {H : Graph (Fin n)} (hs : H.Sub G) (hv : Good G t y Z) :
    Good H t y Z := fun M x => hv (M.lift hs) x

theorem barSub (G : Graph (Fin n)) (S : Finset (Fin n)) : (bar G S).Sub G := by
  intro i
  unfold bar
  split <;> simp

theorem underSub (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ h => (mem_sdiff.mp h).1

theorem rootEffect (hg : Acyclic G) (h : G t = ∅) (M : Net G) (x : X n) :
    M.effect t y x = cond M.joint {y} {t} x := by
  have eq (S : Finset (Fin n)) : marg M.joint (insert t S) x =
      M.cpt t x (x t) * marg (M.doJoint {t} x) S x := by
    unfold marg
    rw [mul_sum]
    simp only [sum_filter, mem_insert, forall_eq_or_imp]
    refine sum_congr rfl fun w _ => ?_
    by_cases hs : ∀ i ∈ S, w i = x i
    · by_cases ht : w t = x t
      · have e := M.local_ t w x (by simp [h])
        simp only [ht,true_and,ite_true,Model.doJoint,mem_singleton,forall_eq,
          ← erase_eq,decomp M t w,e]
      · simp [ht,Model.doJoint]
    · simp [hs]
  have e := eq ∅
  rw [insert_empty_eq,marg_empty,M.sum_doJoint hg,mul_one] at e
  rw [cond,union_comm,singleton_union,eq,e,mul_div_cancel_left₀ _ (M.pos _ _ _).ne']
  rfl

-- Other sink variables can be ignored in tests by making them independent.
theorem smaller (hg : Acyclic G) (rt : G t = ∅)
    (ht : t ∉ insert k Z) (hy : y ∉ insert k Z)
    (hk : k ∉ Z) (ho : ∀ i, k ∉ G i)
    (hv : Good G t y (insert k Z)) : Good G t y Z := by
  simp only [mem_insert,not_or] at ht hy
  let H := bar G {k}
  have hs : H.Sub G := barSub _ _
  have ha := acyclic_subgraph hg hs
  have hh : H t = ∅ := by simp [H,bar,ht.1,rt]
  have hd : Detached H k :=
    ⟨by simp [H,bar],fun j h => ho j (hs _ h)⟩
  have hv' := drop ha ht.2 hy.2 hk (Ne.symm ht.1) (Ne.symm hy.1)
    (.inl (sepDetached hd ht.1 ht.2 hk)) (subGood hs hv)
  intro M x
  let N : Net H := {
    cpt := (reset M k).cpt
    norm := (reset M k).norm
    pos := (reset M k).pos
    local_ := by
      intro i z w h
      by_cases e : i = k
      · simp [reset,toss,e]
      · exact (reset M k).local_ _ _ _ (by simpa [H,bar,e] using h) }
  have e (S : Finset (Fin n)) (hk : k ∉ S) (z : X n) :
      marg M.joint S z = marg N.joint S z :=
    (sameMarginSink hg ho M (reset M k) (fun i hi => by simp [reset,toss,hi]) S hk z).symm
  have c (U W : Finset (Fin n)) (hu : k ∉ U) (hw : k ∉ W) (z : X n) :
      cond M.joint U W z = cond N.joint U W z := by
    rw [cond,cond,e W hw,e _ (by simp [hu,hw])]
  rw [rootEffect hg rt, c {y} {t} (by simp [Ne.symm hy.1]) (by simp [Ne.symm ht.1]),
    ← rootEffect ha hh, ← hv' N]
  have kt : k ∉ ({t} : Finset _) := by simp [Ne.symm ht.1]
  simp only [score,c Z {t} hk kt,c {t} ∅ kt (notMem_empty _),
    c {y} (insert t Z) (by simp [Ne.symm hy.1]) (by simp [Ne.symm ht.1,hk])]

def Sinks (G : Graph (Fin n)) (S : Finset (Fin n)) :=
  ∀ i ∈ S, ∀ j, i ∉ G j

-- If a second sink cannot distinguish the chosen sink's conditional
-- probabilities, delete that second sink and apply induction.
theorem sinkDrop (hg : Acyclic G) (rt : G t = ∅) (kt : k ≠ t) (ky : k ≠ y)
    (ho : ∀ i, k ∉ G i) (ht : t ∉ Z) (hy : y ∉ Z) (hk : k ∉ Z)
    (hs : Sinks G Z) (hv : Good G t y (insert k Z)) :
    DSep G {t} {k} Z ∨ DSep G {y} {k} (insert t Z) := by
  induction Z using Finset.strongInduction with
  | H Z ih =>
    by_cases h : ∃ v ∈ Z, DSep G {k} {v} (insert t (Z.erase v))
    · obtain ⟨v,hvZ,hd⟩ := h
      have ne : v ≠ k := by rintro rfl; contradiction
      have e : insert v (insert k (Z.erase v)) = insert k Z := by rw [insert_comm,insert_erase hvZ]
      have g : Good G t y (insert k (Z.erase v)) :=
        smaller hg rt (by rw [e]; simp [Ne.symm kt,ht]) (by rw [e]; simp [Ne.symm ky,hy])
          (by simp [ne]) (hs v hvZ) (by rw [e]; exact hv)
      rcases ih _ (erase_ssubset hvZ) (fun h => ht (mem_of_mem_erase h))
        (fun h => hy (mem_of_mem_erase h)) (fun h => hk (mem_of_mem_erase h))
        (fun i hi => hs i (mem_of_mem_erase hi)) g with d|d
      · left
        simpa only [insert_erase hvZ] using (addCond hg d.symm (.inr hd)).symm
      · right
        simpa only [insert_comm v t,insert_erase hvZ] using (addCond hg d.symm (.inl hd)).symm
    by_cases h₁ : DSep G {t} {k} Z
    · exact .inl h₁
    right
    by_contra h₂
    have hb : k ∉ insert t Z := by simp [kt,hk]
    have full : ∀ v ∈ insert t Z, ¬ DSep G {k} {v} ((insert t Z).erase v) := by
      intro v he
      rcases mem_insert.mp he with rfl|he
      · rw [erase_insert ht]
        exact fun p => h₁ p.symm
      · have vt : v ≠ t := by rintro rfl; contradiction
        rw [erase_insert_of_ne vt.symm]
        exact fun p => h ⟨_,he,p⟩
    obtain ⟨M,hc,hd⟩ := separate (y := y) hg hb full (fun e => h₂ e.symm)
    exact exclude hg (by simp [Ne.symm kt,ht]) hv ho ky hb (insert_comm _ _ _) M hc hd
      (fun e => (kt e).elim)

theorem rootSep (hg : Acyclic G) (rt : G t = ∅) (ty : t ≠ y)
    (ht : t ∉ Z) (hy : y ∉ Z) (hs : Sinks G Z) (hv : Good G t y Z) :
    DSep G {t} {y} Z := by
  induction Z using Finset.induction_on with
  | empty =>
    apply DSep.symm
    apply byCond hg
    intro M
    rw [insert_empty_eq,← rootEffect hg rt,← hv M,score,off_empty,sum_singleton,
      show cond M.joint ∅ {t} (nil _) = 1 by rw [cond,empty_union,div_self (massPos M _ _)],one_mul]
    exact (cond_total _ (notMem_empty t) ty.symm _ (fun _ => pos M _ _)).symm
  | @insert k Z hk ih =>
    simp only [mem_insert,not_or] at ht hy
    have sk := hs k (mem_insert_self _ _)
    have s : Sinks G Z := fun i hi => hs i (mem_insert_of_mem hi)
    have d := sinkDrop hg rt (Ne.symm ht.1) (Ne.symm hy.1) sk ht.2 hy.2 hk s hv
    have a := ih ht.2 hy.2 s (drop hg ht.2 hy.2 hk (Ne.symm ht.1) (Ne.symm hy.1) d hv)
    rcases d with d|d
    · exact addCond hg a (.inl d)
    · exact (addCond hg a.symm (.inr d)).symm

theorem flipLaw (M : Net G) (t : Fin n) :
    ∃ N : Net G, ∀ S, mass N.joint S = marg M.joint S (flipAt t (nil _)) := by
  let N : Net G := {
    cpt := fun i z u => M.cpt i (flipAt t z) (if i = t then u else flipBit u)
    local_ := by
      intro i z w e
      have h : M.cpt i (flipAt t z) = M.cpt i (flipAt t w) :=
        M.local_ _ _ _ fun j hj => by simp [flipAt,e j hj]
      rw [h]
    pos := fun _ _ _ => M.pos _ _ _
    norm := by
      intro i z
      have h := M.norm i (flipAt t z)
      by_cases e : i = t
      · simpa [e] using h
      rw [Fin.sum_univ_two] at h ⊢
      simpa [e,flipBit,add_comm] using h }
  refine ⟨N,fun S => ?_⟩
  unfold mass marg
  rw [sum_filter,sum_filter]
  apply Fintype.sum_equiv (flipEquiv t)
  intro z
  have eq : flipEquiv t z = flipAt t z := rfl
  rw [eq]
  have same (i) : flipAt t z i = flipAt t (nil _) i ↔ z i = 0 := by
    by_cases e : i = t
    · simp [e,flipAt,nil]
    simp only [flipAt,e,ite_false,nil]
    exact (show Function.Involutive flipBit from flipBit_flipBit).injective.eq_iff
  split_ifs with h h' h'
  · rfl
  · exact (h' (fun i hi => (same i).mpr (h i hi))).elim
  · exact (h (fun i hi => (same i).mp (h' i hi))).elim
  · rfl

theorem differs (hg : Acyclic G) (ht : t ∉ Z) (hk : k ∈ Z)
    (h : ¬ DSep G {t} {k} (Z.erase k)) :
    ∃ M : Net G, cond M.joint {t} Z (nil _) ≠ marg M.joint {t} (nil _) := by
  by_contra! he
  have kt : k ≠ t := by rintro rfl; contradiction
  apply h
  apply distinguish hg ht hk (z := flipAt t (nil _)) (by simp [kt,flipAt,nil,flipBit])
  intro M
  obtain ⟨N,hn⟩ := flipLaw M t
  have e := he N
  unfold cond at e
  change mass N.joint _ / mass N.joint _ = mass N.joint _ at e
  rw [hn,hn,hn] at e
  rw [he M,cond,e]
  exact marg_congr _ _ (by simp [flipAt,nil])

theorem genMarg (G : Graph (Fin n)) (Z : Finset (Fin n)) (t : Fin n) :
    Generic G (fun M => cond M.joint {t} Z (nil _) ≠ marg M.joint {t} (nil _)) := by
  apply genLaw _ (fun p => mass p ({t} ∪ Z) - mass p {t} * mass p Z)
  · intro M
    rw [cond, ne_eq,div_eq_iff (massPos M _ _),ne_eq,sub_eq_zero]
    rfl
  · exact fun M N => (massPoly M N _).sub ((massPoly M N _).mul (massPoly M N _))

theorem sinkT (hg : Acyclic G) (ht : t ∉ Z) (ty : t ≠ y)
    (ho : ∀ i, t ∉ G i) (hv : Good G t y Z)
    (full : ∀ v ∈ Z, ¬ DSep G {t} {v} (Z.erase v)) (ne : Z.Nonempty) :
    DSep G {t} {y} Z := by
  by_contra bad
  obtain ⟨v,hvZ⟩ := ne
  let S := (off Z (nil (Fin n))).erase (nil _)
  obtain ⟨M,hc,hd⟩ := separate hg ht full bad
  have g : Generic G (fun M => cross M.joint Z t y ≠ 0) :=
    genLaw _ (fun P => cross P Z t y) (fun _ => Iff.rfl) (fun _ _ => crossPoly _ _ _ _ _)
  have e := genMany S (Different (G := G) Z t) (fun _ _ => genDiff _ _ _ _)
    (fun i hi => ⟨M,hd i hi⟩)
  obtain ⟨N,⟨c,d⟩,p⟩ := meet (genAnd g e.1) (genMarg G Z t) ⟨M,hc,hd⟩
    (differs hg ht hvZ (full v hvZ))
  exact exclude hg ht hv ho ty ht rfl N c d (fun _ => p)

theorem constantCond (hg : Acyclic G) (ht : t ∉ Z)
    (h : ∀ (M : Net G) (x : X n), cond M.joint {t} Z x = cond M.joint {t} ∅ x) :
    DSep G {t} Z ∅ := by
  apply complete hg
  intro i hi v hv M
  obtain rfl := mem_singleton.mp hi
  let x := nil (Fin n)
  have iv : i ≠ v := by rintro rfl; contradiction
  have d : Disjoint (Z.erase v) ({v} : Finset _) := by simp
  have d' : Disjoint (Z.erase v) (insert i {v}) := by simp [ht]
  have e := sumMargSet M.joint d x
  have a := sumMargSet M.joint d' x
  have ev : Z.erase v ∪ {v} = Z := by rw [union_comm,singleton_union,insert_erase hv]
  rw [union_insert,ev] at a
  rw [ev] at e
  have b : marg M.joint (insert i {v}) x =
      marg M.joint {i} x * marg M.joint {v} x := by
    rw [← a,← e,mul_sum]
    apply sum_congr rfl
    intro z hz
    have p := h M z
    rw [margT hg,cond,singleton_union,div_eq_iff (massPos M _ _)] at p
    rw [p]
    congr 1
    exact marg_congr _ _ (fun j hj => memOff.mp hz _ (by rw [mem_singleton.mp hj]; simp [ht]))
  rw [cross,insert_empty_eq,insert_empty_eq]
  change marg _ _ x * marg _ ∅ x - marg _ _ x * marg _ _ x = 0
  rw [total hg,b,mul_one,sub_self]

theorem obs (hg : Acyclic G) (ht : t ∉ Z) (hy : y ∉ Z)
    (hd : DSep G {t} {y} Z) (hv : Good G t y Z) (M : Net G) (x : X n) :
    cond M.joint {y} {t} x = M.effect t y x := by
  have e (z : X n) :
      (∑ u : Fin 2, cond M.joint {t} ∅ (Function.update z t u) *
        cond M.joint {y} (insert t Z) (Function.update z t u)) =
        cond M.joint {y} (insert t Z) z := by
    have d (w : X n) : cond M.joint {y} (insert t Z) w = cond M.joint {y} Z w := by
      simpa only [singleton_union] using markov hg M hd.symm w
    by_cases ty : t = y
    · subst t
      exact False.elim (noSelf hy M (by
        have p := markov hg M hd (nil _)
        simp only [cond,singleton_union] at p
        exact sub_eq_zero.mpr ((div_eq_div_iff (massPos M _ _) (massPos M _ _)).mp p)))
    simp only [d,condEq _ (show t ∉ ({y} : Finset _) ∪ Z by simp [ty,ht]),← sum_mul]
    rw [sum_cond_one M.joint (notMem_empty _) _ (by rw [total hg]; norm_num),one_mul]
  have d (z : X n) : cond M.joint Z {t} z * cond M.joint {y} (insert t Z) z =
      marg M.joint (Z ∪ ({y} ∪ {t})) z / marg M.joint {t} z := by
    have p := condChain M Z {y} {t} z
    rw [union_comm Z {t},singleton_union t Z] at p
    rw [← p,cond,union_comm {y} Z,union_assoc]
  have dis : Disjoint Z ({y} ∪ ({t} : Finset _)) := by simp [hy,ht]
  rw [← hv M x,score]
  have den (z : X n) (hz : z ∈ off Z x) : marg M.joint {t} z = marg M.joint {t} x :=
    marg_congr _ _ fun i hi => memOff.mp hz i (by rwa [mem_singleton.mp hi])
  simp only [e,d]
  rw [cond,← sumMargSet M.joint dis x,sum_div]
  exact sum_congr rfl fun z hz => by rw [den z hz]

theorem underCase (hg : Acyclic G) (ty : t ≠ y) (ht : t ∉ Z) (hy : y ∉ Z)
    (ho : ∀ i, t ∉ G i) (hv : Good G t y Z) :
    (∀ (M : Net G) (x : X n), cond M.joint {t} Z x = cond M.joint {t} ∅ x) ∨
    (DSep G {t} {y} Z ∧ DSep G {t} {y} ∅) := by
  induction Z using Finset.strongInduction with
  | H Z ih =>
    by_cases h : ∃ k ∈ Z, DSep G {t} {k} (Z.erase k)
    · obtain ⟨k,hk,hd⟩ := h
      have ht' : t ∉ Z.erase k := fun h => ht (mem_of_mem_erase h)
      have hy' : y ∉ Z.erase k := fun h => hy (mem_of_mem_erase h)
      have g := drop hg ht' hy' (notMem_erase k Z) (by rintro rfl; contradiction)
        (by rintro rfl; contradiction) (.inl hd) (by rwa [insert_erase hk])
      rcases ih _ (erase_ssubset hk) ht' hy' g with p|⟨p,q⟩
      · left
        intro M x
        have a := markov hg M hd x
        rw [singleton_union,insert_erase hk] at a
        exact a.trans (p M x)
      · exact .inr ⟨by simpa only [insert_erase hk] using addCond hg p (.inl hd),q⟩
    by_cases he : Z.Nonempty
    · have d := sinkT hg ht ty ho hv (fun i hi hi' => h ⟨i,hi,hi'⟩) he
      have e := noObsBias hg ty.symm (obs hg ht hy d hv)
      have eq : under G {t} = G := by
        funext i
        simp [under,← erase_eq,erase_eq_of_notMem (ho i)]
      exact .inr ⟨d,eq ▸ e⟩
    · rw [not_nonempty_iff_eq_empty.mp he]
      exact .inl (fun _ _ => rfl)

theorem restore (S : Finset (Fin n)) (hs : S ⊆ Z)
    (h : DSep (under G S) {t} {y} Z) : DSep G {t} {y} Z := by
  induction S using Finset.induction_on with
  | empty => simpa using h
  | @insert k S hk ih =>
    have eq : under G (insert k S) = under (under G S) {k} := by
      funext i
      ext j
      simp [under]
      tauto
    rw [eq] at h
    exact ih (fun i hi => hs (mem_insert_of_mem hi)) (uncutCond (hs (mem_insert_self _ _)) h)

-- Hold every use of the treatment fixed at its observed value.
def freeze (M : Net G) (t : Fin n) (x : X n) : Net (under G {t}) where
  cpt i z := M.cpt i (Function.update z t (x t))
  local_ i z w e := M.local_ _ _ _ fun j hj => by
    by_cases h : j = t
    · simp [h]
    · rw [Function.update_of_ne h,Function.update_of_ne h]
      exact e j (mem_sdiff.mpr ⟨hj,by simp [h]⟩)
  pos := fun _ _ _ => M.pos _ _ _
  norm := fun _ _ => M.norm _ _

theorem frozen (hg : Acyclic G) (h : DSep (under G {t}) {t} {y} Z)
    (M : Net G) (x : X n) :
    cond M.joint {y} (insert t Z) x = cond (freeze M t x).joint {y} Z x := by
  have e (S : Finset (Fin n)) (ht : t ∈ S) :
      marg M.joint S x = marg (freeze M t x).joint S x := by
    unfold marg
    rw [sum_filter,sum_filter]
    refine sum_congr rfl fun z _ => ?_
    split
    · next p =>
      have eq : Function.update z t (x t) = z := by rw [← p t ht,Function.update_eq_self]
      simp only [Model.joint,freeze,eq]
    · rfl
  have d := markov (acyclic_subgraph hg (underSub _ _)) (freeze M t x) h.symm x
  rw [singleton_union] at d
  rw [← d,cond,cond,e _ (by simp),e _ (by simp)]

theorem combine (hg : Acyclic G) (ty : t ≠ y) (ht : t ∉ Z)
    (h : DSep (under G {t}) {t} {y} Z) (p : DSep (bar G {t}) {t} {y} Z) :
    DSep G {t} {y} Z := by
  apply DSep.symm
  apply byCond hg
  intro M
  let N : Net (bar G {t}) := {
    cpt := (reset M t).cpt
    pos := (reset M t).pos
    norm := (reset M t).norm
    local_ := by
      intro i z w e
      by_cases k : i = t
      · simp [reset,toss,k]
      · exact (reset M t).local_ _ _ _ (by simpa [bar,k] using e) }
  have a := acyclic_subgraph hg (underSub G {t})
  have s (x : X n) : cond M.joint {y} (insert t Z) x = cond N.joint {y} Z x := by
    have q := markov (acyclic_subgraph hg (barSub _ _)) N p.symm x
    rw [singleton_union] at q
    rw [← q]
    change _ = cond (reset M t).joint {y} (insert t Z) x
    rw [frozen hg h,frozen hg h]
    have same := sameMarginSink a (t := t) (by simp [under]) (freeze (reset M t) t x)
      (freeze M t x) (fun i hi => by simp [freeze,reset,toss,hi])
    rw [cond,cond,same _ (by simp [ty,ht]),same _ ht]
  rw [s,cond_total M.joint ht ty.symm _ (fun _ => pos M _ _)]
  simp only [s,condEq N.joint (show t ∉ ({y} : Finset _) ∪ Z by simp [ht,ty]),← sum_mul,
    sum_cond_one M.joint ht _ (pos M _ _),one_mul]

theorem necessary : Formula.SetNecessary F (C.pruned D) := by
  intro n G hg R t y hr hv
  have ty : t ≠ y := by simpa [hr.treatment,hr.outcome] using hr.disjoint 0 1 (by decide)
  let Z := R 2 ∪ R 3
  have ht : t ∉ Z := by
    have e := disjoint_union_right.mpr ⟨hr.disjoint 0 2 (by decide),hr.disjoint 0 3 (by decide)⟩
    simpa [hr.treatment,Z] using e
  have hy : y ∉ Z := by
    have e := disjoint_union_right.mpr ⟨hr.disjoint 1 2 (by decide),hr.disjoint 1 3 (by decide)⟩
    simpa [hr.outcome,Z] using e
  have g : Good G t y Z := start hr hv
  have hb : DSep (bar G {t}) {t} {y} Z := by
    let H := under (bar G {t}) Z
    have hs : H.Sub G := fun i => (underSub _ _ i).trans (barSub _ _ i)
    have sink : Sinks H Z := fun _ hi _ e => (mem_sdiff.mp e).2 hi
    exact restore Z Subset.rfl (rootSep (acyclic_subgraph hg hs) (by simp [under,bar])
      ty ht hy sink (subGood hs g))
  have hu := acyclic_subgraph hg (underSub G {t})
  apply Crit.Pruned.base
  simp [C,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome]
  rcases underCase hu ty ht hy (by simp [under]) (subGood (underSub _ _) g) with h|⟨h,e⟩
  · exact .inr ⟨constantCond hu ht h,hb⟩
  · exact .inl ⟨combine hg ty ht h hb,e⟩

end

end Front
open IdTheory.SetTools
section Probabilities

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {t : ι} {U W Y Z : Finset ι}

theorem off_eq {z x : ∀ j, V j} (hz : z ∈ off U x) :
    ∀ i ∉ U, z i = x i := (mem_filter.mp hz).2

theorem sum_off_one (t : ι) (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off {t} x, f z = ∑ s : V t, f (Function.update x t s) := by
  simpa only [off_empty, sum_singleton, LawfulSingleton.insert_empty_eq] using
    sum_off_insert (notMem_empty t) x f
theorem pos_joint (M : Model G V) (S : Finset ι) (x : ∀ j, V j) :
    0 < marg M.joint S x := by
  simpa only [M.doJoint_empty] using M.marg_doJoint_pos ∅ S x

theorem chain_sets (M : Model G V) (A B W : Finset ι) (x : ∀ j, V j) :
    cond M.joint A (B ∪ W) x * cond M.joint B W x =
      cond M.joint (A ∪ B) W x := by
  unfold cond
  rw [union_assoc, div_mul_div_cancel₀ (pos_joint M (B ∪ W) x).ne']

end Probabilities
section Bindings

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem binding_disjoint (hR : Binding R t y) :
    t ∉ ({y} : Finset (Fin n)) ∧ t ∉ R 2 ∪ R 3 ∧
      Disjoint ({y} : Finset (Fin n)) (R 2 ∪ R 3) := by
  rw [← disjoint_singleton_left, ← disjoint_singleton_left, ← hR.treatment,
    ← hR.outcome, disjoint_union_right, disjoint_union_right]
  exact ⟨hR.disjoint 0 1 (by decide), ⟨hR.disjoint 0 2 (by decide),
    hR.disjoint 0 3 (by decide)⟩, hR.disjoint 1 2 (by decide), hR.disjoint 1 3 (by decide)⟩

theorem binding_remove (hR : Binding R t y) (i : Fin 2) (v : Fin n) :
    Binding (remove R i v) t y := by
  have sub : ∀ j, remove R i v j ⊆ R j := by
    intro j
    by_cases hj : j = i.succ.succ
    · subst j
      rw [remove, Function.update_self]
      exact sdiff_subset
    · rw [remove, Function.update_of_ne hj]
  refine ⟨?_, ?_, fun j k hjk => disjoint_of_subset_left (sub j)
    (disjoint_of_subset_right (sub k) (hR.disjoint j k hjk))⟩
  · rw [remove, Function.update_of_ne, hR.treatment]
    exact fun h => (by have := congrArg Fin.val h; simp at this)
  · rw [remove, Function.update_of_ne, hR.outcome]
    exact fun h => (by have := congrArg Fin.val h; simp at this)

-- The role sets were disjoint, so precisely v was lost from their union.
theorem union_remove (hR : Binding R t y) (i : Fin 2) (v : Fin n)
    (hv : v ∈ R i.succ.succ) :
    R 2 ∪ R 3 = insert v (remove R i v 2 ∪ remove R i v 3) ∧
      v ∉ remove R i v 2 ∪ remove R i v 3 := by
  have cases : i = 0 ∨ i = 1 := by omega
  rcases cases with rfl | rfl
  · change v ∈ R 2 at hv
    change R 2 ∪ R 3 = insert v ((R 2 \ {v}) ∪ R 3) ∧ v ∉ (R 2 \ {v}) ∪ R 3
    have h3 := disjoint_left.mp (hR.disjoint 2 3 (by decide)) hv
    rw [sdiff_singleton_eq_erase, ← insert_union, insert_erase hv]
    simp [h3]
  · change v ∈ R 3 at hv
    change R 2 ∪ R 3 = insert v (R 2 ∪ (R 3 \ {v})) ∧ v ∉ R 2 ∪ (R 3 \ {v})
    have h2 := disjoint_left.mp (hR.disjoint 3 2 (by decide)) hv
    rw [sdiff_singleton_eq_erase, ← union_insert, insert_erase hv]
    simp [h2]

end Bindings
section Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

/-- Sum out the coordinates of A one at a time, keeping the values on S. -/
theorem sum_marg_set (f : (∀ j, V j) → ℝ) {A S : Finset ι}
    (h : Disjoint A S) (x : ∀ j, V j) :
    ∑ z ∈ off A x, marg f (A ∪ S) z = marg f S x := by
  induction A using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert v A hv ih =>
    obtain ⟨hvS, hAS⟩ := disjoint_insert_left.mp h
    have hv' : v ∉ A ∪ S := by simp [hv, hvS]
    rw [sum_off_insert hv, insert_union]
    simp only [sum_marg_insert f hv']
    exact ih hAS

theorem fixed_off {A S : Finset ι} (h : Disjoint A S)
    {z x : ∀ j, V j} (hz : z ∈ off A x) :
    ∀ i ∈ S, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i (disjoint_left.mp h.symm hi)

theorem marg_ne (S : Finset ι) (x : ∀ j, V j) :
    marg M.joint S x ≠ 0 := by
  rw [← M.doJoint_empty x]
  exact (M.marg_doJoint_pos ∅ S x).ne'

theorem chain (A Y W : Finset ι) (z : ∀ j, V j) :
    cond M.joint A W z * cond M.joint Y (A ∪ W) z =
      cond M.joint (A ∪ Y) W z := by
  unfold cond
  rw [union_assoc, union_left_comm Y A W, div_mul_div_comm,
    mul_comm (marg M.joint W z), mul_div_mul_left _ _ (marg_ne M _ _)]

theorem sum_cond_set {A Y W : Finset ι}
    (hAY : Disjoint A Y) (hAW : Disjoint A W) (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond M.joint (A ∪ Y) W z = cond M.joint Y W x := by
  unfold cond
  rw [union_assoc, ← sum_marg_set M.joint (disjoint_union_right.mpr ⟨hAY, hAW⟩) x,
    Finset.sum_div]
  refine sum_congr rfl fun z hz => ?_
  rw [marg_congr M.joint W (fixed_off hAW hz)]

theorem total {A Y W : Finset ι}
    (hAY : Disjoint A Y) (hAW : Disjoint A W) (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond M.joint A W z * cond M.joint Y (A ∪ W) z =
      cond M.joint Y W x := by
  simp only [chain]
  exact sum_cond_set M hAY hAW x

theorem weights_one {A W : Finset ι} (hAW : Disjoint A W) (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond M.joint A W z = 1 := by
  simpa [cond, div_self (marg_ne M W x)] using
    sum_cond_set M (disjoint_empty_right A) hAW x

variable (hG : Acyclic G)
include hG

theorem obs_rule1 {Y Z W : Finset ι} (hYZ : Disjoint Y Z)
    (hYW : Disjoint Y W) (hZW : Disjoint Z W) (hs : DSep G Y Z W)
    (x : ∀ j, V j) :
    cond M.joint Y (Z ∪ W) x = cond M.joint Y W x := by
  exact markov hG M hs x
/-- Either independence allows averaging over A given T and W, even
though the outcome factor conditions only on A and W. -/
theorem average {T Y A W : Finset ι}
    (hTA : Disjoint T A) (hYA : Disjoint Y A) (hTW : Disjoint T W)
    (hYW : Disjoint Y W) (hAW : Disjoint A W)
    (hs : DSep G T A W ∨ DSep G Y A W) (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond M.joint A (T ∪ W) z * cond M.joint Y (A ∪ W) z =
      cond M.joint Y W x := by
  rcases hs with ht | hy
  · simp only [obs_rule1 M hG hTA.symm hAW hTW ht.symm]
    exact total M hYA.symm hAW x
  · have hone := weights_one M (disjoint_union_right.mpr ⟨hTA.symm, hAW⟩) x
    calc
      _ = ∑ z ∈ off A x, cond M.joint A (T ∪ W) z * cond M.joint Y W x := by
        refine sum_congr rfl fun z hz => ?_
        rw [obs_rule1 M hG hYA hYW hAW hy z,
          cond_congr M.joint Y W (fixed_off (disjoint_union_right.mpr ⟨hYA.symm, hAW⟩) hz)]
      _ = _ := by rw [← Finset.sum_mul, hone, one_mul]
end Probability
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
  {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (M : Model G V) {X S K W T Y A B : Finset ι}

-- Split an assignment sum into successive sums over two disjoint blocks.
lemma sum_off_union (h : Disjoint A B) (x : ∀ j, V j)
    (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off (A ∪ B) x, f z = ∑ q ∈ off A x, ∑ z ∈ off B q, f z := by
  induction B using Finset.induction_on generalizing f with
  | empty => simp only [union_empty, off_empty, Finset.sum_singleton]
  | @insert i B hi ih =>
    obtain ⟨hiA, hab⟩ := disjoint_insert_right.mp h
    rw [union_insert, sum_off_insert (by simp [hi, hiA] : i ∉ A ∪ B), ih hab]
    simp only [sum_off_insert hi]

end

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {X Y Z T W U E L A B : Finset ι}

-- Work with functions of whole assignments, including inside the copy sum.
def p (U E : Finset ι) := cond M.joint U E
def q (X U E : Finset ι) (x : ∀ i, V i) := cond (M.doJoint X x) U E x

def mix (W : Finset ι) (weight f : (∀ i, V i) → ℝ) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off W x, weight z * f z

theorem p_fixed (hWU : Disjoint W U) (hWE : Disjoint W E)
    {x z : ∀ i, V i} (hz : z ∈ off W x) : p M U E z = p M U E x :=
  cond_congr _ _ _ (fixed_off (disjoint_union_right.mpr ⟨hWU, hWE⟩) hz)

theorem p_total (hWU : Disjoint W U) (hWE : Disjoint W E) :
    mix W (p M W E) (p M U (W ∪ E)) = p M U E :=
  funext (total M hWU hWE)

theorem total_empty (hWU : Disjoint W U) :
    mix W (p M W ∅) (p M U W) = p M U ∅ := by
  simpa only [union_empty] using p_total M hWU (disjoint_empty_right W)

theorem p_skip (hWE : Disjoint W E) (hWU : Disjoint W U) (hWL : Disjoint W L) :
    mix W (p M W E) (p M U L) = p M U L := by
  funext x
  unfold mix
  have hone : ∑ z ∈ off W x, p M W E z = 1 := weights_one M hWE x
  calc
    _ = ∑ z ∈ off W x, p M W E z * p M U L x := by
      refine sum_congr rfl fun z hz => ?_
      rw [p_fixed M hWU hWL hz]
    _ = _ := by rw [← Finset.sum_mul, hone, one_mul]

theorem mix_flat (hWU : Disjoint W U) (hUE : Disjoint U E)
    (f g : (∀ i, V i) → ℝ) (x : ∀ i, V i) :
    mix W (p M W E) (mix U f g) x =
      ∑ z ∈ off (W ∪ U) x, p M W E z * (f z * g z) := by
  rw [sum_off_union hWU]
  refine sum_congr rfl fun z _ => ?_
  rw [mix, Finset.mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [p_fixed M hWU.symm hUE hu]

theorem mix_split (hWU : Disjoint W U) (hWE : Disjoint W E)
    (f : (∀ i, V i) → ℝ) :
    mix (W ∪ U) (p M (W ∪ U) E) f =
      mix U (p M U E) (mix W (p M W (U ∪ E)) f) := by
  funext x
  rw [mix_flat M hWU.symm hWE, union_comm U W]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_assoc, mul_comm (p M U E z)]
  exact congrArg (· * f z) (chain_sets M W U E z).symm

-- The outer weight ignores the inner block. The final factor ignores
-- the outer block, so we may average the middle weight first.
theorem mix_swap (middle : (∀ i, V i) → ℝ) (hWU : Disjoint W U)
    (hUE : Disjoint U E) (hWY : Disjoint W Y) (hWL : Disjoint W L) :
    mix W (p M W E) (mix U middle (p M Y L)) =
      mix U (mix W (p M W E) middle) (p M Y L) := by
  funext x
  rw [mix_flat M hWU hUE, union_comm W U, sum_off_union hWU.symm]
  refine sum_congr rfl fun z _ => ?_
  rw [mix, Finset.sum_mul]
  refine sum_congr rfl fun u hu => ?_
  rw [p_fixed M hWY hWL hu, mul_assoc]

theorem mix_comm (hWU : Disjoint W U) (hUE : Disjoint U E)
    (hWL : Disjoint W L) (f : (∀ i, V i) → ℝ) :
    mix W (p M W E) (mix U (p M U L) f) =
      mix U (p M U L) (mix W (p M W E) f) := by
  funext x
  rw [mix_flat M hWU hUE, mix_flat M hWU.symm hWL, union_comm W U]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable (hG : Acyclic G)
include hG

theorem indep (hZU : Disjoint Z U) (hZE : Disjoint Z E) (hUE : Disjoint U E)
    (d : DSep G Z U E) :
    p M U (Z ∪ E) = p M U E :=
  funext (obs_rule1 M hG hZU.symm hUE hZE d.symm)

theorem indep0 (hZU : Disjoint Z U) (d : DSep G Z U ∅) :
    p M U Z = p M U ∅ := by
  simpa only [union_empty] using
    indep M hG hZU (disjoint_empty_right _) (disjoint_empty_right _) d


end
section Locality
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) {W U E : Finset ι}

-- Transport the inner assignments to the same values of U while
-- changing only the coordinates in W.
theorem mix_fixed (hWU : Disjoint W U) (hWE : Disjoint W E)
    {f : (∀ i, V i) → ℝ} (hf : ∀ {z x}, z ∈ off W x → f z = f x)
    {z x : ∀ i, V i} (hz : z ∈ off W x) :
    mix U (p M U E) f z = mix U (p M U E) f x := by
  let put (q r : ∀ i, V i) := fun i => if i ∈ U then r i else q i
  have mem (q r : ∀ i, V i) : put q r ∈ off U q :=
    mem_filter.mpr ⟨mem_univ _, fun i hi => ite_eq_right hi⟩
  have inv (q r v : ∀ i, V i) (hv : v ∈ off U q) : put q (put r v) = v := by
    funext i
    by_cases hi : i ∈ U
    · simp [put, hi]
    simp [put, hi, off_eq hv i hi]
  unfold mix
  refine sum_nbij' (put x) (put z) (fun v _ => mem x v) (fun v _ => mem z v)
    (inv z x) (inv x z) ?_
  intro v hv
  have hv' : v ∈ off W (put x v) := by
    refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
    by_cases hit : i ∈ U
    · simp [put, hit]
    rw [off_eq hv i hit, off_eq hz i hi]
    exact (ite_eq_right hit).symm
  rw [p_fixed M hWU hWE hv', hf hv']

theorem mix_ignore (hWE : Disjoint W E)
    {f : (∀ i, V i) → ℝ} (hf : ∀ {z x}, z ∈ off W x → f z = f x) :
    mix W (p M W E) f = f := by
  funext x
  have hone : ∑ z ∈ off W x, p M W E z = 1 := weights_one M hWE x
  unfold mix
  conv_rhs => rw [← one_mul (f x), ← hone, Finset.sum_mul]
  exact sum_congr rfl fun z hz => congrArg _ (hf hz)

end Locality

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
open Function
-- Shrinking either side and moving some of its nodes to the conditioning
-- set can only shrink the ancestral graph and the set of reachable nodes.
private theorem restrictDir {X Y Z X' Y' Z' : Finset ι} (h : DSepDir G X Y Z)
    (hx : X' ⊆ X) (hy : Y' ⊆ Y) (hz : Z ⊆ Z')
    (hs : X' ∪ Y' ∪ Z' ⊆ X ∪ Y ∪ Z) : DSepDir G X' Y' Z' := by
  have ha : ancestors G (X' ∪ Y' ∪ Z') ⊆ ancestors G (X ∪ Y ∪ Z) := by
    unfold ancestors
    induction Fintype.card ι with
    | zero => exact hs
    | succ k ih =>
      rw [iterate_succ_apply', iterate_succ_apply']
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
    rw [iterate_succ_apply', iterate_succ_apply']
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
end
section Removals
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) (hG : Acyclic G)
variable {T Y A B W : Finset ι}
include hG

noncomputable def expr (T Y A B : Finset ι) :=
  mix B (p M B T) (mix A (p M A B) (mix T (p M T A) (p M Y (T ∪ (A ∪ B)))))

theorem cutProb {X Z S : Finset ι} (d : DSep G X Z S) :
    p M X (Z ∪ S) = p M X S := funext (markov hG M d)

omit hG in
theorem mix_exchange (d : Disjoint W T) (L L' K K' : Finset ι)
    (e : ∀ z, p M W L z * p M T K z = p M T K' z * p M W L' z)
    (dt : Disjoint T L) (dw : Disjoint W K') (f : (∀ i, V i) → ℝ) :
    mix W (p M W L) (mix T (p M T K) f) =
    mix T (p M T K') (mix W (p M W L') f) := by
  funext x
  rw [mix_flat M d dt, mix_flat M d.symm dw, union_comm W T]
  exact sum_congr rfl fun z _ => by rw [← mul_assoc, e, mul_assoc]

theorem removeA (htA : Disjoint T A) (htB : Disjoint T B)
    (_hAY : Disjoint A Y) (_hAB : Disjoint A B)
    (hWT : Disjoint W T) (hWY : Disjoint W Y) (hWA : Disjoint W A) (hWB : Disjoint W B)
    (d : (DSep G B W A ∧ DSep G B W (T ∪ A)) ∨
         (DSep G B W A ∧ DSep G Y W (T ∪ (A ∪ B))) ∨
         (DSep G T W A ∧ DSep G T W (A ∪ B)) ∨
         (DSep G T W A ∧ DSep G Y W (T ∪ (A ∪ B))) ∨
         (DSep G T W (A ∪ B) ∧ DSep G (T ∪ (Y ∪ B)) W A)) :
    expr M T Y (W ∪ A) B = expr M T Y A B := by
  have hab := disjoint_union_right.mpr ⟨hWA,hWB⟩
  have hall := disjoint_union_right.mpr ⟨hWT,hab⟩
  rw [expr,expr,mix_split M hWA hWB,union_assoc W A B,union_left_comm T W]
  congr 1
  congr 1
  by_cases dy : DSep G Y W (T ∪ (A ∪ B))
  · rw [cutProb M hG dy,mix_swap M _ hWT (disjoint_union_right.mpr ⟨htA,htB⟩) hWY hall]
    suffices mix W (p M W (A ∪ B)) (p M T (W ∪ A)) = p M T A by rw [this]
    have g : DSep G B W A ∨ DSep G T W A := by
      rcases d with d|d|d|d|d
      · exact .inl d.1
      · exact .inl d.1
      · exact .inr d.1
      · exact .inr d.1
      · exact .inr (restrictSep d.2.symm subset_union_left Subset.rfl subset_union_right).symm
    rcases g with db|dt
    · rw [union_comm A B,cutProb M hG db.symm,p_total M hWT hWA]
    · rw [cutProb M hG dt,p_skip M hab hWT hWA]
  have c : ∀ z, p M W (A ∪ B) z * p M T (W ∪ A) z =
      p M T A z * p M W (T ∪ (A ∪ B)) z := by
    intro z
    have e : (DSep G B W A ∧ DSep G B W (T ∪ A)) ∨
        (DSep G T W A ∧ DSep G T W (A ∪ B)) := by
      rcases d with d|d|d|d|d
      · exact .inl d
      · exact (dy d.2).elim
      · exact .inr d
      · exact (dy d.2).elim
      · exact .inr ⟨(restrictSep d.2.symm subset_union_left Subset.rfl subset_union_right).symm,d.1⟩
    rcases e with ⟨db,dbt⟩|⟨dt,dta⟩
    · rw [union_comm A B,union_left_comm T B,cutProb M hG db.symm,cutProb M hG dbt.symm]
      unfold p
      rw [chain M,chain M,union_comm W T]
    · rw [cutProb M hG dt,cutProb M hG dta.symm,mul_comm]
  rw [mix_exchange M hWT _ _ _ _ c (disjoint_union_right.mpr ⟨htA,htB⟩) hWA,
    p_total M hWY hall]

theorem removeB (htY : Disjoint T Y) (htA : Disjoint T A)
    (htB : Disjoint T B) (_hAY : Disjoint A Y) (hAB : Disjoint A B) (_hYB : Disjoint Y B)
    (hWT : Disjoint W T) (hWY : Disjoint W Y) (hWA : Disjoint W A) (hWB : Disjoint W B)
    (d : (DSep G A W B ∧ DSep G Y W (T ∪ (A ∪ B))) ∨
         (DSep G T W (A ∪ B) ∧ DSep G T W B) ∨
         (DSep G T W B ∧ DSep G Y W (T ∪ (A ∪ B))) ∨
         (DSep G A W B ∧ DSep G T W B ∧ DSep G (T ∪ A) W B) ∨
         (DSep G T W B ∧ DSep G (T ∪ A) W B ∧ DSep G (T ∪ (Y ∪ A)) W B)) :
    expr M T Y A (W ∪ B) = expr M T Y A B := by
  have hab := disjoint_union_right.mpr ⟨hWA,hWB⟩
  have hall := disjoint_union_right.mpr ⟨hWT,hab⟩
  rw [expr,expr,mix_split M hWB hWT,union_comm B T,union_left_comm A W,union_left_comm T W]
  congr 1
  rcases d with ⟨da,dy⟩|d
  · rw [cutProb M hG da,cutProb M hG dy]
    exact mix_ignore M (disjoint_union_right.mpr ⟨hWT,hWB⟩)
      (mix_fixed M hWA hWB (mix_fixed M hWT hWA (p_fixed M hWY hall)))
  have e : DSep G T W B ∧ (DSep G T W (A ∪ B) ∨ DSep G Y W (T ∪ (A ∪ B))) := by
    have g (h : DSep G (T ∪ A) W B) : DSep G T W (A ∪ B) :=
      ⟨sepMoveDir h.1 (by
        ext; simp; tauto) subset_union_left Subset.rfl subset_union_right,
       sepMoveDir h.2 (by ext; simp) Subset.rfl subset_union_left subset_union_right⟩
    rcases d with ⟨u,v⟩|⟨u,v⟩|⟨_,u,v⟩|⟨u,v,_⟩
    · exact ⟨v,.inl u⟩
    · exact ⟨u,.inr v⟩
    · exact ⟨u,.inl (g v)⟩
    · exact ⟨u,.inl (g v)⟩
  have c (z) : p M W B z * p M A (W ∪ B) z = p M A B z * p M W (A ∪ B) z := by
    unfold p
    rw [chain M,chain M,union_comm W A]
  rw [cutProb M hG e.1.symm,mix_exchange M hWA _ _ _ _ c hAB hWB,
    mix_comm M hWT (disjoint_union_right.mpr ⟨htA,htB⟩) hWA]
  rcases e.2 with dt|dy
  · rw [← cutProb M hG dt.symm,p_total M hWY hall]
  · rw [cutProb M hG dy,p_skip M hab hWY hall]

end Removals

section BindingProof
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

-- Separate the outer sum, leaving the inner treatment copy bound locally.
theorem eval_expr {V : Fin n → Type} [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] (M : Model G V) (hR : Binding R t y) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = expr M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob]
  rw [expr, mix_flat M (hR.disjoint 3 2 (by decide)) (hR.disjoint 2 0 (by decide)),
    union_comm (R 3) (R 2)]
  refine Finset.sum_congr rfl fun z _ => ?_
  exact mul_left_comm _ _ _
end BindingProof
theorem removal {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y : Fin n} {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (hG : Acyclic G) (M : Model G V)
    (hR : Binding R t y) (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) :
    expr M (R 0) (R 1) (R 2) (R 3) =
      expr M (remove R i v 0) (remove R i v 1) (remove R i v 2) (remove R i v 3) := by
  have hs := binding_remove hR i v
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · change v ∈ R 2 at hv
    let A := R 2 \ {v}
    have he : R 2 = {v} ∪ A := by
      rw [show A = R 2 \ {v} from rfl, sdiff_singleton_eq_erase, singleton_union, insert_erase hv]
    have hw (j : Fin 4) (hj : 2 ≠ j) : Disjoint {v} (R j) :=
      disjoint_of_subset_left (singleton_subset_iff.mpr hv) (hR.disjoint 2 j hj)
    change expr M (R 0) (R 1) (R 2) (R 3) = expr M (R 0) (R 1) A (R 3)
    rw [he]
    refine removeA M hG (hs.disjoint 0 2 (by decide)) (hs.disjoint 0 3 (by decide))
      (hs.disjoint 2 1 (by decide)) (hs.disjoint 2 3 (by decide)) (hw 0 (by decide))
      (hw 1 (by decide)) (by simp [A]) (hw 3 (by decide)) ?_
    simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
    exact hd
  · change v ∈ R 3 at hv
    let B := R 3 \ {v}
    have he : R 3 = {v} ∪ B := by
      rw [show B = R 3 \ {v} from rfl, sdiff_singleton_eq_erase, singleton_union, insert_erase hv]
    have hw (j : Fin 4) (hj : 3 ≠ j) : Disjoint {v} (R j) :=
      disjoint_of_subset_left (singleton_subset_iff.mpr hv) (hR.disjoint 3 j hj)
    change expr M (R 0) (R 1) (R 2) (R 3) = expr M (R 0) (R 1) (R 2) B
    rw [he]
    refine removeB M hG (hs.disjoint 0 1 (by decide)) (hs.disjoint 0 2 (by decide))
      (hs.disjoint 0 3 (by decide)) (hs.disjoint 2 1 (by decide))
      (hs.disjoint 2 3 (by decide)) (hs.disjoint 1 3 (by decide))
      (hw 0 (by decide)) (hw 1 (by decide)) (hw 2 (by decide)) (by simp [B]) ?_
    simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
    exact hd


section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem via17 (hG : Acyclic G) (hR : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (d : DSep G (R 0) (R 2) ∅) (e : DSep G (R 2) (R 0) (R 3)) : H n G R := by
  apply GraphCond.Pruned.base
  refine Or.inr (Or.inl ⟨?_,?_⟩)
  · simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion] using And.intro d e
  have eq : regroup ![[0], [1], [2], [3]] R = R := by
    funext i
    rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with rfl|rfl|rfl|rfl <;>
      simp [regroup,roleUnion]
  rw [eq]
  apply Front.necessary n G hG R t y hR
  intro card M x
  have a := cutProb M hG d
  rw [union_empty] at a
  have b := cutProb M hG e
  rw [← hv card M x]
  unfold p at a b
  simp only [Front.F,F,Formula.bindSets,biUnion_insert,singleton_biUnion,biUnion_empty,
    SetFormula.eval_sum,SetFormula.eval_mul,SetFormula.eval_prob,a,b]

theorem sepInside (G : Graph (Fin n)) (U : Finset (Fin n)) {Z X : Finset (Fin n)}
    (h : X ⊆ Z) : DSep G U X Z := by
  constructor
  · simp [DSepDir,sdiff_eq_empty_iff_subset.mpr h]
  · have hh (A) : (addNeighbours G A Z)^[n] ∅ = ∅ :=
      Function.iterate_fixed (by simp [addNeighbours]) _
    simp [DSepDir,sdiff_eq_empty_iff_subset.mpr h,hh]

theorem viaShort {S : Fin 5 → Finset (Fin n)}
    (e : S 4 = S 3)
    (v : C_3_1.pruned D_3_1 n G ![S 0,S 1,S 3]) : H_3 n G S := by
  induction hm : (S 2).card using Nat.strong_induction_on generalizing S with
  | ind m ih =>
    by_cases h : (S 2).Nonempty
    · obtain ⟨i,hi⟩ := h
      apply GraphCond.Pruned.step S 0 i hi
      · simp [D_3,Crit.HoldsSets,Mut.graphSets,roleUnion]
        change DSep G (S 1) {i} (S 2 \ {i} ∪ S 3) ∨ DSep G {i} (S 4) (S 2 \ {i} ∪ S 3)
        rw [e]; exact .inr (sepInside G _ subset_union_right)
      have lt : (remove S 0 i 2).card < m := by
        change (S 2 \ {i}).card < m
        rw [← erase_eq]
        exact (card_erase_lt_of_mem hi).trans_eq hm
      exact ih _ lt e v rfl
    have z := not_nonempty_iff_eq_empty.mp h
    apply GraphCond.Pruned.base
    refine Or.inr ⟨?_,?_⟩
    · simpa [W_3_1,Crit.HoldsSets,Mut.graphSets,roleUnion,z] using
        (sepEmpty G (S 0) (S 4)).symm
    have eq : regroup ![[0],[1],[2,3]] S = ![S 0,S 1,S 3] := by
      funext i
      rcases (show ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 by decide) i with rfl|rfl|rfl <;>
        simp [regroup,roleUnion,z]
    rwa [eq]

theorem short_valid (hG : Acyclic G) (hR : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hw : DSep G (R 0) (R 3) (R 2) ∨ DSep G (R 0) (R 1) (R 2 ∪ R 3)) :
    Binding ![R 0,R 1,R 3] t y ∧ SetFormula.ValidAll G (Short.F.bindSets ![R 0,R 1,R 3]) t y := by
  have hs : Binding ![R 0,R 1,R 3] t y := by
    refine ⟨hR.treatment,hR.outcome,?_⟩
    intro i j he
    let r : Fin 3 → Fin 4 := ![0,1,3]
    have eq : ![R 0,R 1,R 3] = fun i => R (r i) := by
      funext k
      rcases (show ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 by decide) k with rfl|rfl|rfl <;> rfl
    rw [eq]
    exact hR.disjoint _ _ ((show ∀ i j, i ≠ j → r i ≠ r j by decide) _ _ he)
  have val : SetFormula.ValidAll G (Short.F.bindSets ![R 0,R 1,R 3]) t y := by
    intro card M x
    rw [← hv card M x, eval_expr M hR, expr]
    have ta := hR.disjoint 0 2 (by decide)
    have tb := hR.disjoint 0 3 (by decide)
    have ty := hR.disjoint 0 1 (by decide)
    have ab := hR.disjoint 2 3 (by decide)
    have ay := hR.disjoint 2 1 (by decide)
    have p1 : mix (R 0) (p M (R 0) (R 2)) (p M (R 1) (R 0 ∪ (R 2 ∪ R 3))) =
        p M (R 1) (R 2 ∪ R 3) := by
      rcases hw with u|u
      · have q := cutProb M hG u
        rw [union_comm (R 3)] at q
        rw [← q,p_total M ty (disjoint_union_right.mpr ⟨ta,tb⟩)]
      · rw [cutProb M hG u.symm,p_skip M ta ty (disjoint_union_right.mpr ⟨ta,tb⟩)]
    rw [p1,p_total M ay ab]
    simp only [Short.F,Formula.bindSets,singleton_biUnion,SetFormula.eval_sum,
      SetFormula.eval_mul,SetFormula.eval_prob]
    rfl
  exact ⟨hs,val⟩

theorem short_criterion (hG : Acyclic G) (hR : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hw : DSep G (R 0) (R 3) (R 2) ∨ DSep G (R 0) (R 1) (R 2 ∪ R 3)) :
    Short.C.pruned Short.D n G ![R 0,R 1,R 3] := by
  obtain ⟨hs,val⟩ := short_valid hG hR hv hw
  exact Short.necessary n G hG _ _ _ hs val

theorem via14 (hG : Acyclic G) (hR : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hw : DSep G (R 0) (R 3) (R 2) ∨ DSep G (R 0) (R 1) (R 2 ∪ R 3)) : H n G R := by
  have v := short_criterion hG hR hv hw
  apply GraphCond.Pruned.base
  refine Or.inr (Or.inr (Or.inr ⟨∅,empty_subset _,?_,?_⟩))
  · simp [W_3,Crit.HoldsSets,Mut.graphSets,roleUnion]
    change DSep G (R 1) ∅ (R 2 ∪ ((R 3 \ ∅) ∪ R 0)) ∧
      (DSep G (R 0) (R 3 \ ∅) (R 2) ∨ DSep G (R 0) (R 1) (R 2 ∪ (R 3 \ ∅)))
    simp only [sdiff_empty]
    exact ⟨sepEmpty _ _ _,hw⟩
  · apply viaShort
    · change roleUnion _ [3,4] = roleUnion _ [3]
      simp [roleUnion]
      exact empty_subset _
    · change C_3_1.pruned D_3_1 n G ![roleUnion _ [0],roleUnion _ [1],roleUnion _ [3]]
      simp only [roleUnion,List.toFinset_cons,List.toFinset_nil,biUnion_insert,biUnion_empty,union_empty]
      change C_3_1.pruned D_3_1 n G ![R 0,R 1,R 3 \ ∅]
      rw [sdiff_empty]
      exact v

end
namespace Marginal
/-- The shape: (sum_{a, b} P(a | b) P(b | t) (sum_{t} P(t) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {3}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 ∅) (.prob 1 {0, 2, 3}))))))
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [0, 2] [4] [3]))) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.and (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [0, 1, 2] [4] [3])))))))]
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

variable {n : ℕ} {G : Graph (Fin n)} {t y k : Fin n}
    {Z B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
open Front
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
    DSep G {t} {v} ((R 2 \ {v}) ∪ R 3) ∨ DSep G {y} {v} (insert t ((R 2 \ {v}) ∪ R 3)) := by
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


/- The average over the external treatment has weight P(A,B).
   When the treatment is a root or a sink the right hand side
   of the averaged identity is the observational margin of Y. -/
def score (P : Law (Fin n)) (t y : Fin n) (Z : Finset (Fin n)) (x : X n) :=
  ∑ z ∈ off (insert t Z) x, cond P Z ∅ z * (cond P {t} ∅ z *
    cond P {y} (insert t Z) z)

def Good (G : Graph (Fin n)) (t y : Fin n) (Z : Finset (Fin n)) :=
  ∀ (M : Net G) x, score M.joint t y Z x = cond M.joint {y} ∅ x

theorem drop (hg : Acyclic G) (_ht : t ∉ Z) (_hy : y ∉ Z)
    (hk : k ∉ Z) (kt : k ≠ t) (ky : k ≠ y)
    (hd : DSep G {t} {k} Z ∨ DSep G {y} {k} (insert t Z))
    (hv : Good G t y (insert k Z)) : Good G t y Z := by
  intro M x
  rw [← hv M x,score,score,insert_comm t k,sum_off_insert (by simp [kt,hk] : k ∉ insert t Z)]
  refine sum_congr rfl fun z _ => ?_
  have e := eliminatePair M (A := Z) (D := ∅) (Y := {y}) (E := insert t Z)
    (c := k) (by simp [hk]) (by simp [ky,kt,hk]) (by
      rcases hd with d|d
      · right
        intro w
        rw [union_empty,← singleton_union,markov hg M d.symm]
      · left
        intro w
        rw [← singleton_union,markov hg M d]) z
  simp only [condEq _ (show k ∉ ({t} : Finset _) ∪ (∅ : Finset _) by simp [kt]),
    mul_left_comm _ (cond M.joint {t} ∅ z),← mul_sum,e]

theorem pole (hg : Acyclic G) (hv : Good G t y Z)
    (M N : Net G) (u : ℝ)
    (hu : mass (line M N u) (insert t Z) = 0)
    (hn : ∀ z ∈ (off (insert t Z) (nil (Fin n))).erase (nil _),
      marg (line M N u) (insert t Z) z ≠ 0) :
    mass (line M N u) Z * mass (line M N u) {t} *
      mass (line M N u) (insert y (insert t Z)) = 0 := by
  let D := insert t Z
  let x := nil (Fin n)
  refine isolateRatio (show x ∈ off D x by simp [off])
    (fun z s => marg (line M N s) D z)
    (fun z s => marg (line M N s) Z z * marg (line M N s) {t} z *
      marg (line M N s) (insert y D) z)
    (fun s => mass (line M N s) {y}) u (massPoly M N _) (fun _ => margPoly M N _ _)
    (fun _ => ((margPoly M N _ _).mul (margPoly M N _ _)).mul (margPoly M N _ _))
    ?_ (fun s hs he' i _ => massPos (along M N s hs he') _ i) hu hn
  intro s hs he
  have eq := hv (along M N s hs he) x
  simp only [score,cond,union_empty,Front.total hg,div_one,singleton_union,← mul_assoc,
    ← mul_div_assoc] at eq
  exact eq

-- One isolated zero contradicts the averaged equation whenever
-- the outcome still depends on the selected sink.
theorem exclude (hg : Acyclic G) (ht : t ∉ Z) (hv : Good G t y Z)
    (ho : ∀ i, k ∉ G i) (ky : k ≠ y)
    (hb : k ∉ B) (he : insert t Z = insert k B)
    (M : Net G) (hc : cross M.joint B k y ≠ 0)
    (hd : ∀ z ∈ (off B (nil (Fin n))).erase (nil _), Different B k z M)
    (hm : k = t → cond M.joint {k} B (nil _) ≠ marg M.joint {k} (nil _)) : False := by
  let x := nil (Fin n)
  let r := cond M.joint {k} B x
  have er : r = marg M.joint (insert k B) x / marg M.joint B x := by
    simp only [r,cond,singleton_union]
  have hr : 0 < r := er ▸ div_pos (pos _ _ _) (pos _ _ _)
  obtain ⟨N,u,hs,hu⟩ := shift M ho r
  have zx : x k = 0 := rfl
  have h₀ : mass (line M N u) (insert t Z) = 0 := by
    change marg _ _ x = _
    rw [he,hs _ hb,ite_eq_left zx,er,div_mul_cancel₀ _ (massPos M _ _),sub_self]
  have h₁ (z : X n) (hz : z ∈ off (insert t Z) x) (hn : z ≠ x) :
      marg (line M N u) (insert t Z) z ≠ 0 := by
    rw [he] at hz ⊢
    rw [hs _ hb]
    by_cases e : z k = 0
    · rw [ite_eq_left e]
      have h : z ∈ (off B x).erase x := by
        refine mem_erase.mpr ⟨hn,memOff.mpr fun i hi => ?_⟩
        by_cases p : i = k
        · subst i; exact e
        · exact memOff.mp hz _ (by simp [hi,p])
      intro eq
      apply hd _ h
      change r = _
      rw [cond,singleton_union,eq_div_iff (massPos M _ _)]
      exact (sub_eq_zero.mp eq).symm
    · rw [ite_eq_right e,neg_mul,sub_neg_eq_add]
      exact (add_pos (pos M _ _) (mul_pos hr (pos M _ _))).ne'
  have h₂ : marg (line M N u) (insert t Z) (oneAt t x) ≠ 0 := by
    apply h₁
    · refine memOff.mpr fun i hi => Function.update_of_ne ?_ _ _
      exact fun e => hi (e.symm ▸ mem_insert_self _ _)
    · intro e
      have := congrFun e t
      simp [oneAt,x,nil] at this
  have h₃ : mass (line M N u) {t} ≠ 0 := by
    change marg _ _ x ≠ _
    by_cases e : k = t
    · subst t
      rw [← insert_empty_eq,hs _ (notMem_empty _),ite_eq_left zx,Front.total hg,mul_one,insert_empty_eq]
      exact sub_ne_zero.mpr (Ne.symm (hm rfl))
    · rw [hu _ (by simp [e])]
      exact massPos _ _ _
  have ez : Function.update x t 0 = x := by
    exact Function.update_eq_self t x
  have em := sum_marg_insert (line M N u) ht x
  change marg _ _ x = 0 at h₀
  rw [Fin.sum_univ_two,ez,h₀,zero_add] at em
  have hz := pole hg hv M N u h₀ (fun z hz =>
    h₁ z (mem_of_mem_erase hz) (ne_of_mem_erase hz))
  have nz : mass (line M N u) Z ≠ 0 := by
    change marg _ _ x ≠ 0
    rw [← em]
    exact h₂
  have hy := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero nz h₃)
  change marg _ _ x = 0 at hy
  rw [he,insert_comm y k,hs _ (by simp [ky,hb]),ite_eq_left zx,er,sub_eq_zero,div_mul_eq_mul_div,
      eq_div_iff (massPos M _ _)] at hy
  exact hc (sub_eq_zero.mpr hy)

theorem subGood {H : Graph (Fin n)} (hs : H.Sub G) (hv : Good G t y Z) :
    Good H t y Z := fun M x => hv (M.lift hs) x

-- Other sink variables can be ignored in tests by making them independent.
theorem smaller (hg : Acyclic G) (rt : G t = ∅)
    (ht : t ∉ insert k Z) (hy : y ∉ insert k Z)
    (hk : k ∉ Z) (ho : ∀ i, k ∉ G i)
    (hv : Good G t y (insert k Z)) : Good G t y Z := by
  simp only [mem_insert,not_or] at ht hy
  let H := bar G {k}
  have hs : H.Sub G := barSub _ _
  have ha := acyclic_subgraph hg hs
  have hh : H t = ∅ := by simp [H,bar,ht.1,rt]
  have hd : Detached H k :=
    ⟨by simp [H,bar],fun j h => ho j (hs _ h)⟩
  have hv' := drop ha ht.2 hy.2 hk (Ne.symm ht.1) (Ne.symm hy.1)
    (.inl (sepDetached hd ht.1 ht.2 hk)) (subGood hs hv)
  intro M x
  let N : Net H := {
    cpt := (reset M k).cpt
    norm := (reset M k).norm
    pos := (reset M k).pos
    local_ := by
      intro i z w h
      by_cases e : i = k
      · simp [reset,toss,e]
      · exact (reset M k).local_ _ _ _ (by simpa [H,bar,e] using h) }
  have e (S : Finset (Fin n)) (hk : k ∉ S) (z : X n) :
      marg M.joint S z = marg N.joint S z :=
    (sameMarginSink hg ho M (reset M k) (fun i hi => by simp [reset,toss,hi]) S hk z).symm
  have c (U W : Finset (Fin n)) (hu : k ∉ U) (hw : k ∉ W) (z : X n) :
      cond M.joint U W z = cond N.joint U W z := by
    rw [cond,cond,e W hw,e _ (by simp [hu,hw])]
  have kt : k ∉ ({t} : Finset _) := by simp [Ne.symm ht.1]
  have ky : k ∉ ({y} : Finset _) := by simp [Ne.symm hy.1]
  simp only [score,c Z ∅ hk (notMem_empty _),c {t} ∅ kt (notMem_empty _),
    c {y} (insert t Z) ky (by simp [Ne.symm ht.1,hk]),c {y} ∅ ky (notMem_empty _)]
  exact hv' N x

def Sinks (G : Graph (Fin n)) (S : Finset (Fin n)) :=
  ∀ i ∈ S, ∀ j, i ∉ G j

-- If a second sink cannot distinguish the chosen sink's conditional
-- probabilities, delete that second sink and apply induction.
theorem sinkDrop (hg : Acyclic G) (rt : G t = ∅) (kt : k ≠ t) (ky : k ≠ y)
    (ho : ∀ i, k ∉ G i) (ht : t ∉ Z) (hy : y ∉ Z) (hk : k ∉ Z)
    (hs : Sinks G Z) (hv : Good G t y (insert k Z)) :
    DSep G {t} {k} Z ∨ DSep G {y} {k} (insert t Z) := by
  induction Z using Finset.strongInduction with
  | H Z ih =>
    by_cases h : ∃ v ∈ Z, DSep G {k} {v} (insert t (Z.erase v))
    · obtain ⟨v,hvZ,hd⟩ := h
      have ne : v ≠ k := by rintro rfl; contradiction
      have e : insert v (insert k (Z.erase v)) = insert k Z := by rw [insert_comm,insert_erase hvZ]
      have g : Good G t y (insert k (Z.erase v)) :=
        smaller hg rt (by rw [e]; simp [Ne.symm kt,ht]) (by rw [e]; simp [Ne.symm ky,hy])
          (by simp [ne]) (hs v hvZ) (by rw [e]; exact hv)
      rcases ih _ (erase_ssubset hvZ) (fun h => ht (mem_of_mem_erase h))
        (fun h => hy (mem_of_mem_erase h)) (fun h => hk (mem_of_mem_erase h))
        (fun i hi => hs i (mem_of_mem_erase hi)) g with d|d
      · left
        simpa only [insert_erase hvZ] using (addCond hg d.symm (.inr hd)).symm
      · right
        simpa only [insert_comm v t,insert_erase hvZ] using (addCond hg d.symm (.inl hd)).symm
    by_cases h₁ : DSep G {t} {k} Z
    · exact .inl h₁
    right
    by_contra h₂
    have hb : k ∉ insert t Z := by simp [kt,hk]
    have full : ∀ v ∈ insert t Z, ¬ DSep G {k} {v} ((insert t Z).erase v) := by
      intro v he
      rcases mem_insert.mp he with rfl|he
      · rw [erase_insert ht]
        exact fun p => h₁ p.symm
      · have vt : v ≠ t := by rintro rfl; contradiction
        rw [erase_insert_of_ne vt.symm]
        exact fun p => h ⟨_,he,p⟩
    obtain ⟨M,hc,hd⟩ := separate (y := y) hg hb full (fun e => h₂ e.symm)
    exact exclude hg (by simp [Ne.symm kt,ht]) hv ho ky hb (insert_comm _ _ _) M hc hd
      (fun e => (kt e).elim)

theorem rootSep (hg : Acyclic G) (rt : G t = ∅) (_ty : t ≠ y) (h0 : DSep G {t} {y} ∅)
    (ht : t ∉ Z) (hy : y ∉ Z) (hs : Sinks G Z) (hv : Good G t y Z) :
    DSep G {t} {y} Z := by
  induction Z using Finset.induction_on with
  | empty => exact h0
  | @insert k Z hk ih =>
    simp only [mem_insert,not_or] at ht hy
    have sk := hs k (mem_insert_self _ _)
    have s : Sinks G Z := fun i hi => hs i (mem_insert_of_mem hi)
    have d := sinkDrop hg rt (Ne.symm ht.1) (Ne.symm hy.1) sk ht.2 hy.2 hk s hv
    have a := ih ht.2 hy.2 s (drop hg ht.2 hy.2 hk (Ne.symm ht.1) (Ne.symm hy.1) d hv)
    rcases d with d|d
    · exact addCond hg a (.inl d)
    · exact (addCond hg a.symm (.inr d)).symm

theorem sinkT (hg : Acyclic G) (ht : t ∉ Z) (ty : t ≠ y)
    (ho : ∀ i, t ∉ G i) (hv : Good G t y Z)
    (full : ∀ v ∈ Z, ¬ DSep G {t} {v} (Z.erase v)) (ne : Z.Nonempty) :
    DSep G {t} {y} Z := by
  by_contra bad
  obtain ⟨v,hvZ⟩ := ne
  let S := (off Z (nil (Fin n))).erase (nil _)
  obtain ⟨M,hc,hd⟩ := separate hg ht full bad
  have g : Generic G (fun M => cross M.joint Z t y ≠ 0) :=
    genLaw _ (fun P => cross P Z t y) (fun _ => Iff.rfl) (fun _ _ => crossPoly _ _ _ _ _)
  have e := genMany S (Different (G := G) Z t) (fun _ _ => genDiff _ _ _ _)
    (fun i hi => ⟨M,hd i hi⟩)
  obtain ⟨N,⟨c,d⟩,p⟩ := meet (genAnd g e.1) (genMarg G Z t) ⟨M,hc,hd⟩
    (differs hg ht hvZ (full v hvZ))
  exact exclude hg ht hv ho ty ht rfl N c d (fun _ => p)

theorem underCase (hg : Acyclic G) (ty : t ≠ y) (ht : t ∉ Z) (hy : y ∉ Z)
    (ho : ∀ i, t ∉ G i) (hv : Good G t y Z) :
    (∀ (M : Net G) (x : X n), cond M.joint {t} Z x = cond M.joint {t} ∅ x) ∨
    DSep G {t} {y} Z := by
  induction Z using Finset.strongInduction with
  | H Z ih =>
    by_cases h : ∃ k ∈ Z, DSep G {t} {k} (Z.erase k)
    · obtain ⟨k,hk,hd⟩ := h
      have ht' : t ∉ Z.erase k := fun h => ht (mem_of_mem_erase h)
      have hy' : y ∉ Z.erase k := fun h => hy (mem_of_mem_erase h)
      have g := drop hg ht' hy' (notMem_erase k Z) (by rintro rfl; contradiction)
        (by rintro rfl; contradiction) (.inl hd) (by rwa [insert_erase hk])
      rcases ih _ (erase_ssubset hk) ht' hy' g with p|p
      · left
        intro M x
        have a := markov hg M hd x
        rw [singleton_union,insert_erase hk] at a
        exact a.trans (p M x)
      · exact .inr (by simpa only [insert_erase hk] using addCond hg p (.inl hd))
    by_cases he : Z.Nonempty
    · have d := sinkT hg ht ty ho hv (fun i hi hi' => h ⟨i,hi,hi'⟩) he
      exact .inr d
    · rw [not_nonempty_iff_eq_empty.mp he]
      exact .inl (fun _ _ => rfl)

variable {A : Finset (Fin n)} {card : Fin n → ℕ}

abbrev Asn (card : Fin n → ℕ) := ∀ j, Fin (card j)

def inner (P : Asn card → ℝ) (t y : Fin n) (Z : Finset (Fin n)) (x : Asn card) :=
  ∑ u, cond P {t} ∅ (Function.update x t u) *
    cond P {y} (insert t Z) (Function.update x t u)

def actual (P : Asn card → ℝ) (t y : Fin n) (A B : Finset (Fin n)) (x : Asn card) :=
  ∑ z ∈ off (A ∪ B) x, cond P A B z * (cond P B {t} z * inner P t y (A ∪ B) z)

theorem readF (hr : Binding R t y) (P : Asn card → ℝ) (x : Asn card) :
    (F.bindSets R).eval P x = actual P t y (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    hr.treatment, hr.outcome, singleton_union, SetFormula.eval_sum,
    SetFormula.eval_mul, SetFormula.eval_prob]
  unfold actual
  refine sum_congr rfl fun z _ => ?_
  have eq (f : Asn card → ℝ) :
      ∑ w ∈ off {t} z, f w = ∑ u, f (Function.update z t u) := by
    rw [← insert_empty_eq,sum_off_insert (notMem_empty t),off_empty,sum_singleton]
  exact congrArg _ (congrArg _ (eq (fun w => cond P {t} ∅ w *
    cond P {y} (insert t (R 2 ∪ R 3)) w)))

theorem avgFormula (hr : Binding R t y) (M : Net G) (x : X n) :
    (∑ u, cond M.joint {t} ∅ (Function.update x t u) *
      (F.bindSets R).eval M.joint (Function.update x t u)) =
      score M.joint t y (R 2 ∪ R 3) x := by
  obtain ⟨_,ta,tb,_,_,_⟩ := apart hr
  let Z := R 2 ∪ R 3
  have ht : t ∉ Z := by simp [Z,ta,tb]
  let f := fun z : X n => cond M.joint (R 2) (R 3) z *
    (cond M.joint (R 3) {t} z * inner M.joint t y Z z)
  have h : (∑ u, cond M.joint {t} ∅ (Function.update x t u) *
      (F.bindSets R).eval M.joint (Function.update x t u)) =
      ∑ z ∈ off (insert t Z) x, cond M.joint {t} ∅ z * f z := by
    rw [← singleton_union,splitSum (by simp [ht] : Disjoint ({t} : Finset _) Z),
      ← insert_empty_eq,sum_off_insert (notMem_empty _),off_empty,sum_singleton]
    refine sum_congr rfl fun u _ => ?_
    rw [readF hr,actual,mul_sum]
    refine sum_congr rfl fun w hw => ?_
    have hc : cond M.joint {t} ∅ (Function.update x t u) = cond M.joint {t} ∅ w :=
      cond_congr _ _ _ (by simp only [union_empty,mem_singleton,forall_eq]; exact
        ((memOff.mp hw) t ht).symm)
    rw [insert_empty_eq,hc]
  rw [h,score,sum_off_insert ht,sum_off_insert ht]
  refine sum_congr rfl fun z _ => ?_
  have prod (w : X n) : cond M.joint {t} ∅ w * f w =
      cond M.joint (R 2) (R 3) w * (cond M.joint (insert t (R 3)) ∅ w *
        inner M.joint t y Z w) := by
    have e := condChain M {t} (R 3) ∅ w
    rw [union_empty,union_comm,singleton_union] at e
    rw [e]
    unfold f
    ring
  have inn (u : Fin 2) :
      inner M.joint t y Z (Function.update z t u) = inner M.joint t y Z z := by
    simp only [inner,Function.update_idem]
  have eq : cond M.joint Z ∅ z =
      cond M.joint (R 3) ∅ z * cond M.joint (R 2) (R 3) z := by
    simpa only [union_empty] using condChain M (R 3) (R 2) ∅ z
  simp only [prod,inn,condEq _ ht,condEq _ (show t ∉ (R 2 ∪ R 3) ∪ ∅ by simp [ta,tb]),
    ← mul_sum,← sum_mul,sumCond M (show t ∉ R 3 ∪ ∅ by simp [tb])]
  change _ = cond _ Z ∅ z * inner M.joint t y Z z
  rw [eq]
  ring

theorem sinkEffect (hg : Acyclic G) (ho : ∀ i, t ∉ G i) (ty : t ≠ y)
    (M : Net G) (x : X n) : M.effect t y x = cond M.joint {y} ∅ x := by
  have ht : t ∉ ({y} : Finset _) := by simp [ty]
  rw [margT hg,← sum_marg_insert _ ht]
  simp only [margFix M ht]
  rw [sum_comm,Model.effect,marg]
  simp only [sum_filter,mem_insert,forall_eq_or_imp,mem_singleton,forall_eq,Model.doJoint]
  refine sum_congr rfl fun a _ => ?_
  by_cases hy : a y = x y
  · by_cases ha : a t = x t
    · simp only [ha,hy,ite_true,true_and,← erase_eq]
      have f (b : Fin 2) : M.joint (Function.update a t b) =
          M.cpt t a b * ∏ i ∈ univ.erase t, M.cpt i a (a i) := by
        have e (i) : M.cpt i (Function.update a t b) = M.cpt i a :=
          M.local_ _ _ _ fun j hj => Function.update_of_ne
            (show j ≠ t by rintro rfl; exact ho _ hj) _ _
        rw [decomp M t,e,Function.update_self]
        congr 1
        exact prod_congr rfl fun i hi => by rw [e,Function.update_of_ne (ne_of_mem_erase hi)]
      simp only [f,← sum_mul,M.norm,one_mul]
    · simp [ha,hy]
  · simp [hy]

theorem averaged (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (h : G t = ∅ ∨ ∀ i, t ∉ G i) : Good G t y (R 2 ∪ R 3) := by
  intro M x
  have ty := (apart hr).1
  rw [← avgFormula hr]
  simp only [hv (fun _ => 2) M]
  rcases h with h|h
  · simp only [rootEffect hg h]
    exact (cond_total M.joint (notMem_empty t) ty.symm x (fun _ => pos M _ _)).symm
  · simp only [sinkEffect hg h ty,condEq _ (show t ∉ ({y} : Finset _) ∪ ∅ by simp [ty]),
      ← sum_mul,sum_cond_one M.joint (notMem_empty _) _ (pos M _ _),one_mul]

theorem sepOfPaint {X Y : Finset (Fin n)}
    (h : Painting G (ancestors G (X ∪ Y ∪ Z)) X Y Z) : DSep G X Y Z := by
  refine ⟨paintedSep h,paintedSep ?_⟩
  rw [union_comm Y]
  exact mirror h

theorem rootZero (hg : Acyclic G) (rt : G t = ∅) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (hs : Sinks G (R 2 ∪ R 3)) :
    DSep G {t} {y} ∅ := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  let Z := R 2 ∪ R 3
  have ht : t ∉ Z := by simp [Z,ta,tb]
  have hy : y ∉ Z := by simp [Z,ya,yb]
  let K := bar G Z
  have sub : K.Sub G := barSub _ _
  have ac := acyclic_subgraph hg sub
  have root : K t = ∅ := by simp [K,bar,ht,rt]
  have good := averaged ac hr (fun card => (hv card).anti sub) (.inl root)
  have sep : DSep K (R 3) {t} ∅ := by
    apply sepOfPaint
    refine ⟨fun i => i ∈ Z,fun _ h _ => mem_union_right _ h,by simpa using ht,?_⟩
    intro c hc i hi j hj _ _
    by_cases e : c ∈ Z
    · simp [K,bar,e] at hi hj
      rw [hi,hj]
    have no (u) (hu : u ∈ insert c (K c)) : u ∉ Z := by
      rcases mem_insert.mp hu with rfl|hu
      · exact e
      exact fun p => hs _ p c (sub c hu)
    exact iff_of_false (no _ hi) (no _ hj)
  have d : DSep K {t} {y} ∅ := by
    apply DSep.symm
    apply byCond ac
    intro M
    let x := nil (Fin n)
    rw [insert_empty_eq,← rootEffect ac root,← ((hv (fun _ => 2)).anti sub) M,readF hr,
      ← good M,score,sum_off_insert ht,actual]
    refine sum_congr rfl fun z _ => ?_
    have p := markov ac M sep z
    rw [union_empty] at p
    have q := condChain M (R 3) (R 2) ∅ z
    rw [union_empty] at q
    simp only [condEq _ (show t ∉ (R 2 ∪ R 3) ∪ ∅ by simp [ta,tb]),← mul_sum,p,q]
    unfold inner
    ring
  let S := ({t} : Finset _) ∪ {y} ∪ (∅ : Finset (Fin n))
  have avoid (i) (hi : i ∈ ancestors G S) : i ∉ Z := by
    intro h
    obtain ⟨w,hw,e⟩ := anc_iff_reaches.mp hi
    have eq := no_out_reaches (hs _ h) e
    subst w
    simp [S] at hw
    rcases hw with rfl|rfl <;> contradiction
  have anc : ancestors G S ⊆ ancestors K S := by
    intro i hi
    obtain ⟨w,hw,e⟩ := anc_iff_reaches.mp hi
    refine anc_iff_reaches.mpr ⟨w,hw,?_⟩
    induction e using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | @head a b p r ih =>
      have h : b ∈ ancestors G S := anc_iff_reaches.mpr ⟨w,hw,r⟩
      exact (ih h).head (by simpa [K,bar,avoid b h] using p)
  apply transferSep d
  intro i j _ _ e
  refine ⟨anc e.1,anc e.2.1,?_⟩
  rcases e.2.2 with p|p|⟨c,hc,p,q⟩
  · exact .inl (by simpa [K,bar,avoid i e.1] using p)
  · exact .inr (.inl (by simpa [K,bar,avoid j e.2.1] using p))
  · exact .inr (.inr ⟨c,anc hc,by simpa [K,bar,avoid c hc] using p,by simpa [K,bar,avoid c hc] using q⟩)

theorem cuts (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    DSep G {t} {y} (R 2 ∪ R 3) ∨
    (DSep (under G {t}) {t} (R 2 ∪ R 3) ∅ ∧
      DSep (bar G {t}) {t} {y} (R 2 ∪ R 3)) := by
  obtain ⟨ty,ta,tb,ya,yb,_⟩ := apart hr
  let Z := R 2 ∪ R 3
  have ht : t ∉ Z := by simp [Z,ta,tb]
  have hy : y ∉ Z := by simp [Z,ya,yb]
  have hb : DSep (bar G {t}) {t} {y} Z := by
    let K := under (bar G {t}) Z
    have hs : K.Sub G := fun i => (underSub _ _ i).trans (barSub _ _ i)
    have sink : Sinks K Z := fun _ hi _ e => (mem_sdiff.mp e).2 hi
    have v : SetFormula.ValidAll K (F.bindSets R) t y := fun c => (hv c).anti hs
    have rt : K t = ∅ := by simp [K,under,bar]
    have ac := acyclic_subgraph hg hs
    exact restore Z Subset.rfl (rootSep ac rt ty (rootZero ac rt hr v sink)
      ht hy sink (averaged ac hr v (.inl rt)))
  have hu := acyclic_subgraph hg (underSub G {t})
  have ho : ∀ i, t ∉ under G {t} i := by simp [under]
  have g := averaged hu hr (fun c => (hv c).anti (underSub _ _)) (.inr ho)
  rcases underCase hu ty ht hy ho g with h|h
  · exact .inr ⟨constantCond hu ht h,hb⟩
  · exact .inl (combine hg ty ht h hb)

-- When Y ignores the inner treatment, marginalize the whole of A.
def regroupB (R : Fin 4 → Finset (Fin n)) : Fin 3 → Finset (Fin n) :=
  regroup ![[0], [1], [3]] R

theorem bindB (hr : Binding R t y) : Binding (regroupB R) t y := by
  constructor
  · simp [regroupB,regroup,roleUnion,hr.treatment]
  · simp [regroupB,regroup,roleUnion,hr.outcome]
  · intro i j hij
    have eq (k : Fin 3) : regroupB R k = R (![0,1,3] k) := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl|rfl|rfl <;> simp [regroupB,regroup,roleUnion]
    rw [eq,eq]
    apply hr.disjoint
    exact (show Function.Injective (![0,1,3] : Fin 3 → Fin 4) by
      unfold Function.Injective
      decide).ne hij

theorem viaB (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (h : DSep G {t} {y} (R 2 ∪ R 3)) :
    SetFormula.ValidAll G (Short.F.bindSets (regroupB R)) t y := by
  intro card M x
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have e (z : Asn card) :
      inner M.joint t y (R 2 ∪ R 3) z = cond M.joint {y} (R 2 ∪ R 3) z := by
    have d (w : Asn card) : cond M.joint {y} (insert t (R 2 ∪ R 3)) w =
        cond M.joint {y} (R 2 ∪ R 3) w := by
      simpa only [singleton_union] using markov hg M h.symm w
    simp only [inner,d,condEq _ (show t ∉ ({y} : Finset _) ∪ (R 2 ∪ R 3) by simp [ty,ta,tb]),
      ← sum_mul]
    rw [sum_cond_one M.joint (notMem_empty _) _ (by
      rw [marg_empty,← M.doJoint_empty z,M.sum_doJoint hg]
      norm_num),one_mul]
  rw [← hv card M, readF hr,actual]
  have q : regroupB R 2 = R 3 := by simp [regroupB,regroup,roleUnion]
  have eval : (Short.F.bindSets (regroupB R)).eval M.joint x =
      ∑ z ∈ off (R 3) x, cond M.joint (R 3) {t} z * cond M.joint {y} (R 3) z := by
    simp only [Short.F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
      SetFormula.eval_prob,singleton_biUnion,(bindB hr).treatment,(bindB hr).outcome,q]
    rfl
  rw [eval,union_comm (R 2) (R 3),splitSum ab.symm]
  refine sum_congr rfl fun z _ => ?_
  have d : Disjoint (R 2) ({y} ∪ R 3) := by simp [ya,ab]
  have m := sumMargSet M.joint d z
  rw [cond,cond,← m, sum_div,mul_sum]
  refine sum_congr rfl fun w hw => ?_
  have offw : ∀ i ∉ R 2, w i = z i := by simpa [off] using hw
  have ee : cond M.joint (R 3) {t} w = cond M.joint (R 3) {t} z := by
    apply cond_congr
    intro i hi
    apply offw
    rcases mem_union.mp hi with p|p
    · exact disjoint_right.mp ab p
    · rwa [mem_singleton.mp p]
  have ez : marg M.joint (R 3) z = marg M.joint (R 3) w :=
    marg_congr _ _ (fun i hi => (offw i (disjoint_right.mp ab hi)).symm)
  rw [union_comm (R 3) (R 2),e,ee,mul_left_comm (cond M.joint (R 2) _ _),
    ← condChain M,cond,cond,union_comm {y} (R 2),union_assoc,ez]


theorem extendMarg (hg : Acyclic G) (h : DSep G {t} {y} ∅)
    (d : DSep G {t} B ∅) : DSep G {t} {y} B := by
  induction B using Finset.induction_on with
  | empty => exact h
  | @insert b B hb ih =>
    have p := ih (restrictSep d (subset_insert _ _) Subset.rfl (empty_subset _))
    have q := sepMove d (mem_insert_self b B)
    rw [erase_insert hb,union_empty] at q
    exact addCond hg p (.inl q)

-- On a root treatment graph every branch of the smaller criterion
-- separates T and Y given the full set, even before its pruning.
theorem smallRoot {S : Fin 3 → Finset (Fin n)} (hg : Acyclic G) (rt : G t = ∅)
    (hr : Binding S t y) (p : Crit.Pruned Short.C Short.D G S) :
    DSep G {t} {y} (S 2) := by
  induction p with
  | base S h =>
    have eq : bar G {t} = G := by
      funext i
      by_cases e : i = t <;> simp [bar,e,rt]
    simp [Short.C,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome,eq] at h
    rcases h with ⟨d,e⟩|⟨d,e⟩|⟨_,d⟩
    · exact extendMarg hg d e
    · exact (extendMarg hg d.symm e.symm).symm
    · exact d
  | step S i v hv hd _ ih =>
    obtain rfl : i = 0 := by omega
    change v ∈ S 2 at hv
    have q := ih (Short.removed hr 0 v)
    change DSep G {t} {y} (Function.update S 2 (S 2 \ {v}) 2) at q
    rw [Function.update_self] at q
    have e : insert v (S 2 \ {v}) = S 2 := by rw [← erase_eq,insert_erase hv]
    rcases (Short.dropA_iff G hr v).mp hd with d|d
    · exact e ▸ addCond hg q (.inl d)
    · exact e ▸ (addCond hg q.symm (.inl d)).symm

theorem rootB (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (h : DSep (bar G {t}) {t} {y} (R 2 ∪ R 3)) :
    DSep (bar G {t}) {t} {y} (R 3) := by
  have ha := acyclic_subgraph hg (barSub G {t})
  have v := viaB ha hr (fun c => (hv c).anti (barSub _ _)) h
  have q := smallRoot ha (by simp [bar]) (bindB hr)
    (Short.necessary _ _ ha _ _ _ (bindB hr) v)
  simpa [regroupB,regroup,roleUnion] using q
private theorem moral_region (G : Graph (Fin n)) {X Y Z : Finset (Fin n)}
    (hd : DSep G X Y Z) :
    ∃ P : Fin n → Prop, (∀ i ∈ X, i ∉ Z → P i) ∧ (∀ i ∈ Y, i ∉ Z → ¬ P i) ∧
    (∀ c ∈ ancestors G (X ∪ Y ∪ Z),
     ∀ i ∈ insert c (G c), i ∉ Z → ∀ j ∈ insert c (G c), j ∉ Z → P i → P j) := by
  let S := ancestors G (X ∪ Y ∪ Z)
  let L := addNeighbours G S Z
  let R := L^[n] (X \ Z)
  have hr : L R = R := by
    simpa only [Fintype.card_fin] using iterate_finset_fixed L (fun _ => subset_union_left) (X \ Z)
  have hx : X \ Z ⊆ R := subset_iterate_finset L (fun _ => subset_union_left) _ _
  have hy : Disjoint R (Y \ Z) := by simpa only [DSepDir, Fintype.card_fin] using hd.1
  refine ⟨fun i => i ∈ R,fun i h hz => hx (mem_sdiff.mpr ⟨h,hz⟩),
    fun i hi hz hr => disjoint_left.mp hy hr (mem_sdiff.mpr ⟨hi,hz⟩),?_⟩
  intro c hc i hi _ j hj jz hir
  by_cases he : i = j
  · exact he ▸ hir
  rw [← hr]
  simp only [L, addNeighbours, mem_union, mem_filter, mem_univ, true_and]
  have hu : insert c (G c) ⊆ S :=
    insert_subset hc (fun _ e => paClosed G _ hc e)
  refine Or.inr ⟨jz,i,hir,hu hi,hu hj,?_⟩
  rcases mem_insert.mp hi with rfl | hi <;> rcases mem_insert.mp hj with rfl | hj
  · exact (he rfl).elim
  · exact Or.inl hj
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr ⟨c,hc,hi,hj⟩)

theorem colors {X Y : Finset (Fin n)} (d : DSep G X Y Z) :
    Painting G (ancestors G (X ∪ Y ∪ Z)) X Y Z := by
  obtain ⟨P,p,q,s⟩ := moral_region G d
  exact ⟨P,p,q,fun c hc i hi j hj ni nj =>
    ⟨s c hc i hi ni j hj nj,s c hc j hj nj i hi ni⟩⟩

theorem ancMono (h : A ⊆ B) : ancestors G A ⊆ ancestors G B := by
  intro i hi
  obtain ⟨w,hw,p⟩ := anc_iff_reaches.mp hi
  exact anc_iff_reaches.mpr ⟨w,h hw,p⟩

theorem ancAlong {i j : Fin n} (p : Reaches G i j) (hj : j ∈ ancestors G Z) :
    i ∈ ancestors G Z := by
  obtain ⟨w,hw,q⟩ := anc_iff_reaches.mp hj
  exact anc_iff_reaches.mpr ⟨w,hw,p.trans q⟩

-- At a treatment sink, ancestors of the treatment are disjoint from
-- ancestors of Z. Cutting its incoming arrows therefore cannot hide
-- an association of a member of Z with Y given the treatment and the rest.
theorem liftOutcome {a : Fin n} (ty : t ≠ y) (ht : t ∉ insert a Z)
    (hy : y ∉ insert a Z)
    (u : DSep (under G {t}) {t} (insert a Z) ∅)
    (d : DSep (bar G {t}) {y} {a} (insert t Z)) :
    DSep G {y} {a} (insert t Z) := by
  let U := under G {t}
  let K := bar G {t}
  let L := insert a Z
  let S := ({y} : Finset _) ∪ {a} ∪ insert t Z
  have se : S = insert y (insert t L) := by
    simp only [S,L,singleton_union,insert_union]
    rw [insert_comm a t]
  have yS : y ∈ S := by simp [S]
  have ho : ∀ i, t ∉ U i := by simp [U,under]
  have no (i) (p : Reaches U i t) (h : i ∈ ancestors U L) : False := by
    obtain ⟨w,hw,r⟩ := anc_iff_reaches.mp h
    exact not_sep_of_common_source U U (fun _ => Subset.rfl) t w ∅
      (notMem_empty _) (notMem_empty _) (fun _ _ _ => notMem_empty _) i p r
      (restrictSep u (singleton_subset_iff.mpr hw) Subset.rfl (empty_subset _))
  have move (i j) (p : Reaches U i j) (ne : j ≠ t) : Reaches K i j :=
    reaches_sub (isolate_sub _ _) (under_reaches_isolate_bar ne p)
  obtain ⟨P,yes,neg,cl⟩ := colors d
  have nP (i) (p : Reaches U i y) (ni : i ∉ ancestors U L) : P i := by
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl => exact yes _ (mem_singleton_self _) (by simp [ty.symm,(not_or.mp (mt mem_insert.mpr hy)).2])
    | @head b c bc cy ih =>
      have nc : c ∉ ancestors U L := fun h => ni (paClosed _ _ h bc)
      have bt : b ≠ t := by rintro rfl; exact ho _ bc
      have ct : c ≠ t := by rintro rfl; exact ty (no_out_reaches ho cy).symm
      have bz : b ∉ Z := fun h => ni (ancSelf _ _ (mem_insert_of_mem h))
      have cz : c ∉ Z := fun h => nc (ancSelf _ _ (mem_insert_of_mem h))
      have bc' : b ∈ K c := by simpa [K,bar,ct] using (underSub G {t} c bc)
      exact (cl c (anc_iff_reaches.mpr ⟨y,yS,move c y cy ty.symm⟩)
        b (mem_insert_of_mem bc') c (mem_insert_self _ _) (by simp [bt,bz]) (by simp [ct,cz])).mpr (ih nc)
  apply uncutCond (mem_insert_self t Z)
  apply sepOfPaint
  refine ⟨fun i => P i ∨ Reaches U i t,fun i hi e => .inl (yes i hi e),?_,?_⟩
  · intro i hi e
    exact not_or.mpr ⟨neg i hi e,fun p => no i p (ancSelf U L
      (by rw [mem_singleton.mp hi]; exact mem_insert_self _ _))⟩
  intro c hc i hi j hj ei ej
  change c ∈ ancestors U S at hc
  by_cases ct : Reaches U c t
  · have all (b) (h : b ∈ insert c (U c)) : Reaches U b t := by
      rcases mem_insert.mp h with rfl|h
      · exact ct
      exact ct.head h
    exact iff_of_true (.inr (all _ hi)) (.inr (all _ hj))
  have ne : c ≠ t := by rintro rfl; exact ct .refl
  have cf : insert c (U c) ⊆ insert c (K c) := by
    simp only [K,bar,mem_singleton,ne,ite_false]
    exact insert_subset_insert _ (underSub G {t} c)
  have ck : c ∈ ancestors K S := by
    obtain ⟨w,hw,r⟩ := anc_iff_reaches.mp hc
    exact anc_iff_reaches.mpr ⟨w,hw,move c w r (by rintro rfl; exact ct r)⟩
  by_cases h : c ∈ ancestors U L
  · have all (b) (hb : b ∈ insert c (U c)) : ¬ Reaches U b t :=
      fun p => no b p ((insert_subset h (paClosed U L h)) hb)
    change (P i ∨ Reaches U i t) ↔ (P j ∨ Reaches U j t)
    rw [or_iff_left (all i hi),or_iff_left (all j hj)]
    exact cl c ck i (cf hi) j (cf hj) ei ej
  · have cy : Reaches U c y := by
      obtain ⟨w,hw,r⟩ := anc_iff_reaches.mp hc
      rw [se] at hw
      rcases mem_insert.mp hw with rfl|hw
      · exact r
      rcases mem_insert.mp hw with rfl|hw
      · exact (ct r).elim
      exact (h (anc_iff_reaches.mpr ⟨w,hw,r⟩)).elim
    have nz : c ∉ insert t Z := fun p => (mem_insert.mp p).elim ne
      (fun e => h (ancSelf _ _ (mem_insert_of_mem e)))
    have all (b) (hb : b ∈ insert c (U c)) (nb : b ∉ insert t Z) : P b :=
      (cl c ck c (mem_insert_self _ _) b (cf hb) nz nb).mp (nP c cy h)
    exact iff_of_true (.inl (all i hi ei)) (.inl (all j hj ej))

-- A conditioned sink can be given the common color of its parents.
theorem openSink {L : Finset (Fin n)} {a : Fin n}
    (ht : t ∉ insert a Z) (hy : y ∉ insert a Z)
    (s : Tip G L a) (h : Painting G L {t} {y} (insert a Z)) :
    Painting G L {t} {y} Z := by
  obtain ⟨P,p,q,h⟩ := h
  simp only [mem_insert,not_or] at ht hy
  let b := ∃ i ∈ insert a (G a), i ∉ insert a Z ∧ P i
  let Q := fun i => if i = a then b else P i
  have old (i) (e : i ≠ a) : Q i ↔ P i := by simp [Q,e]
  refine ⟨Q,?_,?_,?_⟩
  · intro i hi _
    obtain rfl := mem_singleton.mp hi
    exact (old _ ht.1).mpr (p _ (mem_singleton_self _) (by simp [ht]))
  · intro j hj _
    obtain rfl := mem_singleton.mp hj
    exact fun e => q _ (mem_singleton_self _) (by simp [hy]) ((old _ hy.1).mp e)
  intro c hc i hi j hj ei ej
  by_cases ca : c = a
  · subst c
    have all (k) (hk : k ∈ insert a (G a)) (ek : k ∉ Z) : Q k ↔ b := by
      by_cases ka : k = a
      · simp [Q,ka]
      have kn : k ∉ insert a Z := by simp [ka,ek]
      rw [old k ka]
      refine ⟨fun e => ⟨k,hk,kn,e⟩,?_⟩
      rintro ⟨l,hl,ln,e⟩
      exact (h a hc l hl k hk ln kn).mp e
    exact (all _ hi ei).trans (all _ hj ej).symm
  have ne (k) (hk : k ∈ insert c (G c)) : k ≠ a := by
    rintro rfl
    exact (mem_insert.mp hk).elim (Ne.symm ca) (s.last c hc)
  exact (old i (ne _ hi)).trans ((h c hc i hi j hj (by simp [ne _ hi,ei])
    (by simp [ne _ hj,ej])).trans (old j (ne _ hj)).symm)

-- If the two separations with and without A hold, we can release
-- at least one member of A while retaining a coloring of all ancestors.
theorem release (hg : Acyclic G) (ht : t ∉ A ∪ B) (hy : y ∉ A ∪ B)
    (h : DSep G {t} {y} (A ∪ B)) (d : DSep G {t} {y} B) (abD : Disjoint A B) (ha : A.Nonempty) :
    ∃ a ∈ A, Painting G (ancestors G ({t} ∪ {y} ∪ (A ∪ B)))
      {t} {y} ((A ∪ B).erase a) := by
  let S := ({t} : Finset _) ∪ {y} ∪ (A ∪ B)
  let S₀ := ({t} : Finset _) ∪ {y} ∪ B
  let L := ancestors G S
  let K := ancestors G S₀
  by_cases sub : L ⊆ K
  · obtain ⟨a,aa⟩ := ha
    have ab := disjoint_left.mp abD aa
    have le : B ⊆ (A ∪ B).erase a := fun i hi =>
      mem_erase.mpr ⟨ne_of_mem_of_not_mem hi ab,mem_union_right _ hi⟩
    obtain ⟨P,p,q,u⟩ := colors d
    exact ⟨a,aa,P,fun i hi e => p i hi (fun r => e (le r)),
      fun i hi e => q i hi (fun r => e (le r)),
      fun c hc i hi j hj ei ej => u c (sub hc) i hi j hj (fun r => ei (le r)) (fun r => ej (le r))⟩
  have ne : (L \ K).Nonempty := by
    by_contra e
    exact sub fun i hi => Classical.byContradiction (fun p => e ⟨i,mem_sdiff.mpr ⟨hi,p⟩⟩)
  obtain ⟨rank,lt⟩ := hg
  obtain ⟨a,aa,mx⟩ := exists_max_image (L \ K) rank ne
  obtain ⟨al,ak⟩ := mem_sdiff.mp aa
  have tip : Tip G L a := by
    refine ⟨al,fun _ hi => paClosed G S hi,?_⟩
    intro j hj e
    have nj : j ∉ K := fun p => ak (paClosed G S₀ p e)
    exact (not_lt_of_ge (mx j (mem_sdiff.mpr ⟨hj,nj⟩))) (lt _ _ e)
  have am : a ∈ S := (ancShrink (S := S) rfl tip).1
  have ma : a ∈ A := by
    rcases mem_union.mp am with p|p
    · exact (ak (ancSelf G S₀ (mem_union_left _ p))).elim
    exact (mem_union.mp p).resolve_right (fun q => ak (ancSelf G S₀ (mem_union_right _ q)))
  have e : insert a ((A ∪ B).erase a) = A ∪ B := insert_erase (mem_union_left _ ma)
  exact ⟨a,ma,openSink (by rwa [e]) (by rwa [e]) tip (by rw [e]; exact colors h)⟩

theorem side {a : Fin n} (_ht : t ∉ insert a Z) (_hy : y ∉ insert a Z)
    (h : Painting G (ancestors G ({t} ∪ {y} ∪ insert a Z)) {t} {y} Z) :
    DSep G {t} {a} Z ∨ DSep G {y} {a} (insert t Z) := by
  obtain ⟨P,p,q,h⟩ := h
  by_cases pa : P a
  · right
    apply DSep.symm
    apply sepOfPaint
    have eq : ({a} : Finset _) ∪ {y} ∪ insert t Z = {t} ∪ {y} ∪ insert a Z := by
      ext i
      simp only [mem_union,mem_singleton,mem_insert]
      tauto
    rw [eq]
    exact ⟨P,by simpa using (fun _ : a ∉ insert t Z => pa),
      fun i hi e => q i hi (fun r => e (mem_insert_of_mem r)),
      fun c hc i hi j hj ei ej => h c hc i hi j hj (fun r => ei (mem_insert_of_mem r))
        (fun r => ej (mem_insert_of_mem r))⟩
  · left
    apply sepOfPaint
    have sub : ({t} : Finset _) ∪ {a} ∪ Z ⊆ {t} ∪ {y} ∪ insert a Z := by
      intro i hi
      simp only [mem_union,mem_singleton,mem_insert] at hi ⊢
      tauto
    exact ⟨P,p,by simpa using (fun _ : a ∉ Z => pa),fun c hc => h c (ancMono sub hc)⟩

theorem findDrop (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (u : DSep (under G {t}) {t} (R 2 ∪ R 3) ∅)
    (h : DSep (bar G {t}) {t} {y} (R 2 ∪ R 3))
    (ha : (R 2).Nonempty) : ∃ a ∈ R 2, (D 0).HoldsSets G (isolateRole R 0 a) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ht : t ∉ R 2 ∪ R 3 := by simp [ta,tb]
  have hy : y ∉ R 2 ∪ R 3 := by simp [ya,yb]
  obtain ⟨a,aa,m⟩ := release (acyclic_subgraph hg (barSub _ _)) ht hy h (rootB hg hr hv h) ab ha
  refine ⟨a,aa,(dropA_iff G hr a).mpr ?_⟩
  let Z := (R 2 ∪ R 3).erase a
  have e : insert a Z = R 2 ∪ R 3 := insert_erase (mem_union_left _ aa)
  have eq : R 2 \ {a} ∪ R 3 = Z := by
    have na : a ∉ R 3 := disjoint_left.mp ab aa
    ext i
    by_cases p : i = a <;> simp [p,na,Z]
  rw [eq]
  have ht' : t ∉ insert a Z := by rwa [e]
  have hy' : y ∉ insert a Z := by rwa [e]
  rcases side (G := bar G {t}) ht' hy' (by rw [e]; exact m) with p|p
  · left
    have k := sepMove u (mem_union_left (R 3) aa)
    rw [union_empty] at k
    exact combine hg (ne_of_mem_of_not_mem aa ta).symm
      (fun q => ht (mem_of_mem_erase q)) k p
  · right
    exact liftOutcome ty ht' hy' (by rwa [e]) p

end
end Marginal
namespace Conditional
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

variable {n : ℕ} {G : Graph (Fin n)} {t y k : Fin n}
    {Z B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
open Front
private theorem apart (hr : Binding R t y) :
    t ≠ y ∧ t ∉ R 2 ∧ t ∉ R 3 ∧ y ∉ R 2 ∧ y ∉ R 3 ∧ Disjoint (R 2) (R 3) := by
  have hh (i j : Fin 4) (h : i ≠ j) := hr.disjoint i j h
  refine ⟨?_,?_,?_,?_,?_,hh 2 3 (by decide)⟩
  · simpa [hr.treatment,hr.outcome] using hh 0 1 (by decide)
  · simpa [hr.treatment] using hh 0 2 (by decide)
  · simpa [hr.treatment] using hh 0 3 (by decide)
  · simpa [hr.outcome] using hh 1 2 (by decide)
  · simpa [hr.outcome] using hh 1 3 (by decide)

variable {A : Finset (Fin n)} {card : Fin n → ℕ}

abbrev Asn (card : Fin n → ℕ) := ∀ j, Fin (card j)

/- The average over the external treatment has weight P(A,B).
   When the treatment is a root or a sink the right hand side
   of the averaged identity is the observational margin of Y. -/
def score (P : Law (Fin n)) (t y : Fin n) (A Z : Finset (Fin n)) (x : X n) :=
  ∑ z ∈ off (insert t Z) x, cond P Z ∅ z * (cond P {t} A z *
    cond P {y} (insert t Z) z)

def Good (G : Graph (Fin n)) (t y : Fin n) (A Z : Finset (Fin n)) :=
  ∀ (M : Net G) x, score M.joint t y A Z x = cond M.joint {y} ∅ x

theorem drop (hg : Acyclic G) (_ht : t ∉ Z) (_hy : y ∉ Z)
    (ka : k ∉ A) (hk : k ∉ Z) (kt : k ≠ t) (ky : k ≠ y)
    (hd : DSep G {t} {k} Z ∨ DSep G {y} {k} (insert t Z))
    (hv : Good G t y A (insert k Z)) : Good G t y A Z := by
  intro M x
  rw [← hv M x,score,score,insert_comm t k,sum_off_insert (by simp [kt,hk] : k ∉ insert t Z)]
  refine sum_congr rfl fun z _ => ?_
  have e := eliminatePair M (A := Z) (D := ∅) (Y := {y}) (E := insert t Z)
    (c := k) (by simp [hk]) (by simp [ky,kt,hk]) (by
      rcases hd with d|d
      · right
        intro w
        rw [union_empty,← singleton_union,markov hg M d.symm]
      · left
        intro w
        rw [← singleton_union,markov hg M d]) z
  simp only [condEq _ (show k ∉ ({t} : Finset _) ∪ A by simp [kt,ka]),
    mul_left_comm _ (cond M.joint {t} A z),← mul_sum,e]

theorem subGood {H : Graph (Fin n)} (hs : H.Sub G) (hv : Good G t y A Z) :
    Good H t y A Z := fun M x => hv (M.lift hs) x

-- Other sink variables can be ignored in tests by making them independent.
theorem smaller (ta : t ∉ A) (hg : Acyclic G) (ka : k ∉ A)
    (ht : t ∉ insert k Z) (hy : y ∉ insert k Z)
    (hk : k ∉ Z) (ho : ∀ i, k ∉ G i)
    (hv : Good G t y (insert k A) (insert k Z)) : Good G t y A Z := by
  simp only [mem_insert,not_or] at ht hy
  let H := bar G {k}
  have hs : H.Sub G := barSub _ _
  have ha := acyclic_subgraph hg hs
  have hd : Detached H k :=
    ⟨by simp [H,bar],fun j h => ho j (hs _ h)⟩

  have v : Good H t y A (insert k Z) := by
    intro M x
    have e := subGood hs hv M x
    have d := markov ha M (sepDetached hd ht.1 (ta) ka)
    rw [singleton_union] at d
    simpa only [score,d] using e
  have hv' := drop ha ht.2 hy.2 ka hk (Ne.symm ht.1) (Ne.symm hy.1)
    (.inl (sepDetached hd ht.1 ht.2 hk)) v
  intro M x
  let N : Net H := {
    cpt := (reset M k).cpt
    norm := (reset M k).norm
    pos := (reset M k).pos
    local_ := by
      intro i z w h
      by_cases e : i = k
      · simp [reset,toss,e]
      · exact (reset M k).local_ _ _ _ (by simpa [H,bar,e] using h) }
  have e (S : Finset (Fin n)) (hk : k ∉ S) (z : X n) :
      marg M.joint S z = marg N.joint S z :=
    (sameMarginSink hg ho M (reset M k) (fun i hi => by simp [reset,toss,hi]) S hk z).symm
  have c (U W : Finset (Fin n)) (hu : k ∉ U) (hw : k ∉ W) (z : X n) :
      cond M.joint U W z = cond N.joint U W z := by
    rw [cond,cond,e W hw,e _ (by simp [hu,hw])]
  have kt : k ∉ ({t} : Finset _) := by simp [Ne.symm ht.1]
  have ky : k ∉ ({y} : Finset _) := by simp [Ne.symm hy.1]
  simp only [score,c Z ∅ hk (notMem_empty _),c {t} A kt ka,
    c {y} (insert t Z) ky (by simp [Ne.symm ht.1,hk]),c {y} ∅ ky (notMem_empty _)]
  exact hv' N x

def inner (P : Asn card → ℝ) (t y : Fin n) (A Z : Finset (Fin n)) (x : Asn card) :=
  ∑ u, cond P {t} A (Function.update x t u) *
    cond P {y} (insert t Z) (Function.update x t u)

def actual (P : Asn card → ℝ) (t y : Fin n) (A B : Finset (Fin n)) (x : Asn card) :=
  ∑ z ∈ off (A ∪ B) x, cond P A B z * (cond P B {t} z * inner P t y A (A ∪ B) z)

theorem readF (hr : Binding R t y) (P : Asn card → ℝ) (x : Asn card) :
    (F.bindSets R).eval P x = actual P t y (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    hr.treatment, hr.outcome, singleton_union, SetFormula.eval_sum,
    SetFormula.eval_mul, SetFormula.eval_prob]
  unfold actual
  refine sum_congr rfl fun z _ => ?_
  have eq (f : Asn card → ℝ) :
      ∑ w ∈ off {t} z, f w = ∑ u, f (Function.update z t u) := by
    rw [← insert_empty_eq,sum_off_insert (notMem_empty t),off_empty,sum_singleton]
  exact congrArg _ (congrArg _ (eq (fun w => cond P {t} (R 2) w *
    cond P {y} (insert t (R 2 ∪ R 3)) w)))

theorem avgFormula (hr : Binding R t y) (M : Net G) (x : X n) :
    (∑ u, cond M.joint {t} ∅ (Function.update x t u) *
      (F.bindSets R).eval M.joint (Function.update x t u)) =
      score M.joint t y (R 2) (R 2 ∪ R 3) x := by
  obtain ⟨_,ta,tb,_,_,_⟩ := apart hr
  let Z := R 2 ∪ R 3
  have ht : t ∉ Z := by simp [Z,ta,tb]
  let f := fun z : X n => cond M.joint (R 2) (R 3) z *
    (cond M.joint (R 3) {t} z * inner M.joint t y (R 2) Z z)
  have h : (∑ u, cond M.joint {t} ∅ (Function.update x t u) *
      (F.bindSets R).eval M.joint (Function.update x t u)) =
      ∑ z ∈ off (insert t Z) x, cond M.joint {t} ∅ z * f z := by
    rw [← singleton_union,splitSum (by simp [ht] : Disjoint ({t} : Finset _) Z),
      ← insert_empty_eq,sum_off_insert (notMem_empty _),off_empty,sum_singleton]
    refine sum_congr rfl fun u _ => ?_
    rw [readF hr,actual,mul_sum]
    refine sum_congr rfl fun w hw => ?_
    have hc : cond M.joint {t} ∅ (Function.update x t u) = cond M.joint {t} ∅ w :=
      cond_congr _ _ _ (by simp only [union_empty,mem_singleton,forall_eq]; exact
        ((memOff.mp hw) t ht).symm)
    rw [insert_empty_eq,hc]
  rw [h,score,sum_off_insert ht,sum_off_insert ht]
  refine sum_congr rfl fun z _ => ?_
  have prod (w : X n) : cond M.joint {t} ∅ w * f w =
      cond M.joint (R 2) (R 3) w * (cond M.joint (insert t (R 3)) ∅ w *
        inner M.joint t y (R 2) Z w) := by
    have e := condChain M {t} (R 3) ∅ w
    rw [union_empty,union_comm,singleton_union] at e
    rw [e]
    unfold f
    ring
  have inn (u : Fin 2) :
      inner M.joint t y (R 2) Z (Function.update z t u) = inner M.joint t y (R 2) Z z := by
    simp only [inner,Function.update_idem]
  have eq : cond M.joint Z ∅ z =
      cond M.joint (R 3) ∅ z * cond M.joint (R 2) (R 3) z := by
    simpa only [union_empty] using condChain M (R 3) (R 2) ∅ z
  simp only [prod,inn,condEq _ ht,condEq _ (show t ∉ (R 2 ∪ R 3) ∪ ∅ by simp [ta,tb]),
    ← mul_sum,← sum_mul,sumCond M (show t ∉ R 3 ∪ ∅ by simp [tb])]
  change _ = cond _ Z ∅ z * inner M.joint t y (R 2) Z z
  rw [eq]
  ring

theorem averaged (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (h : G t = ∅ ∨ ∀ i, t ∉ G i) : Good G t y (R 2) (R 2 ∪ R 3) := by
  intro M x
  have ty := (apart hr).1
  rw [← avgFormula hr]
  simp only [hv (fun _ => 2) M]
  rcases h with h|h
  · simp only [rootEffect hg h]
    exact (cond_total M.joint (notMem_empty t) ty.symm x (fun _ => pos M _ _)).symm
  · simp only [Marginal.sinkEffect hg h ty,condEq _ (show t ∉ ({y} : Finset _) ∪ ∅ by simp [ty]),
      ← sum_mul,sum_cond_one M.joint (notMem_empty _) _ (pos M _ _),one_mul]


-- Clearing both margins in the two nested conditionals.
theorem pole (hg : Acyclic G) (hv : Good G t y A Z)
    (M N : Net G) (u : ℝ)
    (hu : mass (line M N u) (insert t Z) = 0)
    (hn : ∀ z ∈ (off (insert t Z) (nil (Fin n))).erase (nil _),
      marg (line M N u) (insert t Z) z ≠ 0)
    (ha : ∀ z, marg (line M N u) A z ≠ 0) :
    mass (line M N u) Z * mass (line M N u) (insert t A) *
      mass (line M N u) (insert y (insert t Z)) = 0 := by
  let D := insert t Z
  let x := nil (Fin n)
  refine isolateRatio (show x ∈ off D x by simp [off])
    (fun z s => marg (line M N s) A z * marg (line M N s) D z)
    (fun z s => marg (line M N s) Z z * marg (line M N s) (insert t A) z *
      marg (line M N s) (insert y D) z)
    (fun s => mass (line M N s) {y}) u (massPoly M N _)
    (fun _ => (margPoly M N _ _).mul (margPoly M N _ _))
    (fun _ => ((margPoly M N _ _).mul (margPoly M N _ _)).mul (margPoly M N _ _))
    ?_ (fun s hs he' i _ => mul_ne_zero (massPos (along M N s hs he') _ i)
      (massPos (along M N s hs he') _ i))
    (mul_eq_zero_of_right _ hu) (fun i hi => mul_ne_zero (ha i) (hn i hi))
  intro s hs he
  have eq := hv (along M N s hs he) x
  simp only [score,cond,union_empty,Front.total hg,div_one,singleton_union,
    div_mul_div_comm] at eq
  simp only [← mul_div_assoc,← mul_assoc] at eq
  exact eq

-- One isolated zero contradicts the averaged equation whenever
-- the outcome still depends on the selected sink.
theorem exclude (hg : Acyclic G) (ht : t ∉ Z) (hv : Good G t y A Z)
    (ho : ∀ i, k ∉ G i) (ky : k ≠ y)
    (hb : k ∉ B) (he : insert t Z = insert k B)
    (M : Net G) (hc : cross M.joint B k y ≠ 0)
    (hd : ∀ z ∈ (off B (nil (Fin n))).erase (nil _), Different B k z M)

    (ka : k ∉ A)
    (hm : k ∈ insert t A → cond M.joint {k} B (nil _) ≠ cond M.joint {t} A (nil _)) : False := by
  let x := nil (Fin n)
  let r := cond M.joint {k} B x
  have er : r = marg M.joint (insert k B) x / marg M.joint B x := by
    simp only [r,cond,singleton_union]
  have hr : 0 < r := er ▸ div_pos (pos _ _ _) (pos _ _ _)
  obtain ⟨N,u,hs,hu⟩ := shift M ho r
  have zx : x k = 0 := rfl
  have h₀ : mass (line M N u) (insert t Z) = 0 := by
    change marg _ _ x = _
    rw [he,hs _ hb,ite_eq_left zx,er,div_mul_cancel₀ _ (massPos M _ _),sub_self]
  have h₁ (z : X n) (hz : z ∈ off (insert t Z) x) (hn : z ≠ x) :
      marg (line M N u) (insert t Z) z ≠ 0 := by
    rw [he] at hz ⊢
    rw [hs _ hb]
    by_cases e : z k = 0
    · rw [ite_eq_left e]
      have h : z ∈ (off B x).erase x := by
        refine mem_erase.mpr ⟨hn,memOff.mpr fun i hi => ?_⟩
        by_cases p : i = k
        · subst i; exact e
        · exact memOff.mp hz _ (by simp [hi,p])
      intro eq
      apply hd _ h
      change r = _
      rw [cond,singleton_union,eq_div_iff (massPos M _ _)]
      exact (sub_eq_zero.mp eq).symm
    · rw [ite_eq_right e,neg_mul,sub_neg_eq_add]
      exact (add_pos (pos M _ _) (mul_pos hr (pos M _ _))).ne'
  have h₂ : marg (line M N u) (insert t Z) (oneAt t x) ≠ 0 := by
    apply h₁
    · refine memOff.mpr fun i hi => Function.update_of_ne ?_ _ _
      exact fun e => hi (e.symm ▸ mem_insert_self _ _)
    · intro e
      have := congrFun e t
      simp [oneAt,x,nil] at this

  have h₃ : mass (line M N u) (insert t A) ≠ 0 := by
    change marg _ _ x ≠ _
    by_cases e : k = t
    · subst t
      rw [hs _ ka,ite_eq_left zx]
      intro h
      apply hm (mem_insert_self _ _)
      change r = marg _ (_ ∪ _) _ / marg _ _ _
      rw [singleton_union,eq_div_iff (massPos M _ _)]
      exact (sub_eq_zero.mp h).symm
    · rw [hu _ (by simp [e,ka])]
      exact massPos _ _ _
  have ez : Function.update x t 0 = x := by
    exact Function.update_eq_self t x
  have em := sum_marg_insert (line M N u) ht x
  change marg _ _ x = 0 at h₀
  rw [Fin.sum_univ_two,ez,h₀,zero_add] at em
  have hz := pole hg hv M N u h₀ (fun z hz =>
    h₁ z (mem_of_mem_erase hz) (ne_of_mem_erase hz))
    (fun z => by rw [hu _ ka]; exact massPos _ _ _)
  have nz : mass (line M N u) Z ≠ 0 := by
    change marg _ _ x ≠ 0
    rw [← em]
    exact h₂
  have hy := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero nz h₃)
  change marg _ _ x = 0 at hy
  rw [he,insert_comm y k,hs _ (by simp [ky,hb]),ite_eq_left zx,er,sub_eq_zero,div_mul_eq_mul_div,
      eq_div_iff (massPos M _ _)] at hy
  exact hc (sub_eq_zero.mpr hy)


def toggle (k : Fin n) (z : X n) : X n := fun i => if i = k then flipBit (z i) else z i

def toggleE (k : Fin n) : X n ≃ X n where
  toFun := toggle k
  invFun := toggle k
  left_inv x := by funext i; by_cases h : i = k <;> simp [toggle,h,flipBit_flipBit]
  right_inv x := by funext i; by_cases h : i = k <;> simp [toggle,h,flipBit_flipBit]

theorem flipLaw (M : Net G) (t : Fin n) :
    ∃ N : Net G, ∀ S, mass N.joint S = marg M.joint S (toggle t (nil _)) := by
  let N : Net G := {
    cpt := fun i z u => M.cpt i (toggle t z) (if i = t then flipBit u else u)
    local_ := by
      intro i z w e
      have h : M.cpt i (toggle t z) = M.cpt i (toggle t w) :=
        M.local_ _ _ _ fun j hj => by simp [toggle,e j hj]
      rw [h]
    pos := fun _ _ _ => M.pos _ _ _
    norm := by
      intro i z
      have h := M.norm i (toggle t z)
      by_cases e : i = t
      · rw [Fin.sum_univ_two] at h ⊢; simpa [e,flipBit,add_comm] using h
      simpa [e] using h }
  refine ⟨N,fun S => ?_⟩
  unfold mass marg
  rw [sum_filter,sum_filter]
  apply Fintype.sum_equiv (toggleE t)
  intro z
  have eq : toggleE t z = toggle t z := rfl
  rw [eq]
  have same (i) : toggle t z i = toggle t (nil _) i ↔ z i = 0 := by
    by_cases e : i = t
    · simp only [toggle,e,ite_true,nil]
      exact (show Function.Involutive flipBit from flipBit_flipBit).injective.eq_iff
    simp [toggle,e,nil]
  split_ifs with h h' h'
  · rfl
  · exact (h' (fun i hi => (same i).mpr (h i hi))).elim
  · exact (h (fun i hi => (same i).mp (h' i hi))).elim
  · rfl


theorem genCond (G : Graph (Fin n)) (t : Fin n) (A Z : Finset (Fin n)) :
    Generic G (fun M => cond M.joint {t} Z (nil _) ≠ cond M.joint {t} A (nil _)) := by
  apply genLaw _ (fun p => mass p ({t} ∪ Z) * mass p A - mass p ({t} ∪ A) * mass p Z)
  · intro M
    rw [cond, cond, ne_eq, div_eq_div_iff (massPos M _ _) (massPos M _ _),
      ne_eq, sub_eq_zero]
    rfl
  · exact fun M N => ((massPoly M N _).mul (massPoly M N _)).sub
      ((massPoly M N _).mul (massPoly M N _))

theorem differs (hg : Acyclic G) (ht : t ∉ Z) (hk : k ∈ Z) (ka : k ∉ A)
    (h : ¬ DSep G {t} {k} (Z.erase k)) :
    ∃ M : Net G, cond M.joint {t} Z (nil _) ≠ cond M.joint {t} A (nil _) := by
  by_contra! he
  have kt := ne_of_mem_of_not_mem hk ht
  apply h
  apply distinguish hg ht hk (z := toggle k (nil _)) (by simp [toggle,nil,flipBit])
  intro M
  obtain ⟨N,hn⟩ := flipLaw M k
  have e := he N
  unfold cond at e
  change mass N.joint _ / mass N.joint _ = mass N.joint _ / mass N.joint _ at e
  rw [hn,hn,hn,hn] at e
  rw [he M]
  conv_rhs => unfold cond; rw [e]
  apply cond_congr
  intro i hi
  exact (ite_eq_right (ne_of_mem_of_not_mem hi
    (by simp [kt,ka] : k ∉ ({t} : Finset _) ∪ A))).symm

theorem sinkT (hg : Acyclic G) (ht : t ∉ Z) (ty : t ≠ y)
    (ho : ∀ i, t ∉ G i) (hv : Good G t y A Z) (ta : t ∉ A)
    (full : ∀ v ∈ Z, ¬ DSep G {t} {v} (Z.erase v)) (ne : ¬ Z ⊆ A) :
    DSep G {t} {y} Z := by
  by_contra bad
  obtain ⟨v,hvZ,va⟩ := not_subset.mp ne
  let S := (off Z (nil (Fin n))).erase (nil _)
  obtain ⟨M,hc,hd⟩ := separate hg ht full bad
  have g : Generic G (fun M => cross M.joint Z t y ≠ 0) :=
    genLaw _ (fun P => cross P Z t y) (fun _ => Iff.rfl) (fun _ _ => crossPoly _ _ _ _ _)
  have e := genMany S (Different (G := G) Z t) (fun _ _ => genDiff _ _ _ _)
    (fun i hi => ⟨M,hd i hi⟩)
  obtain ⟨N,⟨c,d⟩,p⟩ := meet (genAnd g e.1) (genCond G t A Z) ⟨M,hc,hd⟩
    (differs hg ht hvZ va (full v hvZ))
  exact exclude hg ht hv ho ty ht rfl N c d ta (fun _ => p)

theorem nested {W : Finset (Fin n)} (M : Net G) (ht : t ∉ Z)
    (s : A ⊆ W) (w : W ⊆ Z)
    (e : ∀ x, cond M.joint {t} Z x = cond M.joint {t} A x) (x : X n) :
    cond M.joint {t} W x = cond M.joint {t} A x := by
  have h : Disjoint (Z \ W) W := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  have d : Disjoint (Z \ W) {t} := disjoint_singleton_right.mpr (fun q => ht (sdiff_subset q))
  rw [← IdTheory.Discovered.Shape44.total M d h,sdiff_union_of_subset w]
  conv_rhs => rw [← one_mul (cond _ _ _ _), ← weights_one M h x, sum_mul]
  refine sum_congr rfl fun z hz => ?_
  rw [e,cond_congr _ {t} A (fixed_off (disjoint_union_right.mpr ⟨d,h.mono_right s⟩) hz)]

-- Set aside all outgoing edges of the conditioning variables in A.
-- This lets us discard an irrelevant A coordinate even if P(t | A)
-- reads that coordinate in the original model.
theorem sink (hg : Acyclic G) (ty : t ≠ y) (ht : t ∉ Z) (hy : y ∉ Z)
    (ho : ∀ i, t ∉ G i) (sub : A ⊆ Z) (sinks : Sinks G A)
    (hv : Good G t y A Z) :
    (∀ (M : Net G) (x : X n), cond M.joint {t} Z x = cond M.joint {t} A x) ∨
    DSep G {t} {y} Z := by
  induction Z using Finset.strongInduction generalizing A with
  | H Z ih =>
    by_cases h : ∃ k ∈ Z, DSep G {t} {k} (Z.erase k)
    · obtain ⟨k,hk,hd⟩ := h
      have ht' : t ∉ Z.erase k := fun h => ht (mem_of_mem_erase h)
      have hy' : y ∉ Z.erase k := fun h => hy (mem_of_mem_erase h)
      have s : A.erase k ⊆ Z.erase k := erase_subset_erase _ sub
      have ta : t ∉ A.erase k := fun h => ht' (s h)
      have g : Good G t y (A.erase k) (Z.erase k) := by
        by_cases ka : k ∈ A
        · apply smaller ta hg (notMem_erase _ _) (by rwa [insert_erase hk]) (by rwa [insert_erase hk])
            (notMem_erase _ _) (sinks _ ka)
          rwa [insert_erase hk,insert_erase ka]
        rw [erase_eq_of_notMem ka]
        exact drop hg ht' hy' ka (notMem_erase k Z) (ne_of_mem_of_not_mem hk ht)
          (ne_of_mem_of_not_mem hk hy) (.inl hd) (by rwa [insert_erase hk])
      rcases ih _ (erase_ssubset hk) ht' hy' s (fun i hi => sinks i (mem_of_mem_erase hi)) g with p|p
      · left
        intro M x
        have q (z : X n) : cond M.joint {t} Z z = cond M.joint {t} (A.erase k) z := by
          have a := markov hg M hd z
          rw [singleton_union,insert_erase hk] at a
          exact a.trans (p M z)
        exact (q x).trans (nested M ht (erase_subset _ _) sub q x).symm
      · exact .inr (by simpa only [insert_erase hk] using addCond hg p (.inl hd))
    by_cases he : Z ⊆ A
    · rw [Subset.antisymm he sub]
      exact .inl (fun _ _ => rfl)
    exact .inr (sinkT hg ht ty ho hv (fun e => ht (sub e))
      (fun i hi hi' => h ⟨i,hi,hi'⟩) he)

theorem cut (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    DSep (under G {t}) {t} (R 3) (R 2) ∨
    DSep (under G {t}) {t} {y} (R 2 ∪ R 3) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ht : t ∉ R 2 ∪ R 3 := by simp [ta,tb]
  have hy : y ∉ R 2 ∪ R 3 := by simp [ya,yb]
  let U := under G {t}
  let K := under U (R 2)
  have hs : K.Sub G := fun i => (underSub U _ i).trans (underSub G _ i)
  have ac := acyclic_subgraph hg hs
  have sk : ∀ i, t ∉ K i := by simp [K,U,under]
  have sa : Sinks K (R 2) := fun i hi _ h => (mem_sdiff.mp h).2 hi
  rcases sink ac ty ht hy sk subset_union_left sa
    (averaged ac hr (fun _ => (hv _).anti hs) (.inr sk)) with p|p
  · left
    apply complete (acyclic_subgraph hg (underSub G _))
    intro i hi j hj M
    obtain rfl := mem_singleton.mp hi
    have d : DSep K {i} {j} (R 2) := by
      apply byCond ac
      intro N
      exact nested N ht (subset_insert _ _) (insert_subset (mem_union_right _ hj) subset_union_left)
        (p N) _
    have q := markov (acyclic_subgraph hg (underSub G _)) M (restore _ Subset.rfl d) (nil _)
    simp only [cond,singleton_union] at q
    rw [div_eq_div_iff (massPos M _ _) (massPos M _ _)] at q
    exact sub_eq_zero.mpr q
  · exact .inr (restore _ subset_union_left p)
end
end Conditional
namespace Inactive
/-- The shape: (sum_{a, b} P(a | b) P(b | t) (sum_{t} P(t | a) P(y | b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {3}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 {2}) (.prob 1 {0, 3}))))))
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [0, 1] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 3])))))]
section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
def Reduced (G : Graph (Fin n)) (R : Fin 4 → Finset (Fin n)) :=
  ∀ (i : Fin 2) (v : Fin n), v ∈ R i.succ.succ → ¬ (D i).HoldsSets G (isolateRole R i v)

end
namespace Tags
section Sets

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)}

theorem joint_pos (M : Model G (fun i => Fin (card i)))
    (x : ∀ j, Fin (card j)) : 0 < M.joint x :=
  prod_pos (fun i _ => M.pos i x (x i))

theorem positive_margin (M : Model G (fun i => Fin (card i)))
    (S : Finset (Fin n)) (x : ∀ j, Fin (card j)) : 0 < marg M.joint S x :=
  marg_pos (fun w => (joint_pos M w).le) S (joint_pos M x)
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

variable {a : Fin n} {H : Finset (Fin n)}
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


structure Group3 (G : Graph (Fin n)) (A : Finset (Fin n)) (t y : Fin n) where
  H : Finset (Fin n)
  E : Finset (Fin n × Fin n)
  start : y ∈ H
  edge : ∀ e ∈ E, e.1 ∈ H ∧ e.2 ∈ H ∧ e.1 ∉ A ∧ e.1 ∈ G e.2
  exit : ∀ i ∈ H, i ∉ A → i ≠ y → ∃ j, (i,j) ∈ E
  connected : ∀ S ⊆ H, y ∈ S → (∀ e ∈ E, e.1 ∈ S ↔ e.2 ∈ S) → S = H

noncomputable def flag3 (N : Group3 G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (i : Fin n) (w : Scene n m) : ℝ :=
  if i ∈ N.H then K i (core ∘ w) *
    ((if i = y then tint (w y) y else 1) * signs N.E (tint ∘ w) i) else 0

theorem flag3_prod (N : Group3 G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (S : Finset (Fin n)) (hs : S ⊆ N.H)
    (w : Scene n m) :
    (∏ i ∈ S, flag3 N K i w) = (∏ i ∈ S, K i (core ∘ w)) *
    ((if y ∈ S then tint (w y) y else 1) * ∏ i ∈ S, signs N.E (tint ∘ w) i) := by
  unfold flag3
  rw [prod_congr rfl (fun i hi => ite_eq_left (hs hi))]
  simp only [prod_mul_distrib,prod_ite_eq']

theorem flag3_all (N : Group3 G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (w : Scene n m) :
    tint (w y) y * (∏ i ∈ N.H, flag3 N K i w) = ∏ i ∈ N.H, K i (core ∘ w) := by
  have sq (a b : Fin n) : tint (w a) b * tint (w a) b = 1 := by
    unfold tint; split <;> norm_num
  rw [flag3_prod N K _ Subset.rfl,ite_eq_left N.start, signs_prod]
  have eq : (∏ e ∈ N.E,
    ((if e.1 ∈ N.H then tint (w e.1) e.2 else 1) *
    (if e.2 ∈ N.H then tint (w e.1) e.2 else 1))) = 1 := by
    apply prod_eq_one
    intro e he
    rw [ite_eq_left (N.edge e he).1,ite_eq_left (N.edge e he).2.1,sq]
  simp only [Function.comp_apply,eq,mul_one]
  rw [mul_left_comm, sq, mul_one]

theorem no_loop8 (hG : Acyclic G) (N : Group3 G A t y) (i : Fin n) :
    (i,i) ∉ N.E := by
  obtain ⟨r,hr⟩ := hG
  exact fun h => lt_irrefl _ (hr i i (N.edge _ h).2.2.2)

theorem flag3_zero (hG : Acyclic G) (hy : y ∉ A)
    (N : Group3 G A t y) (K : Fin n → (Fin n → Fin m) → ℝ)
    (S : Finset (Fin n)) (ne : S ≠ N.H)
    (D : Finset (Scene n m)) (P : Scene n m → ℝ)
    (hD : ∀ i ∉ A, i ∈ N.H → ∀ j w, w ∈ D → reverseBit w i j ∈ D)
    (hP : ∀ i ∉ A, i ∈ N.H → ∀ j w, P (reverseBit w i j) = P w) :
    ∑ w ∈ D, tint (w y) y * P w * ∏ i ∈ S, flag3 N K i w = 0 := by
  classical
  by_cases sub : S ⊆ N.H
  case neg =>
    obtain ⟨i,hi,ni⟩ := not_subset.mp sub
    exact sum_eq_zero fun w _ => by rw [prod_eq_zero hi (by simp [flag3,ni]),mul_zero]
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
    have yy : (y,y) ≠ (i,j) := fun h => no_loop8 hG N y (h.symm ▸ e)
    rw [flag3_prod _ _ _ sub,flag3_prod N K S sub w, hP i ia it, r.2.1, r.2.2.2 _ _ yy,
      sign_cut (bit' := tint ∘ reverseBit w i j) (bit := tint ∘ w) S e cut r.2.2.1 r.2.2.2]
    ring
  · have yt := nt y N.start
    apply vanish D _ (fun w => reverseBit w y y) (fun w => (reverse_prop w y y).1) (hD y hy yt y)
    intro w
    have r := reverse_prop w y y
    rw [flag3_prod _ _ _ sub,flag3_prod N K S sub w, hP y hy yt, r.2.1, r.2.2.1,ite_eq_right ys]
    have eq (i : Fin n) : signs N.E (tint ∘ reverseBit w y y) i = signs N.E (tint ∘ w) i := by
      apply prod_congr rfl
      intro e he
      have h : (e.1,e.2) ≠ (y,y) := fun h => no_loop8 hG N y (h ▸ he)
      simp only [Function.comp_apply,r.2.2.2 _ _ h]
    simp only [eq,ys,ite_false]
    ring

theorem flag3_local (N : Group3 G A t y) {K : Fin n → (Fin n → Fin m) → ℝ}
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (i : Fin n) (w w' : Scene n m) (h : ∀ j ∈ insert i (G i), w j = w' j) :
    flag3 N K i w = flag3 N K i w' := by
  have s : signs N.E (tint ∘ w) i = signs N.E (tint ∘ w') i := by
    apply prod_congr rfl
    intro e he
    by_cases ei : i = e.1
    · rw [Function.comp_apply,Function.comp_apply,h e.1 (mem_insert.mpr (Or.inl ei.symm))]
    by_cases ej : i = e.2
    · subst i
      rw [Function.comp_apply,Function.comp_apply,h e.1 (mem_insert_of_mem (N.edge _ he).2.2.2)]
    simp [ei,ej]
  unfold flag3
  rw [s,loc i (core ∘ w) (core ∘ w') (fun j hj => congrArg core (h j hj))]
  by_cases e : i = y
  · subst i; rw [h y (mem_insert_self _ _)]
  simp [e]

theorem flag3_bound (N : Group3 G A t y) {K : Fin n → (Fin n → Fin m) → ℝ}
    (bound : ∀ i w, |K i w| ≤ 1) (i : Fin n) (w : Scene n m) :
    -1 ≤ flag3 N K i w := by
  have abs (a b : Fin n) : |tint (w a) b| = 1 := by
    unfold tint; split <;> norm_num
  apply (abs_le.mp (show |flag3 N K i w| ≤ 1 from ?_)).1
  unfold flag3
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

theorem flag3_norm (hG : Acyclic G) (N : Group3 G A t y)
    (M : Model G (fun _ => Fin m)) (K : Fin n → (Fin n → Fin m) → ℝ)
    (norm : ∀ i ∈ N.H, i ∈ A → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0)
    (i : Fin n) (w : Scene n m) :
    ∑ v, (wide M).cpt i w v * flag3 N K i (Function.update w i v) = 0 := by
  classical
  by_cases hi : i ∈ N.H
  case neg => simp [flag3,hi]
  by_cases ha : i ∈ A ∧ i ≠ y
  · have sig (v) : signs N.E (tint ∘ Function.update w i v) i = signs N.E (tint ∘ w) i := by
      apply prod_congr rfl
      intro e he
      have ni : e.1 ≠ i := ne_of_mem_of_not_mem ha.1 (N.edge e he).2.2.1 |>.symm
      simp only [Function.comp_apply,Function.update_of_ne ni]
    simp only [flag3,ite_eq_left hi,ite_eq_right ha.2,sig,wide,one_mul,core_update]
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
  change _ = -(_ * flag3 N K i z)
  simp only [flag3,ite_eq_left hi,h.2.1]
  rcases hj with ⟨rfl,rfl⟩|⟨e,iy⟩
  · have sig : signs N.E (tint ∘ reverseBit z j j) j = signs N.E (tint ∘ z) j := by
      apply prod_congr rfl
      intro a he
      have ne : (a.1,a.2) ≠ (j,j) := fun h => no_loop8 hG N j (h ▸ he)
      simp only [Function.comp_apply,h.2.2.2 _ _ ne]
    rw [sig]; simp [h.2.2.1]
  · have ji : j ≠ i := fun e' => no_loop8 hG N i (e' ▸ e)
    have sig := sign_cut (bit' := tint ∘ reverseBit z i j) (bit := tint ∘ z) {i} e
      (by simp [ji]) h.2.2.1 h.2.2.2
    rw [prod_singleton,prod_singleton] at sig
    simp [iy,sig]

end Obstacles

section
variable {n m : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

noncomputable def wt (P : (∀ i, Fin (card i)) → ℝ)
    (A B : Finset (Fin n)) (t : Fin n) (x z : ∀ i, Fin (card i)) :=
  (cond P A B z * cond P B {t} (Function.update z t (x t))) * cond P {t} A z

theorem flat (P : (∀ i, Fin (card i)) → ℝ) (ht : t ∉ A) (tb : t ∉ B)
    (x : ∀ i, Fin (card i)) (f : (∀ i, Fin (card i)) → ℝ) :
    ∑ z ∈ off (insert t (A ∪ B)) x, wt P A B t x z * f z =
    ∑ z ∈ off (A ∪ B) x, cond P A B z * (cond P B {t} z *
      ∑ u, cond P {t} A (Function.update z t u) * f (Function.update z t u)) := by
  have h : t ∉ A ∪ B := by simp [ht,tb]
  rw [sum_off_insert h]
  refine sum_congr rfl fun z hz => ?_
  have e := off_eq hz t h
  simp only [wt,condEq P h,Function.update_idem,← e,Function.update_eq_self,mul_sum,mul_assoc]

theorem wt_sum (M : Model G (fun i => Fin (card i))) (ht : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (x : ∀ i, Fin (card i)) :
    ∑ z ∈ off (insert t (A ∪ B)) x, wt M.joint A B t x z = 1 := by
  have h := flat M.joint ht tb x (fun _ => 1)
  simp only [mul_one,sum_cond_one _ ht _ (positive_margin M _ _)] at h
  rw [h,union_comm,splitSum ab.symm]
  refine Eq.trans ?_ (weights_one M (disjoint_singleton_right.mpr tb) x)
  refine sum_congr rfl fun z _ => ?_
  have eq (w) (hw : w ∈ off A z) : cond M.joint B {t} w = cond M.joint B {t} z :=
    cond_congr _ _ _ (fixed_off (disjoint_union_right.mpr ⟨ab,disjoint_singleton_right.mpr ht⟩) hw)
  rw [← one_mul (cond _ _ _ z),← weights_one M ab z,sum_mul]
  exact sum_congr rfl fun w hw => by rw [eq w hw]

theorem eval_score (hr : Binding R t y) (P : (∀ i, Fin (card i)) → ℝ)
    (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval P x =
      ∑ z ∈ off (insert t (R 2 ∪ R 3)) x, wt P (R 2) (R 3) t x z *
        cond P {y} (insert t (R 3)) z := by
  rw [flat P (apart hr).2.1 (apart hr).2.2.1]
  simp only [F,Formula.bindSets,hr.outcome,hr.treatment,biUnion_insert,singleton_biUnion,
    singleton_union,SetFormula.eval_sum,SetFormula.eval_mul,SetFormula.eval_prob]
  apply sum_congr rfl
  intro z _
  rw [← sum_off_one t z (fun w => cond P {t} (R 2) w * cond P {y} (insert t (R 3)) w)]
  rfl

def Screens (G : Graph (Fin n)) (y : Fin n) (U Z : Finset (Fin n)) :=
  ∀ (card : Fin n → ℕ) (M : Model G (fun i => Fin (card i))) w,
    cond M.joint {y} U w = cond M.joint {y} Z w

variable {Z : Finset (Fin n)}
def Scored (G : Graph (Fin n)) (R : Fin 4 → Finset (Fin n)) (t y : Fin n)
    (U : Finset (Fin n)) : Prop :=
  ∀ (card : Fin n → ℕ) (M : Model G (fun i => Fin (card i))) x,
    (∑ z ∈ off (insert t (R 2 ∪ R 3)) x, wt M.joint (R 2) (R 3) t x z *
      cond M.joint {y} U z) = M.effect t y x

theorem score44 (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (IdTheory.Discovered.Shape44.F.bindSets R) t y) :
    Scored G R t y (insert t (R 2 ∪ R 3)) := by
  intro card M x
  rw [← hv card M x,Conditional.readF hr,flat M.joint (apart hr).2.1 (apart hr).2.2.1]
  rfl

theorem score45 (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    Scored G R t y (insert t (R 3)) := by
  intro card M x
  rw [← hv card M x,eval_score hr]

theorem wvalid (hr : Binding R t y) {U : Finset (Fin n)} (hv : Scored G R t y U)
    (sc : Screens G y U Z) (hy : y ∉ Z)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ) (x : ∀ i, Fin (card i)) :

    (∑ z ∈ off (insert t (R 2 ∪ R 3)) x, wt M.joint (R 2) (R 3) t x z *
      (marg (fun w => g (w y) * M.joint w) Z z / marg M.joint Z z)) =
      ∑ w, g (w y) * M.doJoint {t} x w := by
  classical
  obtain ⟨ty,_,_,ya,yb,_⟩ := apart hr
  have yu : y ∉ insert t (R 2 ∪ R 3) := by simp [ya,yb,ty.symm]
  have eq (v : Fin (card y)) :

      (∑ z ∈ off (insert t (R 2 ∪ R 3)) x, wt M.joint (R 2) (R 3) t x z *
          (marg M.joint (insert y Z) (Function.update z y v) /
            marg M.joint Z z)) =
      marg (M.doJoint {t} x) (insert y ∅) (Function.update x y v) := by
    have e := hv card M (Function.update x y v)
    rw [Model.effect,M.doJoint_congr {t} (x0' := x)
      (by simp [Function.update_of_ne ty])] at e
    simp only [sc card M] at e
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

      have e : Function.update (Function.update z y v) t (Function.update x y v t) =
          Function.update (Function.update z t (x t)) y v := by
        rw [Function.update_of_ne ty,Function.update_comm ty.symm]
      simp only [wt,e,condEq _ (show y ∉ R 2 ∪ R 3 by simp [ya,yb]),
        condEq _ (show y ∉ R 3 ∪ ({t} : Finset _) by simp [yb,ty.symm]),
        condEq _ (show y ∉ ({t} : Finset _) ∪ R 2 by simp [ya,ty.symm])]
      simp only [cond]
      rw [singleton_union y, marg_congr M.joint Z (z' := z)
        (z := Function.update z y v) (fun i hi => Function.update_of_ne
          (ne_of_mem_of_not_mem hi hy) _ _)]
  have e := congrArg (fun f : Fin (card y) → ℝ => ∑ v, g v * f v) (funext eq)
  rw [test_marginal _ _ _ (notMem_empty _) _,marg_empty] at e
  rw [← e]
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := off _ _)]
  apply sum_congr rfl
  intro z _
  rw [← test_marginal M.joint y g hy z, sum_div, mul_sum]
  apply sum_congr rfl
  intro v _
  ring

theorem fullTransfer (hr : Binding R t y) {U : Finset (Fin n)} (hv : Scored G R t y U)
    (sc : Screens G y U Z) (hy : y ∉ Z)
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
      marg (fun w => g (w y) * M.joint w * ∏ i ∈ S, L i w (w i)) Z z = 0)
    (target : ∀ S : Finset (Fin n), Disjoint S D → S ≠ H →
      ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ S, L i w (w i) = 0) :

    (∑ z ∈ off (insert t (R 2 ∪ R 3)) x, wt M.joint (R 2) (R 3) t x z *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) Z z /
        marg M.joint Z z)) =
      if Disjoint H D then ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, L i w (w i) else 0 := by
  classical
  let f (w : ∀ i, Fin (card i)) (i : Fin n) := L i w (w i)
  let U := univ \ D
  let K (s : ℝ) (w : ∀ i, Fin (card i)) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : ∀ i, Fin (card i)) := M.joint w * ∏ i, K s w i
  let q (z : ∀ i, Fin (card i)) :=
    marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, f w i) Z z
  let goal := if Disjoint H D then ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, f w i else 0
  have expn (s : ℝ) (w : ∀ i, Fin (card i)) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : ∀ i, Fin (card i)) :
      marg (fun w => g (w y) * P s w) Z z = (1-s)^H.card * q z := by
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

    have vanish (J) (hJ : J ∈ U.powerset) (ne : J ≠ H) :
        (∑ w, g (w y) * (M.doJoint D x w * ((1-s)^J.card * ∏ i ∈ J, f w i))) = 0 := by
      have h := congrArg ((1-s)^J.card * ·) (target J (disjoint_left.mpr fun _ hi =>
        (mem_sdiff.mp (mem_powerset.mp hJ hi)).2) ne)
      simp only [mul_sum,mul_zero] at h
      rw [← h]
      apply sum_congr rfl
      intro w _
      change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
      ring

    by_cases ht : Disjoint H D
    case neg =>
      simp only [goal,ht,ite_false,mul_zero]
      apply sum_eq_zero
      intro J hJ
      apply vanish J hJ
      rintro rfl
      exact ht (disjoint_left.mpr fun _ hi => (mem_sdiff.mp (mem_powerset.mp hJ hi)).2)
    have sub : H ⊆ U := fun i hi => mem_sdiff.mpr ⟨mem_univ _,
      disjoint_left.mp ht hi⟩
    rw [sum_eq_single_of_mem H (mem_powerset.mpr sub)]
    · simp only [goal,ht,ite_true,mul_sum]
      apply sum_congr rfl
      intro w _
      ring

    exact vanish
  let a := R 2
  let b := R 3
  let u (z : ∀ i, Fin (card i)) := Function.update z t (x t)
  let numer (z : ∀ i, Fin (card i)) (s : ℝ) :=
    ((marg (P s) (a ∪ b) z * marg (P s) (b ∪ {t}) (u z)) * marg (P s) ({t} ∪ a) z) * q z
  let denom (z : ∀ i, Fin (card i)) (s : ℝ) :=
    ((marg (P s) b z * marg (P s) {t} (u z)) * marg (P s) a z) * marg (P s) Z z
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
      numer z s / denom z s = wt (P s) a b t x z * (q z / marg (P s) Z z) := by
    simp only [numer,denom,u,wt,cond,div_mul_div_comm]
  have h : ∑ z ∈ off (insert t (a ∪ b)) x, numer z 1 / denom z 1 = goal := by
    apply interpolate_sum _ numer denom (fun _ => goal)
      (fun z => pol_mul (pol_mul (pol_mul (pol _ _) (pol _ _)) (pol _ _)) ⟨0,deg_const _ _⟩)
      (fun z => pol_mul (pol_mul (pol_mul (pol _ _) (pol _ _)) (pol _ _)) (pol _ _))
      ⟨0,deg_const 0 _⟩ _ zero_lt_one le_rfl
    · intro s hs hs'
      obtain ⟨N,e,he⟩ := ex s hs hs'.le
      have eq := wvalid hr hv sc hy N g x
      rw [hd,he,e] at eq
      apply mul_left_cancel₀ (pow_pos (sub_pos.mpr hs') H.card).ne'
      rw [← eq,mul_sum]
      apply sum_congr rfl
      intro z _
      rw [frac,signed]
      ring
    · intro z s hs hs'
      obtain ⟨N,e,_⟩ := ex s hs hs'
      unfold denom
      rw [← e]

      exact mul_pos (mul_pos (mul_pos (positive_margin _ _ _) (positive_margin _ _ _))
        (positive_margin _ _ _)) (positive_margin _ _ _)
  have ep : P 1 = M.joint := by funext w; simp [P,K]
  simp only [frac,ep] at h
  exact h

end

section
variable {n m : ℕ} {G : Graph (Fin n)}
    {t y : Fin n} {A B Z : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

theorem projected_adjust (M : Model G (fun _ => Fin m))
    (x : Scene n m) (ha : t ∉ A) (tb : t ∉ B) (hab : Disjoint A B) (f : Vec n m → ℝ) :
    (∑ z ∈ off (insert t (A ∪ B)) x, wt (wide M).joint A B t x z * f (core ∘ z)) =
    ∑ z ∈ off (insert t (A ∪ B)) (core ∘ x), wt M.joint A B t (core ∘ x) z * f z := by
  let r (S : Finset (Fin n)) := (tagSet S).card / (Fintype.card (Shade n) : ℝ)^n
  let c := ((r (A ∪ B) / r B) * (r (B ∪ {t}) / r {t}) * (r ({t} ∪ A) / r A)) *
    (tagSet (insert t (A ∪ B))ᶜ).card
  have wc (z : Scene n m) (U V : Finset (Fin n)) :
      cond (wide M).joint U V z = r (U ∪ V) / r V * cond M.joint U V (core ∘ z) := by
    have e (S : Finset (Fin n)) : marg (wide M).joint S z = r S * marg M.joint S (core ∘ z) := by
      simpa only [mul_one] using wide_marg M S z (fun _ => 1)
    rw [cond,cond,e,e,div_mul_div_comm]
  have expand (g : Vec n m → ℝ) :
      (∑ z ∈ off (insert t (A ∪ B)) x, wt (wide M).joint A B t x z * g (core ∘ z)) =
      c * ∑ z ∈ off (insert t (A ∪ B)) (core ∘ x), wt M.joint A B t (core ∘ x) z * g z := by
    unfold c
    rw [mul_assoc _ ((tagSet (insert t (A ∪ B))ᶜ).card : ℝ),← expand_off, mul_sum]
    apply sum_congr rfl
    intro z _
    simp only [wt,wc,core_update,Function.comp_apply]
    ring
  have one := expand (fun _ => 1)
  simp only [mul_one,wt_sum _ ha tb hab] at one
  rw [expand,← one,one_mul]

noncomputable def left3 (H Z A B : Finset (Fin n)) (t : Fin n) (P : Test G) :=
  ∑ z ∈ off (insert t (A ∪ B)) P.x, wt P.M.joint A B t P.x z *
    (marg (fun w => P.M.joint w * ∏ i ∈ H, P.K i w) Z z / marg P.M.joint Z z)

theorem pair3 (P Q : Test G) (H : Finset (Fin n)) :
    left3 H Z A B t (pairTest P Q) = left3 H Z A B t P * left3 H Z A B t Q := by
  let f (U : Test G) (z : Vec n U.k) :=

    wt U.M.joint A B t U.x z *
      (marg (fun w => U.M.joint w * ∏ i ∈ H, U.K i w) Z z / marg U.M.joint Z z)
  have e (U : Test G) : left3 H Z A B t U = marg (f U) (insert t (A ∪ B))ᶜ U.x := by
    unfold left3 marg off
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
      marg (fun z => (pairTest P Q).M.joint z * ∏ i ∈ H, (pairTest P Q).K i z) Z w =
      marg (fun z => P.M.joint z * ∏ i ∈ H, P.K i z) Z (fstV w) *
      marg (fun z => Q.M.joint z * ∏ i ∈ H, Q.K i z) Z (sndV w) := by
    rw [← zipSum]
    refine congrArg (fun g => marg g Z w) (funext fun z => ?_)

    rw [val]
    simp only [prod_mul_distrib]
    ring

  have f1 (z : Fin n → Zip P.k Q.k) :
      fstV (Function.update z t ((pairTest P Q).x t)) = Function.update (fstV z) t (P.x t) := by
    funext i
    by_cases e : i = t
    · subst i
      simp [fstV,pairTest,zipV]
    simp [fstV,Function.update_of_ne e]
  have f2 (z : Fin n → Zip P.k Q.k) :
      sndV (Function.update z t ((pairTest P Q).x t)) = Function.update (sndV z) t (Q.x t) := by
    funext i
    by_cases e : i = t
    · subst i
      simp [sndV,pairTest,zipV]
    simp [sndV,Function.update_of_ne e]
  have eq : f (pairTest P Q) = fun z => f P (fstV z) * f Q (sndV z) := by
    funext z
    simp only [f,wt,cond,mv,mk,f1,f2,← div_mul_div_comm]
    ring
  rw [e,e,e,eq,zipSum]
  simp [fz,sz]

def Silent (G : Graph (Fin n)) (H Z A B : Finset (Fin n)) (t a : Fin n) :=
  ∀ P : Test G, Center P a → left3 H Z A B t P = 0

theorem fullIdentity (hG : Acyclic G) (hr : Binding R t y)
    {U : Finset (Fin n)} (hv : Scored G R t y U)
    (sc : Screens G y U Z) (hy : y ∉ Z) (ht : t ∈ Z)
    (N : Group3 G Z t y) 
    (M : Model G (fun _ => Fin m)) (x : Fin n → Fin m)
    (K : Fin n → (Fin n → Fin m) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (bound : ∀ i w, |K i w| ≤ 1)
    (norm : ∀ i ∈ N.H, i ∈ Z → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0) :

    (∑ z ∈ off (insert t (R 2 ∪ R 3)) x, wt M.joint (R 2) (R 3) t x z *
      (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w) Z z /
        marg M.joint Z z)) =
      if Disjoint N.H {t} then ∑ w, M.doJoint {t} x w * ∏ i ∈ N.H, K i w else 0 := by
  classical
  obtain ⟨_,ta,_,_,ya,ab⟩ := apart hr
  let z : Scene n m := fun i => paint n m (x i,fun _ => false)
  have zx : core ∘ z = x := by funext i; simp [core,z]
  let L (i : Fin n) (w : Scene n m) (v : Colors n m) := flag3 N K i (Function.update w i v)
  let g (v : Colors n m) := tint v y
  have ll : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w' := by
    intro i w w' h
    funext v
    apply flag3_local N loc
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
      marg (fun w => g (w y) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) Z v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]
    apply flag3_zero hG hy N K S ne
    · intro i hi _ j w hw
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ j w
    exact prod_congr rfl (fun a _ => inv i j w a)
  let D : Finset (Fin n) := {t}
  have target (S : Finset (Fin n)) (_ : Disjoint S D) (ne : S ≠ N.H) :
      ∑ w, g (w y) * (wide M).doJoint D z w * ∏ i ∈ S, L i w (w i) = 0 := by
    simp only [L,Function.update_eq_self]
    apply flag3_zero hG hy N K S ne _ _ (fun _ _ _ _ _ _ => mem_univ _)
    intro i hi it j w
    have h : (∀ a ∈ D, reverseBit w i j a = z a) ↔ ∀ a ∈ D, w a = z a :=
      forall₂_congr fun a ha => by
        rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem ha (show i ∉ D from fun e => hi (by rwa [mem_singleton.mp e])))]
    simp only [Model.doJoint,h,inv]
    split <;> rfl
  have e := fullTransfer hr hv sc hy (wide M) g z N.H L ll (flag3_norm hG N M K norm)
    (fun i w v => flag3_bound N bound i _) D (fun _ => rfl) zero target
  let k (w : Fin n → Fin m) := ∏ i ∈ N.H, K i w
  have e' (P : Scene n m → ℝ) (w : Scene n m) :
      g (w y) * P w * ∏ i ∈ N.H, L i w (w i) = P w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,mul_assoc]
    rw [mul_left_comm,flag3_all]
  have ratio (u : Scene n m) :
      marg (fun w => (wide M).joint w * k (core ∘ w)) Z u / marg (wide M).joint Z u =
        marg (fun w => M.joint w * k w) Z (core ∘ u) / marg M.joint Z (core ∘ u) := by
    have h := wide_marg M Z u (fun _ => 1)
    simp only [mul_one] at h
    rw [wide_marg,h]
    apply mul_div_mul_left
    intro hz
    rw [hz,zero_mul] at h
    exact (positive_margin _ _ _).ne' h
  simp only [e',ratio,projected_do hG] at e
  rw [projected_adjust M z ta (apart hr).2.2.1 ab (fun v => marg (fun w => M.joint w * k w) Z v /
    marg M.joint Z v),zx] at e
  exact e


theorem wt_pos (M : Model G (fun _ => Fin m)) (x z : Vec n m) : 0 < wt M.joint A B t x z := by
  have h (S U w) : 0 < cond M.joint S U w := div_pos (positive_margin M _ _) (positive_margin M _ _)
  exact mul_pos (mul_pos (h _ _ _) (h _ _ _)) (h _ _ _)

theorem hasSilent (hG : Acyclic G) (hr : Binding R t y)
    {U : Finset (Fin n)} (hv : Scored G R t y U)
    (sc : Screens G y U Z) (hy : y ∉ Z) (ht : t ∈ Z)
    (N : Group3 G Z t y)
    (ct : ∃ c ∈ N.H, t ∈ insert c (G c)) :
    ∃ a ∈ N.H ∩ Z, Silent G N.H Z (R 2) (R 3) t a := by
  by_contra! hn
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  let L := left3 (G := G) N.H Z (R 2) (R 3) t
  let J := rhsV (G := G) N.H {t}
  have work (S : Finset (Fin n)) (hs : S ⊆ N.H ∩ Z) :
      ∃ Q : Test G, L Q ≠ 0 ∧ ∀ a ∈ S, Center Q a := by
    induction S using Finset.induction_on with
    | empty =>
      let P : Test G := ⟨2,Binary.fair G,fun _ => 0,fun _ _ => 1,by intros; rfl,by intros; simp⟩
      refine ⟨P,?_,by simp⟩
      have h (x : Vec n 2) : marg P.M.joint Z x / marg P.M.joint Z x = 1 :=
        div_self (positive_margin _ _ _).ne'
      simp only [L,left3,show ∀ i w, P.K i w = 1 from fun _ _ => rfl,prod_const_one,mul_one,h,
        wt_sum P.M ta tb ab]
      exact one_ne_zero
    | @insert a S _ ih =>
      obtain ⟨ha,hS⟩ := insert_subset_iff.mp hs
      obtain ⟨Q,hQ,cQ⟩ := ih hS
      obtain ⟨U,hu⟩ := not_forall.mp (hn a ha)
      obtain ⟨cu,nu⟩ := not_imp.mp hu
      refine ⟨pairTest U Q,?_,?_⟩
      · unfold L; rw [pair3]; exact mul_ne_zero nu hQ
      intro i hi
      apply pair_center
      rcases mem_insert.mp hi with rfl | hi
      · exact Or.inl cu
      exact Or.inr (cQ _ hi)
  obtain ⟨Q,nq,cq⟩ := work _ Subset.rfl

  have ok (U : Test G) (c : ∀ a ∈ N.H ∩ Z, Center U a) :
      L U = if Disjoint N.H {t} then J U else 0 :=
    fullIdentity hG hr hv sc hy ht N U.M U.x U.K U.loc U.bd
      (fun i hi ha => c i (mem_inter.mpr ⟨hi,ha⟩))
  have eq := ok Q cq
  by_cases h : Disjoint N.H {t}
  case neg => rw [ite_eq_right h] at eq; exact nq eq
  obtain ⟨c,hc,tc⟩ := ct
  let K (i : Fin n) (w : Vec n 2) : ℝ := if i = c then (if w t = 0 then 0 else 1) else 1
  have loc (i z w) (he : ∀ j ∈ insert i (G i), z j = w j) : K i z = K i w := by
    by_cases e : i = c
    · subst i; simp [K,he _ tc]
    simp [K,e]
  let P : Test G := ⟨2,Binary.fair G,fun _ => 0,K,loc,by intros; unfold K; split_ifs <;> simp⟩
  have val (w) : ∏ i ∈ N.H, P.K i w = if w t = 0 then 0 else 1 := by
    simp [P,K,prod_ite_eq',hc]
  have r : J P = 0 := by
    unfold J rhsV
    apply sum_eq_zero
    intro w _
    by_cases e : w t = 0
    · rw [val,ite_eq_left e,mul_zero]
    simp [Model.doJoint,P,e]
  have p : 0 < L P := by
    have zz (x : Vec n 2) : Function.update x t 1 ∈ off (insert t (R 2 ∪ R 3)) x := by
      simp only [off,mem_filter,mem_univ,true_and]
      exact fun i hi => Function.update_of_ne (show i ≠ t from fun e => hi (mem_insert.mpr (.inl e))) _ _
    have nn (w : Vec n 2) : 0 ≤ P.M.joint w * ∏ i ∈ N.H, P.K i w := by
      rw [val]; split <;> simp [(joint_pos P.M w).le]
    apply sum_pos'
    · intro w _
      exact mul_nonneg (wt_pos _ _ _).le (div_nonneg (sum_nonneg fun _ _ => nn _) (positive_margin _ _ _).le)
    refine ⟨_,zz P.x,mul_pos (wt_pos _ _ _) (div_pos (marg_pos nn _ ?_) (positive_margin _ _ _))⟩
    rw [val,Function.update_self,ite_eq_right (by decide : (1 : Fin 2) ≠ 0),mul_one]
    exact joint_pos _ _
  have e := ok (pairTest P Q) fun a ha => pair_center P Q a (Or.inr (cq a ha))
  rw [ite_eq_left h,show L (pairTest P Q) = L P * L Q from pair3 _ _ _,
      show J (pairTest P Q) = J P * J Q from pair_rhs _ _ _ _,r,zero_mul] at e
  exact mul_ne_zero p.ne' nq e
end

section
variable {n m : ℕ} {G : Graph (Fin n)}
    {t y a : Fin n} {A B H Z : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

abbrev Net (G : Graph (Fin n)) (m : ℕ) := Model G (fun _ => Fin m)

-- Joint mass generated by first observing the outer treatment d and B,
-- then sampling A given B and resampling the treatment given A.
noncomputable def cell (M : Net G m) (A B Z : Finset (Fin n)) (t : Fin n)
    (d : Fin m) (x : Vec n m) :=
  ∑ z ∈ off (insert t (A ∪ B) \ Z) x, cond M.joint A B z *
    marg M.joint (B ∪ {t}) (Function.update z t d) * cond M.joint {t} A z

noncomputable def ratio (M : Net G m) (A B Z : Finset (Fin n)) (t a : Fin n)
    (d : Fin m) (x : Vec n m) :=
  cell M A B Z t d x * (marg (M.doJoint {a} x) Z x / marg M.joint Z x)

def Stable (G : Graph (Fin n)) (A B Z : Finset (Fin n)) (t a : Fin n) : Prop :=
  ∀ (m : ℕ) (M : Net G m) (d : Fin m) (x u : Vec n m),
    (∀ i, i ≠ a → u i = x i) → ratio M A B Z t a d x = ratio M A B Z t a d u

noncomputable def pinned (M : Net G m) (Z : Finset (Fin n)) (a : Fin n) (x w : Vec n m) :=
  if ∀ i ∈ Z, w i = x i then M.joint w / M.cpt a w (w a) else 0

theorem evalRatio (M : Net G m) (ha : a ∈ Z) (zs : Z ⊆ insert t (A ∪ B))
    (d x : Vec n m) (dx : ∀ i ∉ insert t (A ∪ B), x i = d i) :
    ratio M A B Z t a (d t) x =
    marg M.joint {t} d * ∑ z ∈ off (insert t (A ∪ B)) d, wt M.joint A B t d z *
        (marg (pinned M Z a x) Z z / marg M.joint Z z) := by
  let S := insert t (A ∪ B)
  have sub : off (S \ Z) x ⊆ off S d := by
    intro z hz
    simp only [off,mem_filter,mem_univ,true_and]
    exact
      fun i hi => (off_eq hz i (fun h => hi (mem_sdiff.mp h).1)).trans (dx i hi)
  have h (w : Vec n m) (hw : ∀ i ∈ Z, w i = x i) :
      pinned M Z a x w = M.doJoint {a} x w := by
    rw [pinned,ite_eq_left hw,Model.doJoint,ite_eq_left (by simpa using hw _ ha),
      ← erase_eq, Model.joint,← mul_prod_erase univ _ (mem_univ a),
      mul_div_cancel_left₀ _ (M.pos _ _ _).ne']
  rw [ratio,cell,sum_mul,mul_sum]
  refine Eq.trans ?_ (sum_subset sub ?_)
  · refine sum_congr rfl fun z hz => ?_
    have e : ∀ i ∈ Z, z i = x i := fun i hi => off_eq hz i (by simp [hi])
    have em : marg (pinned M Z a x) Z z = marg (M.doJoint {a} x) Z x := by
      rw [marg_congr _ _ e]
      rw [marg_eq_agree,marg_eq_agree]
      apply sum_congr rfl
      exact fun w hw => h w (mem_agree.mp hw)
    rw [em,marg_congr M.joint _ e,wt]
    have ec : cond M.joint B {t} (Function.update z t (d t)) * marg M.joint {t} d =
        marg M.joint (B ∪ {t}) (Function.update z t (d t)) := by
      rw [cond,marg_congr M.joint {t} (z' := d) (z := Function.update z t (d t)) (by simp),
        div_mul_cancel₀ _ (massPos _ _ _)]
    rw [← ec]
    ring
  intro z hz hn
  have ne : ¬ ∀ i ∈ Z, z i = x i := by
    intro e
    apply hn
    simp only [off,mem_filter,mem_univ,true_and]
    intro i hi
    by_cases h : i ∈ Z
    · exact e i h
    have si : i ∉ S := fun h' => hi (mem_sdiff.mpr ⟨h',h⟩)
    exact (off_eq hz i si).trans (dx i si).symm
  have ep : marg (pinned M Z a x) Z z = 0 := by
    rw [marg_eq_agree]
    apply sum_eq_zero
    intro w hw
    exact ite_eq_right fun e => ne fun i hi => ((mem_agree.mp hw) _ hi).symm.trans (e _ hi)
  rw [ep,zero_div,mul_zero,mul_zero]

theorem silent_stable (hG : Acyclic G)
    (cover : ∀ i ∈ Z, ∃ c ∈ H, i ∈ insert c (G c))
    (ah : a ∈ H) (ha : a ∈ Z) (zs : Z ⊆ insert t (A ∪ B))
    (mu : Silent G H Z A B t a) : Stable G A B Z t a := by
  classical
  intro m M b x u hx
  let d := Function.update x t b
  let δ (z w : Vec n m) : ℝ := if w a = z a then 1 else 0
  let r (w : Vec n m) := (δ x w - δ u w) / M.cpt a w (w a)
  let C := 1 + ∑ w, |r w|
  have cp : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => abs_nonneg _)
  let L (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ Z, j ≠ a → j ∈ insert i (G i) → w j = x j then 1 else 0
  let K (i : Fin n) (w : Vec n m) := L i w * (if i = a then r w / C else 1)
  have loc (i z w) (h : ∀ j ∈ insert i (G i), z j = w j) : K i z = K i w := by
    have e : L i z = L i w := by
      have hh : (∀ j ∈ Z, j ≠ a → j ∈ insert i (G i) → z j = x j) ↔
          (∀ j ∈ Z, j ≠ a → j ∈ insert i (G i) → w j = x j) := by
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
  let P : Test G := ⟨m,M,d,K,loc,bd⟩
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
  let f (z w : Vec n m) := if ∀ j ∈ Z, w j = z j then M.joint w / M.cpt a w (w a) else 0
  have eq (w) : C * (M.joint w * ∏ i ∈ H, K i w) = f x w - f u w := by
    have e : (∏ i ∈ H, K i w) = (∏ i ∈ H, L i w) * (r w / C) := by
      simp only [K,prod_mul_distrib,prod_ite_eq',ite_eq_left ah]
    rw [e]
    by_cases h : ∀ j ∈ Z, j ≠ a → w j = x j
    · have px : (∏ i ∈ H, L i w) = 1 :=
        prod_eq_one fun i _ => ite_eq_left fun j hj ne _ => h j hj ne
      have p (z : Vec n m) (hz : ∀ i, i ≠ a → z i = x i) :
          (∀ j ∈ Z, w j = z j) ↔ w a = z a := by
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
  have mm (z) : C * marg (fun w => M.joint w * ∏ i ∈ H, K i w) Z z =
      marg (f x) Z z - marg (f u) Z z := by
    simp only [marg,mul_sum,eq,sum_sub_distrib]

  have dx (i) (hi : i ∉ insert t (A ∪ B)) : x i = d i :=
    (Function.update_of_ne (by rintro rfl; simp at hi : i ≠ t) _ _).symm
  have du (i) (hi : i ∉ insert t (A ∪ B)) : u i = d i :=
    (hx i (ne_of_mem_of_not_mem (zs ha) hi).symm).trans (dx i hi)
  have dt : d t = b := Function.update_self _ _ _
  rw [← dt,evalRatio M ha zs d x dx,evalRatio M ha zs d u du]
  congr 1
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  refine Eq.trans ?_ ((congrArg (C * ·) (mu P cen)).trans (mul_zero _))
  unfold left3
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  dsimp only [P]
  rw [mul_left_comm C,← mul_div_assoc C,mm]
  unfold f pinned
  ring

theorem silent_leaf (hG : Acyclic G) (ht : t ∉ A) (tb : t ∉ B) (hab : Disjoint A B)
    (ah : a ∈ H) (mu : Silent G H Z A B t a) :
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
  have div (z : Vec n 2) : marg M.joint Z z / marg M.joint Z z = 1 :=
    div_self (positive_margin M Z z).ne'
  have h0 := mu P cen
  simp only [left3,P,val,mul_one,div,wt_sum M ht tb hab] at h0
  exact one_ne_zero h0


theorem group (t : Fin n) (hy : y ∉ A) (red : ∀ a ∈ A, ¬ DSep G {y} {a} (A \ {a})) :
    ∃ N : Group3 G A t y, (∀ a ∈ A, ∃ c ∈ N.H, a ∈ insert c (G c)) ∧
      (∀ c ∈ N.H, ∀ j ∈ G c, j ∉ A → j ∈ N.H) := by
  classical
  let U := ancestors G (insert y A)
  let L (v : Fin n) := ∀ P : Fin n → Prop, P y →
    (∀ c ∈ U, ∀ j ∈ G c, j ∉ A → (P j ↔ P c)) → P v
  let H := univ.filter L
  have mem (v) : v ∈ H ↔ L v := by simp [H]
  have ym : y ∈ H := (mem _).mpr fun _ h _ => h
  have sub : H ⊆ U := by
    intro i hi
    refine (mem _).mp hi (fun i => i ∈ U) (ancSelf _ _ (mem_insert_self _ _)) ?_
    exact fun _ hc _ e _ => iff_of_true (paClosed _ _ hc e) hc
  have edge {c j} (hu : c ∈ U) (e : j ∈ G c) (nj : j ∉ A) : j ∈ H ↔ c ∈ H := by
    rw [mem,mem]
    exact ⟨fun l P hy h => (h c hu j e nj).mp (l P hy h),
      fun l P hy h => (h c hu j e nj).mpr (l P hy h)⟩
  let E := (univ : Finset (Fin n × Fin n)).filter fun e =>
    e.2 ∈ H ∧ e.1 ∉ A ∧ e.1 ∈ G e.2
  have em (i j) : (i,j) ∈ E ↔ j ∈ H ∧ i ∉ A ∧ i ∈ G j := by simp [E]

  have yA := hy
  have out (i) (hi : i ∈ H) (ni : i ∉ A) (ny : i ≠ y) : ∃ j, (i,j) ∈ E := by
    obtain ⟨d,hd,q⟩ := anc_iff_reaches.mp (sub hi)
    rcases q.cases_head with rfl | ⟨j,e,r⟩
    · exact ((mem_insert.mp hd).elim ny ni).elim
    have uj := anc_iff_reaches.mpr ⟨d,hd,r⟩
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
  let N : Group3 G A t y := {
    H := H, E := E, start := ym, exit := out, connected := conn
    edge := by
      rintro ⟨i,j⟩ he
      obtain ⟨hj,ni,e⟩ := (em _ _).mp he
      exact ⟨(edge (sub hj) e ni).mpr hj,hj,ni,e⟩
  }

  have cover (a) (ha : a ∈ A) (bad : ¬ DSep G {y} {a} (A \ {a})) :
      ∃ c ∈ N.H, a ∈ insert c (G c) := by
    by_contra hn
    apply bad
    have hu : {y} ∪ {a} ∪ (A \ {a}) = insert y A := by
      rw [union_assoc, ← insert_eq, ← insert_eq, ← erase_eq, insert_erase ha]
    apply sep_coloring (fun i => i ∈ H ∧ i ∉ A)
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      exact ⟨ym,yA⟩
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      exact fun h => h.2 ha
    rw [hu]
    intro c hc i hi ni j hj nj
    have prop (k) (hk : k ∈ insert c (G c)) (nk : k ∉ A \ {a}) :
        (k ∈ H ∧ k ∉ A) ↔ c ∈ H := by
      have ne (h : c ∈ H) : k ∉ A := by
        intro m
        have e : k = a := by_contra fun h => nk (mem_sdiff.mpr ⟨m,by simp [h]⟩)
        exact hn ⟨c,h,e ▸ hk⟩
      rcases mem_insert.mp hk with rfl|e
      · exact ⟨And.left,fun h => ⟨h,ne h⟩⟩
      exact ⟨fun h => (edge hc e h.2).mp h.1,fun h => ⟨(edge hc e (ne h)).mpr h,ne h⟩⟩
    exact (prop i hi ni).trans (prop j hj nj).symm

  exact ⟨N,fun a ha => cover a ha (red _ ha),
    fun c hc j hj nj => (edge (sub hc) hj nj).mpr hc⟩
end

section
variable {n m : ℕ} {G : Graph (Fin n)}
    {t y a : Fin n} {A B Z : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

theorem minimal (hg : Acyclic G) (hy : y ∉ B) :
    ∃ Z ⊆ B, Screens G y B Z ∧ ∀ a ∈ Z, ¬ DSep G {y} {a} (Z \ {a}) := by
  induction B using Finset.strongInduction with
  | H B ih =>
    by_cases e : ∃ a ∈ B, DSep G {y} {a} (B \ {a})
    · obtain ⟨a,ha,h⟩ := e
      have lt : B \ {a} ⊂ B := by rw [← erase_eq]; exact erase_ssubset ha
      obtain ⟨Z,z,s,r⟩ := ih _ lt (fun h => hy (sdiff_subset h))
      refine ⟨Z,z.trans sdiff_subset,?_,r⟩
      intro card M w
      have g := markov hg M h w
      rw [singleton_union,← erase_eq,insert_erase ha] at g
      rw [← erase_eq] at s
      exact g.trans (s card M w)
    exact ⟨B,Subset.rfl,fun _ _ _ => rfl,fun a ha p => e ⟨a,ha,p⟩⟩

theorem missed (hg : Acyclic G) (s : Screens G y B Z) (z : Z ⊆ B)
    (ha : a ∈ B) (na : a ∉ Z) (ne : a ≠ y) : DSep G {y} {a} (B \ {a}) := by
  rw [← erase_eq]
  apply Front.byCond hg
  intro M
  rw [insert_erase ha,s (fun _ => 2) M,cond_total _ (notMem_erase a B) ne.symm _
    (fun _ => positive_margin M _ _)]
  simp only [insert_erase ha,s (fun _ => 2) M,condEq _ (show a ∉ ({y} : Finset _) ∪ Z by simp [ne,na]),
    ← sum_mul,sum_cond_one _ (notMem_erase a B) _ (positive_margin M _ _),one_mul]

structure Active (G : Graph (Fin n)) (A B V : Finset (Fin n)) (t : Fin n) : Prop where
  sub : V ⊆ B
  ta : t ∉ A
  tb : t ∉ B
  ab : Disjoint A B
  a : ∀ i ∈ A, ¬ DSep G {t} {i} (A \ {i}) ∧ ¬ DSep G B {i} (A \ {i})
  b : ∀ i ∈ B, ¬ DSep G {t} {i} (B \ {i}) ∨ ¬ DSep G A {i} (B \ {i})
  both : ∀ i ∈ B, i ∉ V → ¬ DSep G {t} {i} (B \ {i}) ∧ ¬ DSep G A {i} (B \ {i})

theorem active (hg : Acyclic G) (hr : Binding R t y) (red : Reduced G R)
    (z : Z ⊆ R 3) (s : Screens G y (insert t (R 3)) (insert t Z)) :
    Active G (R 2) (R 3) Z t := by
  obtain ⟨_,ta,tb,_,yb,ab⟩ := apart hr
  have nd (v) (hv : v ∈ R 3) := red 1 v hv
  have db (i) (hi : i ∈ R 3) :
      ¬ ((DSep G (R 2) {i} (R 3 \ {i}) ∧ DSep G {t} {i} (R 3 \ {i})) ∨
        (DSep G (R 2) {i} (R 3 \ {i}) ∧ DSep G {y} {i} (insert t (R 3 \ {i}))) ∨
        (DSep G {t} {i} (R 3 \ {i}) ∧ DSep G {y} {i} (insert t (R 3 \ {i})))) := by
    intro h
    apply nd i hi
    simp [D,Crit.HoldsSets,Mut.graphSets,roleUnion]
    change (DSep G (R 2) {i} (R 3 \ {i}) ∧ DSep G (R 0) {i} (R 3 \ {i})) ∨
      (DSep G (R 2) {i} (R 3 \ {i}) ∧ DSep G (R 1) {i} (R 0 ∪ (R 3 \ {i}))) ∨
      (DSep G (R 0) {i} (R 3 \ {i}) ∧ DSep G (R 0 ∪ R 1) {i} (R 3 \ {i})) ∨
      (DSep G (R 0) {i} (R 3 \ {i}) ∧ DSep G (R 1) {i} (R 0 ∪ (R 3 \ {i})))
    rw [hr.treatment,hr.outcome,singleton_union]
    exact h.imp_right (Or.imp_right Or.inr)
  refine ⟨z,ta,tb,ab,?_,?_,?_⟩
  · intro i hi
    have h := red 0 i hi
    simp [D,Crit.HoldsSets,Mut.graphSets,roleUnion] at h
    change ¬ DSep G (R 3) {i} (R 2 \ {i}) ∧ ¬ DSep G (R 0) {i} (R 2 \ {i}) at h
    rwa [hr.treatment,and_comm] at h
  · intro i hi
    by_cases h : DSep G {t} {i} (R 3 \ {i})
    · exact .inr fun g => db i hi (.inl ⟨g,h⟩)
    exact .inl h
  · intro i hi iz
    have ne := ne_of_mem_of_not_mem hi tb
    have h := missed hg s (insert_subset_insert t z) (mem_insert_of_mem hi)
      (by simp [ne,iz]) (ne_of_mem_of_not_mem hi yb)
    rw [← erase_eq,erase_insert_of_ne ne.symm,erase_eq] at h
    exact ⟨fun g => db i hi (.inr (.inr ⟨g,h⟩)),fun g => db i hi (.inr (.inl ⟨g,h⟩))⟩

theorem obstruction (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G R)
    (ny : ¬ DSep G {t} {y} (R 3)) :
    ∃ V, Active G (R 2) (R 3) V t ∧ ∃ a ∈ insert t V, Stable G (R 2) (R 3) (insert t V) t a := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  obtain ⟨Z,z,s,r⟩ := minimal hg (show y ∉ insert t (R 3) by simp [ty.symm,yb])
  have hz : y ∉ Z := fun h => (show y ∉ insert t (R 3) by simp [ty.symm,yb]) (z h)
  have tz : t ∈ Z := by
    by_contra h
    have d := missed hg s z (mem_insert_self _ _) h ty
    rw [← erase_eq,erase_insert tb] at d
    exact ny d.symm
  obtain ⟨N,cov,_⟩ := group t hz r
  obtain ⟨a,ha,mu⟩ := hasSilent hg hr (score45 hr hv) s hz tz N (cov _ tz)
  have st := silent_stable hg cov (mem_inter.mp ha).1 (mem_inter.mp ha).2
    (z.trans (insert_subset_insert t subset_union_right)) mu
  refine ⟨Z.erase t,active hg hr red ?_ ?_,?_⟩
  · exact fun i hi => (mem_insert.mp (z (mem_of_mem_erase hi))).resolve_left (ne_of_mem_erase hi)
  · rw [insert_erase tz]; exact s
  · rw [insert_erase tz]; exact ⟨a,(mem_inter.mp ha).2,st⟩
end
section
variable {n m : ℕ} {G : Graph (Fin n)}
    {t a : Fin n} {A B Z : Finset (Fin n)}
theorem offUpdate {i : Fin n} (hi : i ∉ A) (x : Vec n m) (u : Fin m)
    (f : Vec n m → ℝ) :
    ∑ z ∈ off A (Function.update x i u), f z =
      ∑ z ∈ off A x, f (Function.update z i u) := by
  symm
  apply sum_nbij' (fun z => Function.update z i u) (fun z => Function.update z i (x i))
  · intro z hz
    simp only [off,mem_filter,mem_univ,true_and]
    intro j hj
    by_cases h : j = i
    · simp [h]
    simp only [Function.update_of_ne h,off_eq hz j hj]
  · intro z hz
    simp only [off,mem_filter,mem_univ,true_and]
    intro j hj
    by_cases h : j = i
    · simp [h]
    simp only [Function.update_of_ne h,off_eq hz j hj]
  · intro z hz
    rw [Function.update_idem,← off_eq hz i hi,Function.update_eq_self]
  · intro z hz
    have e : z i = u := (off_eq hz i hi).trans (Function.update_self _ _ _)
    rw [Function.update_idem,← e,Function.update_eq_self]
  · exact fun _ _ => rfl

noncomputable def route (M : Net G m) (A B Z : Finset (Fin n))
    (t : Fin n) (x : Vec n m) :=
  ∑ z ∈ off (B \ Z) x, cond M.joint A B z * marg M.joint (B ∪ {t}) z

noncomputable def row (M : Net G m) (A B Z : Finset (Fin n))
    (t : Fin n) (x : Vec n m) :=
  route M A B Z t x / marg M.joint (insert t Z) x

theorem cell_eq {J : Graph (Fin n)} (M : Net G m) (h : Active J A B Z t) (d : Fin m) (x : Vec n m) :
    cell M A B (insert t Z) t d x =
      ∑ z ∈ off A x, route M A B Z t (Function.update z t d) * cond M.joint {t} A z := by
  have q : insert t (A ∪ B) \ insert t Z = A ∪ (B \ Z) := by
    ext i
    simp only [mem_sdiff,mem_insert,mem_union]
    have h₁ : i = t → i ∉ A ∧ i ∉ B := by rintro rfl; exact ⟨h.ta,h.tb⟩
    have h₂ : i ∈ A → i ∉ Z := fun k p => disjoint_left.mp h.ab k (h.sub p)
    tauto
  have ht : t ∉ B \ Z := fun h' => h.tb (sdiff_subset h')
  have ab := h.ab.mono_right (sdiff_subset (s := B) (t := Z))
  rw [cell,q,splitSum ab]
  refine sum_congr rfl fun z _ => ?_
  rw [route,offUpdate ht,sum_mul]
  refine sum_congr rfl fun w hw => ?_
  have e : cond M.joint {t} A w = cond M.joint {t} A z :=
    cond_congr _ _ _ (fixed_off (disjoint_union_right.mpr ⟨disjoint_singleton_right.mpr ht,ab.symm⟩) hw)
  rw [condEq _ (show t ∉ A ∪ B by simp [h.ta,h.tb]),e]

theorem route_sum {J : Graph (Fin n)} (M : Net G m) (h : Active J A B Z t) (x : Vec n m) :
    ∑ z ∈ off A x, route M A B Z t z = marg M.joint (insert t Z) x := by
  have hd : Disjoint (B \ Z) (insert t Z) := disjoint_insert_right.mpr
    ⟨fun e => h.tb (sdiff_subset e),disjoint_left.mpr fun _ hi => (mem_sdiff.mp hi).2⟩
  have he : B \ Z ∪ insert t Z = B ∪ {t} := by
    rw [union_insert,sdiff_union_of_subset h.sub,union_comm B,singleton_union]
  unfold route
  rw [← splitSum (h.ab.mono_right sdiff_subset), union_comm,
    splitSum (h.ab.mono_right sdiff_subset).symm, ← sumMargSet M.joint hd x,he]
  refine sum_congr rfl fun z _ => ?_
  conv_rhs => rw [← one_mul (marg _ _ z),← weights_one M h.ab z,sum_mul]
  refine sum_congr rfl fun w hw => ?_
  rw [marg_congr M.joint _ (fixed_off (disjoint_union_right.mpr
    ⟨h.ab,disjoint_singleton_right.mpr h.ta⟩) hw)]

theorem cell_sum {J : Graph (Fin n)} (M : Net G m) (h : Active J A B Z t) (d : Fin m) (x : Vec n m) :
    ∑ v, cell M A B (insert t Z) t d (Function.update x t v) =
      marg M.joint (insert t Z) (Function.update x t d) := by
  simp only [cell_eq M h,offUpdate h.ta,Function.update_idem]
  rw [sum_comm,← route_sum M h,offUpdate h.ta]
  simp only [← mul_sum,sum_cond_one _ h.ta _ (positive_margin M _ _),mul_one]

theorem cell_pos (M : Net G m) (A B Z : Finset (Fin n)) (t : Fin n) (d : Fin m) (x : Vec n m) :
    0 < cell M A B Z t d x := by
  have h (S U w) : 0 < cond M.joint S U w := div_pos (positive_margin _ _ _) (positive_margin _ _ _)
  exact sum_pos (fun _ _ => mul_pos (mul_pos (h _ _ _) (positive_margin _ _ _)) (h _ _ _))
    ⟨x,by simp [off]⟩

theorem stableT_rows (M : Net G m) (h : Active G A B Z t)
    (st : Stable G A B (insert t Z) t t) (x : Vec n m) (d e : Fin m) :
    cell M A B (insert t Z) t d x / marg M.joint (insert t Z) (Function.update x t d) =
    cell M A B (insert t Z) t e x / marg M.joint (insert t Z) (Function.update x t e) := by
  rw [div_eq_div_iff (massPos _ _ _) (massPos _ _ _),← cell_sum M h,← cell_sum M h,mul_sum,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  let u := Function.update x t v
  have s (i : Fin m) := st m M i x u (fun j hj => Function.update_of_ne hj _ _)
  apply mul_right_cancel₀ (div_ne_zero (M.marg_doJoint_pos {t} (insert t Z) x).ne'
    (massPos M (insert t Z) x))
  rw [mul_right_comm,mul_right_comm (cell _ _ _ _ _ e x)]
  have p := s d
  have q := s e
  unfold ratio at p q
  rw [p,q]; ring

theorem stableB_root {J : Graph (Fin n)} (M : Net G m) (h : Active J A B Z t)
    (st : Stable G A B (insert t Z) t a) (ha : a ∈ Z) (root : G a = ∅)
    (x u : Vec n m) (hx : ∀ i, i ≠ a → u i = x i) :
    marg (M.doJoint {a} x) (insert t Z) x = marg (M.doJoint {a} u) (insert t Z) u := by
  have ne := ne_of_mem_of_not_mem (h.sub ha) h.tb
  have za : a ∈ insert t Z := mem_insert_of_mem ha
  let S := insert t Z
  have mass (w : Vec n m) : marg M.joint S w = M.cpt a w (w a) * marg (M.doJoint {a} w) S w := by
    rw [marg_eq_agree,marg_eq_agree,mul_sum]
    apply sum_congr rfl
    intro z hz
    have e := (mem_agree.mp hz) a za
    have j := M.local_ a z w (by simp [root])
    rw [Model.doJoint,ite_eq_left (by simpa using e),← erase_eq,Model.joint,
        ← mul_prod_erase univ _ (mem_univ a),j,e]
  have val (d) (w : Vec n m) : ratio M A B S t a d w =
      cell M A B S t d w / M.cpt a w (w a) := by
    rw [ratio,mass,← mul_div_assoc,div_mul_eq_div_div_swap,
      mul_div_cancel_right₀ _ (M.marg_doJoint_pos _ _ _).ne']
  have e (w : Vec n m) : ∑ v, ratio M A B S t a (w t) (Function.update w t v) =
      marg (M.doJoint {a} w) S w := by
    have k (v) : M.cpt a (Function.update w t v) (Function.update w t v a) = M.cpt a w (w a) :=
      by rw [Function.update_of_ne ne, M.local_ a _ w (by simp [root])]
    simp only [val,k,← sum_div,S,cell_sum M h,Function.update_eq_self]
    rw [mass,mul_div_cancel_left₀ _ (M.pos _ _ _).ne']
  rw [← e,← e,hx _ ne.symm]
  refine sum_congr rfl fun v _ => st m M _ _ _ fun i hi => ?_
  by_cases p : i = t
  · simp [p]
  rw [Function.update_of_ne p,Function.update_of_ne p,hx _ hi]
end
section
variable {n m : ℕ} {G : Graph (Fin n)} {t a : Fin n} {A B Z : Finset (Fin n)}

theorem stableB_do (M : Net G m) (h : Active G A B Z t)
    (st : Stable G A B (insert t Z) t a) (ha : a ∈ Z)
    (x u : Vec n m) (hx : ∀ i, i ≠ a → u i = x i) :
    marg (M.doJoint {a} x) (insert t Z) x = marg (M.doJoint {a} u) (insert t Z) u := by
  let J := bar G {a}
  let N : Net J m := {
    cpt := fun i w => if i = a then M.cpt i x else M.cpt i w
    local_ := by
      intro i w v e
      by_cases eq : i = a
      · simp [eq]
      simp only [eq, ite_false]
      exact M.local_ i w v (by simpa [J,bar,eq] using e)
    pos := by intro i w v; split <;> exact M.pos _ _ _
    norm := by intro i w; split <;> exact M.norm _ _ }
  have sub : J.Sub G := Front.barSub _ _
  have st' : Stable J A B (insert t Z) t a := fun _ P => st _ (P.lift sub)
  have eq (z) : M.doJoint {a} z = N.doJoint {a} z := by
    funext w
    unfold Model.doJoint
    split
    · exact prod_congr rfl fun i hi => by simp [N,show i ≠ a by simpa using (mem_sdiff.mp hi).2]
    rfl
  rw [eq,eq]
  exact stableB_root N h st' ha (by simp [J,bar]) x u hx

-- A positive matrix with two positive fixed vectors forces proportionality.
theorem proportional (p q : Fin m → ℝ) (L K : Fin m → Fin m → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hk : ∀ i j, 0 < K i j)
    (hl : ∀ i, ∑ j, L i j = p i) (hu : ∀ i, ∑ j, K i j = q i)
    (he : ∀ i j, L i j / p j = K i j / q j) (i j : Fin m) :
    L i j / p i = K i j / q i := by
  obtain ⟨k,_,h⟩ := univ.exists_max_image (fun v => p v / q v) ⟨i,mem_univ _⟩
  have em (a b) : L a b = K a b * (p b / q b) := by
    rw [← mul_div_assoc,eq_div_iff (hq _).ne']
    exact (div_eq_div_iff (hp _).ne' (hq _).ne').mp (he _ _)
  have u (v) : p v / q v = p k / q k := by
    by_contra bad
    have lt : ∑ w, L k w < ∑ w, K k w * (p k / q k) := by
      simp only [em]
      apply sum_lt_sum
      · exact fun w _ => mul_le_mul_of_nonneg_left (h w (mem_univ _)) (hk _ _).le
      exact ⟨v,mem_univ _,mul_lt_mul_of_pos_left ((h v (mem_univ _)).lt_of_ne bad) (hk _ _)⟩
    rw [hl,← sum_mul,hu,mul_div_cancel₀ _ (hq _).ne'] at lt
    exact lt_irrefl _ lt
  rw [em,u j,← u i,← mul_div_assoc,div_right_comm,
    mul_div_cancel_right₀ _ (hp _).ne']

theorem stableB_rows (M : Net G m) (h : Active G A B Z t)
    (st : Stable G A B (insert t Z) t a) (ha : a ∈ Z)
    (x u : Vec n m) (hx : ∀ i, i ≠ a → u i = x i) (d : Fin m) :
    cell M A B (insert t Z) t d x / marg M.joint (insert t Z) (Function.update x t d) =
    cell M A B (insert t Z) t d u / marg M.joint (insert t Z) (Function.update u t d) := by
  let S := insert t Z
  let p (z : Vec n m) (i : Fin m) := marg M.joint S (Function.update z t i)
  let L (z : Vec n m) (i j : Fin m) := cell M A B S t i (Function.update z t j)
  have e (i j) : L x i j / p x j = L u i j / p u j := by
    have hx' (k) (hk : k ≠ a) : Function.update u t j k = Function.update x t j k := by
      by_cases q : k = t
      · simp [q]
      rw [Function.update_of_ne q,Function.update_of_ne q,hx k hk]
    have eq := st m M i _ _ hx'
    unfold ratio at eq
    rw [stableB_do M h st ha _ _ hx',← mul_div_assoc,← mul_div_assoc,
       mul_div_right_comm,mul_div_right_comm (cell _ _ _ _ _ i (Function.update u t j))] at eq
    exact mul_right_cancel₀ (M.marg_doJoint_pos _ _ _).ne' eq
  have w := proportional (p x) (p u) (L x) (L u) (fun _ => positive_margin _ _ _)
    (fun _ => positive_margin _ _ _) (fun _ _ => cell_pos _ _ _ _ _ _ _)
    (fun _ => cell_sum M h _ _) (fun _ => cell_sum M h _ _) e d (x t)
  have et : u t = x t := hx _ (ne_of_mem_of_not_mem (h.sub ha) h.tb).symm
  have eu : Function.update u t (x t) = u := by rw [← et,Function.update_eq_self]
  simpa only [L,p,S,Function.update_eq_self,eu] using w

-- Changing this input cannot change the distribution of the new treatment.
def Fixed (G : Graph (Fin n)) (A B Z : Finset (Fin n)) (t a : Fin n) :=
  ∀ (m : ℕ) (M : Net G m) (x u : Vec n m), (∀ i, i ≠ a → u i = x i) →
    ∀ v : Fin m,
      (∑ w ∈ off A x, row M A B Z t w * cond M.joint {t} A (Function.update w t v)) =
      ∑ w ∈ off A u, row M A B Z t w * cond M.joint {t} A (Function.update w t v)

theorem fixed_of (h : Active G A B Z t) (ha : a ∈ insert t Z)
    (st : Stable G A B (insert t Z) t a) : Fixed G A B Z t a := by
  intro m M x u hx v
  have e (z : Vec n m) :
      cell M A B (insert t Z) t (z t) (Function.update z t v) /
        marg M.joint (insert t Z) z =
      ∑ w ∈ off A z, row M A B Z t w * cond M.joint {t} A (Function.update w t v) := by
    rw [cell_eq M h,offUpdate h.ta,sum_div]
    refine sum_congr rfl fun w hw => ?_
    have ew := off_eq hw t h.ta
    have g : marg M.joint (insert t Z) w = marg M.joint (insert t Z) z :=
      marg_congr _ _ (fixed_off (disjoint_insert_right.mpr ⟨h.ta,h.ab.mono_right h.sub⟩) hw)
    rw [Function.update_idem,← ew,Function.update_eq_self,row,g,div_mul_eq_mul_div]
  rw [← e,← e]
  rcases mem_insert.mp ha with rfl|ha
  · have he : Function.update u a v = Function.update x a v := by
      funext i
      by_cases hi : i = a
      · simp [hi]
      rw [Function.update_of_ne hi,Function.update_of_ne hi,hx _ hi]
    have w := stableT_rows M h st (Function.update x a v) (x a) (u a)
    rw [Function.update_idem,Function.update_eq_self,← he,Function.update_idem,Function.update_eq_self] at w
    rw [← he]
    exact w
  · have ht := hx t (ne_of_mem_of_not_mem (h.sub ha) h.tb).symm
    have w := stableB_rows M h st ha (Function.update x t v) (Function.update u t v) (by
      intro i hi
      by_cases ei : i = t
      · simp [ei]
      rw [Function.update_of_ne ei,Function.update_of_ne ei,hx i hi]) (x t)
    have eu : Function.update u t (x t) = u := by rw [← ht,Function.update_eq_self]
    rw [Function.update_idem,Function.update_idem,Function.update_eq_self,eu] at w
    rw [ht]; exact w
end
namespace Flow
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y i a : Fin n} {A B S J Z H : Finset (Fin n)}

structure Plan (A B S J Z : Finset (Fin n)) : Prop where
  ab : Disjoint A B
  src : Disjoint A S
  prev : Disjoint B J
  pf : Disjoint A J
  az : A ⊆ Z
  bz : Disjoint B Z

noncomputable def mass (M : Net G m) (A B S J : Finset (Fin n)) (x : Vec n m) :=
    ∑ z ∈ off B x, cond M.joint A S z * cond M.joint B J z

theorem norm (p : Plan A B S J Z) (M : Net G m) (x : Vec n m) :
    ∑ z ∈ off (A ∪ B) x, cond M.joint A S z * cond M.joint B J z = 1 := by
  rw [union_comm,splitSum p.ab.symm,← weights_one M p.prev x]
  refine sum_congr rfl fun z hz => ?_
  conv_rhs => rw [← one_mul (cond _ _ _ z),← weights_one M p.src z,sum_mul]
  refine sum_congr rfl fun w hw => ?_
  rw [cond_congr M.joint B J (fixed_off (disjoint_union_right.mpr ⟨p.ab,p.pf⟩) hw)]

theorem flatten (p : Plan A B S J Z) (M : Net G m) (x : Vec n m) (f : Vec n m → ℝ)
    (hf : ∀ w z, (∀ i ∈ Z, w i = z i) → f w = f z) :
    (∑ z ∈ off (A ∪ B) x, (cond M.joint A S z * cond M.joint B J z) * f z) =
    ∑ w ∈ off A x, mass M A B S J w * f w := by
  rw [splitSum p.ab]
  refine sum_congr rfl fun w _ => ?_
  rw [mass,sum_mul]
  exact sum_congr rfl fun z hz => by rw [hf z w (fixed_off p.bz hz)]

def Same (G : Graph (Fin n)) (y a : Fin n) (A B S J Z : Finset (Fin n)) :=
  ∀ m (M : Net G m) (x u : Vec n m), (∀ i, i ≠ a → u i = x i) → ∀ v,
    (∑ z ∈ off A x, mass M A B S J z * cond M.joint {y} Z (Function.update z y v)) =
    ∑ z ∈ off A u, mass M A B S J z * cond M.joint {y} Z (Function.update z y v)

theorem expect (p : Plan A B S J Z) (hy : y ∉ Z) (hv : Same G y a A B S J Z)
    (M : Net G m) (x u : Vec n m) (hx : ∀ i, i ≠ a → u i = x i) (g : Fin m → ℝ) :
    (∑ z ∈ off (A ∪ B) x, (cond M.joint A S z * cond M.joint B J z) *
      (marg (fun w => g (w y) * M.joint w) Z z / marg M.joint Z z)) =
    ∑ z ∈ off (A ∪ B) u, (cond M.joint A S z * cond M.joint B J z) *
      (marg (fun w => g (w y) * M.joint w) Z z / marg M.joint Z z) := by
  have e (r : Vec n m) :
      (∑ z ∈ off (A ∪ B) r, (cond M.joint A S z * cond M.joint B J z) *
        (marg (fun w => g (w y) * M.joint w) Z z / marg M.joint Z z)) =
      ∑ v, g v * ∑ z ∈ off A r, mass M A B S J z * cond M.joint {y} Z (Function.update z y v) := by
    rw [flatten p M _ _ (by intros w z h; rw [marg_congr _ Z h,marg_congr _ Z h])]
    simp only [mul_sum]
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun z _ => ?_
    rw [← test_marginal _ _ _ hy _,sum_div,mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [cond,singleton_union,marg_congr M.joint Z (z := Function.update z y v)
      (z' := z) (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi hy) _ _)]
    ring
  rw [e,e]
  simp only [hv m M x u hx]

theorem transfer (p : Plan A B S J Z) (hy : y ∉ Z) (an : a ∉ A ∪ B)
    (hv : Same G y a A B S J Z)
    (M : Model G (fun _ => Fin m)) (g : Fin m → ℝ)
    (x : Vec n m) (v : Fin m) (H : Finset (Fin n))
    (L : (i : Fin n) → (∀ j, Fin m) → Fin m → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w')
    (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0)
    (small : ∀ i w v, -1 ≤ L i w v)
    (zero : ∀ S : Finset (Fin n), S ≠ H → ∀ z,
      marg (fun w => g (w y) * M.joint w * ∏ i ∈ S, L i w (w i)) Z z = 0) :
    (∑ z ∈ off (A ∪ B) x, (cond M.joint A S z * cond M.joint B J z) *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) Z z /
        marg M.joint Z z)) =
    ∑ z ∈ off (A ∪ B) (Function.update x a v), (cond M.joint A S z * cond M.joint B J z) *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) Z z /
        marg M.joint Z z) := by
  classical
  let f (w : ∀ i, Fin m) (i : Fin n) := L i w (w i)
  let K (s : ℝ) (w : ∀ i, Fin m) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : ∀ i, Fin m) := M.joint w * ∏ i, K s w i
  let q (z : ∀ i, Fin m) :=
    marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, f w i) Z z
  have expn (s : ℝ) (w : ∀ i, Fin m) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : ∀ i, Fin m) :
      marg (fun w => g (w y) * P s w) Z z = (1-s)^H.card * q z := by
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
      ∃ N : Model G (fun _ => Fin m), N.joint = P s := by
    let N : Model G (fun _ => Fin m) := {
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
    refine ⟨N,?_⟩
    · funext w
      simp only [N, P, Model.joint,prod_mul_distrib]
      rfl
  have pol (S : Finset (Fin n)) (z : ∀ i, Fin m) :
      Pol (fun s => marg (P s) S z) := by
    apply pol_sum _ (fun w s => P s w)
    intro w
    refine pol_mul ⟨0,deg_const 0 _⟩ (pol_prod _ (fun i s => K s w i) ?_)
    intro i
    refine ⟨1,fun u => ⟨_,deg_const 0 (-f w i),?_⟩⟩
    intro s
    unfold K
    ring


  let u (z : Vec n m) := Function.update z a v
  let r (z : Vec n m) (s : ℝ) := marg (P s) (A ∪ S) z * marg (P s) (B ∪ J) z * q z
  let d (z : Vec n m) (s : ℝ) := marg (P s) S z * marg (P s) J z * marg (P s) Z z
  let num (z : Vec n m) (s : ℝ) := r z s * d (u z) s - r (u z) s * d z s
  let den (z : Vec n m) (s : ℝ) := d z s * d (u z) s
  have dp (z s) (hs : 0 < s) (he : s ≤ 1) : 0 < d z s := by
    obtain ⟨W,e⟩ := ex s hs he
    unfold d
    rw [← e]
    exact mul_pos (mul_pos (positive_margin _ _ _) (positive_margin _ _ _)) (positive_margin _ _ _)
  have frac (z s) (hs : 0 < s) (he : s ≤ 1) : num z s / den z s =
      (cond (P s) A S z * cond (P s) B J z) * (q z / marg (P s) Z z) -
      (cond (P s) A S (u z) * cond (P s) B J (u z)) * (q (u z) / marg (P s) Z (u z)) := by
    simp only [cond,div_mul_div_comm]
    change _ = r z s / d z s - r (u z) s / d (u z) s
    rw [div_sub_div _ _ (dp _ _ hs he).ne' (dp _ _ hs he).ne',mul_comm (d z s) (r (u z) s)]
  have pr (z) : Pol (r z) := pol_mul (pol_mul (pol _ _) (pol _ _)) ⟨0,deg_const 0 _⟩
  have pd (z) : Pol (d z) := pol_mul (pol_mul (pol _ _) (pol _ _)) (pol _ _)
  have pn (z) : Pol (num z) := by
    have hn := pol_mul (show Pol (fun _ => (-1:ℝ)) from ⟨0,deg_const 0 _⟩) (pol_mul (pr (u z)) (pd z))
    simpa only [num,sub_eq_add_neg,neg_one_mul] using pol_add (pol_mul (pr z) (pd (u z))) hn
  have h : ∑ z ∈ off (A ∪ B) x, num z 1 / den z 1 = 0 := by
    apply interpolate_sum _ num den (fun _ => 0) pn
      (fun z => pol_mul (pd z) (pd (u z)))
      ⟨0,deg_const 0 _⟩ _ zero_lt_one le_rfl
    · intro s hs he
      obtain ⟨N,e⟩ := ex s hs he.le
      have eq := expect p hy hv N x (u x) (fun i hi => Function.update_of_ne hi _ _) g
      unfold u at eq
      rw [e,offUpdate an] at eq
      apply mul_left_cancel₀ (pow_pos (sub_pos.mpr he) H.card).ne'
      rw [mul_zero,← sub_eq_zero.mpr eq,← sum_sub_distrib,mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [frac z s hs he.le,signed,signed]
      unfold u
      ring
    exact fun z s hs he => mul_pos (dp z s hs he) (dp (u z) s hs he)
  have ep : P 1 = M.joint := by funext w; simp [P,K]
  simp only [fun z => frac z 1 zero_lt_one le_rfl,ep,sum_sub_distrib,sub_eq_zero] at h
  rw [offUpdate an]
  exact h
end
end Flow
namespace Flow
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y i a : Fin n} {A B S J Z H : Finset (Fin n)}
theorem projected_adjust (M : Model G (fun _ => Fin m))
    (x : Scene n m) (p : Plan A B S J Z) (f : Vec n m → ℝ) :
    (∑ z ∈ off (A ∪ B) x, (cond (wide M).joint A S z * cond (wide M).joint B J z) * f (core ∘ z)) =
    ∑ z ∈ off (A ∪ B) (core ∘ x), (cond M.joint A S z * cond M.joint B J z) * f z := by
  let r (S : Finset (Fin n)) := (tagSet S).card / (Fintype.card (Shade n) : ℝ)^n
  let c := ((r (A ∪ S) / r S) * (r (B ∪ J) / r J)) *
    (tagSet (A ∪ B)ᶜ).card
  have wc (z : Scene n m) (U V : Finset (Fin n)) :
      cond (wide M).joint U V z = r (U ∪ V) / r V * cond M.joint U V (core ∘ z) := by
    have e (S : Finset (Fin n)) : marg (wide M).joint S z = r S * marg M.joint S (core ∘ z) := by
      simpa only [mul_one] using wide_marg M S z (fun _ => 1)
    rw [cond,cond,e,e,div_mul_div_comm]
  have expand (g : Vec n m → ℝ) :
      (∑ z ∈ off (A ∪ B) x, (cond (wide M).joint A S z * cond (wide M).joint B J z) * g (core ∘ z)) =
      c * ∑ z ∈ off (A ∪ B) (core ∘ x), (cond M.joint A S z * cond M.joint B J z) * g z := by
    unfold c
    rw [mul_assoc _ ((tagSet (A ∪ B)ᶜ).card : ℝ),← expand_off, mul_sum]
    apply sum_congr rfl
    intro z _
    simp only [wc]
    ring
  have one := expand (fun _ => 1)
  simp only [mul_one,norm p] at one
  rw [expand,← one,one_mul]

noncomputable def left3 (H Z A B S J : Finset (Fin n)) (P : Test G) (x : Vec n P.k) :=
  ∑ z ∈ off (A ∪ B) x, (cond P.M.joint A S z * cond P.M.joint B J z) *
    (marg (fun w => P.M.joint w * ∏ i ∈ H, P.K i w) Z z / marg P.M.joint Z z)

theorem pair3 (P Q : Test G) (H : Finset (Fin n)) (x : Vec n P.k) (u : Vec n Q.k) :
    left3 H Z A B S J (pairTest P Q) (zipV x u) = left3 H Z A B S J P x * left3 H Z A B S J Q u := by
  let f (U : Test G) (z : Vec n U.k) :=

    (cond U.M.joint A S z * cond U.M.joint B J z) *
      (marg (fun w => U.M.joint w * ∏ i ∈ H, U.K i w) Z z / marg U.M.joint Z z)
  have e (U : Test G) (z : Vec n U.k) : left3 H Z A B S J U z = marg (f U) (A ∪ B)ᶜ z := by
    unfold left3 marg off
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
      marg (fun z => (pairTest P Q).M.joint z * ∏ i ∈ H, (pairTest P Q).K i z) Z w =
      marg (fun z => P.M.joint z * ∏ i ∈ H, P.K i z) Z (fstV w) *
      marg (fun z => Q.M.joint z * ∏ i ∈ H, Q.K i z) Z (sndV w) := by
    rw [← zipSum]
    refine congrArg (fun g => marg g Z w) (funext fun z => ?_)

    rw [val]
    simp only [prod_mul_distrib]
    ring


  have eq : f (pairTest P Q) = fun z => f P (fstV z) * f Q (sndV z) := by
    funext z
    simp only [f,cond,mv,mk,← div_mul_div_comm]
    ring
  rw [e,e,e,eq,zipSum]
  simp [fz,sz]

def Muted (G : Graph (Fin n)) (H Z A B S J : Finset (Fin n)) (i : Fin n) :=
  ∀ P : Test G, Center P i → left3 H Z A B S J P P.x = 0

theorem identity (hG : Acyclic G) (p : Plan A B S J Z) (hy : y ∉ Z)
    (an : a ∉ A ∪ B) (hv : Same G y a A B S J Z)
    (N : Group3 G Z t y) (P : Test G) (v : Fin P.k)
    (cen : ∀ i ∈ N.H ∩ Z, Center P i) :
    left3 N.H Z A B S J P P.x = left3 N.H Z A B S J P (Function.update P.x a v) := by
  classical
  let m := P.k
  let M := P.M
  let x := P.x
  let K := P.K
  have loc := P.loc
  have bound := P.bd
  have nn := fun i hi ha => cen i (mem_inter.mpr ⟨hi,ha⟩)
  let z : Scene n m := fun i => paint n m (x i,fun _ => false)
  have zx : core ∘ z = x := by funext i; simp [core,z]
  let L (i : Fin n) (w : Scene n m) (v : Colors n m) := flag3 N K i (Function.update w i v)
  let g (v : Colors n m) := tint v y
  have ll : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w' := by
    intro i w w' h
    funext v
    apply flag3_local N loc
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
      marg (fun w => g (w y) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) Z v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]
    apply flag3_zero hG hy N K S ne
    · intro i hi _ j w hw
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ j w
    exact prod_congr rfl (fun a _ => inv i j w a)
  let u := paint n m (v,fun _ => false)
  have e := transfer p hy an hv (wide M) g z u N.H L ll (flag3_norm hG N M K nn)
    (fun i w v => flag3_bound N bound i _) zero
  let k (w : Fin n → Fin m) := ∏ i ∈ N.H, K i w
  have e' (P : Scene n m → ℝ) (w : Scene n m) :
      g (w y) * P w * ∏ i ∈ N.H, L i w (w i) = P w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,mul_assoc]
    rw [mul_left_comm,flag3_all]
  have ratio (u : Scene n m) :
      marg (fun w => (wide M).joint w * k (core ∘ w)) Z u / marg (wide M).joint Z u =
        marg (fun w => M.joint w * k w) Z (core ∘ u) / marg M.joint Z (core ∘ u) := by
    have h := wide_marg M Z u (fun _ => 1)
    simp only [mul_one] at h
    rw [wide_marg,h]
    apply mul_div_mul_left
    intro hz
    rw [hz,zero_mul] at h
    exact (positive_margin _ _ _).ne' h

  have ez : core ∘ Function.update z a u = Function.update x a v := by
    rw [core_update,zx];simp [u,core]
  simp only [e',ratio] at e
  let f (v : Vec n m) := marg (fun w => M.joint w * k w) Z v / marg M.joint Z v
  rw [projected_adjust M z p f,projected_adjust M _ p f,zx,ez] at e
  exact e

theorem lift (hg : Acyclic G) (p : Plan A B S J Z) (hy : y ∉ Z)
    (an : a ∉ A ∪ B) (hv : Same G y a A B S J Z)
    (N : Group3 G Z t y)
    (hn : ∀ i ∈ N.H ∩ Z, ¬ Muted G N.H Z A B S J i)
    (P : Test G) (u : Vec n P.k) (hx : ∀ i, i ≠ a → u i = P.x i) :
    left3 N.H Z A B S J P P.x = left3 N.H Z A B S J P u := by
  let L (Q : Test G) := left3 N.H Z A B S J Q Q.x
  have work (S : Finset (Fin n)) (hs : S ⊆ N.H ∩ Z) :
      ∃ Q : Test G, L Q ≠ 0 ∧ ∀ a ∈ S, Center Q a := by
    induction S using Finset.induction_on with
    | empty =>
      let P : Test G := ⟨2,Binary.fair G,fun _ => 0,fun _ _ => 1,by intros; rfl,by intros; simp⟩
      refine ⟨P,?_,by simp⟩
      have h (x : Vec n 2) : marg P.M.joint Z x / marg P.M.joint Z x = 1 :=
        div_self (positive_margin _ _ _).ne'
      simp only [L,left3,show ∀ i w, P.K i w = 1 from fun _ _ => rfl,prod_const_one,mul_one,h,
        norm p P.M]
      exact one_ne_zero
    | @insert a S _ ih =>
      obtain ⟨ha,hS⟩ := insert_subset_iff.mp hs
      obtain ⟨Q,hQ,cQ⟩ := ih hS
      obtain ⟨U,hu⟩ := not_forall.mp (hn a ha)
      obtain ⟨cu,nu⟩ := not_imp.mp hu
      refine ⟨pairTest U Q,?_,?_⟩
      · unfold L; rw [show (pairTest U Q).x = zipV U.x Q.x from rfl]; rw [pair3]; exact mul_ne_zero nu hQ
      intro i hi
      apply pair_center
      rcases mem_insert.mp hi with rfl | hi
      · exact Or.inl cu
      exact Or.inr (cQ _ hi)
  obtain ⟨Q,nq,cq⟩ := work _ Subset.rfl

  have e := identity hg p hy an hv N (pairTest P Q) (zipV u Q.x a)
    (fun i hi => pair_center P Q i (Or.inr (cq i hi)))
  have eq : Function.update (pairTest P Q).x a (zipV u Q.x a) = zipV u Q.x := by
    funext j
    by_cases h : j = a
    · simp [h]
    rw [Function.update_of_ne h]
    simp [pairTest,zipV,hx j h]
  rw [eq,show (pairTest P Q).x = zipV P.x Q.x from rfl,pair3,pair3] at e
  exact mul_right_cancel₀ nq e
end
end Flow
namespace Flow
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y i a : Fin n} {A B S J Z H : Finset (Fin n)}

theorem collapse (p : Plan A B S J Z) (P : Test G) (x : Vec n P.k) :
    left3 H Z A B S J P x =
      ∑ z ∈ off A x, mass P.M A B S J z *
        (marg (fun w => P.M.joint w * ∏ i ∈ H, P.K i w) Z z / marg P.M.joint Z z) :=
  flatten p P.M x _ (by intro w z e; rw [marg_congr _ _ e,marg_congr _ _ e])

theorem muted_mem (p : Plan A B S J Z) (ah : a ∈ H) (ha : a ∈ Z)
    (mu : Muted G H Z A B S J a) : a ∈ A := by
  by_contra h
  let M := Binary.fair G
  let K (j : Fin n) (w : Vec n 2) : ℝ :=
    if j = a then if w a = 0 then 1 else -1 else 1
  have loc (j z w) (hj : ∀ k ∈ insert j (G j), z k = w k) : K j z = K j w := by
    by_cases e : j = a
    · subst j; simp [K,hj _ (mem_insert_self _ _)]
    simp [K,e]
  let P : Test G := ⟨2,M,fun _ => 0,K,loc,by intros; unfold K; split_ifs <;> norm_num⟩
  have cen : Center P a := by
    intro z
    change (∑ v : Fin 2, (1/2 : ℝ) * K a (Function.update z a v)) = 0
    norm_num [Fin.sum_univ_two,K]
  apply one_ne_zero (α := ℝ)
  refine Eq.trans ?_ (mu P cen)
  rw [← norm p P.M P.x]
  refine sum_congr rfl fun z hz => ?_
  have e : marg (fun w => P.M.joint w * ∏ i ∈ H, P.K i w) Z z = marg P.M.joint Z z := by
    rw [marg_eq_agree,marg_eq_agree]
    refine sum_congr rfl fun w hw => ?_
    have eq : w a = 0 := (mem_agree.mp hw a ha).trans (off_eq hz a
      (by simp [h,disjoint_right.mp p.bz ha]))
    simp [P,K,eq]
  rw [e,div_self (massPos _ _ _),mul_one]

theorem eval (p : Plan A B S J Z) (ha : a ∈ A) (M : Net G m)
    (x u : Vec n m) (hx : ∀ i ∉ A, u i = x i) :
    (∑ z ∈ off A x, mass M A B S J z *
        (marg (pinned M A a u) Z z / marg M.joint Z z)) =
    mass M A B S J u * (marg (M.doJoint {a} u) Z u / marg M.joint Z u) := by
  rw [sum_eq_single_of_mem u (by simpa [off] using hx)]
  · have e : marg (pinned M A a u) Z u = marg (M.doJoint {a} u) Z u := by
      rw [marg_eq_agree,marg_eq_agree]
      refine sum_congr rfl fun w hw => ?_
      have g : ∀ i ∈ A, w i = u i := fun i hi => mem_agree.mp hw _ (p.az hi)
      rw [pinned,ite_eq_left g,Model.doJoint,ite_eq_left (by simpa using g _ ha),
        ← erase_eq, Model.joint,← mul_prod_erase univ _ (mem_univ a),
        mul_div_cancel_left₀ _ (M.pos _ _ _).ne']
    rw [e]
  intro z hz ne
  have e : marg (pinned M A a u) Z z = 0 := by
    rw [marg_eq_agree]
    refine sum_eq_zero fun w hw => ite_eq_right fun g => ne ?_
    funext i
    by_cases hi : i ∈ A
    · exact (mem_agree.mp hw _ (p.az hi)).symm.trans (g i hi)
    exact (off_eq hz i hi).trans (hx i hi).symm
  rw [e,zero_div,mul_zero]

def Still (G : Graph (Fin n)) (A B S J Z : Finset (Fin n)) (a : Fin n) :=
  ∀ (m : ℕ) (M : Net G m) (x u : Vec n m), (∀ i, i ≠ a → u i = x i) →
    mass M A B S J x * (marg (M.doJoint {a} x) Z x / marg M.joint Z x) =
    mass M A B S J u * (marg (M.doJoint {a} u) Z u / marg M.joint Z u)

theorem invariant (hG : Acyclic G) (p : Plan A B S J Z)
    (cover : ∀ i ∈ A, ∃ c ∈ H, i ∈ insert c (G c))
    (ah : a ∈ H) (ha : a ∈ A)
    (mu : Muted G H Z A B S J a) : Still G A B S J Z a := by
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
  have mm (z) : C * marg (fun w => M.joint w * ∏ i ∈ H, K i w) Z z =
      marg (f x) Z z - marg (f u) Z z := by
    simp only [marg,mul_sum,eq,sum_sub_distrib]

  apply sub_eq_zero.mp
  rw [← eval p ha M x x (fun _ _ => rfl), ← eval p ha M x u (fun i hi =>
    hx i (ne_of_mem_of_not_mem ha hi).symm), ← sum_sub_distrib]
  refine Eq.trans ?_ ((congrArg (C * ·) (mu P cen)).trans (mul_zero _))
  rw [collapse p,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  dsimp only [P]
  rw [mul_left_comm C,← mul_div_assoc C,mm]
  unfold f pinned
  ring

theorem group (t : Fin n) (hy : y ∉ A) :
    ∃ N : Group3 G A t y, (∀ a ∈ A, ¬ DSep G {y} {a} (A \ {a}) → ∃ c ∈ N.H, a ∈ insert c (G c)) ∧
      (∀ c ∈ N.H, ∀ j ∈ G c, j ∉ A → j ∈ N.H) := by
  classical
  let U := ancestors G (insert y A)
  let L (v : Fin n) := ∀ P : Fin n → Prop, P y →
    (∀ c ∈ U, ∀ j ∈ G c, j ∉ A → (P j ↔ P c)) → P v
  let H := univ.filter L
  have mem (v) : v ∈ H ↔ L v := by simp [H]
  have ym : y ∈ H := (mem _).mpr fun _ h _ => h
  have sub : H ⊆ U := by
    intro i hi
    refine (mem _).mp hi (fun i => i ∈ U) (ancSelf _ _ (mem_insert_self _ _)) ?_
    exact fun _ hc _ e _ => iff_of_true (paClosed _ _ hc e) hc
  have edge {c j} (hu : c ∈ U) (e : j ∈ G c) (nj : j ∉ A) : j ∈ H ↔ c ∈ H := by
    rw [mem,mem]
    exact ⟨fun l P hy h => (h c hu j e nj).mp (l P hy h),
      fun l P hy h => (h c hu j e nj).mpr (l P hy h)⟩
  let E := (univ : Finset (Fin n × Fin n)).filter fun e =>
    e.2 ∈ H ∧ e.1 ∉ A ∧ e.1 ∈ G e.2
  have em (i j) : (i,j) ∈ E ↔ j ∈ H ∧ i ∉ A ∧ i ∈ G j := by simp [E]

  have yA := hy
  have out (i) (hi : i ∈ H) (ni : i ∉ A) (ny : i ≠ y) : ∃ j, (i,j) ∈ E := by
    obtain ⟨d,hd,q⟩ := anc_iff_reaches.mp (sub hi)
    rcases q.cases_head with rfl | ⟨j,e,r⟩
    · exact ((mem_insert.mp hd).elim ny ni).elim
    have uj := anc_iff_reaches.mpr ⟨d,hd,r⟩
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
  let N : Group3 G A t y := {
    H := H, E := E, start := ym, exit := out, connected := conn
    edge := by
      rintro ⟨i,j⟩ he
      obtain ⟨hj,ni,e⟩ := (em _ _).mp he
      exact ⟨(edge (sub hj) e ni).mpr hj,hj,ni,e⟩
  }

  have cover (a) (ha : a ∈ A) (bad : ¬ DSep G {y} {a} (A \ {a})) :
      ∃ c ∈ N.H, a ∈ insert c (G c) := by
    by_contra hn
    apply bad
    have hu : {y} ∪ {a} ∪ (A \ {a}) = insert y A := by
      rw [union_assoc, ← insert_eq, ← insert_eq, ← erase_eq, insert_erase ha]
    apply sep_coloring (fun i => i ∈ H ∧ i ∉ A)
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      exact ⟨ym,yA⟩
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      exact fun h => h.2 ha
    rw [hu]
    intro c hc i hi ni j hj nj
    have prop (k) (hk : k ∈ insert c (G c)) (nk : k ∉ A \ {a}) :
        (k ∈ H ∧ k ∉ A) ↔ c ∈ H := by
      have ne (h : c ∈ H) : k ∉ A := by
        intro m
        have e : k = a := by_contra fun h => nk (mem_sdiff.mpr ⟨m,by simp [h]⟩)
        exact hn ⟨c,h,e ▸ hk⟩
      rcases mem_insert.mp hk with rfl|e
      · exact ⟨And.left,fun h => ⟨h,ne h⟩⟩
      exact ⟨fun h => (edge hc e h.2).mp h.1,fun h => ⟨(edge hc e (ne h)).mpr h,ne h⟩⟩
    exact (prop i hi ni).trans (prop j hj nj).symm

  exact ⟨N,cover,
    fun c hc j hj nj => (edge (sub hc) hj nj).mpr hc⟩
end
end Flow
namespace Flow
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y a : Fin n} {A B S J Z H : Finset (Fin n)}

theorem marker (p : Plan A B S J Z) (M : Net G m) (x : Vec n m)
    (sub : A ⊆ H) (hz : H ⊆ Z) {D : Finset (Fin n)}
    (cov : ∀ i ∈ H, ∃ c ∈ D, i ∈ insert c (G c)) :
    ∃ P : Test G, ∃ e : P.k = m, P.x = (fun i => Fin.cast e.symm (x i)) ∧
      ∀ u : Vec n m, (∀ i, i ≠ a → u i = x i) → a ∉ A →
        left3 D Z A B S J P (fun i => Fin.cast e.symm (u i)) =
          if ∀ i ∈ H, u i = x i then mass M A B S J u else 0 := by
  classical
  let K (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ H, j ∈ insert i (G i) → w j = x j then 1 else 0
  have loc (i z w) (h : ∀ j ∈ insert i (G i), z j = w j) : K i z = K i w := by
    have hh : (∀ j ∈ H, j ∈ insert i (G i) → z j = x j) ↔
        (∀ j ∈ H, j ∈ insert i (G i) → w j = x j) :=
      ⟨fun g j hj e => (h j e).symm.trans (g _ hj e),
        fun g j hj e => (h j e).trans (g _ hj e)⟩
    simp only [K,hh]
  let P : Test G := ⟨m,M,x,K,loc,by intros; unfold K; split <;> simp⟩
  refine ⟨P,rfl,rfl,?_⟩
  intro u hu an
  have val (z : Vec n m) :
      marg (fun w => M.joint w * ∏ i ∈ D, K i w) Z z / marg M.joint Z z =
        if ∀ i ∈ H, z i = x i then 1 else 0 := by
    by_cases h : ∀ i ∈ H, z i = x i
    · rw [ite_eq_left h,div_eq_iff (massPos M _ _),one_mul,marg_eq_agree,marg_eq_agree]
      refine sum_congr rfl fun w hw => ?_
      have g : ∏ i ∈ D, K i w = 1 := prod_eq_one fun i _ => ite_eq_left fun j hj _ =>
        (mem_agree.mp hw _ (hz hj)).trans (h j hj)
      rw [g,mul_one]
    rw [ite_eq_right h,div_eq_iff (massPos M _ _),zero_mul,marg_eq_agree]
    push Not at h
    obtain ⟨j,hj,ne⟩ := h
    obtain ⟨i,hi,he⟩ := cov j hj
    refine sum_eq_zero fun w hw => ?_
    have g : K i w = 0 := ite_eq_right fun hh => ne
      ((mem_agree.mp hw _ (hz hj)).symm.trans (hh j hj he))
    rw [prod_eq_zero hi g,mul_zero]
  rw [collapse p]
  simp only [P,Fin.cast_refl,val]
  rw [sum_eq_single_of_mem u (by simp [off])]
  · split <;> simp
  intro z hz' ne
  have no : ¬ ∀ i ∈ H, z i = x i := by
    intro eq
    apply ne
    funext i
    by_cases hi : i ∈ A
    · exact (eq i (sub hi)).trans (hu i (ne_of_mem_of_not_mem hi an)).symm
    exact off_eq hz' i hi
  rw [ite_eq_right no,mul_zero]

def Constant (G : Graph (Fin n)) (A B S J : Finset (Fin n)) (a : Fin n) :=
  ∀ (m : ℕ) (M : Net G m) (x u : Vec n m), (∀ i, i ≠ a → u i = x i) →
    mass M A B S J x = mass M A B S J u

theorem detect (hg : Acyclic G) (p : Plan A B S J Z) (hy : y ∉ Z)
    (an : a ∉ A ∪ B) (hv : Same G y a A B S J Z)
    (red : ∀ i ∈ A, ¬ DSep G {y} {i} (Z \ {i})) :
    (∃ i ∈ A, Still G A B S J Z i) ∨
    (Constant G A B S J a ∧ (a ∈ Z → DSep G {y} {a} (Z \ {a}))) := by
  obtain ⟨N,cov,_⟩ := group y hy (G := G)
  have c : ∀ i ∈ A, ∃ j ∈ N.H, i ∈ insert j (G j) :=
    fun i hi => cov _ (p.az hi) (red _ hi)
  by_cases h : ∃ i ∈ N.H ∩ Z, Muted G N.H Z A B S J i
  · obtain ⟨i,hi,mu⟩ := h
    obtain ⟨ih,iz⟩ := mem_inter.mp hi
    have ia := muted_mem p ih iz mu
    exact .inl ⟨i,ia,invariant hg p c ih ia mu⟩
  push Not at h
  have test {m : ℕ} (M : Net G m) (x u : Vec n m) (hx : ∀ i, i ≠ a → u i = x i)
      (D : Finset (Fin n)) (sub : A ⊆ D) (dz : D ⊆ Z)
      (dc : ∀ i ∈ D, ∃ j ∈ N.H, i ∈ insert j (G j)) :
      mass M A B S J x = if ∀ i ∈ D, u i = x i then mass M A B S J u else 0 := by
    have na : a ∉ A := fun e => an (mem_union_left _ e)
    obtain ⟨P,e,ex,v⟩ := marker (a := a) p M x sub dz dc
    have eq := lift hg p hy an hv N h P (fun i => Fin.cast e.symm (u i)) (by
      intro i hi; rw [ex]; simp only [hx i hi])
    rw [ex,v x (fun _ _ => rfl) na,v u hx na,ite_eq_left (fun _ _ => rfl)] at eq
    exact eq
  right
  constructor
  · intro m M x u hx
    rw [test M x u hx A Subset.rfl p.az c,ite_eq_left]
    exact fun i hi => hx i (ne_of_mem_of_not_mem (mem_union_left _ hi) an)
  intro az
  by_contra ns
  let x : Vec n 2 := fun _ => 0
  let M := Binary.fair G
  have e := test M x (Function.update x a 1) (fun _ hi => Function.update_of_ne hi _ _)
    (insert a A) (subset_insert _ _) (insert_subset_iff.mpr ⟨az,p.az⟩) (by
      intro i hi
      rcases mem_insert.mp hi with rfl|h'
      · exact cov _ az ns
      exact c i h')
  rw [ite_eq_right (by intro h'; have q := h' a (mem_insert_self _ _); simp [x] at q)] at e
  have pos (U V z) : 0 < cond M.joint U V z :=
    div_pos (positive_margin _ _ _) (positive_margin _ _ _)
  exact (sum_pos (s := off B x) (fun z _ => mul_pos (pos A S z) (pos B J z))
    ⟨x,by simp [off]⟩).ne' e
end
end Flow
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y a : Fin n} {A B S J Z : Finset (Fin n)}
theorem sepOne (hg : Acyclic G) {X Y Z : Finset (Fin n)}
    (h : ∀ i ∈ X, ∀ j ∈ Y, DSep G {i} {j} Z) : DSep G X Y Z := by
  apply Binary.complete hg
  intro i hi j hj M
  have e := markov hg M (h _ hi _ hj) (Binary.nil _)
  rw [cond,cond,div_eq_div_iff (massPos M _ _) (massPos M _ _),singleton_union,singleton_union,
    singleton_union] at e
  exact sub_eq_zero.mpr e
theorem vary_sep (hg : Acyclic G) (ab : Disjoint A B) (ha : a ∈ A)
    (e : ∀ (M : Net G 2) (x u : Vec n 2), (∀ i, i ≠ a → u i = x i) →
      cond M.joint B A x = cond M.joint B A u) :
    DSep G B {a} (A \ {a}) := by
  apply sepOne hg
  intro i hi j hj
  obtain rfl := mem_singleton.mp hj
  rw [← erase_eq]
  let x := Binary.nil (Fin n)
  refine Binary.distinguish hg (disjoint_right.mp ab hi) ha
    (z := Function.update x j 1) (by simp) ?_
  intro M
  have d := ab.symm.mono_left (erase_subset i B)
  rw [← sum_cond_set M (disjoint_singleton_right.mpr (notMem_erase i B)) d x,
      ← sum_cond_set M (disjoint_singleton_right.mpr (notMem_erase i B)) d (Function.update x j 1),
      union_comm,singleton_union,insert_erase hi,offUpdate (disjoint_right.mp d ha)]
  exact sum_congr rfl fun z _ => e M _ _ (fun i h => Function.update_of_ne h _ _)

theorem strip (M : Net G m) (ab : Disjoint A B) (ha : a ∈ A)
    (e : ∀ (x u : Vec n m), (∀ i, i ≠ a → u i = x i) →
      cond M.joint B A x * marg (M.doJoint {a} x) A x =
      cond M.joint B A u * marg (M.doJoint {a} u) A u)
    (x u : Vec n m) (hx : ∀ i, i ≠ a → u i = x i) :
    marg (M.doJoint {a} x) A x = marg (M.doJoint {a} u) A u ∧
    cond M.joint B A x = cond M.joint B A u := by
  let D (z) := marg (M.doJoint {a} z) A z
  have keep (z w) (hw : w ∈ off B z) : D w = D z := by
    have h := fixed_off ab.symm hw
    unfold D
    rw [M.doJoint_congr {a} (x0 := w) (x0' := z) (by simpa using h a ha)]
    exact marg_congr _ _ h
  have sum (z) : ∑ w ∈ off B z, cond M.joint B A w * D w = D z := by
    conv_rhs => rw [← one_mul (D z),← weights_one M ab.symm z,sum_mul]
    exact sum_congr rfl fun w hw => by rw [keep z w hw]
  have h : D x = D u := by
    have eq : u = Function.update x a (u a) := by
      funext i; by_cases hi : i = a
      · simp [hi]
      rw [Function.update_of_ne hi,hx _ hi]
    rw [← sum,← sum]
    conv_rhs => rw [eq,offUpdate (disjoint_left.mp ab ha)]
    exact sum_congr rfl fun w hw => e w _ fun i hi => Function.update_of_ne hi _ _
  refine ⟨h,mul_right_cancel₀ (M.marg_doJoint_pos {a} A u).ne' ?_⟩
  rw [← e x u hx,show marg (M.doJoint {a} x) A x = _ from h]

noncomputable def smooth (M : Net G m) (A B Z : Finset (Fin n)) (t : Fin n) (x : Vec n m) :=
  ∑ w ∈ off (B \ Z) x, cond M.joint (B \ Z) (A ∪ Z) w * cond M.joint {t} B w

theorem condU (M : Net G m) (h : Active G A B Z t) (x : Vec n m) :
    cond M.joint (B \ Z) (A ∪ Z) x =
      marg M.joint (A ∪ B) x / marg M.joint (A ∪ Z) x := by
  rw [cond,union_left_comm,sdiff_union_of_subset h.sub]

theorem route_eq (M : Net G m) (h : Active G A B Z t) (x : Vec n m) :
    route M A B Z t x = smooth M A B Z t x * marg M.joint (A ∪ Z) x := by
  have d : Disjoint (B \ Z) (A ∪ Z) :=
    disjoint_union_right.mpr ⟨h.ab.symm.mono_left sdiff_subset,sdiff_disjoint⟩
  rw [route,smooth,sum_mul]
  refine sum_congr rfl fun w hw => ?_
  rw [← marg_congr M.joint _ (fixed_off d hw),condU M h,mul_right_comm _ (cond _ _ _ _),
    div_mul_cancel₀ _ (massPos _ _ _),cond,cond,union_comm B {t},div_mul_eq_mul_div,mul_div_assoc]

theorem route_total (M : Net G m) (h : Active G A B Z t) (x : Vec n m) :
    ∑ v, route M A B Z t (Function.update x t v) = marg M.joint (A ∪ Z) x := by
  have d : Disjoint (B \ Z) (A ∪ Z) :=
    disjoint_union_right.mpr ⟨h.ab.symm.mono_left sdiff_subset,sdiff_disjoint⟩
  have nt : t ∉ B \ Z := fun e => h.tb (sdiff_subset e)
  unfold route
  simp only [offUpdate nt,condEq M.joint (show t ∉ A ∪ B by simp [h.ta,h.tb]),
    union_comm B {t},singleton_union]
  rw [sum_comm,← sumMargSet M.joint d,union_left_comm,sdiff_union_of_subset h.sub]
  simp only [← mul_sum,sum_marg_insert M.joint h.tb,cond,div_mul_cancel₀ _ (massPos M _ _)]

theorem emptyMass (M : Net G m) (x : Vec n m) (U V : Finset (Fin n)) :
    Flow.mass M U ∅ V ∅ x = cond M.joint U V x := by
  simp [Flow.mass,off_empty,cond,div_self (massPos M ∅ x)]

theorem smooth_detect (hg : Acyclic G) (h : Active G A B Z t)
    (an : a ∉ B \ Z) (ne : a ≠ t)
    (hs : ∀ (m : ℕ) (M : Net G m) (x u : Vec n m), (∀ i, i ≠ a → u i = x i) →
      smooth M A B Z t x = smooth M A B Z t u) :
    (∀ (m : ℕ) (M : Net G m) (x u : Vec n m), (∀ i, i ≠ a → u i = x i) →
      cond M.joint (B \ Z) (A ∪ Z) x = cond M.joint (B \ Z) (A ∪ Z) u) ∧
    (a ∈ B → DSep G {t} {a} (B \ {a})) := by
  have d : Disjoint (B \ Z) (A ∪ Z) :=
    disjoint_union_right.mpr ⟨h.ab.symm.mono_left sdiff_subset,sdiff_disjoint⟩
  have p : Flow.Plan (B \ Z) ∅ (A ∪ Z) ∅ B :=
    ⟨by simp,d,by simp,by simp,sdiff_subset,by simp⟩
  have r (i) (hi : i ∈ B \ Z) := (h.both _ (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2).1
  have v : Flow.Same G t a (B \ Z) ∅ (A ∪ Z) ∅ B := by
    intro m M x u hx j
    have q := hs m M (Function.update x t j) (Function.update u t j) (by
      intro i hi
      by_cases ht : i = t
      · simp [ht]
      rw [Function.update_of_ne ht,Function.update_of_ne ht,hx _ hi])
    have nn : t ∉ (B \ Z) ∪ (A ∪ Z) := by
      simp [h.ta,h.tb,show t ∉ Z from fun e => h.tb (h.sub e)]
    simpa only [smooth,offUpdate (show t ∉ B \ Z from fun e => h.tb (sdiff_subset e)),
      condEq M.joint nn,emptyMass] using q
  rcases Flow.detect hg p h.tb (by simpa using an) v r with ⟨i,hi,st⟩|⟨e,g⟩
  · obtain ⟨ib,iz⟩ := mem_sdiff.mp hi
    exfalso
    apply (h.both i ib iz).2
    apply vary_sep hg h.ab.symm ib
    intro M x u hx
    refine (strip M h.ab.symm ib ?_ x u hx).2
    intro w z hz
    have eq (w : Vec n 2) :
        Flow.mass M (B \ Z) ∅ (A ∪ Z) ∅ w *
          (marg (M.doJoint {i} w) B w / marg M.joint B w) * marg M.joint (A ∪ Z) w =
        cond M.joint A B w * marg (M.doJoint {i} w) B w := by
      rw [emptyMass,condU M h,mul_right_comm,div_mul_cancel₀ _ (massPos _ _ _),cond,
        ← mul_div_assoc,div_mul_eq_mul_div]
    rw [← eq,← eq,st 2 M w z hz,marg_congr M.joint (A ∪ Z) (z := z) (z' := w)
      (fun j hj => hz j (ne_of_mem_of_not_mem hj (disjoint_left.mp d hi)))]
  exact ⟨fun m M x u hx => by simpa only [emptyMass] using e m M x u hx,fun hh => g hh⟩
end
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y a : Fin n} {A B Z : Finset (Fin n)}
theorem massRow (M : Net G m) (h : Active G A B Z t) (x : Vec n m) :
    Flow.mass M A (B \ Z) B (insert t Z) x = row M A B Z t x := by
  have hd : Disjoint (B \ Z) (insert t Z) := disjoint_insert_right.mpr
    ⟨fun e => h.tb (sdiff_subset e),sdiff_disjoint⟩
  have he : B \ Z ∪ insert t Z = B ∪ {t} := by
    rw [union_insert,sdiff_union_of_subset h.sub,union_comm B,singleton_union]
  rw [Flow.mass,row,route,sum_div]
  refine sum_congr rfl fun w hw => ?_
  rw [cond,cond,he,marg_congr M.joint _ (fixed_off hd hw),mul_div_assoc]

theorem noStill (hg : Acyclic G) (h : Active G A B Z t) (ha : a ∈ A)
    (st : Flow.Still G A (B \ Z) B (insert t Z) A a) : False := by
  have na := ne_of_mem_of_not_mem ha h.ta
  have az := h.ab.mono_right h.sub
  have inv {m : ℕ} (M : Net G m) (x u : Vec n m) (hx : ∀ i, i ≠ a → u i = x i) :
      route M A B Z t x * (marg (M.doJoint {a} x) A x / marg M.joint A x) =
      route M A B Z t u * (marg (M.doJoint {a} u) A u / marg M.joint A u) := by
    have g := st m M x u hx
    have e := marg_congr M.joint (insert t Z) (z := u) (z' := x)
      (fun i hi => hx i (ne_of_mem_of_not_mem hi (by simp [na,disjoint_left.mp az ha])))
    rw [massRow M h,massRow M h,row,row,e,div_mul_eq_mul_div,div_mul_eq_mul_div] at g
    exact (div_left_inj' (massPos _ _ _)).mp g
  have eq {m : ℕ} (M : Net G m) (x u : Vec n m) (hx : ∀ i, i ≠ a → u i = x i) :
      cond M.joint Z A x * marg (M.doJoint {a} x) A x =
      cond M.joint Z A u * marg (M.doJoint {a} u) A u := by
    have e (w : Vec n m) :
        cond M.joint Z A w * marg (M.doJoint {a} w) A w =
        ∑ i, route M A B Z t (Function.update w t i) *
          (marg (M.doJoint {a} (Function.update w t i)) A (Function.update w t i) /
            marg M.joint A (Function.update w t i)) := by
      have p (i : Fin m) (j) (hj : j ∈ A) : Function.update w t i j = w j :=
        Function.update_of_ne (ne_of_mem_of_not_mem hj h.ta) _ _
      have d (i : Fin m) : M.doJoint {a} (Function.update w t i) = M.doJoint {a} w :=
        M.doJoint_congr _ (by simpa using p i a ha)
      simp only [d,fun i => marg_congr M.joint A (p i),
        fun i => marg_congr (M.doJoint {a} w) A (p i),← sum_mul,route_total M h]
      rw [cond,union_comm,div_mul_eq_mul_div,mul_div_assoc]
    rw [e,e]
    refine sum_congr rfl fun v _ => inv M _ _ ?_
    intro i hi
    by_cases ht : i = t
    · simp [ht]
    rw [Function.update_of_ne ht,Function.update_of_ne ht,hx _ hi]
  have pair {m : ℕ} (M : Net G m) (x u : Vec n m) (hx : ∀ i, i ≠ a → u i = x i) :=
    strip M az ha (eq M) x u hx
  have f {m : ℕ} (M : Net G m) (x u : Vec n m) (hx : ∀ i, i ≠ a → u i = x i) :
      smooth M A B Z t x = smooth M A B Z t u := by
    have g := inv M x u hx
    have e (w : Vec n m) :
        route M A B Z t w * (marg (M.doJoint {a} w) A w / marg M.joint A w) =
        smooth M A B Z t w * (cond M.joint Z A w * marg (M.doJoint {a} w) A w) := by
      rw [route_eq M h,cond,union_comm Z A]; ring
    rw [e,e,eq M _ _ hx] at g
    exact mul_right_cancel₀ (mul_ne_zero (div_ne_zero (massPos _ _ _) (massPos _ _ _))
      (M.marg_doJoint_pos _ _ _).ne') g
  obtain ⟨c,_⟩ := smooth_detect hg h (fun e => disjoint_left.mp h.ab ha (sdiff_subset e)) na
    (fun _ => f)
  apply (h.a _ ha).2
  apply vary_sep hg h.ab ha
  intro M x u hx
  have e (w) : cond M.joint B A w =
      cond M.joint (B \ Z) (A ∪ Z) w * cond M.joint Z A w := by
    rw [condU M h,cond,cond,union_comm B A,union_comm Z A,div_mul_div_cancel₀ (massPos _ _ _)]
  rw [e,e,c 2 M x u hx,(pair M x u hx).2]

theorem rowFixed (hg : Acyclic G) (h : Active G A B Z t)
    (ha : a ∈ insert t Z) (st : Stable G A B (insert t Z) t a)
    (M : Net G m) (x u : Vec n m) (hx : ∀ i, i ≠ a → u i = x i) :
    row M A B Z t x = row M A B Z t u := by
  have ad := h.ab.mono_right (sdiff_subset (s := B) (t := Z))
  have d : Disjoint (B \ Z) (insert t Z) := disjoint_insert_right.mpr
    ⟨fun e => h.tb (sdiff_subset e),sdiff_disjoint⟩
  have k := disjoint_insert_right.mpr ⟨h.ta,h.ab.mono_right h.sub⟩
  have p : Flow.Plan A (B \ Z) B (insert t Z) A := ⟨ad,h.ab,d,k,Subset.rfl,ad.symm⟩
  have e : Flow.Same G t a A (B \ Z) B (insert t Z) A := by
    intro l N z w hw i
    simp only [massRow N h]
    exact fixed_of h ha st l N z w hw i
  have an : a ∉ A ∪ (B \ Z) := disjoint_right.mp (disjoint_union_left.mpr ⟨k,d⟩) ha
  rcases Flow.detect hg p h.ta an e (fun i hi => (h.a i hi).1) with ⟨i,hi,g⟩|⟨g,_⟩
  · exact (noStill hg h hi g).elim
  simpa only [massRow M h] using g m M x u hx
end
section
variable {n m : ℕ} {G : Graph (Fin n)} {t a : Fin n} {A B Z : Finset (Fin n)}
theorem scaleSame (p q : Fin m → ℝ) (L K : Fin m → Fin m → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hk : ∀ i j, 0 < K i j)
    (hl : ∀ i, ∑ j, L i j = p i) (hu : ∀ i, ∑ j, K i j = q i)
    (he : ∀ i j, L i j / p j = K i j / q j) (i j : Fin m) :
    p i / q i = p j / q j := by
  obtain ⟨k,_,h⟩ := univ.exists_max_image (fun v => p v / q v) ⟨i,mem_univ _⟩
  have em (a b) : L a b = K a b * (p b / q b) := by
    rw [← mul_div_assoc,eq_div_iff (hq _).ne']
    exact (div_eq_div_iff (hp _).ne' (hq _).ne').mp (he _ _)
  have u (v) : p v / q v = p k / q k := by
    by_contra bad
    have lt : ∑ w, L k w < ∑ w, K k w * (p k / q k) := by
      simp only [em]
      apply sum_lt_sum
      · exact fun w _ => mul_le_mul_of_nonneg_left (h w (mem_univ _)) (hk _ _).le
      exact ⟨v,mem_univ _,mul_lt_mul_of_pos_left ((h v (mem_univ _)).lt_of_ne bad) (hk _ _)⟩
    rw [hl,← sum_mul,hu,mul_div_cancel₀ _ (hq _).ne'] at lt
    exact lt_irrefl _ lt
  exact (u i).trans (u j).symm
theorem stableB_cond (M : Net G m) (h : Active G A B Z t)
    (st : Stable G A B (insert t Z) t a) (ha : a ∈ Z)
    (x u : Vec n m) (hx : ∀ i, i ≠ a → u i = x i) :
    cond M.joint {t} Z x = cond M.joint {t} Z u := by
  let S := insert t Z
  let p (z : Vec n m) (i : Fin m) := marg M.joint S (Function.update z t i)
  let L (z : Vec n m) (i j : Fin m) := cell M A B S t i (Function.update z t j)
  have e (i j) : L x i j / p x j = L u i j / p u j := by
    have hx' (k) (hk : k ≠ a) : Function.update u t j k = Function.update x t j k := by
      by_cases q : k = t
      · simp [q]
      rw [Function.update_of_ne q,Function.update_of_ne q,hx k hk]
    have eq := st m M i _ _ hx'
    unfold ratio at eq
    rw [stableB_do M h st ha _ _ hx',← mul_div_assoc,← mul_div_assoc,
       mul_div_right_comm,mul_div_right_comm (cell _ _ _ _ _ i (Function.update u t j))] at eq
    exact mul_right_cancel₀ (M.marg_doJoint_pos _ _ _).ne' eq
  have w := scaleSame (p x) (p u) (L x) (L u) (fun _ => positive_margin _ _ _)
    (fun _ => positive_margin _ _ _) (fun _ _ => cell_pos _ _ _ _ _ _ _)
    (fun _ => cell_sum M h _ _) (fun _ => cell_sum M h _ _) e
  have tn : t ∉ Z := fun e => h.tb (h.sub e)
  have et : u t = x t := hx _ (ne_of_mem_of_not_mem ha tn).symm
  have eu : Function.update u t (x t) = u := by rw [← et,Function.update_eq_self]
  rw [cond,cond,singleton_union,div_eq_div_iff (massPos _ _ _) (massPos _ _ _),
    ← sum_marg_insert M.joint tn u,← sum_marg_insert M.joint tn x,mul_sum,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  have eq := (div_eq_div_iff (show p u (x t) ≠ 0 from massPos _ _ _)
    (show p u v ≠ 0 from massPos _ _ _)).mp (w (x t) v)
  simpa only [p,S,Function.update_eq_self,eu,mul_comm] using eq

theorem rowAverage (M : Net G m) (h : Active G A B Z t) (x : Vec n m) :
    ∑ v, row M A B Z t (Function.update x t v) *
      cond M.joint {t} Z (Function.update x t v) = cond M.joint A Z x := by
  have tn : t ∉ Z := fun e => h.tb (h.sub e)
  conv_rhs => rw [cond,← route_total M h,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [row,cond,singleton_union,marg_congr M.joint Z (z := Function.update x t i) (z' := x)
      (fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj tn) _ _),
    div_mul_div_cancel₀ (massPos _ _ _)]

theorem balance (M : Net G m) (h : Active G A B Z t) (x : Vec n m) :
    row M A B Z t x * cond M.joint {t} Z x = smooth M A B Z t x * cond M.joint A Z x := by
  rw [row,cond,singleton_union,div_mul_div_cancel₀ (massPos _ _ _),route_eq M h,cond,mul_div_assoc]

theorem condPos (M : Net G m) (U V : Finset (Fin n)) (x : Vec n m) :
    0 < cond M.joint U V x := div_pos (positive_margin _ _ _) (positive_margin _ _ _)

theorem normalize (M : Net G m) (h : Active G A B Z t)
    (an : a ∉ A)
    (e : ∀ (x u : Vec n m), (∀ i, i ≠ a → u i = x i) →
       cond M.joint (A ∪ (B \ Z)) Z x = cond M.joint (A ∪ (B \ Z)) Z u)
    (x u : Vec n m) (hx : ∀ i, i ≠ a → u i = x i) :
    cond M.joint A B x = cond M.joint A B u := by
  have az := h.ab.mono_right h.sub
  have au := h.ab.mono_right (sdiff_subset (s := B) (t := Z))
  have g : cond M.joint (B \ Z) Z x = cond M.joint (B \ Z) Z u := by
    have eq : u = Function.update x a (u a) := by
      funext i
      by_cases hi : i = a
      · simp [hi]
      rw [Function.update_of_ne hi,hx _ hi]
    rw [← sum_cond_set M au az x,← sum_cond_set M au az u]
    conv_rhs => rw [eq,offUpdate an]
    exact sum_congr rfl fun z _ => e z _ fun i hi => Function.update_of_ne hi _ _
  have q := e x u hx
  rw [union_comm A,← chain M,← chain M,sdiff_union_of_subset h.sub,g] at q
  exact mul_left_cancel₀ (condPos _ _ _ _).ne' q

theorem noB (hg : Acyclic G) (h : Active G A B Z t)
    (ha : a ∈ Z) (st : Stable G A B (insert t Z) t a) : False := by
  have na := ne_of_mem_of_not_mem (h.sub ha) h.tb
  have k {m : ℕ} (M : Net G m) (x u : Vec n m) (hx : ∀ i, i ≠ a → u i = x i) :
      cond M.joint A Z x = cond M.joint A Z u := by
    rw [← rowAverage M h,← rowAverage M h]
    refine sum_congr rfl fun v _ => ?_
    have hn (i) (hi : i ≠ a) : Function.update u t v i = Function.update x t v i := by
      by_cases ht : i = t
      · simp [ht]
      rw [Function.update_of_ne ht,Function.update_of_ne ht,hx _ hi]
    rw [rowFixed hg h (mem_insert_of_mem ha) st M _ _ hn,stableB_cond M h st ha _ _ hn]
  have f (m : ℕ) (M : Net G m) (x u : Vec n m) (hx : ∀ i, i ≠ a → u i = x i) :
      smooth M A B Z t x = smooth M A B Z t u := by
    apply mul_right_cancel₀ (condPos M A Z u).ne'
    rw [← balance M h u,← k M x u hx,← balance M h,
      rowFixed hg h (mem_insert_of_mem ha) st M x u hx,stableB_cond M h st ha x u hx]
  obtain ⟨c,r⟩ := smooth_detect hg h (by simp [ha]) na f
  rcases h.b a (h.sub ha) with e|e
  · exact e (r (h.sub ha))
  apply e
  apply vary_sep hg h.ab.symm (h.sub ha)
  intro M
  refine normalize M h (disjoint_right.mp h.ab (h.sub ha)) ?_
  intro x u hx
  rw [← chain M,← chain M,c _ M x u hx,k M x u hx]
end
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y a : Fin n} {A B Z : Finset (Fin n)}

theorem moveAll (f : Vec n m → ℝ)
    (e : ∀ i ∈ A, ∀ x u, (∀ k, k ≠ i → u k = x k) → f x = f u)
    (x u : Vec n m) (h : ∀ k ∉ A, u k = x k) : f x = f u := by
  induction A using Finset.induction_on generalizing x with
  | empty =>
    have g : u = x := funext fun i => h _ (notMem_empty _)
    rw [g]
  | @insert i A _ ih =>
    refine (e i (mem_insert_self _ _) x (Function.update x i (u i))
      (fun _ hi => Function.update_of_ne hi _ _)).trans ?_
    apply ih (fun j hj => e j (mem_insert_of_mem hj))
    intro j hj
    by_cases q : j = i
    · simp [q]
    rw [Function.update_of_ne q,h j (by simp [q,hj])]

theorem allB (hg : Acyclic G) (h : Active G A B Z t)
    (st : Stable G A B (insert t Z) t t) : Z = B := by
  have tn : t ∉ Z := fun e => h.tb (h.sub e)
  have sm {m : ℕ} (M : Net G m) (x : Vec n m) :
      smooth M A B Z t x = cond M.joint {t} Z x := by
    have e : cond M.joint A Z x = row M A B Z t x := by
      rw [← rowAverage M h]
      conv_rhs => rw [← mul_one (row _ _ _ _ _ _),← sum_cond_one M.joint tn x
        (positive_margin _ _ _),mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← rowFixed hg h (mem_insert_self _ _) st M x (Function.update x t i)
        (fun _ hi => Function.update_of_ne hi _ _)]
    apply mul_right_cancel₀ (condPos M A Z x).ne'
    rw [← balance M h,e,mul_comm]
  have q (i) (hi : i ∈ A) :
      ∀ (M : Net G 2) (x u : Vec n 2), (∀ k, k ≠ i → u k = x k) →
        cond M.joint (B \ Z) (A ∪ Z) x = cond M.joint (B \ Z) (A ∪ Z) u := by
    have ns := disjoint_left.mp h.ab hi
    have nt := ne_of_mem_of_not_mem hi h.ta
    refine (smooth_detect hg h (fun e => ns (sdiff_subset e)) nt ?_).1 2
    intro m M x u hx
    rw [sm,sm]
    exact cond_congr _ _ _ fun j hj => (hx j (ne_of_mem_of_not_mem hj
      (by simp [nt,show i ∉ Z from fun e => ns (h.sub e)]))).symm
  have f (M : Net G 2) (x : Vec n 2) : cond M.joint A B x = cond M.joint A Z x := by
    have az := h.ab.mono_right h.sub
    have au := h.ab.mono_right (sdiff_subset (s := B) (t := Z))
    have g : cond M.joint (B \ Z) Z x = cond M.joint (B \ Z) (A ∪ Z) x := by
      rw [← total M au az x]
      conv_rhs => rw [← one_mul (cond _ _ _ x),← weights_one M az x,sum_mul]
      refine sum_congr rfl fun z hz => ?_
      rw [← moveAll (cond M.joint (B \ Z) (A ∪ Z)) (fun i hi => q i hi M)
        x z (off_eq hz)]
    have p := chain M (B \ Z) A Z x
    rw [sdiff_union_of_subset h.sub,union_comm (B \ Z) A,← chain M,← g,mul_comm] at p
    exact mul_right_cancel₀ (condPos _ _ _ _).ne' p
  refine Subset.antisymm h.sub ?_
  intro i hi
  by_contra hn
  apply (h.both i hi hn).2
  apply vary_sep hg h.ab.symm hi
  intro M x u hx
  rw [f,f]
  exact cond_congr _ _ _ fun j hj => (hx j (ne_of_mem_of_not_mem hj
    (by simp [hn,disjoint_right.mp h.ab hi]))).symm

theorem finalStable (hg : Acyclic G)
    {R : Fin 4 → Finset (Fin n)} (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G R)
    (ny : ¬ DSep G {t} {y} (R 3)) :
    Active G (R 2) (R 3) (R 3) t ∧ Stable G (R 2) (R 3) (insert t (R 3)) t t := by
  obtain ⟨Z,h,a,ha,st⟩ := obstruction hg hr hv red ny
  rcases mem_insert.mp ha with rfl|ha
  · obtain rfl := allB hg h st
    exact ⟨h,st⟩
  exact (noB hg h ha st).elim
end
namespace Adjustment
namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}

abbrev LawOn (G : Graph ι) (V : Type) [Fintype V] := Model G (fun _ => V)

structure Device (G : Graph ι) (L : Finset ι) (V : Type) [Fintype V] where
  law : LawOn G V
  mass : V → ℝ
  read : V → ℝ
  sq : ∀ u, read u * read u = 1
  positive : ∀ u, 0 < mass u
  total : ∑ u, mass u = 1
  balance : ∑ u, mass u * read u = 0
  blank : ∀ i ∉ L, ∀ z, law.cpt i z = mass
  only : ∀ i z w, (∀ j ∈ L, z j = w j) → law.cpt i z = law.cpt i w

noncomputable def base (G : Graph ι) (L : Finset ι) : Device G L (Fin 2) where
  law := fair G
  mass _ := 1/2
  read := bitSign
  sq := bitSign_sq
  positive _ := by norm_num
  total := by rw [Fin.sum_univ_two]; norm_num
  balance := by rw [Fin.sum_univ_two]; norm_num [bitSign]
  blank _ _ _ := rfl
  only _ _ _ _ := rfl

noncomputable def moment (M : LawOn G V) (Z : Finset ι) (x : ι → V)
    (f : (ι → V) → ℝ) := marg (fun w => M.joint w * f w) Z x

def Good (f : V → ℝ) := ∀ u, |f u| ≤ 1

theorem goodRead (D : Device G L V) : Good D.read := by
  intro u
  have h := D.sq u
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

noncomputable def delta (M : LawOn G V) (Z : Finset ι) (i j : ι) (f g : V → ℝ)
    (x : ι → V) :=
  moment M Z x (fun w => f (w i)*g (w j)) * moment M Z x (fun _ => 1) -
  moment M Z x (fun w => f (w i)) * moment M Z x (fun w => g (w j))

def Link (G : Graph ι) (L Z : Finset ι) (i j : ι) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nonempty V)
    (D : Device G L V) (f g : V → ℝ), Good f ∧ Good g ∧
      ∀ x, 0 < delta D.law Z i j f g x

theorem reverse (h : Link G L Z i j) : Link G L Z j i := by
  obtain ⟨V,F,E,H,D,f,g,hf,hg,u⟩ := h
  refine ⟨V,F,E,H,D,g,f,hg,hf,fun x => ?_⟩
  have hx := u x
  unfold delta at hx ⊢
  simp only [mul_comm] at hx ⊢
  exact hx

def join (z : (ι → V) × (ι → W)) := fun i => (z.1 i,z.2 i)

def unzip (ι V W : Type) : ((ι → V) × (ι → W)) ≃ (ι → V × W) where
  toFun := join
  invFun z := (fun i => (z i).1,fun i => (z i).2)
  left_inv _ := rfl
  right_inv _ := rfl

def tensor (M : LawOn G V) (N : LawOn G W) : LawOn G (V × W) where
  cpt i z u := M.cpt i (fun j => (z j).1) u.1 * N.cpt i (fun j => (z j).2) u.2
  local_ i z w h := by
    funext a
    rw [M.local_ i _ (fun j => (w j).1) (fun j hj => by rw [h j hj]),
        N.local_ i _ (fun j => (w j).2) (fun j hj => by rw [h j hj])]
  pos _ _ _ := mul_pos (M.pos _ _ _) (N.pos _ _ _)
  norm i z := by rw [Fintype.sum_prod_type]; simp only [← mul_sum,N.norm i _,mul_one]; exact M.norm _ _

noncomputable def dual (D : Device G L V) (E : Device G L W) : Device G L (V × W) where
  law := tensor D.law E.law
  mass u := D.mass u.1 * E.mass u.2
  read u := D.read u.1
  sq _ := D.sq _
  positive _ := mul_pos (D.positive _) (E.positive _)
  total := by rw [Fintype.sum_prod_type]; simp [← mul_sum,D.total,E.total]
  balance := by
    rw [Fintype.sum_prod_type]
    simp only [← sum_mul,← mul_sum,E.total,mul_one,D.balance]
  blank i hi z := by funext; simp [tensor,D.blank i hi,E.blank i hi]
  only i z w h := by
    funext a
    simp only [tensor]
    rw [D.only i _ (fun j => (w j).1) (fun j hj => by rw [h j hj]),
        E.only i _ (fun j => (w j).2) (fun j hj => by rw [h j hj])]

theorem tensorM (M : LawOn G V) (N : LawOn G W) (x : ι → V × W)
    (f : (ι → V) → ℝ) (g : (ι → W) → ℝ) :
    moment (tensor M N) Z x (fun w => f (fun i => (w i).1)*g (fun i => (w i).2)) =
      moment M Z (fun i => (x i).1) f * moment N Z (fun i => (x i).2) g := by
  unfold moment marg
  simp only [sum_filter]
  rw [← (unzip ι V W).sum_comp,Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  have e : (∀ i ∈ Z, unzip ι V W (z,w) i = x i) ↔
      (∀ i ∈ Z, z i = (x i).1) ∧ (∀ i ∈ Z, w i = (x i).2) := by
    rw [show unzip ι V W (z,w) = fun k => (z k,w k) from rfl]; simp [Prod.ext_iff,forall_and]
  simp only [e]
  rw [show unzip ι V W (z,w) = fun k => (z k,w k) from rfl]
  split_ifs <;> simp only [Model.joint,tensor,prod_mul_distrib,mul_zero,zero_mul] <;> first | rfl | tauto | ring

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}

def Reads (L : Finset ι) (f : (ι → V) → ℝ) := ∀ w z, (∀ i ∈ L, w i = z i) → f w = f z

theorem Reads.mono {f : (ι → V) → ℝ} (h : Reads L f) (hs : L ⊆ X) :
    Reads X f := fun w z e => h w z fun i hi => e _ (hs hi)

theorem linkExtend (hs : L ⊆ X) (h : Link G L Z i j) : Link G X Z i j := by
  obtain ⟨V,F,E,H,D,f,g,hf,hg,u⟩ := h
  exact ⟨V,F,E,H,{D with
    blank := fun k hk => D.blank k (fun e => hk (hs e))
    only := fun k z w h => D.only k z w (fun j hj => h _ (hs hj))},f,g,hf,hg,u⟩

theorem blankMoment (D : Device G L V) (hm : m ∉ L) (hn : m ∉ Z)
    (f : (ι → V) → ℝ) (hf : Reads L f) (x : ι → V) :
    moment D.law (insert m Z) x f = D.mass (x m) * moment D.law Z x f := by
  let P (w : ι → V) := D.law.joint w * f w
  have cv (w : ι → V) (a : V) :
      D.mass (x m) * P (Function.update w m a) = D.mass a * P (Function.update w m (x m)) := by
    have e (b : V) : P (Function.update w m b) = D.mass b *
        ((∏ k ∈ univ.erase m, D.law.cpt k w (w k)) * f w) := by
      have r (i) (hi : i ∈ L) : Function.update w m b i = w i :=
        Function.update_of_ne (fun e : i = m => hm (e ▸ hi)) _ _
      unfold P Model.joint
      rw [← mul_prod_erase _ _ (mem_univ m),D.blank m hm, Function.update_self, hf _ _ r,mul_assoc]
      congr 2
      exact prod_congr rfl fun k hk => by rw [D.only k _ _ r,Function.update_of_ne (ne_of_mem_erase hk)]
    rw [e,e,mul_left_comm]
  change marg P (insert m Z) x = D.mass (x m) * marg P Z x
  rw [← sum_marg_insert P hn x,mul_sum]
  have e (a : V) : D.mass (x m) * marg P (insert m Z) (Function.update x m a) =
      D.mass a * marg P (insert m Z) x := by
    rw [marg,marg,mul_sum,mul_sum]
    refine sum_nbij' (fun w => Function.update w m (x m)) (fun w => Function.update w m a)
      ?_ ?_ ?_ ?_ ?_
    · intro w hw
      refine mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩
      by_cases hi' : i = m
      · subst i; simp
      rw [Function.update_of_ne hi',(mem_filter.mp hw).2 _ hi,Function.update_of_ne hi']
    · intro w hw
      refine mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩
      by_cases hi' : i = m
      · subst i; simp
      rw [Function.update_of_ne hi',(mem_filter.mp hw).2 _ hi,Function.update_of_ne hi']
    · intro w hw
      have h : w m = a := by simpa using (mem_filter.mp hw).2 m (mem_insert_self _ _)
      rw [Function.update_idem,← h,Function.update_eq_self]
    · intro w hw
      rw [Function.update_idem,← (mem_filter.mp hw).2 m (mem_insert_self _ _),Function.update_eq_self]
    · intro w hw
      have h : w m = a := by simpa using (mem_filter.mp hw).2 m (mem_insert_self _ _)
      simpa only [← h,Function.update_eq_self] using cv w a
  simp only [e,← sum_mul,D.total,one_mul]

def modify (D : Device G L V) (hm : m ∉ L) (hp : G m ⊆ L)
    (f : (ι → V) → ℝ) (hf : Reads (G m) f) (hb : ∀ z, |f z| < 1) :
    Device G (insert m L) V where
  law := {
    cpt := fun i z u => if i = m then D.mass u * (1 + D.read u * f z) else D.law.cpt i z u
    local_ := by
      intro i z w e
      funext u
      by_cases hi : i = m
      · subst i; simp [hf z w e]
      · simp [hi,D.law.local_ i z w e]
    pos := by
      intro i z u
      split
      · have a := abs_lt.mp (show |D.read u * f z| < 1 by
          rw [abs_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (goodRead D u)) (hb z))
        exact mul_pos (D.positive _) (by linarith)
      · exact D.law.pos i z u
    norm := by
      intro i z
      by_cases hi : i = m
      · simp only [hi,ite_true,mul_add,mul_one,← mul_assoc,sum_add_distrib,← sum_mul,D.total,D.balance]
        ring
      · simp only [hi,ite_false]; exact D.law.norm _ _ }
  mass := D.mass
  read := D.read
  sq := D.sq
  positive := D.positive
  total := D.total
  balance := D.balance
  blank := by
    intro i hi z
    have a := not_or.mp (mt mem_insert.mpr hi)
    simp [a.1,D.blank i a.2 z]
  only := by
    intro i z w e
    have h : ∀ j ∈ L, z j = w j := fun j hj => e _ (mem_insert_of_mem hj)
    simp only [D.only i z w h,hf z w (fun j hj => h j (hp hj))]

theorem modifyJoint (D : Device G L V) (hm : m ∉ L) (hp : G m ⊆ L)
    (f : (ι → V) → ℝ) (hf : Reads (G m) f) (hb : ∀ z, |f z| < 1) (w) :
    (modify D hm hp f hf hb).law.joint w = D.law.joint w * (1 + D.read (w m)*f w) := by
  unfold Model.joint
  rw [← mul_prod_erase _ _ (mem_univ m),← mul_prod_erase _ (fun i => D.law.cpt i w (w i)) (mem_univ m)]
  have e : ∀ k ∈ univ.erase m, (modify D hm hp f hf hb).law.cpt k w (w k) =
      D.law.cpt k w (w k) := fun k hk => by simp [modify,ne_of_mem_erase hk]
  rw [prod_congr rfl e,D.blank m hm]
  simp [modify]; ring

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}

variable (D : Device G L V) (hm : m ∉ L) (hp : G m ⊆ L)
    (f : (ι → V) → ℝ) (hf : Reads (G m) f) (hb : ∀ z, |f z| < 1)

theorem modifyAt (hz : m ∉ Z) (k : (ι → V) → ℝ) (hk : Reads L k) (x : ι → V)
    (g : V → ℝ) :
    moment (modify D hm hp f hf hb).law (insert m Z) x (fun w => g (w m)*k w) =
      D.mass (x m) * g (x m) * (moment D.law Z x k +
        D.read (x m) * moment D.law Z x (fun w => f w*k w)) := by
  have hu : Reads L (fun w => f w * k w) :=
    fun w z e => by dsimp only; rw [hf.mono hp w z e,hk w z e]
  rw [mul_comm (D.mass _),mul_assoc,mul_add (D.mass _),mul_left_comm (D.mass _) (D.read _),
    ← blankMoment D hm hz k hk x,← blankMoment D hm hz _ hu x]
  unfold moment marg
  rw [mul_sum,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun w hw => ?_
  dsimp only
  rw [modifyJoint,(mem_filter.mp hw).2 _ (mem_insert_self _ _)]
  ring

theorem modifyFree (hz : m ∉ Z) (k : (ι → V) → ℝ) (hk : Reads L k) (x : ι → V)
    (g : V → ℝ) :
    moment (modify D hm hp f hf hb).law Z x (fun w => g (w m)*k w) =
      (∑ u, D.mass u*g u) * moment D.law Z x k +
      (∑ u, D.mass u*g u*D.read u) * moment D.law Z x (fun w => f w*k w) := by
  have e (u : V) (a : (ι → V) → ℝ) :
      moment D.law Z (Function.update x m u) a = moment D.law Z x a := by
    apply marg_congr
    intro i hi
    exact Function.update_of_ne (show i ≠ m by rintro rfl; contradiction) _ _
  conv_lhs => rw [moment,← sum_marg_insert _ hz]
  rw [sum_mul,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← moment,modifyAt D hm hp f hf hb hz k hk,Function.update_self,e,e]
  ring

theorem freeSimple (hz : m ∉ Z) (k : (ι → V) → ℝ) (hk : Reads L k) (x : ι → V) :
    moment (modify D hm hp f hf hb).law Z x k = moment D.law Z x k ∧
    moment (modify D hm hp f hf hb).law Z x (fun w => D.read (w m)*k w) =
      moment D.law Z x (fun w => f w*k w) := by
  constructor
  · simpa only [mul_one,one_mul,D.balance,D.total,zero_mul,add_zero] using
      modifyFree D hm hp f hf hb hz k hk x (fun _ => 1)
  · simpa only [mul_assoc,D.sq,D.balance,mul_one,D.total,zero_mul,one_mul,zero_add] using
      modifyFree D hm hp f hf hb hz k hk x D.read

theorem atSimple (hz : m ∉ Z) (k : (ι → V) → ℝ) (hk : Reads L k) (x : ι → V) :
    moment (modify D hm hp f hf hb).law (insert m Z) x k =
      D.mass (x m) * (moment D.law Z x k +
        D.read (x m) * moment D.law Z x (fun w => f w*k w)) := by
  simpa only [mul_one,one_mul] using modifyAt D hm hp f hf hb hz k hk x (fun _ => 1)

theorem selfLink (G : Graph ι) (Z L : Finset ι) (hn : m ∉ Z) : Link G L Z m m := by
  let B := base G (∅ : Finset ι)
  refine linkExtend (empty_subset L) ⟨_,inferInstance,inferInstance,inferInstance,
    B,B.read,B.read,goodRead B,goodRead B,fun x => ?_⟩
  have h : moment B.law Z x (fun w => B.read (w m)) = 0 := by
    rw [moment,← sum_marg_insert _ hn]
    have e (u : Fin 2) :
        marg (fun w => B.law.joint w * B.read (w m)) (insert m Z) (Function.update x m u) =
          B.mass u * B.read u * moment B.law Z x (fun _ => 1) := by
      have q := blankMoment B (notMem_empty m) hn (fun _ => 1) (fun _ _ _ => rfl) (Function.update x m u)
      have a : moment B.law Z (Function.update x m u) (fun _ => 1) = moment B.law Z x (fun _ => 1) :=
        marg_congr _ _ (fun i hi => Function.update_of_ne (show i ≠ m by rintro rfl; contradiction) _ _)
      rw [a,Function.update_self] at q
      rw [mul_right_comm,← q,moment,marg,marg,sum_mul]
      exact sum_congr rfl fun w hw => by
        rw [(mem_filter.mp hw).2 m (mem_insert_self _ _),Function.update_self,mul_one]
    simp only [e,← sum_mul,B.balance,zero_mul]
  have hm : moment B.law Z x (fun _ => 1) ≠ 0 := by
    simpa only [moment,mul_one] using massPos B.law Z x
  simp only [delta,B.sq,h,mul_zero,sub_zero]
  exact mul_self_pos.mpr hm

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}

theorem readLocal (hi : i ∈ L) (a : V → ℝ) : Reads L (fun w => a (w i)) :=
  fun _ _ e => congrArg a (e _ hi)

theorem readsMul {a b : (ι → V) → ℝ} (ha : Reads L a) (hb : Reads L b) :
    Reads L (fun w => a w * b w) := fun z w e => congrArg₂ (· * ·) (ha z w e) (hb z w e)

theorem readsOne : Reads L (fun _ : ι → V => 1) := fun _ _ _ => rfl

theorem propagate (hm : m ∉ L) (hz : m ∉ Z) (hp : G m ⊆ L) (hi : i ∈ L) (hq : q ∈ G m)
    (h : Link G L Z q i) : Link G (insert m L) Z m i := by
  obtain ⟨V,F,E,H,D,f,g,hf,hg,u⟩ := h
  let k (w : ι → V) := f (w q) / 2
  have kr : Reads (G m) k := fun z w e => by simp [k,e q hq]
  have kb (w) : |k w| < 1 := by
    simp only [k,abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [hf (w q)]
  let R := modify D hm hp k kr kb
  refine ⟨V,F,E,H,R,D.read,g,goodRead D,hg,fun x => ?_⟩
  obtain ⟨e1,e2⟩ := freeSimple D hm hp k kr kb hz _ (readsOne) x
  obtain ⟨e3,e4⟩ := freeSimple D hm hp k kr kb hz _ (readLocal hi g) x
  simp only [mul_one] at e2
  have h1 : moment D.law Z x k = moment D.law Z x (fun w => f (w q)) / 2 := by
    unfold moment marg k
    rw [sum_div]; exact sum_congr rfl fun _ _ => by dsimp; ring
  have h2 : moment D.law Z x (fun w => k w * g (w i)) =
      moment D.law Z x (fun w => f (w q)*g (w i)) / 2 := by
    unfold moment marg k
    rw [sum_div]; exact sum_congr rfl fun _ _ => by dsimp; ring
  rw [delta,e4,e1,e2,e3,h1,h2]
  have a := u x
  unfold delta at a
  linarith only [a]

theorem subtractM (D : Device G L V) (E : Device G L W) (f a : (ι → V) → ℝ)
    (g b : (ι → W) → ℝ) (x : ι → V × W) :
    let l := fun i => (x i).1
    let r := fun i => (x i).2
    moment (dual D E).law Z x (fun w =>
      ((f (fun i => (w i).1)-g (fun i => (w i).2))/4) *
        (a (fun i => (w i).1)*b (fun i => (w i).2))) =
      (moment D.law Z l (fun w => f w*a w) * moment E.law Z r b -
       moment D.law Z l a * moment E.law Z r (fun w => g w*b w))/4 := by
  dsimp only
  rw [← tensorM,← tensorM]
  unfold moment marg
  rw [← sum_sub_distrib,sum_div]
  refine sum_congr rfl fun w _ => ?_
  simp only [dual]
  ring

noncomputable def opp (f : V → ℝ) (g : W → ℝ) (p q : ι) (w : ι → V × W) : ℝ :=
  (f (w p).1 - g (w q).2)/4

theorem oppLocal (f : V → ℝ) (g : W → ℝ) (hp : p ∈ G m) (hq : q ∈ G m) :
    Reads (G m) (opp f g p q) := fun z w e => by simp [opp,e _ hp,e _ hq]

theorem oppBound {f : V → ℝ} {g : W → ℝ} (hf : Good f) (hg : Good g)
    (w : ι → V × W) : |opp f g p q w| < 1 := by
  unfold opp
  rw [abs_lt]
  constructor <;> linarith [abs_le.mp (hf (w p).1),abs_le.mp (hg (w q).2)]

theorem oppMoment (D : Device G L V) (E : Device G L W) (hm : m ∉ L)
    (hz : m ∉ Z) (hp : G m ⊆ L) (pp : p ∈ G m) (pq : q ∈ G m)
    {f : V → ℝ} {g : W → ℝ} (hf : Good f) (hg : Good g)
    (a : (ι → V) → ℝ) (b : (ι → W) → ℝ) (ha : Reads L a) (hb : Reads L b)
    (x : ι → V × W) :
    let l := fun i => (x i).1
    let r := fun i => (x i).2
    let T := modify (dual D E) hm hp _ (oppLocal f g pp pq) (oppBound hf hg)
    moment T.law (insert m Z) x (fun w => a (fun i => (w i).1)*b (fun i => (w i).2)) =
      (dual D E).mass (x m) * (moment D.law Z l a * moment E.law Z r b +
      (dual D E).read (x m) * ((moment D.law Z l (fun w => f (w p)*a w) * moment E.law Z r b -
       moment D.law Z l a * moment E.law Z r (fun w => g (w q)*b w))/4)) := by
  dsimp only
  have e : Reads L (fun w : ι → V × W => a (fun i => (w i).1)*b (fun i => (w i).2)) :=
    fun z w h => congrArg₂ (· * ·) (ha _ _ (fun i hi => by rw [h i hi]))
      (hb _ _ (fun i hi => by rw [h i hi]))
  rw [atSimple _ _ _ _ _ _ hz _ e x,← subtractM D E (fun w => f (w p)) a (fun w => g (w q)) b x]
  exact congrArg (fun u => (dual D E).mass (x m) * (u + _)) (tensorM D.law E.law x a b)

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}

theorem posCross {a b c d e f g h u v : ℝ} (hs : v*v = 1) (hu : 0 < u)
    (h1 : 0 < a*d-c*b) (h2 : 0 < e*h-g*f) :
    0 < u * (b*f + v*((a*f-b*e)/4)) * (u*(d*h+v*((c*h-d*g)/4))) -
      u * (b*h + v*((a*h-b*g)/4)) * (u*(d*f+v*((c*f-d*e)/4))) := by
  have l : 0 < (v*v)*u*u*(a*d-c*b)*(e*h-g*f)/16 := by
    rw [hs]
    exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos one_pos hu) hu) h1) h2) (by norm_num)
  convert l using 1
  ring

set_option maxHeartbeats 150000 in
theorem collide (hm : m ∉ L) (hz : m ∉ Z) (hp : G m ⊆ L) (pp : p ∈ G m)
    (pq : q ∈ G m) (hi : i ∈ L) (hj : j ∈ L)
    (h1 : Link G L Z p i) (h2 : Link G L Z q j) : Link G (insert m L) (insert m Z) i j := by
  obtain ⟨V,F,DV,H,D,f,a,hf,ha,u⟩ := h1
  obtain ⟨W,E,DW,I,K,g,b,hg,hb,w⟩ := h2
  let T := modify (dual D K) hm hp _ (oppLocal f g pp pq) (oppBound hf hg)
  refine ⟨V × W,inferInstance,inferInstance,inferInstance,T,fun x => a x.1,fun x => b x.2,
    fun x => ha _,fun x => hb _,fun x => ?_⟩
  have e := oppMoment D K hm hz hp pp pq hf hg
  have e1 := e _ _ (readLocal hi a) (readLocal hj b) x
  have e2 := e _ _ (readLocal hi a) readsOne x
  have e3 := e _ _ readsOne (readLocal hj b) x
  have e4 := e _ _ readsOne readsOne x
  simp only [one_mul,mul_one] at e1 e2 e3 e4
  dsimp only [delta,T]
  rw [e1,e4,e2,e3]
  exact posCross ((dual D K).sq (x m)) ((dual D K).positive (x m)) (u (fun i => (x i).1)) (w (fun i => (x i).2))

theorem retain (hm : m ∉ L) (hz : m ∉ Z) (hi : i ∈ L) (hj : j ∈ L)
    (h : Link G L Z i j) : Link G (insert m L) (insert m Z) i j := by
  obtain ⟨V,F,E,H,D,f,g,hf,hg,u⟩ := h
  apply linkExtend (subset_insert _ _)
  refine ⟨V,F,E,H,D,f,g,hf,hg,fun x => ?_⟩
  have e := blankMoment D hm hz
  rw [delta,e _ (readsMul (readLocal hi f) (readLocal hj g)),e _ readsOne,
    e _ (readLocal hi f),e _ (readLocal hj g)]
  convert mul_pos (mul_pos (D.positive (x m)) (D.positive (x m))) (u x) using 1
  unfold delta
  ring

def Apart (G : Graph ι) (L X Y Z : Finset ι) :=
  ∀ i ∈ X, ∀ j ∈ Y, ¬ Link G L Z i j

theorem turnApart (h : Apart G L X Y Z) : Apart G L Y X Z :=
  fun i hi j hj u => h _ hj _ hi (reverse u)

theorem eraseLeft (ht : Tip G L m) (hy : Y ⊆ L) (hm : m ∈ X) (hz : m ∉ Z)
    (h : Apart G L X Y Z) :
    m ∉ Y ∧ Apart G (L.erase m) (X.erase m ∪ G m) (Y.erase m) (Z.erase m) := by
  have hs : G m ⊆ L.erase m := fun _ e => mem_erase.mpr
    ⟨by rintro rfl; exact ht.last _ ht.mem e,ht.closed _ ht.mem e⟩
  rw [erase_eq_of_notMem hz]
  refine ⟨fun e => h m hm m e (selfLink G _ _ hz),?_⟩
  intro i hi j hj e
  have hyj := mem_of_mem_erase hj
  rcases mem_union.mp hi with hi|hi
  · exact h _ (mem_of_mem_erase hi) _ hyj (linkExtend (erase_subset _ _) e)
  · apply h m hm j hyj
    simpa only [insert_erase ht.mem] using propagate (notMem_erase m L) hz hs
      (mem_erase.mpr ⟨ne_of_mem_erase hj,hy hyj⟩) hi e

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}

theorem lower (ht : Tip G L m) (hx : X ⊆ L) (hy : Y ⊆ L) (hs : m ∈ X ∪ Y ∪ Z)
    (h : Apart G L X Y Z) :
    ((m ∉ Y ∨ m ∈ Z) ∧ Apart G (L.erase m) (X.erase m ∪ G m) (Y.erase m) (Z.erase m)) ∨
    ((m ∉ X ∨ m ∈ Z) ∧ Apart G (L.erase m) (Y.erase m ∪ G m) (X.erase m) (Z.erase m)) := by
  by_cases hz : m ∈ Z
  · have hs : G m ⊆ L.erase m := fun _ e => mem_erase.mpr
      ⟨by rintro rfl; exact ht.last _ ht.mem e,ht.closed _ ht.mem e⟩
    have hxy : Apart G (L.erase m) (X.erase m) (Y.erase m) (Z.erase m) := by
      intro i hi j hj e
      apply h i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)
      simpa only [insert_erase ht.mem,insert_erase hz] using
        retain (notMem_erase m L) (notMem_erase m Z) (erase_subset_erase m hx hi)
          (erase_subset_erase m hy hj) e
    by_cases hp : Apart G (L.erase m) (G m) (Y.erase m) (Z.erase m)
    · exact .inl ⟨.inr hz,fun i hi => (mem_union.mp hi).elim (hxy i) (hp i)⟩
    unfold Apart at hp
    push Not at hp
    obtain ⟨p,pp,j,hj,u⟩ := hp
    refine .inr ⟨.inr hz,?_⟩
    intro q hq i hi w
    rcases mem_union.mp hq with hq|hq
    · exact turnApart hxy _ hq _ hi w
    apply h _ (mem_of_mem_erase hi) _ (mem_of_mem_erase hj)
    simpa only [insert_erase ht.mem,insert_erase hz] using
      collide (notMem_erase m L) (notMem_erase m Z) hs hq pp
        (erase_subset_erase m hx hi) (erase_subset_erase m hy hj) w u
  rcases mem_union.mp ((mem_union.mp hs).resolve_right hz) with e|e
  · obtain ⟨a,b⟩ := eraseLeft ht hy e hz h
    exact .inl ⟨.inl a,b⟩
  · obtain ⟨a,b⟩ := eraseLeft ht hx e hz (turnApart h)
    exact .inr ⟨.inl a,b⟩

theorem color (hg : Acyclic G) (hL : L = ancestors G (X ∪ Y ∪ Z))
    (h : Apart G L X Y Z) : Painting G L X Y Z := by
  induction L using Finset.strongInduction generalizing X Y Z with
  | H L ih =>
    have hu : X ∪ Y ∪ Z ⊆ L := hL.symm ▸ ancSelf G _
    have hx : X ⊆ L := fun _ hi => hu (mem_union_left _ (mem_union_left _ hi))
    have hy : Y ⊆ L := fun _ hi => hu (mem_union_left _ (mem_union_right _ hi))
    have hz : Z ⊆ L := subset_union_right.trans hu
    obtain ⟨r,hr⟩ := hg
    by_cases he : L.Nonempty
    · obtain ⟨m,hm,hmax⟩ := L.exists_max_image r he
      have ht : Tip G L m := ⟨hm,fun i hi => by rw [hL] at hi ⊢; exact paClosed G _ hi,
        fun i hi hj => (not_lt_of_ge (hmax _ hi)) (hr i m hj)⟩
      obtain ⟨hs,e⟩ := ancShrink hL ht
      rcases lower ht hx hy hs h with ⟨hn,h'⟩|⟨hn,h'⟩
      · refine grow ht hn (ih _ (erase_ssubset hm) ?_ h')
        rw [e]; congr 1; ext; simp; tauto
      · refine mirror (grow ht hn (ih _ (erase_ssubset hm) ?_ h'))
        rw [e]; congr 1; ext; simp; tauto
    · exact ⟨fun _ => True,fun _ _ _ => trivial,fun i hi => (he ⟨i,hy hi⟩).elim,
        fun k hk => (he ⟨k,hk⟩).elim⟩


/-- A single strictly positive model witnesses dependence with the same
strict sign in every stratum of the conditioning variables. -/
theorem uniformWitness (hg : Acyclic G) (h : ¬ DSep G X Y Z) :
    ∃ i ∈ X, ∃ j ∈ Y, Link G (ancestors G (X ∪ Y ∪ Z)) Z i j := by
  by_contra! hn
  have e := color hg (X := X) (Y := Y) (Z := Z) rfl hn
  exact h ⟨paintedSep e,paintedSep (by rw [union_comm Y X]; exact mirror e)⟩

theorem singleton (hg : Acyclic G) (h : ¬ DSep G {i} {j} Z) :
    Link G (ancestors G ({i} ∪ {j} ∪ Z)) Z i j := by
  simpa only [mem_singleton,exists_eq_left] using uniformWitness hg h

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}
theorem oneMoment (M : LawOn G V) (Z : Finset ι) (x : ι → V) :
    moment M Z x (fun _ => 1) = marg M.joint Z x := by simp [moment]

theorem pos (M : LawOn G V) (Z : Finset ι) (x : ι → V) :
    0 < marg M.joint Z x :=
  marg_pos (fun w => (prod_pos fun i _ => M.pos i w (w i)).le) Z (prod_pos fun i _ => M.pos i x (x i))

end Signed
end Adjustment
namespace Relay

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {A B : Finset ι} {t v y : ι}

variable {U : ι → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]

def changeSpace (e : ∀ i, V i ≃ U i) : (∀ i, V i) ≃ (∀ i, U i) where
  toFun x i := e i (x i)
  invFun z i := (e i).symm (z i)
  left_inv := by intro x; funext i; simp
  right_inv := by intro x; funext i; simp

def convertModel (M : Model G V) (e : ∀ i, V i ≃ U i) : Model G U where
  cpt i z u := M.cpt i ((changeSpace e).symm z) ((e i).symm u)
  local_ i z w h := by
    funext a
    rw [M.local_ i ((changeSpace e).symm z) ((changeSpace e).symm w)
      (fun j hj => congrArg (e j).symm (h j hj))]
  pos i z u := M.pos _ _ _
  norm i z := ((e i).symm.sum_comp (M.cpt i ((changeSpace e).symm z))).trans (M.norm _ _)

end Relay
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y i a : Fin n} {A B S J Z H : Finset (Fin n)}
variable {card : Fin n → ℕ}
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
    fun _ hi _ hj => paClosed _ _ hi hj
  have sub := ancSelf G A
  unfold Model.joint
  rw [e, ancestral hG K hK hn hc _ sub, ancestral hG M.cpt M.local_ M.norm hc _ sub]
  exact sum_congr rfl (fun z _ => prod_congr rfl (fun i hi =>
    ite_eq_right (show i ≠ a from fun e => h (e ▸ hi))))

theorem do_sink (hG : Acyclic G) (M : Model G (fun _ => Fin m))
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

theorem enough_mass (n : ℕ) :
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
theorem marginal_lt_of_outside {n : ℕ} {card : Fin n → ℕ}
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

theorem cond_large_of_two_points {n : ℕ} {card : Fin n → ℕ}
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

theorem fair_copy (G : Graph (Fin n)) (a : Fin n) :
    ∃ (M : Model G (fun _ => Fin 2)) (x : Fin 2 → Vec n 2),
      (∀ i, Reaches G a i → x 0 i ≠ x 1 i) ∧
      (∀ z v, M.cpt a z v = 1/2) ∧ ∀ b, (15 / 32 : ℝ) < M.joint (x b) := by
  classical
  let U := fun i => Reaches G a i
  have step (i : Fin n) (hi : U i ∧ i ≠ a) : ∃ p ∈ G i, U p := by
    rcases hi.1.cases_tail with h | ⟨p, hp, he⟩
    · exact (hi.2 h).elim
    exact ⟨p, he, hp⟩
  let x (b : Fin 2) (i : Fin n) := if U i then b else 0
  let prediction (i : Fin n) (z : Vec n 2) :=
    if hi : U i ∧ i ≠ a then z (step i hi).choose else 0
  obtain ⟨q,hq,hq1,hlarge⟩ := enough_mass n
  let M : Model G (fun _ => Fin 2) := {
    cpt := fun i z v => if i = a then 1/2 else (if v = prediction i z then q else 0) + (1-q)/2
    local_ := by
      intro i z w e
      have h : prediction i z = prediction i w := by
        unfold prediction
        split
        next hi => exact e _ (step _ hi).choose_spec.1
        · rfl
      rw [h]
    pos := by intros; split_ifs <;> linarith
    norm := by
      intro i z
      by_cases h : i = a
      · norm_num [h]
      simp only [ite_eq_right h]
      rw [sum_add_distrib]
      simp
      ring
  }
  refine ⟨M,x,fun i hi => by simp [x,show U i from hi],by intros; simp [M],?_⟩
  intro b
  have hi : M.cpt a (x b) (x b a) = 1 / 2 := by simp [M]
  rw [Model.joint,← mul_prod_erase _ _ (mem_univ a),hi,erase_eq]
  rw [show (15 / 32 : ℝ) = 1 / 2 * (15/16) by norm_num]
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  apply (hlarge (univ \ {a} : Finset (Fin n)).card
    (by simpa using card_le_univ (univ \ {a} : Finset (Fin n)))).trans_le
  rw [← prod_const]
  refine prod_le_prod₀ (fun _ _ => hq.le) fun i hi => ?_
  have ne : i ≠ a := by simpa using hi
  have e : prediction i (x b) = x b i := by
    by_cases h : U i
    · simp [prediction,x,h,ne,(step i ⟨h,ne⟩).choose_spec.2]
    simp [prediction,x,h]
  simp only [M,ite_eq_right ne,e,ite_true]
  linarith

end
section
variable {n m : ℕ} {G : Graph (Fin n)} {t a : Fin n} {A B : Finset (Fin n)}

noncomputable def predict (M : Net G m) (A B : Finset (Fin n)) (t : Fin n) (x : Vec n m) :=
    ∑ w ∈ off A x, cond M.joint A B w * cond M.joint {t} A w

theorem predict_sum (M : Net G m) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (x : Vec n m) :
    ∑ v, predict M A B t (Function.update x t v) = 1 := by
  simp only [predict,offUpdate ta,condEq M.joint (show t ∉ A ∪ B by simp [ta,tb])]
  rw [sum_comm]
  simp only [← mul_sum,sum_cond_one M.joint ta _ (positive_margin M _ _),mul_one,weights_one M ab]

theorem cell_predict {J : Graph (Fin n)} (M : Net G m) (h : Active J A B B t) (d : Fin m) (x : Vec n m) :
    cell M A B (insert t B) t d x =
      marg M.joint (insert t B) (Function.update x t d) * predict M A B t x := by
  rw [cell_eq M h,predict,mul_sum]
  refine sum_congr rfl fun w hw => ?_
  have e : ∀ i ∈ insert t B, Function.update w t d i = Function.update x t d i := by
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · simp
    have ne := ne_of_mem_of_not_mem hi h.tb
    rw [Function.update_of_ne ne,Function.update_of_ne ne,off_eq hw i (disjoint_right.mp h.ab hi)]
  rw [route,show B \ B = ∅ by simp,off_empty,sum_singleton,union_comm B {t},singleton_union,
    marg_congr M.joint _ e,condEq _ (show t ∉ A ∪ B by simp [h.ta,h.tb])]
  ring

theorem predict_eq {J : Graph (Fin n)} (M : Net G m) (h : Active J A B B t)
    (st : Stable G A B (insert t B) t t)
    (x : Vec n m) (p : Fin m → ℝ) (hp : ∑ i, p i = 1)
    (k : ℝ) (hk : 0 < k)
    (e : ∀ v, let z := Function.update x t v
              marg M.joint (insert t B) z = marg (M.doJoint {t} z) (insert t B) z * (p v * k)) :
    predict M A B t x = p (x t) := by
  let S := insert t B
  let q := predict M A B t
  let D (z) := marg (M.doJoint {t} z) S z
  let C := marg M.joint S (Function.update x t (x t))
  have ee (v) : ratio M A B S t t (x t) (Function.update x t v) * (p v * k) =
      C * q (Function.update x t v) := by
    let z := Function.update x t v
    have eq : D z * (p v * k) = marg M.joint S z := (e v).symm
    unfold ratio
    rw [mul_assoc,div_mul_eq_mul_div,eq,div_self (massPos _ _ _),mul_one,
      cell_predict M h,Function.update_idem]
  have step (v) : q x * p v = q (Function.update x t v) * p (x t) := by
    apply mul_left_cancel₀ (show C ≠ 0 from massPos _ _ _)
    rw [← mul_assoc,← mul_assoc]
    have ex := ee (x t)
    rw [Function.update_eq_self] at ex
    rw [← ex,← ee v,st m M (x t) x (Function.update x t v) (fun i hi => Function.update_of_ne hi _ _)]
    ring
  have r := sum_congr (s₁ := univ) rfl (fun i _ => step i)
  rw [← mul_sum,hp,mul_one,← sum_mul,show (∑ v, q (Function.update x t v)) = 1 from
    predict_sum M h.ta h.tb h.ab x,one_mul] at r
  exact r
end
section
variable {n m : ℕ} {G G₀ : Graph (Fin n)} {t y i a : Fin n} {A B S J Z H : Finset (Fin n)}

theorem predict_sink (hg : Acyclic G) (h : Active G₀ A B B t)
    (nt : t ∉ ancestors G B) (st : Stable G A B (insert t B) t t)
    (M : Net G m) (x : Vec n m) :
    predict M A B t x = cond M.joint {t} B x := by
  have eq := predict_eq M h st x (fun i => cond M.joint {t} B (Function.update x t i))
    (sum_cond_one M.joint h.tb x (positive_margin M _ _)) 1 zero_lt_one (by
      intro v
      dsimp only
      rw [do_sink hg M (by rwa [erase_insert h.tb]),erase_insert h.tb,cond,singleton_union,
         mul_one,mul_div_cancel₀ _ (massPos _ _ _)])
  rwa [Function.update_eq_self] at eq

theorem factorMass (hg : Acyclic G) (ab : Disjoint A B)
    (nt : t ∉ ancestors G A)
    (u : Active G₀ B A A t ∧ Stable G B A (insert t A) t t) (M : Net G m) (x : Vec n m) :
    (∑ z ∈ off B x, cond M.joint A B z * marg M.joint (insert t B) z) =
    marg M.joint (insert t A) x := by
  have eq := congrArg (· * marg M.joint A x) (predict_sink hg u.1 nt u.2 M x)
  rw [predict,sum_mul] at eq
  simp only [cond,singleton_union,div_mul_cancel₀ _ (massPos M _ _)] at eq
  refine Eq.trans ?_ eq
  refine sum_congr rfl fun z hz => ?_
  have e := marg_congr M.joint A (fixed_off ab.symm hz)
  rw [cond,union_comm A B,← e, mul_right_comm,div_mul_cancel₀ _ (massPos _ _ _)]
  ring

open Adjustment.Signed
variable {V : Type} [Fintype V] [DecidableEq V]

theorem generalMass (hg : Acyclic G) (ab : Disjoint A B)
    (nt : t ∉ ancestors G A)
    (u : Active G₀ B A A t ∧ Stable G B A (insert t A) t t) (M : LawOn G V) (x : Fin n → V) :
    (∑ z ∈ off B x, cond M.joint A B z * marg M.joint (insert t B) z) =
    marg M.joint (insert t A) x := by
  let e := fun _ : Fin n => Fintype.equivFin V
  let N := Relay.convertModel M e
  let E := Relay.changeSpace e
  have eq (z w : Fin n → V) (i) : E z i = E w i ↔ z i = w i := (e i).injective.eq_iff
  have ct (z : Fin n → V) (i) : N.cpt i (E z) (E z i) = M.cpt i z (z i) := by
    change M.cpt i (E.symm (E z)) ((e i).symm (e i (z i))) = _
    simp
  have hm (S : Finset (Fin n)) (w) : marg M.joint S w = marg N.joint S (E w) := by
    have h (z) : N.joint (E z) = M.joint z := prod_congr rfl fun i _ => ct z i
    rw [marg,marg,sum_filter,sum_filter,← E.sum_comp]
    exact sum_congr rfl fun z _ => by simp only [eq,h]; split_ifs <;> rfl
  rw [hm,← factorMass hg ab nt u,off,off,sum_filter,sum_filter,← E.sum_comp]
  exact sum_congr rfl fun z _ => by simp only [eq,cond,hm]

theorem agreeOff {ι : Type} [Fintype ι] [DecidableEq ι] {S : Finset ι} {z w : ι → V}
    (h : w ∈ off S z) : ∀ i ∉ S, w i = z i := (mem_filter.mp h).2

theorem weigh {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι} (M : LawOn G V) (f : (ι → V) → ℝ) (S : Finset ι)
    (hf : ∀ w z, (∀ i ∈ S, w i = z i) → f w = f z) (x) :
    marg (fun w => M.joint w * f w) S x = marg M.joint S x * f x := by
  rw [marg,marg,sum_mul]
  exact sum_congr rfl fun w hw => by rw [hf w x (mem_filter.mp hw).2]

theorem allMass (P : (Fin n → V) → ℝ) (S : Finset (Fin n)) (x) :
    ∑ z ∈ off S x, marg P S z = marg P ∅ x := by
  simpa only [union_empty] using sumMargSet P (A := ∅) (B := S) (by simp) x

theorem screen (hg : Acyclic G) (ab : Disjoint A B) (ta : t ∉ A) (tb : t ∉ B)
    (nt : t ∉ ancestors G A)
    (u : Active G₀ B A A t ∧ Stable G B A (insert t A) t t) : DSep G A {t} B := by
  by_contra hn
  obtain ⟨i,hi,j,hj,link⟩ := uniformWitness hg hn
  obtain rfl := mem_singleton.mp hj
  obtain ⟨V,F,E,W,D,f,g,_,_,good⟩ := link
  let M := D.law
  let x : Fin n → V := fun _ => Classical.choice W
  let R (w : Fin n → V) := M.joint w * (f (w i) * g (w j))
  let P (w : Fin n → V) := M.joint w * f (w i)
  let Q (w : Fin n → V) := M.joint w * g (w j)
  let J (w : Fin n → V) := marg P (A ∪ B) w / marg M.joint B w * marg Q (insert j B) w
  have b1 : Disjoint {j} B := disjoint_singleton_left.mpr tb
  have b2 : Disjoint (insert j A) B := disjoint_insert_left.mpr ⟨tb,ab⟩
  have a1 : Disjoint A {j} := disjoint_singleton_right.mpr ta
  have q : marg R ∅ x = ∑ w ∈ off ((insert j A) ∪ B) x, J w := by
    rw [← allMass R (insert j A) x,splitSum b2]
    refine sum_congr rfl fun z _ => ?_
    have r : marg R (insert j A) z = marg M.joint (insert j A) z * (f (z i) * g (z j)) :=
      weigh M (fun w => f (w i) * g (w j)) _ (by
        intro w v e; rw [e i (mem_insert_of_mem hi),e j (mem_insert_self _ _)]) z
    rw [r,← generalMass hg ab nt u,sum_mul]
    refine sum_congr rfl fun w hw => ?_
    have pf : marg P (A ∪ B) w = marg M.joint (A ∪ B) w * f (w i) :=
      weigh M (fun v => f (v i)) _ (by intro v d e; rw [e i (mem_union_left _ hi)]) w
    have qg : marg Q (insert j B) w = marg M.joint (insert j B) w * g (w j) :=
      weigh M (fun v => g (v j)) _ (by intro v d e; rw [e j (mem_insert_self _ _)]) w
    unfold J
    rw [pf,qg,agreeOff hw i (disjoint_left.mp ab hi),agreeOff hw j tb,cond]
    ring
  have te : insert j A ∪ B = B ∪ (A ∪ {j}) := by rw [union_comm A, singleton_union, union_comm B]
  rw [te,splitSum (show Disjoint B (A ∪ {j}) from disjoint_union_right.mpr ⟨ab.symm,b1.symm⟩),
    ← allMass R B x] at q
  apply (ne_of_gt _ q)
  apply sum_lt_sum_of_nonempty ⟨x,by simp [off]⟩
  intro z _
  rw [splitSum a1]
  have inner (w) : (∑ v ∈ off {j} w, J v) =
      marg P (A ∪ B) w / marg M.joint B w * marg Q B w := by
    rw [← sumMargSet Q b1 w, mul_sum,singleton_union]
    refine sum_congr rfl fun v hv => ?_
    have e := agreeOff hv
    unfold J
    rw [marg_congr P _ (z := v) (z' := w) (fun k hk => e k
      (disjoint_left.mp (disjoint_union_left.mpr ⟨a1,b1.symm⟩) hk)),
      marg_congr M.joint B (z := v) (z' := w) (fun k hk => e k (disjoint_left.mp b1.symm hk))]
  have outer : (∑ w ∈ off A z, ∑ v ∈ off {j} w, J v) =
      marg P B z / marg M.joint B z * marg Q B z := by
    rw [← sumMargSet P ab z,sum_div,sum_mul]
    refine sum_congr rfl fun w hw => ?_
    have e : ∀ k ∈ B, w k = z k := fun k hk => agreeOff hw k (disjoint_left.mp ab.symm hk)
    rw [inner,marg_congr M.joint B e,marg_congr Q B e]
  rw [outer,div_mul_eq_mul_div,div_lt_iff₀ (Adjustment.Signed.pos M _ _)]
  have d := good z
  rw [delta,oneMoment,sub_pos] at d
  exact d

end
section
variable {n m : ℕ} {G : Graph (Fin n)} {t i a : Fin n} {A B S : Finset (Fin n)}

theorem random_eq (N : Net G 2) (fair : ∀ z v, N.cpt t z v = 1/2)
    (x : Vec n 2) (S : Finset (Fin n)) :
    marg N.joint (insert t S) x =
      marg (N.doJoint {t} x) (insert t S) x * (1/2) := by
  rw [marg_eq_agree,marg_eq_agree,sum_mul]
  refine sum_congr rfl fun w hw => ?_
  have e := mem_agree.mp hw _ (mem_insert_self _ _)
  rw [Model.doJoint,ite_eq_left (by simpa using e),← erase_eq,Model.joint,
    ← mul_prod_erase univ _ (mem_univ t),fair,mul_comm]

theorem noAncestorA (hg : Acyclic G) (h : Active G A B B t)
    (st : Stable G A B (insert t B) t t) (ht : t ∈ ancestors G B) :
    t ∉ ancestors G A := by
  intro ht'
  obtain ⟨a,ha,pa⟩ := anc_iff_reaches.mp ht'
  obtain ⟨b,hb,pb⟩ := anc_iff_reaches.mp ht
  obtain ⟨M,x,d,fair,big⟩ := fair_copy G t
  have hn : ∑ w, M.joint w = 1 := by
    rw [← M.doJoint_empty (x 0),M.sum_doJoint hg]
  have pos (w) := (joint_pos M w).le
  have ha' := cond_large_of_two_points M.joint pos hn A B _ _ (big 1) (big 0)
    (fun e => d b pb (e b hb))
  have ht' := cond_large_of_two_points M.joint pos hn {t} A _ _ (big 1) (big 0)
    (fun e => d a pa (e a ha))
  have eq : predict M A B t (x 1) = 1/2 := predict_eq M h st (x 1) (fun _ => 1/2)
    (by norm_num) 1 zero_lt_one (by intro v; rw [mul_one]; exact random_eq M fair _ B)
  have lo : (3/4:ℝ)*(3/4) < predict M A B t (x 1) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left ht' (by norm_num))
      ((mul_le_mul_of_nonneg_right ha'.le (condPos _ _ _ _).le).trans
        (single_le_sum (f := fun z => cond M.joint A B z * cond M.joint {t} A z)
          (fun _ _ => mul_nonneg (condPos _ _ _ _).le (condPos _ _ _ _).le)
          (show x 1 ∈ off A (x 1) by simp [off])))
  rw [eq] at lo
  norm_num at lo

-- Auxiliary observations respond to the first treatment coordinate.
noncomputable def signal (N : Net G 2) (t : Fin n) (v : Fin 2) (z : Vec n 2) :=
  ∏ i, N.cpt i (Function.update z t v) (z i)

theorem signal_eq (N : Net G 2) (fair : ∀ z v, N.cpt t z v = 1/2)
    (v : Fin 2) (z : Vec n 2) :
    signal N t v z = N.joint (Function.update z t v) := by
  rw [signal,Model.joint,← mul_prod_erase univ _ (mem_univ t),
    ← mul_prod_erase univ (fun i => N.cpt i (Function.update z t v) (Function.update z t v i))
      (mem_univ t),fair,fair]
  congr 1
  exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]

noncomputable def readout (N : Net G 2) (t : Fin n) (S : Finset (Fin n))
    (v : Fin 2) (z : Vec n 2) :=
  marg N.joint (insert t S) (Function.update z t v)

theorem signal_marg (N : Net G 2) (fair : ∀ z v, N.cpt t z v = 1/2)
    (S : Finset (Fin n)) (v : Fin 2) (x : Vec n 2) :
    marg (signal N t v) (insert t S) x = readout N t S v x := by
  have sum (f : Vec n 2 → ℝ) (z) :
      marg f (insert t S) z = ∑ w ∈ off (insert t S)ᶜ z, f w := by simp only [off,marg,mem_compl,not_not]
  rw [readout,sum,sum,offUpdate (by simp : t ∉ (insert t S)ᶜ)]
  exact sum_congr rfl fun z _ => signal_eq N fair v z

theorem informative (hg : Acyclic G) (tb : t ∉ B) (ht : t ∈ ancestors G B) :
    ∃ (N : Net G 2) (z : Vec n 2), (∀ x v, N.cpt t x v = 1/2) ∧
      readout N t B 0 z ≠ readout N t B 1 z := by
  obtain ⟨b,hb,pb⟩ := anc_iff_reaches.mp ht
  obtain ⟨M,x,d,fair,big⟩ := fair_copy G t
  refine ⟨M,x 1,fair,?_⟩
  have hn : ∑ w, M.joint w = 1 := by
    rw [← M.doJoint_empty (x 0),M.sum_doJoint hg]
  have hi := cond_large_of_two_points M.joint (fun w => (joint_pos M w).le)
    hn {t} B _ _ (big 1) (big 0) (fun e => d b pb (e b hb))
  intro eq
  have g (v) : readout M t B v (x 1) = readout M t B 0 (x 1) := by
    rcases (show v = 0 ∨ v = 1 by omega) with rfl|rfl
    · rfl
    exact eq.symm
  have e : marg M.joint B (x 1) = ∑ v, readout M t B v (x 1) :=
    (sum_marg_insert M.joint tb (x 1)).symm
  have q := g (x 1 t)
  rw [readout,Function.update_eq_self] at q
  rw [cond,singleton_union,lt_div_iff₀ (positive_margin M _ _),q,e,Fin.sum_univ_two,eq] at hi
  have hp : 0 < readout M t B 1 (x 1) := positive_margin _ _ _
  linarith
end
section
variable {n : ℕ} {G : Graph (Fin n)} {t : Fin n} {A B S : Finset (Fin n)}

abbrev Duo (n : ℕ) := Fin n → Zip 2 2

noncomputable def coupled (M N : Net G 2) (t : Fin n) :
    Net G (Fintype.card (Fin 2 × Fin 2)) where
  cpt i z v := M.cpt i (fstV z) ((zipVal 2 2).symm v).1 *
    N.cpt i (Function.update (sndV z) t (fstV z t)) ((zipVal 2 2).symm v).2
  local_ := by
    intro i z w h
    have e (j) (hj : j ∈ G i) : fstV z j = fstV w j := by simp [fstV,h j hj]
    have d (j) (hj : j ∈ G i) :
        Function.update (sndV z) t (fstV z t) j = Function.update (sndV w) t (fstV w t) j := by
      by_cases q : j = t
      · subst j; simp [e t hj]
      simp [Function.update_of_ne q,sndV,h j hj]
    rw [M.local_ _ _ _ e,N.local_ _ _ _ d]
  pos := fun _ _ _ => mul_pos (M.pos _ _ _) (N.pos _ _ _)
  norm := by
    intro i z
    rw [zipOne, M.norm,N.norm,one_mul]

theorem jointC (M N : Net G 2) (t : Fin n) (x : Duo n) :
    (coupled M N t).joint x = M.joint (fstV x) * signal N t (fstV x t) (sndV x) := by
  simp only [Model.joint,coupled,signal,prod_mul_distrib,fstV,sndV]

theorem marginC (M N : Net G 2) (fair : ∀ z v, N.cpt t z v = 1/2)
    (S : Finset (Fin n)) (x : Duo n) (f : Vec n 2 → ℝ) :
    marg (fun w => (coupled M N t).joint w * f (fstV w)) (insert t S) x =
    marg (fun w => M.joint w * f w) (insert t S) (fstV x) *
      readout N t S (fstV x t) (sndV x) := by
  rw [← signal_marg N fair,← zipSum,marg_eq_agree,marg_eq_agree]
  refine sum_congr rfl fun w hw => ?_
  have e : fstV w t = fstV x t := by simp [fstV,mem_agree.mp hw _ (mem_insert_self _ _)]
  rw [jointC,e,mul_right_comm]

theorem probC (M N : Net G 2) (fair : ∀ z v, N.cpt t z v = 1/2)
    (S : Finset (Fin n)) (x : Duo n) :
    marg (coupled M N t).joint (insert t S) x =
    marg M.joint (insert t S) (fstV x) * readout N t S (fstV x t) (sndV x) := by
  simpa only [mul_one] using marginC M N fair S x (fun _ => 1)

theorem doC (M N : Net G 2) (fair : ∀ z v, N.cpt t z v = 1/2)
    (S : Finset (Fin n)) (x : Duo n) :
    marg ((coupled M N t).doJoint {t} x) (insert t S) x =
    marg (M.doJoint {t} (fstV x)) (insert t S) (fstV x) *
      readout N t S (fstV x t) (sndV x) * 2 := by
  rw [← signal_marg N fair,← zipSum,marg_eq_agree,marg_eq_agree,sum_mul]
  refine sum_congr rfl fun w hw => ?_
  have e := mem_agree.mp hw _ (mem_insert_self _ _)
  have ef : fstV w t = fstV x t := by simp [fstV,e]
  rw [Model.doJoint,Model.doJoint,ite_eq_left (by simpa using e),ite_eq_left (by simpa using ef),
    ← erase_eq,signal,← mul_prod_erase univ (fun i => N.cpt i _ (sndV w i)) (mem_univ t),fair]
  simp only [coupled,prod_mul_distrib,ef]
  change (∏ i ∈ univ.erase t, M.cpt i (fstV w) (fstV w i)) *
    (∏ i ∈ univ.erase t, N.cpt i (Function.update (sndV w) t (fstV x t)) (sndV w i)) = _
  ring

theorem fst_update (x : Duo n) (t : Fin n) (v : Zip 2 2) :
    fstV (Function.update x t v) = Function.update (fstV x) t ((zipVal 2 2).symm v).1 := by
  funext i
  by_cases h : i = t
  · simp [h,fstV]
  simp [fstV,Function.update_of_ne h]

theorem read_update (N : Net G 2) (S : Finset (Fin n)) (x : Duo n) (t : Fin n)
    (u : Zip 2 2) (v : Fin 2) :
    readout N t S v (sndV (Function.update x t u)) = readout N t S v (sndV x) := by
  unfold readout
  congr 1
  funext i
  by_cases h : i = t
  · simp [h]
  simp [sndV,Function.update_of_ne h]

theorem momentC (M N : Net G 2) (fair : ∀ z v, N.cpt t z v = 1/2)
    (tn : t ∉ S) (x : Duo n) (f : Vec n 2 → ℝ) :
    marg (fun w => (coupled M N t).joint w * f (fstV w)) S x =
    (∑ v, marg (fun w => M.joint w * f w) (insert t S) (Function.update (fstV x) t v) *
      readout N t S v (sndV x)) * 2 := by
  rw [← sum_marg_insert _ tn,← Equiv.sum_comp (zipVal 2 2)]
  simp only [marginC M N fair,fst_update,Function.update_self,read_update,
    Equiv.symm_apply_apply,Fintype.sum_prod_type,Fin.sum_univ_two]
  ring

theorem marginalC (M N : Net G 2) (fair : ∀ z v, N.cpt t z v = 1/2)
    (tn : t ∉ S) (x : Duo n) :
    marg (coupled M N t).joint S x =
    (∑ v, marg M.joint (insert t S) (Function.update (fstV x) t v) *
      readout N t S v (sndV x)) * 2 := by
  simpa only [mul_one] using momentC M N fair tn x (fun _ => 1)

theorem readA (hg : Acyclic G) (N : Net G 2) (fair : ∀ z v, N.cpt t z v = 1/2)
    (ta : t ∉ A) (na : t ∉ ancestors G A) (v : Fin 2) (x : Vec n 2) :
    readout N t A v x = marg N.joint A x * (1/2) := by
  rw [readout,random_eq N fair,do_sink hg N (by rwa [erase_insert ta]),erase_insert ta,
    marg_congr N.joint A (z := Function.update x t v) (z' := x)
      (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi ta) _ _)]

theorem conditionalA (hg : Acyclic G) (M N : Net G 2) (fair : ∀ z v, N.cpt t z v = 1/2)
    (ta : t ∉ A) (na : t ∉ ancestors G A) (x : Duo n) :
    cond (coupled M N t).joint {t} A x = cond M.joint {t} A (fstV x) * (1/2) := by
  rw [cond,cond,singleton_union,probC M N fair,marginalC M N fair ta]
  simp only [readA hg N fair ta na,← sum_mul,sum_marg_insert M.joint ta]
  have e := massPos M A (fstV x)
  have d := massPos N A (sndV x)
  rw [div_mul_eq_div_div,mul_div_mul_right _ _ (mul_ne_zero d (by norm_num))]
  ring
end
section
variable {n m : ℕ} {G : Graph (Fin n)} {t : Fin n} {A B : Finset (Fin n)}

theorem center_moment (M : Net G m) (ta : t ∉ A) (ab : Disjoint A B)
    (x : Vec n m) (f : Vec n m → ℝ)
    (hf : ∀ w, cond M.joint {t} A (Function.update w t (x t)) - predict M A B t x = f w) :
    marg (fun w => M.joint w * f w) B x = 0 := by
  have e (w) : marg (fun w => M.joint w * f w) (A ∪ B) w = marg M.joint (A ∪ B) w * f w := by
    apply weigh
    intro z u g
    rw [← hf,← hf]
    congr 1
    apply cond_congr
    intro i hi
    by_cases h : i = t
    · simp [h]
    rw [Function.update_of_ne h,Function.update_of_ne h]
    exact g _ (mem_union_left _ ((mem_union.mp hi).resolve_left (by simpa using h)))
  rw [← sumMargSet _ ab x]
  apply (div_eq_zero_iff.mp (show _ / marg M.joint B x = 0 from ?_)).resolve_right (massPos _ _ _)
  rw [sum_div]
  have z : ∑ w ∈ off A x, (cond M.joint A B w *
      (cond M.joint {t} A w - predict M A B t x)) = 0 := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,weights_one M ab,one_mul]
    exact sub_self _
  refine Eq.trans ?_ z
  refine sum_congr rfl fun w hw => ?_
  rw [e,← hf,← off_eq hw t ta,Function.update_eq_self,← div_mul_eq_mul_div,cond,cond,
    marg_congr M.joint _ (fixed_off ab hw)]

theorem predictC (M N : Net G 2) (h : Active G A B B t)
    (st : Stable G A B (insert t B) t t) (fair : ∀ z v, N.cpt t z v = 1/2)
    (sink : ∀ z, marg (M.doJoint {t} z) (insert t B) z = marg M.joint B z)
    (x : Duo n) :
    predict (coupled M N t) A B t x = cond M.joint {t} B (fstV x) * (1/2) := by
  let p (v : Zip 2 2) := cond M.joint {t} B (fstV (Function.update x t v)) * (1/2)
  have hp : ∑ v, p v = 1 := by
    simp only [p,fst_update]
    rw [zipOne (fun j => cond M.joint {t} B (Function.update (fstV x) t j)) (fun _ => 1/2),
      sum_cond_one M.joint h.tb _ (positive_margin M _ _)]
    norm_num
  have e := predict_eq (coupled M N t) h st x p hp 1 zero_lt_one (by
    intro v
    dsimp only [p]
    rw [probC M N fair,doC M N fair,sink,mul_one,cond,singleton_union]
    let z := fstV (Function.update x t v)
    let b := readout N t B (z t) (sndV (Function.update x t v))
    have q := mul_div_cancel₀ (marg M.joint (insert t B) z) (massPos M B z)
    change _ = marg M.joint B z * b * 2 * (marg M.joint (insert t B) z / marg M.joint B z * (1/2))
    calc
      _ = (marg M.joint B z * (marg M.joint (insert t B) z / marg M.joint B z)) * b :=
        congrArg (· * b) q.symm
      _ = _ := by ring)
  simpa only [p,Function.update_eq_self] using e

theorem sensor_moment (hg : Acyclic G) (h : Active G A B B t)
    (st : Stable G A B (insert t B) t t) (ht : t ∈ ancestors G B)
    (M : Net G 2) (sink : ∀ z, marg (M.doJoint {t} z) (insert t B) z = marg M.joint B z)
    (x : Vec n 2) :
    marg (fun w => M.joint w * (cond M.joint {t} A (Function.update w t (x t)) -
       cond M.joint {t} B x)) (insert t B) x = 0 := by
  obtain ⟨N,z,fair,ne⟩ := informative hg h.tb ht
  let f (w) := cond M.joint {t} A (Function.update w t (x t)) - cond M.joint {t} B x
  let P (w) := M.joint w * f w
  have val : predict M A B t x = cond M.joint {t} B x := by
    have eq := predict_eq M h st x (fun i => cond M.joint {t} B (Function.update x t i))
      (sum_cond_one M.joint h.tb x (positive_margin M _ _)) 1 zero_lt_one (by
        intro i
        dsimp only
        rw [sink,cond,singleton_union,mul_one,mul_div_cancel₀ _ (massPos _ _ _)])
    rwa [Function.update_eq_self] at eq
  have one : marg P B x = 0 :=
    center_moment M h.ta h.ab x f (by intro w; rw [val])
  let L := coupled M N t
  let y := zipV x z
  have two : marg (fun w => L.joint w * f (fstV w)) B y = 0 := by
    have g := center_moment L h.ta h.ab y (fun w => f (fstV w) * (1/2)) (by
      intro w
      rw [conditionalA hg M N fair h.ta (noAncestorA hg h st ht),predictC M N h st fair sink,
        fst_update,← sub_mul,← show fstV y t = ((zipVal 2 2).symm (y t)).1 from rfl,
        show fstV y = x from fz _ _]
      )
    simp only [marg,← mul_assoc,← sum_mul] at g ⊢
    exact (mul_eq_zero.mp g).resolve_right (by norm_num)
  unfold L at two
  rw [momentC M N fair h.tb,show fstV y = x from fz _ _,show sndV y = z from sz _ _] at two
  let p (i) := marg P (insert t B) (Function.update x t i)
  let r (i) := readout N t B i z
  have q : p 0 + p 1 = 0 := by rw [← sum_marg_insert P h.tb,Fin.sum_univ_two] at one; exact one
  have d : p 0 * r 0 + p 1 * r 1 = 0 := by
    rw [Fin.sum_univ_two] at two
    exact (mul_eq_zero.mp two).resolve_right (by norm_num)
  have a : p 0 = 0 := by
    apply mul_right_cancel₀ (show r 0 - r 1 ≠ 0 from sub_ne_zero.mpr ne)
    linarith only [d,congrArg (· * r 1) q]
  have e (v) : p v = 0 := by
    rcases (show v = (0 : Fin 2) ∨ v = 1 by omega) with rfl|rfl
    · exact a
    linarith
  have g := e (x t)
  simp only [p,Function.update_eq_self] at g
  exact g
end
section
variable {n : ℕ} {G : Graph (Fin n)} {t : Fin n} {A B : Finset (Fin n)}

theorem force_constant (M : Net G 2) (ta : t ∉ A) (ab : Disjoint A B)
    (x : Vec n 2) (ci : ∀ w, cond M.joint {t} (B ∪ A) w = cond M.joint {t} A w)
    (val : predict M A B t x = cond M.joint {t} B x)
    (zero : marg (fun w => M.joint w * (cond M.joint {t} A (Function.update w t (x t)) -
       cond M.joint {t} B x)) (insert t B) x = 0) :
    cond M.joint {t} A x = cond M.joint {t} B x := by
  let r (w) := cond M.joint {t} A w
  let s := cond M.joint {t} B x
  let p (w) := cond M.joint A B w
  have avg : ∑ w ∈ off A x, p w * (r w - s) = 0 := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,p,weights_one M ab,one_mul]
    exact sub_eq_zero.mpr val
  have corr : ∑ w ∈ off A x, p w * r w * (r w - s) = 0 := by
    have d : Disjoint A (insert t B) := disjoint_insert_right.mpr ⟨ta,ab⟩
    rw [← sumMargSet _ d] at zero
    apply mul_left_cancel₀ (massPos M B x)
    rw [mul_zero,← zero,mul_sum]
    refine sum_congr rfl fun w hw => ?_
    have q := weigh M (fun z => cond M.joint {t} A (Function.update z t (x t)) - s)
      (A ∪ insert t B) (by
        intro z u g
        congr 1
        apply cond_congr
        intro i hi
        by_cases ne : i = t
        · simp [ne]
        rw [Function.update_of_ne ne,Function.update_of_ne ne]
        exact g _ (mem_union_left _ ((mem_union.mp hi).resolve_left (by simpa using ne)))) w
    conv_rhs at q => rw [← off_eq hw t ta,Function.update_eq_self]
    refine Eq.trans ?_ q.symm
    have e : marg M.joint B x * p w * r w = marg M.joint (A ∪ insert t B) w := by
      unfold p r
      rw [← ci,union_comm B A,cond,← marg_congr M.joint _ (fixed_off ab hw),
        mul_div_cancel₀ _ (massPos _ _ _),cond,mul_div_cancel₀ _ (massPos _ _ _),
        union_insert,singleton_union]
    rw [← e]
    simp only [r,mul_assoc]
  have sq : ∑ w ∈ off A x, p w * (r w - s)^2 = 0 := by

    have h := congrArg (· * s) avg
    rw [zero_mul,sum_mul] at h
    refine Eq.trans ?_ ((congrArg₂ (· - ·) corr h).trans (sub_self _))
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have nn (w) (_ : w ∈ off A x) : 0 ≤ p w * (r w - s)^2 :=
    mul_nonneg (condPos M _ _ _).le (sq_nonneg _)
  have xx := (sum_eq_zero_iff_of_nonneg nn).mp sq x (by simp [off])
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp xx).resolve_left (condPos _ _ _ _).ne'))

theorem independent (hg : Acyclic G) (ta : t ∉ A) (ab : Disjoint A B)
    (eq : ∀ (M : Net G 2) (x : Vec n 2),
      cond M.joint {t} A x = cond M.joint {t} B x) : ∀ i ∈ A, DSep G {t} {i} ∅ := by
  intro i hi
  apply Front.byCond hg
  intro M
  let x := Binary.nil (Fin n)
  have e (U V : Finset (Fin n)) (uv : Disjoint U V) (ev : U ∪ V = A) :
      cond M.joint {t} V x = cond M.joint {t} B x := by
    have s : U ⊆ A := ev ▸ subset_union_left
    have jt : t ∉ U := fun h => ta (s h)
    rw [← total M (disjoint_singleton_right.mpr jt) uv,ev]
    conv_rhs => rw [← one_mul (cond _ _ _ x),← weights_one M uv x,sum_mul]
    refine sum_congr rfl fun z hz => ?_
    rw [eq M,cond_congr M.joint {t} B (fixed_off (disjoint_union_right.mpr
      ⟨disjoint_singleton_right.mpr jt,ab.mono_left s⟩) hz)]
  rw [insert_empty_eq,e (A.erase i) {i} (by simp) (by rw [union_comm,singleton_union,insert_erase hi]),
    e A ∅ (by simp) (union_empty _)]

theorem downstream (hg : Acyclic G) (h : Active G A B B t)
    (st : Stable G A B (insert t B) t t) (ht : t ∈ ancestors G B) :
    DSep G {t} A ∅ := by
  let U := under G {t}
  have sub : U.Sub G := Front.underSub G _
  have hu : Acyclic U := acyclic_subgraph hg sub
  have nt : t ∉ ancestors U B := by
    intro e
    obtain ⟨b,hb,q⟩ := anc_iff_reaches.mp e
    exact h.tb ((no_out_reaches (fun i hi => (mem_sdiff.mp hi).2 (mem_singleton_self _)) q) ▸ hb)
  have st' : Stable U A B (insert t B) t t := fun _ M => st _ (M.lift sub)
  have ci := (screen (G₀ := G) hu h.ab.symm h.tb h.ta nt ⟨h,st'⟩).symm
  have d : ∀ i ∈ A, DSep U {t} {i} ∅ := by
    refine independent hu h.ta h.ab ?_
    intro M x
    refine force_constant M h.ta h.ab x (markov hu M ci) (predict_sink hu h nt st' M x) ?_
    exact sensor_moment hg h st ht (M.lift sub) (fun z => by
      change marg (M.doJoint {t} z) (insert t B) z = marg M.joint B z
      rw [do_sink hu M (by rwa [erase_insert h.tb]),erase_insert h.tb]) x
  have na := noAncestorA hg h st ht
  apply sepOne hg
  intro j hj i hi
  obtain rfl := mem_singleton.mp hj
  by_contra hn
  obtain ⟨q,qj,qi⟩ := common_source_of_not_sep_empty G j i hn
  have r : Reaches U q i := reach_cut_out qi (fun _ e p =>
    na (anc_iff_reaches.mpr ⟨i,hi,p.head e⟩))
  exact not_sep_of_common_source U U (fun _ _ h => h) _ _ _ (notMem_empty _) (notMem_empty _)
    (fun _ _ _ => notMem_empty _) q (under_into_t G hg j q qj) r (d i hi)
end
end Tags
end Inactive
section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

def Reduced (G : Graph (Fin n)) (R : Fin 4 → Finset (Fin n)) :=
  ∀ (i : Fin 2) (v : Fin n), v ∈ R i.succ.succ → ¬ (D i).HoldsSets G (isolateRole R i v)

theorem marginal_case (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G R)
    (ht : DSep G {t} (R 2) ∅) : H n G R := by
  by_cases a : (R 2).Nonempty
  · have v : SetFormula.ValidAll G (Marginal.F.bindSets R) t y := by
      intro card M x
      have d := cutProb M hg ht
      rw [union_empty] at d
      unfold p at d
      rw [← hv card M x]
      simp only [Marginal.F,F,Formula.bindSets,biUnion_insert,singleton_biUnion,biUnion_empty,
        SetFormula.eval_sum,SetFormula.eval_mul,SetFormula.eval_prob,hr.treatment,d]
    rcases Marginal.cuts hg hr v with u|⟨u,q⟩
    · exact via14 hg hr hv (.inr (by rw [hr.treatment,hr.outcome]; exact u))
    obtain ⟨i,hi,h⟩ := Marginal.findDrop hg hr v u q a
    have gt := sepMove ht hi
    rw [union_empty,erase_eq,← hr.treatment] at gt
    exfalso
    apply red 0 i hi
    simp [D,Marginal.D,Crit.HoldsSets,Mut.graphSets,roleUnion] at h ⊢
    change DSep G (R 0) {i} (R 2 \ {i} ∪ R 3) ∨
      DSep G (R 1) {i} (R 0 ∪ (R 2 \ {i} ∪ R 3)) at h
    rcases h with h|h
    · exact Or.inr (Or.inr (Or.inl ⟨gt,h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨gt,h⟩)))
  · exact via17 hg hr hv (by rwa [hr.treatment]) (by
      rw [not_nonempty_iff_eq_empty.mp a]
      exact (sepEmpty _ _ _).symm)

theorem extraCond {A B : Finset (Fin n)} (hg : Acyclic G)
    (ta : t ∉ A) (tb : t ∉ B) (ty : t ≠ y)
    (h : DSep G {y} A (insert t B)) (u : DSep G {y} {t} B) :
    DSep G {y} {t} (A ∪ B) := by
  apply Front.byCond hg
  intro M
  have ht : t ∉ A ∪ B := by simp [ta,tb]
  have e (z : Front.X n) : cond M.joint {y} (insert t (A ∪ B)) z = cond M.joint {y} B z := by
    rw [← union_insert,markov hg M h,← singleton_union,markov hg M u]
  rw [e,cond_total M.joint ht ty.symm _ (fun _ => Front.pos M _ _)]
  simp only [e,condEq _ (show t ∉ ({y} : Finset _) ∪ B by simp [ty,tb]),
    ← sum_mul,sum_cond_one _ ht _ (Front.pos M _ _),one_mul]

theorem inactive_red (hg : Acyclic G) (hr : Binding R t y) (red : Reduced G R)
    (h : DSep G {y} (R 2) (insert t (R 3))) : Inactive.Reduced G R := by
  intro i a ha hd
  apply red i a ha
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl|rfl
  · change a ∈ R 2 at ha
    have d := sepMove h ha
    rw [erase_eq,union_insert,← singleton_union,← hr.treatment,← hr.outcome] at d
    simp [Inactive.D,D,Crit.HoldsSets,Mut.graphSets,roleUnion] at hd ⊢
    rcases hd with db|dt
    · exact .inr (.inl ⟨db,d⟩)
    · exact .inr (.inr (.inr (.inl ⟨dt,d⟩)))
  · change a ∈ R 3 at ha
    let B := R 3 \ {a}
    have e : insert a B = R 3 := by unfold B; rw [← erase_eq,insert_erase ha]
    have d (u : DSep G (R 1) {a} (R 0 ∪ B)) :
        DSep G (R 1) {a} (R 0 ∪ (R 2 ∪ B)) := by
      rw [hr.outcome,hr.treatment,union_left_comm]
      rw [hr.outcome,hr.treatment,singleton_union] at u
      rw [singleton_union]
      have ay : a ≠ y := ne_of_mem_of_not_mem ha
        (by simpa [hr.outcome] using hr.disjoint 1 3 (by decide))
      have at' : a ≠ t := ne_of_mem_of_not_mem ha
        (by simpa [hr.treatment] using hr.disjoint 0 3 (by decide))
      apply extraCond hg (disjoint_right.mp (hr.disjoint 2 3 (by decide)) ha)
        (by simp [B,at']) ay _ u
      rwa [insert_comm,e]
    simp [Inactive.D,D,Crit.HoldsSets,Mut.graphSets,roleUnion] at hd ⊢
    change (DSep G (R 2) {a} B ∧ DSep G (R 0) {a} B) ∨
      (DSep G (R 2) {a} B ∧ DSep G (R 1) {a} (R 0 ∪ B)) ∨
      (DSep G (R 0) {a} B ∧ DSep G (R 0 ∪ R 1) {a} B) ∨
      (DSep G (R 0) {a} B ∧ DSep G (R 1) {a} (R 0 ∪ B)) at hd
    rcases hd with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
    · have uv : DSep G (R 0 ∪ R 2) {a} B := by
        apply Binary.complete hg
        intro j hj k hk M
        obtain rfl := mem_singleton.mp hk
        have p : DSep G {j} {k} B := by
          rcases mem_union.mp hj with hj|hj
          · exact (restrictSep v.symm (singleton_subset_iff.mpr hj) Subset.rfl
              subset_union_right).symm
          · exact (restrictSep u.symm (singleton_subset_iff.mpr hj) Subset.rfl
              subset_union_right).symm
        have q := markov hg M p (Binary.nil _)
        rw [cond,cond,div_eq_div_iff (massPos M _ _) (massPos M _ _),singleton_union,
          singleton_union,singleton_union] at q
        exact sub_eq_zero.mpr q
      exact .inr (.inr (.inr (.inl ⟨u,v,uv⟩)))
    · exact .inl ⟨u,d v⟩
    · have q := restrictSep v.symm (subset_union_right : R 1 ⊆ _) (subset_union_right : B ⊆ R 0 ∪ B)
        (union_subset_union subset_union_left Subset.rfl)
      exact .inr (.inr (.inl ⟨u,d q.symm⟩))
    · exact .inr (.inr (.inl ⟨u,d v⟩))

theorem inactive_valid (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (h : DSep G {y} (R 2) (insert t (R 3))) :
    SetFormula.ValidAll G (Inactive.F.bindSets R) t y := by
  intro card M x
  rw [← hv card M x]
  have e := markov hg M h
  rw [union_insert] at e
  simp only [Inactive.F,F,Formula.bindSets,biUnion_insert,singleton_biUnion,
    SetFormula.eval_sum,SetFormula.eval_mul,SetFormula.eval_prob,hr.treatment,hr.outcome,
    singleton_union,e]

end
section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem inactive_case (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G R)
    (u : DSep G {y} (R 2) (insert t (R 3))) : H n G R := by
  by_cases q : DSep G {t} {y} (R 3)
  · have ty := (binding_disjoint hr).1
    have d := extraCond hg (B := R 3)
      (fun h => (binding_disjoint hr).2.1 (mem_union_left _ h))
      (fun h => (binding_disjoint hr).2.1 (mem_union_right _ h))
      (by simpa using ty) u q.symm
    exact via14 hg hr hv (.inr (by rw [hr.treatment,hr.outcome]; exact d.symm))
  obtain ⟨h,st⟩ := Inactive.Tags.finalStable hg hr (inactive_valid hg hr hv u)
    (inactive_red hg hr red u) q
  by_cases ht : t ∈ ancestors G (R 3)
  · exact marginal_case hg hr hv red (Inactive.Tags.downstream hg h st ht)
  have v := Inactive.Tags.screen (G₀ := G) hg h.ab.symm h.tb h.ta ht ⟨h,st⟩
  exact via14 hg hr hv (.inl (by rw [hr.treatment]; exact v.symm))

structure Core (G : Graph (Fin n)) (R : Fin 4 → Finset (Fin n)) (t y : Fin n) : Prop where
  reduced : Reduced G R
  failBase : ¬ C.HoldsSets G R
  ta : ¬ DSep G {t} (R 2) ∅
  tb : ¬ DSep G {t} (R 3) (R 2)
  ty : ¬ DSep G {t} {y} (R 2 ∪ R 3)
  ya : ¬ DSep G {y} (R 2) (insert t (R 3))
  cut : DSep (under G {t}) {t} (R 3) (R 2) ∨
    DSep (under G {t}) {t} {y} (R 2 ∪ R 3)

theorem reduce_in (hg : Acyclic G) {A B : Finset (Fin n)}
    (main : ∀ (S : Fin 4 → Finset (Fin n)), Binding S t y →
      SetFormula.ValidAll G (F.bindSets S) t y → Core G S t y → S 2 ⊆ A → S 3 ⊆ B → H n G S)
    (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ra : R 2 ⊆ A) (rb : R 3 ⊆ B) : H n G R := by
  induction hm : (R 2 ∪ R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases h : Reduced G R
    · by_cases a : DSep G {t} (R 2) ∅
      · exact marginal_case hg hr hv h a
      by_cases b : DSep G {t} (R 3) (R 2) ∨ DSep G {t} {y} (R 2 ∪ R 3)
      · exact via14 hg hr hv (by rw [hr.treatment,hr.outcome]; exact b)
      by_cases c : DSep G {y} (R 2) (insert t (R 3))
      · exact inactive_case hg hr hv h c
      by_cases d : C.HoldsSets G R
      · exact GraphCond.Pruned.base _ (.inl d)
      exact main R hr hv ⟨h,d,a,(not_or.mp b).1,(not_or.mp b).2,c,Conditional.cut hg hr hv⟩ ra rb
    unfold Reduced at h
    push Not at h
    obtain ⟨i,v,hin,hd⟩ := h
    apply GraphCond.Pruned.step R i v hin hd
    obtain ⟨eu,hu⟩ := union_remove hr i v hin
    rw [eu,card_insert_of_notMem hu] at hm
    have hs := binding_remove hr i v
    have sub (j : Fin 4) : remove R i v j ⊆ R j := by
      by_cases q : j = i.succ.succ
      · subst j
        simpa only [remove,Function.update_self] using
          (sdiff_subset : R i.succ.succ \ {v} ⊆ R i.succ.succ)
      simp [remove,Function.update_of_ne q]
    refine ih _ (Nat.lt_succ_self _ |>.trans_eq hm) hs ?_ ((sub _).trans ra) ((sub _).trans rb) rfl
    intro card M x
    rw [eval_expr M hs,← removal hg M hr i v hin hd,← eval_expr M hr,hv card M x]

theorem reduce (hg : Acyclic G)
    (main : ∀ (S : Fin 4 → Finset (Fin n)), Binding S t y →
      SetFormula.ValidAll G (F.bindSets S) t y → Core G S t y → H n G S)
    (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y) : H n G R := by
  exact reduce_in hg (fun S hs v r _ _ => main S hs v r) hr hv
    (Subset.refl (R 2)) (Subset.refl (R 3))

theorem necessary_of_core
    (main : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y → Core G R t y → H n G R) :
    Formula.SetNecessary F H := by
  intro n G hg R t y hr hv
  exact reduce hg (fun S => main n G hg S t y) hr hv

theorem necessary_sink (hg : Acyclic G) (ho : ∀ i, t ∉ G i)
    (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y) : H n G R := by
  refine reduce hg ?_ hr hv
  intro S _ _ h
  have e : under G {t} = G := by
    funext i
    simp [under,← erase_eq,erase_eq_of_notMem (ho i)]
  have c := h.cut
  rw [e] at c
  exact (c.elim h.tb h.ty).elim

end
section
open SetTools.Binary
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem noForward (hg : Acyclic G) {A : Finset (Fin n)}
    (h : t ∉ ancestors G A) : DSep (bar G {t}) {t} A ∅ := by
  apply Inactive.Tags.sepOne (acyclic_subgraph hg (Front.barSub _ _))
  intro i hi j hj
  obtain rfl := mem_singleton.mp hi
  by_contra d
  obtain ⟨k,p,q⟩ := common_source_of_not_sep_empty _ _ _ d
  obtain rfl := root_source (by simp [bar]) p
  exact h (anc_iff_reaches.mpr ⟨j,hj,reaches_sub (Front.barSub _ _) q⟩)

theorem rootCuts (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (na : t ∉ ancestors G (R 2)) :
    DSep (bar G {t}) {t} {y} (R 2 ∪ R 3) ∧ DSep (bar G {t}) {t} {y} (R 3) := by
  let U := bar G {t}
  have ac := acyclic_subgraph hg (Front.barSub G {t})
  have v : SetFormula.ValidAll U (Marginal.F.bindSets R) t y := by
    intro card M x
    have d := cutProb M ac (noForward hg na)
    rw [union_empty] at d
    unfold p at d
    rw [← (hv card).anti (Front.barSub G {t}) M x]
    simp only [Marginal.F,F,Formula.bindSets,biUnion_insert,singleton_biUnion,biUnion_empty,
      SetFormula.eval_sum,SetFormula.eval_mul,SetFormula.eval_prob,hr.treatment,d]
  have e : bar U {t} = U := by
    funext i
    by_cases p : i = t <;> simp [bar,U,p]
  have b : DSep U {t} {y} (R 2 ∪ R 3) := by
    rcases Marginal.cuts ac hr v with d|⟨_,d⟩
    · exact d
    · rwa [e] at d
  exact ⟨b,by simpa only [e] using Marginal.rootB (G := U) ac hr v (by rwa [e])⟩

theorem Core.outgoing (h : Core G R t y) (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (na : t ∉ ancestors G (R 2)) :
    DSep (under G {t}) {t} (R 3) (R 2) ∧ t ∈ ancestors G (R 3) := by
  obtain ⟨ty,ta,tb,_,_,_⟩ := Inactive.Tags.apart hr
  have sb := h.cut.resolve_right (fun d => h.ty (Front.combine hg ty (by simp [ta,tb])
    d (rootCuts hg hr hv na).1))
  refine ⟨sb,?_⟩
  by_contra nb
  have u : DSep (bar G {t}) {t} (R 2 ∪ R 3) ∅ := by
    apply noForward hg
    intro ht
    obtain ⟨i,hi,p⟩ := anc_iff_reaches.mp ht
    rcases mem_union.mp hi with ha|hb
    · exact na (anc_iff_reaches.mpr ⟨_,ha,p⟩)
    · exact nb (anc_iff_reaches.mpr ⟨_,hb,p⟩)
  have d := restrictSep u (subset_union_right : R 3 ⊆ _) (empty_subset (R 2))
    (subset_union_left.trans subset_union_left)
  apply h.tb
  apply Inactive.Tags.sepOne hg
  intro i hi j hj
  obtain rfl := mem_singleton.mp hi
  have l := singleton_subset_iff.mpr hj
  exact Front.combine hg (ne_of_mem_of_not_mem hj tb).symm ta
    (restrictSep sb l Subset.rfl subset_union_right) (restrictSep d l Subset.rfl subset_union_right)

theorem necessary_pre (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (pre : t ∉ ancestors G (R 2 ∪ R 3)) : H n G R := by
  refine reduce_in hg ?_ hr hv (Subset.refl (R 2)) (Subset.refl (R 3))
  intro S hs v r sa sb
  have a : t ∉ ancestors G (S 2) := fun p =>
    pre (Marginal.ancMono (sa.trans subset_union_left) p)
  exact (pre (Marginal.ancMono (sb.trans subset_union_right) (r.outgoing hg hs v a).2)).elim
end
namespace Conditional
open SetTools.Binary Front
noncomputable section
set_option maxHeartbeats 700000
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
  {t y k : Fin n} {A B Z : Finset (Fin n)}

theorem blocked (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (rt : G t = ∅) (d : DSep G {t} (R 3) ∅) : DSep G {t} {y} ∅ := by
  obtain ⟨ty,ta,tb,_,_,ab⟩ := Inactive.Tags.apart hr
  apply DSep.symm
  apply byCond hg
  intro M
  let x := nil (Fin n)
  have ht : t ∉ R 2 ∪ R 3 := by simp [ta,tb]
  have eq (v : Fin 2) :
      (F.bindSets R).eval M.joint (Function.update x t v) = (F.bindSets R).eval M.joint x := by
    have s := markov hg M d.symm
    rw [union_empty] at s
    rw [readF hr,readF hr,actual,actual]
    apply sum_nbij' (fun z => Function.update z t (x t)) (fun z => Function.update z t v)
    · intro z hz
      refine memOff.mpr fun i hi => ?_
      by_cases e : i = t
      · simp [e]
      rw [Function.update_of_ne e,memOff.mp hz i hi,Function.update_of_ne e]
    · intro z hz
      refine memOff.mpr fun i hi => ?_
      by_cases e : i = t
      · simp [e]
      rw [Function.update_of_ne e,Function.update_of_ne e,memOff.mp hz i hi]
    · intro z hz
      have e := memOff.mp hz t ht
      rw [Function.update_self] at e
      rw [Function.update_idem,← e,Function.update_eq_self]
    · intro z hz
      rw [Function.update_idem,← memOff.mp hz t ht,Function.update_eq_self]
    · intro z _
      simp only [s,condEq _ ht,condEq _ (show t ∉ R 3 ∪ ∅ by simp [tb]),inner,
        Function.update_idem]
  rw [insert_empty_eq,cond_total M.joint (notMem_empty t) ty.symm x (fun _ => pos M _ _)]
  simp only [insert_empty_eq,← rootEffect hg rt,← hv (fun _ => 2) M,eq,← sum_mul,
    sum_cond_one _ (notMem_empty _) _ (pos M _ _),one_mul]
  rfl

-- Every directed path from the treatment to the outcome must pass through B.
theorem intercept (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    t ∉ ancestors (under G (R 3)) {y} := by
  obtain ⟨_,_,tb,_,yb,_⟩ := Inactive.Tags.apart hr
  let L := bar G (R 3)
  let K := bar L {t}
  have la : Acyclic L := acyclic_subgraph hg (barSub _ _)
  have hs : K.Sub G := fun i => (barSub L _ i).trans (barSub G _ i)
  have na : t ∉ ancestors L (R 3) := by
    intro w
    obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp w
    exact tb ((root_source (by simp [L,bar,hj]) p).symm ▸ hj)
  have sep := blocked (acyclic_subgraph hg hs) hr (fun c => (hv c).anti hs)
    (by simp [K,bar]) (noForward la na)
  intro h
  obtain ⟨w,hw,p⟩ := anc_iff_reaches.mp h
  obtain rfl := mem_singleton.mp hw
  have lift {j : Fin n} (p : Reaches (under G (R 3)) t j) (h : j ∉ R 3) : Reaches L t j := by
    induction p with
    | refl => exact .refl
    | @tail i j _ q ih =>
      have e := (mem_sdiff.mp q).1
      have ne := (mem_sdiff.mp q).2
      exact (ih ne).tail (by simpa [L,bar,h] using e)
  have reach := lift p yb
  exact not_sep_of_common_source K K (fun _ _ h => h) t w ∅ (notMem_empty _)
    (notMem_empty _) (fun _ _ _ => notMem_empty _) t .refl (bar_reaches_from la reach) sep

theorem noEffect (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (ss : Sinks G (R 3)) :
    Good G t y (R 2) (R 2 ∪ R 3) := by
  have e : under G (R 3) = G := by
    funext i
    ext j
    exact mem_sdiff.trans ⟨And.left,fun h => ⟨h,fun hj => ss _ hj _ h⟩⟩
  have nt := intercept hg hr hv
  rw [e] at nt
  intro M x
  rw [← avgFormula hr]
  obtain ⟨ty,_,_,_,_,_⟩ := Inactive.Tags.apart hr
  simp only [hv (fun _ => 2) M,Model.effect,Inactive.Tags.marg_no_source hg M nt,
    ← margT hg M y,condEq _ (show t ∉ ({y} : Finset _) ∪ ∅ by simp [ty]),
    ← sum_mul,sum_cond_one M.joint (notMem_empty _) _ (pos M _ _),one_mul]

-- Other sink variables can be ignored in tests by making them independent.
theorem smallerB (hg : Acyclic G) (ka : k ∉ A)
    (ht : t ∉ insert k Z) (hy : y ∉ insert k Z)
    (hk : k ∉ Z) (ho : ∀ i, k ∉ G i)
    (hv : Good G t y A (insert k Z)) : Good G t y A Z := by
  simp only [mem_insert,not_or] at ht hy
  let H := bar G {k}
  have hs : H.Sub G := barSub _ _
  have ha := acyclic_subgraph hg hs
  have hd : Detached H k :=
    ⟨by simp [H,bar],fun j h => ho j (hs _ h)⟩

  have hv' := drop ha ht.2 hy.2 ka hk (Ne.symm ht.1) (Ne.symm hy.1)
    (.inl (sepDetached hd ht.1 ht.2 hk)) (subGood hs hv)
  intro M x
  let N : Net H := {
    cpt := (reset M k).cpt
    norm := (reset M k).norm
    pos := (reset M k).pos
    local_ := by
      intro i z w h
      by_cases e : i = k
      · simp [reset,toss,e]
      · exact (reset M k).local_ _ _ _ (by simpa [H,bar,e] using h) }
  have e (S : Finset (Fin n)) (hk : k ∉ S) (z : X n) :
      marg M.joint S z = marg N.joint S z :=
    (sameMarginSink hg ho M (reset M k) (fun i hi => by simp [reset,toss,hi]) S hk z).symm
  have c (U W : Finset (Fin n)) (hu : k ∉ U) (hw : k ∉ W) (z : X n) :
      cond M.joint U W z = cond N.joint U W z := by
    rw [cond,cond,e W hw,e _ (by simp [hu,hw])]
  have kt : k ∉ ({t} : Finset _) := by simp [Ne.symm ht.1]
  have ky : k ∉ ({y} : Finset _) := by simp [Ne.symm hy.1]
  simp only [score,c Z ∅ hk (notMem_empty _),c {t} A kt ka,
    c {y} (insert t Z) ky (by simp [Ne.symm ht.1,hk]),c {y} ∅ ky (notMem_empty _)]
  exact hv' N x
theorem sinkDrop (hg : Acyclic G) (az : A ⊆ Z) (kt : k ≠ t) (ky : k ≠ y)
    (ho : ∀ i, k ∉ G i) (ht : t ∉ Z) (hy : y ∉ Z) (hk : k ∉ Z)
    (hs : Sinks G Z) (hv : Good G t y A (insert k Z)) :
    DSep G {t} {k} Z ∨ DSep G {y} {k} (insert t Z) := by
  induction Z using Finset.strongInduction generalizing A with
  | H Z ih =>
    by_cases h : ∃ v ∈ Z, DSep G {k} {v} (insert t (Z.erase v))
    · obtain ⟨v,hvZ,hd⟩ := h
      have ne : v ≠ k := by rintro rfl; contradiction
      have e : insert v (insert k (Z.erase v)) = insert k Z := by rw [insert_comm,insert_erase hvZ]
      have g : Good G t y (A.erase v) (insert k (Z.erase v)) := by
        by_cases va : v ∈ A
        · apply smaller (fun m => ht (az (mem_of_mem_erase m))) hg (notMem_erase _ _)
            (by rw [e]; simp [Ne.symm kt,ht]) (by rw [e]; simp [Ne.symm ky,hy])
            (by simp [ne]) (hs v hvZ)
          rwa [e,insert_erase va]
        rw [erase_eq_of_notMem va]
        exact smallerB hg va (by rw [e]; simp [Ne.symm kt,ht]) (by rw [e]; simp [Ne.symm ky,hy])
          (by simp [ne]) (hs v hvZ) (by rw [e]; exact hv)
      rcases ih _ (erase_ssubset hvZ) (erase_subset_erase v az) (fun h => ht (mem_of_mem_erase h))
        (fun h => hy (mem_of_mem_erase h)) (fun h => hk (mem_of_mem_erase h))
        (fun i hi => hs i (mem_of_mem_erase hi)) g with d|d
      · left
        simpa only [insert_erase hvZ] using (addCond hg d.symm (.inr hd)).symm
      · right
        simpa only [insert_comm v t,insert_erase hvZ] using (addCond hg d.symm (.inl hd)).symm
    by_cases h₁ : DSep G {t} {k} Z
    · exact .inl h₁
    right
    by_contra h₂
    have hb : k ∉ insert t Z := by simp [kt,hk]
    have full : ∀ v ∈ insert t Z, ¬ DSep G {k} {v} ((insert t Z).erase v) := by
      intro v he
      rcases mem_insert.mp he with rfl|he
      · rw [erase_insert ht]
        exact fun p => h₁ p.symm
      · have vt : v ≠ t := by rintro rfl; contradiction
        rw [erase_insert_of_ne vt.symm]
        exact fun p => h ⟨_,he,p⟩
    obtain ⟨M,hc,hd⟩ := separate (y := y) hg hb full (fun e => h₂ e.symm)
    exact exclude hg (by simp [Ne.symm kt,ht]) hv ho ky hb (insert_comm _ _ _) M hc hd
      (fun h => hk (az h)) (fun h => (hk (az ((mem_insert.mp h).resolve_left kt))).elim)

-- Make every member of both summed roles a sink. At each b the
-- treatment contact or the outcome contact must be absent. All the
-- arrows out of other conditioned variables may then be restored.
theorem individual (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (hk : k ∈ R 3) :
    let Z := R 2 ∪ (R 3).erase k
    DSep (under G {k}) {t} {k} Z ∨ DSep (under G {k}) {y} {k} (insert t Z) := by
  intro Z
  obtain ⟨_,ta,tb,ya,yb,ab⟩ := Inactive.Tags.apart hr
  have kt := ne_of_mem_of_not_mem hk tb
  have ky := ne_of_mem_of_not_mem hk yb
  have hz : k ∉ Z := by simp [Z,disjoint_right.mp ab hk]
  have e : insert k Z = R 2 ∪ R 3 := by unfold Z; rw [← union_insert,insert_erase hk]
  let K := under (under G {k}) Z
  have hs : K.Sub G := fun i => (underSub _ _ i).trans (underSub _ _ i)
  have ac := acyclic_subgraph hg hs
  have ss : Sinks K Z := fun _ hi _ u => (mem_sdiff.mp u).2 hi
  have sk : ∀ i, k ∉ K i := fun _ u => (mem_sdiff.mp (mem_sdiff.mp u).1).2 (mem_singleton_self _)
  have sb : Sinks K (R 3) := by
    intro i hi
    by_cases q : i = k
    · exact q ▸ sk
    exact ss i (mem_union_right _ (mem_erase.mpr ⟨q,hi⟩))
  have v := noEffect ac hr (fun c => (hv c).anti hs) sb
  rw [← e] at v
  rcases sinkDrop ac (show R 2 ⊆ Z from subset_union_left) kt ky sk
    (by simp [Z,ta,tb]) (by simp [Z,ya,yb]) hz ss v with d|d
  · exact .inl (restore _ Subset.rfl d)
  · exact .inr (restore _ (subset_insert _ _) d)

end
end Conditional
namespace Middle
/-- The shape: (sum_{a, b} P(a | b) P(b | t) P(y | a)). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {3}) (.mul (.prob 3 {0}) (.prob 1 {2}))))

/-- When a variable `C` may be removed, from A: (({B} ⊥ {C} | {A} in G) ∨ ({Y} ⊥ {C} | {A} in G)); from B: (({A} ⊥ {C} | {B} in G) ∨ ({T} ⊥ {C} | {B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [2])), (.or (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [0] [4] [3]))]

open Short

section Main
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)}

private noncomputable def score (P : (∀ i, Fin (card i)) → ℝ) (t y : Fin n)
    (A B : Finset (Fin n)) (x : ∀ i, Fin (card i)) : ℝ :=
  ∑ z ∈ off (A ∪ B) x,
    cond P A B z * (cond P B {t} z * cond P {y} A z)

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

private theorem delA (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hd : DSep G B {v} A ∨ DSep G {y} {v} A)
    (x : ∀ i, Fin (card i)) :
    score M.joint t y (insert v A) B x = score M.joint t y A B x := by
  have htB : v ∉ ({t} : Finset (Fin n)) := by simp [ht]
  have hyv : v ∉ ({y} : Finset (Fin n)) := by simp [hy]
  unfold score
  rw [insert_union, sum_off_insert (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  simp only [const_cond M.joint hb htB]
  rcases hd.symm with hd | hd
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {y} (insert v A) w = cond M.joint {y} A w :=
      globalMarkov hG M hd w
    simp only [he, const_cond M.joint hyv ha, ← sum_mul]
    rw [sum_cond_added _ _ _ ha hb]
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {v} (A ∪ B) w = cond M.joint {v} A w := by
      rw [union_comm]
      exact globalMarkov hG M hd.symm w
    simp only [Short.chain M A B v, he, const_cond M.joint ha hb]
    rw [← tot M {y} A hyv ha z, mul_sum, mul_sum]
    exact sum_congr rfl fun _ _ => by ring

private theorem delB (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hd : DSep G A {v} B ∨ DSep G {t} {v} B)
    (x : ∀ i, Fin (card i)) :
    score M.joint t y A (insert v B) x = score M.joint t y A B x := by
  have htB : v ∉ ({t} : Finset (Fin n)) := by simp [ht]
  have hyv : v ∉ ({y} : Finset (Fin n)) := by simp [hy]
  unfold score
  rw [union_insert, sum_off_insert (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  simp only [const_cond M.joint hyv ha]
  rcases hd.symm with hd | hd
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {v} (B ∪ {t}) w = cond M.joint {v} B w := by
      rw [union_comm]; exact globalMarkov hG M hd.symm w
    simp only [Short.chain M B {t} v, he, const_cond M.joint hb htB]
    rw [← tot M A B ha hb z, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint A (insert v B) w = cond M.joint A B w :=
      globalMarkov hG M hd w
    simp only [he, const_cond M.joint ha hb, ← mul_sum, ← sum_mul]
    rw [sum_cond_added _ _ _ hb htB]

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

theorem dropA_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 0).HoldsSets G (isolateRole R 0 v) ↔
    DSep G (R 3) {v} (R 2 \ {v}) ∨ DSep G {y} {v} (R 2 \ {v}) := by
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
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h1,h2,h3,h4]

private theorem dropB_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 1).HoldsSets G (isolateRole R 1 v) ↔
    DSep G (R 2) {v} (R 3 \ {v}) ∨ DSep G {t} {v} (R 3 \ {v}) := by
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
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h2,h3,h4]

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
  (∀ v ∈ A, ¬ DSep G B {v} (A \ {v}) ∧ ¬ DSep G {y} {v} (A \ {v})) ∧
  (∀ v ∈ B, ¬ DSep G A {v} (B \ {v}) ∧ ¬ DSep G {t} {v} (B \ {v}))

end Main

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
theorem splitSum {A B : Finset ι} (hd : Disjoint A B)
    (x : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ z ∈ off (A ∪ B) x, f z = ∑ z ∈ off A x, ∑ w ∈ off B z, f w := by
  induction B using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert c B hc ih =>
    obtain ⟨ha,hb⟩ := disjoint_insert_right.mp hd
    rw [union_insert,sum_off_insert (by simp [hc,ha])]
    simp only [ih hb, sum_off_insert hc]

theorem sumMargSet (P : (∀ i, V i) → ℝ) {A B : Finset ι} (h : Disjoint B A) (z : ∀ i, V i) :
    (∑ w ∈ off B z, marg P (B ∪ A) w) = marg P A z := by
  induction B using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert c B hc ih =>
    obtain ⟨ha,hb⟩ := disjoint_insert_left.mp h
    rw [insert_union,sum_off_insert hc]
    simp only [sum_marg_insert P (show c ∉ B ∪ A by simp [ha,hc])]
    exact ih hb

end

section Graph
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)}

variable {R : Fin 4 → Finset (Fin n)}
private theorem offAgree {S : Finset (Fin n)} {x w : ∀ i, Fin (card i)} (hw : w ∈ off S x) : ∀ i ∉ S, w i = x i := by
  simpa [off] using hw

-- Marginalize a whole block once either conditional can ignore the
-- variable on the other side of that block.
private theorem collapse (hG : Acyclic G) (M : Model G fun i => Fin (card i))
    {U V X : Finset (Fin n)} (du : Disjoint V U) (dx : Disjoint V X)
    (h : DSep G U X V) (z : ∀ i, Fin (card i)) :
    (∑ w ∈ off V z, cond M.joint U V w * cond M.joint V X w) =
      cond M.joint U X z := by
  have eq (w) (hw : w ∈ off V z) :
      cond M.joint U V w * cond M.joint V X w =
        marg M.joint (V ∪ (U ∪ X)) w / marg M.joint X z := by
    rw [← globalMarkov hG M h w, union_comm X V, cond, cond,
      div_mul_div_cancel₀ (positive_margin M _ _).ne', ← union_assoc, union_comm U,
      union_assoc]
    rw [marg_congr M.joint X (z := w) (z' := z)
      (fun i hi => (offAgree hw) i (disjoint_right.mp dx hi))]
  rw [sum_congr rfl eq, ← sum_div, sumMargSet _ (disjoint_union_right.mpr ⟨du,dx⟩)]
  rfl

theorem viaA (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (h : DSep G (R 2) {t} (R 3)) :
    C_3_1.pruned D_3_1 n G (regroup ![[0],[1],[2]] R) := by
  obtain ⟨_,_,tb,_,yb,ab⟩ := apart hr
  let S : Fin 3 → Finset (Fin n) := regroup ![[0], [1], [2]] R
  have he (i : Fin 3) : S i = R i.castSucc := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> simp [S,regroup,roleUnion]
  have hs : Binding S t y := by
    refine ⟨(he 0).trans hr.treatment,(he 1).trans hr.outcome,fun i j hij => ?_⟩
    rw [he,he]
    exact hr.disjoint _ _ (fun e => hij (Fin.castSucc_injective _ e))
  apply Short.necessary n G hG S t y hs
  intro card M x
  rw [← hv card M x,Short.eval_score hs,eval_score hr,he 2]
  change Short.score M.joint t y (R 2) x = _
  rw [Short.score,score,splitSum ab]
  refine sum_congr rfl fun z _ => ?_
  have cy (w) (hw : w ∈ off (R 3) z) :
      cond M.joint {y} (R 2) w = cond M.joint {y} (R 2) z := by
    apply cond_congr
    intro i hi
    apply (offAgree hw)
    rcases mem_union.mp hi with h|h
    · rwa [mem_singleton.mp h]
    · exact disjoint_left.mp ab h
  rw [← collapse hG M ab.symm (by simpa using tb) h, sum_mul]
  exact sum_congr rfl fun w hw => by rw [cy w hw,mul_assoc]

private theorem sumTotal (M : Model G fun i => Fin (card i)) {S Z : Finset (Fin n)}
    (h : Disjoint S Z) (z : ∀ i, Fin (card i)) :
    ∑ w ∈ off S z, cond M.joint S Z w = 1 := by
  have e (w) (hw : w ∈ off S z) : marg M.joint Z w = marg M.joint Z z :=
    marg_congr _ _ fun i hi => offAgree hw i (disjoint_right.mp h hi)
  unfold cond
  rw [sum_congr rfl (fun w hw => congrArg (marg M.joint (S ∪ Z) w / ·) (e w hw)),
    ← sum_div, sumMargSet _ h, div_self (positive_margin M _ _).ne']

private theorem tiny (M : Model G fun i => Fin (card i)) {S : Finset (Fin n)}
    (hc : ∀ i ∈ S, card i = 1) (z : ∀ i, Fin (card i)) :
    off S z = {z} ∧ (∀ D, cond M.joint S D z = 1) ∧
    ∀ D, cond M.joint D S z = cond M.joint D ∅ z := by
  have eq (i) (hi : i ∈ S) (v w : Fin (card i)) : v = w :=
    (show Subsingleton (Fin (card i)) by rw [hc i hi]; infer_instance).elim _ _
  have he (D) : marg M.joint (S ∪ D) z = marg M.joint D z := by
    unfold marg
    apply sum_congr _ (fun _ _ => rfl)
    ext w
    simp only [mem_filter,mem_univ,true_and,mem_union,or_imp,forall_and]
    exact and_iff_right fun i hi => eq i hi _ _
  refine ⟨?_,fun D => ?_,fun D => ?_⟩
  · ext w
    simp only [mem_singleton]
    constructor
    · intro h
      exact funext fun i => if hi : i ∈ S then eq i hi _ _ else offAgree h _ hi
    · rintro rfl; simp [off]
  · rw [cond,he,div_self (positive_margin M _ _).ne']
  · have e := he ∅
    rw [union_empty] at e
    rw [cond,cond,union_comm D,he,union_empty,e]

private theorem tiny_score (hr : Binding R t y)
    (M : Model G fun i => Fin (card i)) (z : ∀ i, Fin (card i))
    (hc : (∀ i ∈ R 2, card i = 1) ∨ (∀ i ∈ R 3, card i = 1)) :
    (F.bindSets R).eval M.joint z = cond M.joint {y} ∅ z := by
  obtain ⟨_,_,tb,_,yb,ab⟩ := apart hr
  rw [eval_score hr,score,splitSum ab]
  rcases hc with h|h
  · rw [(tiny M h z).1,sum_singleton]
    have e (w) (hw : w ∈ off (R 3) z) :
        cond M.joint {y} (R 2) w = cond M.joint {y} ∅ z := by
      rw [(tiny M h w).2.2]
      apply cond_congr
      simpa using offAgree hw y yb
    rw [sum_congr rfl (fun w hw => by
      rw [(tiny M h w).2.1,one_mul,e w hw] : ∀ w ∈ off (R 3) z, _ = cond M.joint (R 3) {t} w * cond M.joint {y} ∅ z),
      ← sum_mul,sumTotal M (by simpa using tb),one_mul]
  · simp only [(fun w => (tiny M h w).1),sum_singleton,(fun w => (tiny M h w).2.1),
      one_mul,(fun w => (tiny M h w).2.2)]
    have e (w) (hw : w ∈ off (R 2) z) : cond M.joint (R 2) ∅ w * cond M.joint {y} (R 2) w =
        marg M.joint (R 2 ∪ {y}) w / marg M.joint ∅ z := by
      rw [mul_comm,cond,cond,union_empty,div_mul_div_cancel₀ (positive_margin M _ _).ne',
        union_comm,marg_empty,marg_empty]
    rw [sum_congr rfl e,← sum_div,sumMargSet _ (by simpa using (apart hr).2.2.2.1),cond,union_empty]

private theorem cuts (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    (S : Finset (Fin n)) → (S = R 2 ∨ S = R 3) → t ∉ ancestors (under G S) {y} := by
  classical
  intro S he hpath
  have hty := (apart hr).1
  let A := S
  have hta : t ∉ A := by rcases he with rfl|rfl <;> simp [A,(apart hr).2.1,(apart hr).2.2.1]
  have hya : y ∉ A := by rcases he with rfl|rfl <;> simp [A,(apart hr).2.2.2.1,(apart hr).2.2.2.2.1]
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
  have hvalid0 := ((hv card).anti hsub) M z
  have hvalid1 := ((hv card).anti hsub) M (x 1)
  have hc : (∀ i ∈ R 2, card i = 1) ∨ (∀ i ∈ R 3, card i = 1) := by
    rcases he with he|he
    · left; rw [← he]; exact W.oneCard
    · right; rw [← he]; exact W.oneCard
  rw [tiny_score hr M _ hc] at hvalid0 hvalid1
  have e : cond M.joint {y} ∅ z = cond M.joint {y} ∅ (x 1) :=
    cond_congr _ _ _ (by simpa using hzy)
  change _ = M.effect t y z at hvalid0
  change _ = M.effect t y (x 1) at hvalid1

  linarith

-- Three assignments witness the three numerators. If each can
-- fail at just one family, at least one of the four demands
-- (T, B, A, or the intervention outcome) can be met without failure.
private abbrev World (n : ℕ) := Fin n → Fin 4

private theorem rare_obstruction (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (good : Fin n → World n → Fin 4 → Prop)
    (hlocal : ∀ i x x', (∀ j ∈ G i, x j = x' j) → good i x = good i x')
    (hd : ∀ i x, good i x 0)
    (w₁ w₂ w₃ z : World n)
    (ht : z t = w₁ t) (hy : z y = w₃ y)
    (zB : ∀ i ∈ R 3, z i = w₁ i) (hB : ∀ i ∈ R 3, w₂ i = z i)
    (zA : ∀ i ∈ R 2, z i = w₂ i) (hA : ∀ i ∈ R 2, w₃ i = z i)
    (p q r : Fin n)
    (h₁ : ∀ i, i ≠ p → good i w₁ (w₁ i))
    (h₂ : ∀ i, i ≠ q → good i w₂ (w₂ i))
    (h₃ : ∀ i, i ≠ r → good i w₃ (w₃ i))
    (c₁ : ∀ x, x t = z t → (∀ i, good i x (x i)) → False)
    (c₂ : ∀ x, (∀ i ∈ R 3, x i = z i) → (∀ i, good i x (x i)) → False)
    (cA : ∀ x, (∀ i ∈ R 2, x i = z i) → (∀ i, good i x (x i)) → False)
    (c₃ : ∀ x, x t = z t → x y = z y → (∀ i, i ≠ t → good i x (x i)) → False) :
    False := by
  classical
  let N : ℝ := Fintype.card (World n)
  let L : ℝ := (1/4 : ℝ)^n
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hl : 0 < L := pow_pos (by norm_num) _
  let e := min 1 ((L*L*L) / (N*N*N*N) / 2)
  have ep : 0 < e := lt_min zero_lt_one (half_pos (div_pos
    (mul_pos (mul_pos hl hl) hl) (mul_pos (mul_pos (mul_pos hn hn) hn) hn)))
  have es : e ≤ 1 := min_le_left _ _
  have small : N*N*N*N*e < L*L*L := by
    rw [mul_comm, ← lt_div_iff₀ (mul_pos (mul_pos (mul_pos hn hn) hn) hn)]
    exact (min_le_right _ _).trans_lt (half_lt_self (by
      exact div_pos (mul_pos (mul_pos hl hl) hl) (mul_pos (mul_pos (mul_pos hn hn) hn) hn)))
  let f (i : Fin n) (x : World n) (v : Fin 4) : ℝ := if good i x v then 1 else e
  have fp (i x v) : 0 < f i x v := by unfold f; split <;> first | exact zero_lt_one | exact ep
  have fle (i x v) : f i x v ≤ 1 := by unfold f; split <;> first | exact le_rfl | exact es
  let d (i : Fin n) (x : World n) := ∑ v, f i x v
  have dlo (i x) : 1 ≤ d i x := by
    have hh := single_le_sum (s := univ) (f := f i x) (fun v _ => (fp i x v).le) (mem_univ 0)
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
  have upper (x : World n) (S : Finset (Fin n)) (h : ¬ ∀ i ∈ S, good i x (x i)) :
      ∏ i ∈ S, M.cpt i x (x i) ≤ e := by
    obtain ⟨i, hin⟩ := not_forall.mp h
    obtain ⟨hiS,hbad⟩ := not_imp.mp hin
    rw [← mul_prod_erase _ _ hiS]
    apply le_trans (mul_le_of_le_one_right (M.pos i x _).le
      (prod_le_one₀ (fun j _ => (M.pos j x _).le) (fun j _ => hi j x)))
    change f i x _ / d i x ≤ e
    rw [show f i x (x i) = e from ite_eq_right hbad]
    exact div_le_self ep.le (dlo i x)
  have lower (x : World n) (k : Fin n) (h : ∀ i, i ≠ k → good i x (x i)) :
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
  have up (P : World n → ℝ) (S : Finset (Fin n)) (z : World n)
      (h : ∀ w, (∀ i ∈ S, w i = z i) → P w ≤ e) : marg P S z ≤ N * e := by
    rw [marg_eq_agree]
    calc
      _ ≤ ∑ _w ∈ agree S z, e := sum_le_sum fun w hw => h w (mem_agree.mp hw)
      _ ≤ ∑ _w : World n, e := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ep.le)
      _ = _ := by simp [N]
  have zT (i) (h : i ∈ ({t} : Finset (Fin n))) : z i = w₁ i := by
    obtain rfl := mem_singleton.mp h
    exact ht
  have u₁ : marg M.joint {t} z ≤ N * e :=
    up _ _ _ fun w hw => upper w univ fun h => c₁ w
      (hw t (by simp)) (fun i => h i (mem_univ _))
  have u₂ : marg M.joint (R 3) z ≤ N * e :=
    up _ _ _ fun w hw => upper w univ fun h => c₂ w hw (fun i => h i (mem_univ _))
  have uA : marg M.joint (R 2) z ≤ N * e :=
    up _ _ _ fun w hw => upper w univ fun h => cA w hw (fun i => h i (mem_univ _))
  have u₃ : M.effect t y z ≤ N * e := by
    apply up
    intro w hw
    unfold Model.doJoint
    split
    next hh =>
      exact upper w _ fun h => c₃ w (hh t (by simp))
        (hw y (by simp)) (fun i hi => h i (by simp [hi]))
    next => exact ep.le
  have lm (S : Finset (Fin n)) (w : World n) (h : ∀ i ∈ S, w i = z i) :
      M.joint w ≤ marg M.joint S z := by
    rw [marg_eq_agree]
    exact single_le_sum (fun w _ => (joint_pos M w).le) (mem_agree.mpr h)
  have l₁ : e * L ≤ marg M.joint (R 3 ∪ {t}) z := by
    apply (lower w₁ p h₁).trans
    apply lm
    intro i hi
    exact (mem_union.mp hi).elim (fun h => (zB i h).symm) (fun h => (zT i h).symm)
  have l₂ : e * L ≤ marg M.joint (R 2 ∪ R 3) z := by
    apply (lower w₂ q h₂).trans
    apply lm
    intro i hi
    exact (mem_union.mp hi).elim (fun h => (zA i h).symm) (hB i)
  have l₃ : e * L ≤ marg M.joint ({y} ∪ R 2) z := by
    apply (lower w₃ r h₃).trans
    apply lm
    intro i hi
    rcases mem_union.mp hi with h | h
    · obtain rfl := mem_singleton.mp h
      exact hy.symm
    · exact hA i h
  have hval := hv (fun _ => 4) M z
  rw [eval_score hr,score] at hval
  have one : cond M.joint (R 2) (R 3) z *
      (cond M.joint (R 3) {t} z * cond M.joint {y} (R 2) z) ≤ N * e := by
    apply le_trans _ u₃
    rw [← hval]
    have nn (S H : Finset (Fin n)) (w : World n) : 0 ≤ cond M.joint S H w :=
      (div_pos (positive_margin _ _ _) (positive_margin _ _ _)).le
    exact single_le_sum (fun w _ => mul_nonneg (nn _ _ w)
      (mul_nonneg (nn _ _ w) (nn _ _ w))) (by simp [off])
  rw [cond,cond,cond,div_mul_div_comm,div_mul_div_comm,
    div_le_iff₀ (mul_pos (positive_margin M _ _)
      (mul_pos (positive_margin M _ _) (positive_margin M _ _)))] at one
  have lo := mul_le_mul l₂ (mul_le_mul l₁ l₃ (mul_pos ep hl).le (positive_margin M _ _).le)
    (mul_pos (mul_pos ep hl) (mul_pos ep hl)).le (positive_margin M _ _).le
  have up' := mul_le_mul_of_nonneg_left (mul_le_mul u₂
    (mul_le_mul u₁ uA (positive_margin M _ _).le (mul_pos hn ep).le)
    (mul_pos (positive_margin M _ _) (positive_margin M _ _)).le (mul_pos hn ep).le)
      (mul_pos hn ep).le
  have bad := lo.trans (one.trans up')
  have hh := mul_lt_mul_of_pos_right small (mul_pos (mul_pos ep ep) ep)
  linarith only [hh,bad]

-- Each ancestral family must use one of the three assignments.
-- At a member of B the first two labels may be exchanged, and at
-- a member of A the last two labels may be exchanged.
private structure Paint (G : Graph (Fin n)) (A B Z D : Finset (Fin n))
    (p q r : Fin n) (L U : Fin n → Prop) : Prop where
  dis : ∀ i, L i → ¬ U i
  left : p ∈ ancestors (bar G D) Z → p ∉ D → ¬ L p
  mid : q ∈ ancestors (bar G D) Z → L q ∨ U q
  right : r ∈ ancestors (bar G D) Z → ¬ U r
  lstep : ∀ i ∈ ancestors (bar G D) Z, ∀ j ∈ bar G D i, j ∉ B → (L i ↔ L j)
  ustep : ∀ i ∈ ancestors (bar G D) Z, ∀ j ∈ bar G D i, j ∉ A → (U i ↔ U j)

variable {Z E : Finset (Fin n)} {p q r : Fin n} {L U : Fin n → Prop}

private theorem alternatives (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (p q r : Fin n) :
    (∃ L U, Paint G (R 2) (R 3) {t} ∅ p q r L U ∧ L t ∧ ¬ U t) ∨
    (∃ L U, Paint G (R 2) (R 3) (R 3) ∅ p q r L U ∧ ∀ i ∈ R 3, ¬ U i) ∨
    (∃ L U, Paint G (R 2) (R 3) (R 2) ∅ p q r L U ∧ ∀ i ∈ R 2, ¬ L i) ∨
    (∃ L U, Paint G (R 2) (R 3) {y} {t} p q r L U ∧ U y ∧ ¬ L y) := by
  classical
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  let a : World n := fun i => if i ∈ R 3 then 2 else 1
  let b : World n := fun _ => 2
  let c : World n := fun i => if i ∈ R 2 then 2 else 3
  let z : World n := fun i => if i = t then 1 else if i = y then 3 else 2
  let fits (w : World n) (i : Fin n) (x : World n) (v : Fin 4) :=
    v = w i ∧ ∀ j ∈ G i, x j = w j
  let good (i : Fin n) (x : World n) (v : Fin 4) :=
    v = 0 ∨ (i ≠ p ∧ fits a i x v) ∨ (i ≠ q ∧ fits b i x v) ∨ (i ≠ r ∧ fits c i x v)
  have mk (Z E : Finset (Fin n)) (x : World n)
      (fix : ∀ i ∈ E, x i = 1 ∧ i ∉ R 3)
      (obs : ∀ i ∈ Z, x i ≠ 0) (h : ∀ i ∉ E, good i x (x i)) :
      ∃ L U, Paint G (R 2) (R 3) Z E p q r L U ∧
        (∀ i ∈ Z, i ∉ R 3 → (L i ↔ x i = 1)) ∧
        (∀ i ∈ Z, i ∉ R 2 → (U i ↔ x i = 3)) := by
    let K := bar G E
    let S := ancestors K Z
    have he {i j} (hj : j ∈ K i) : i ∉ E ∧ j ∈ G i := by
      by_cases e : i ∈ E
      · simp [K,bar,e] at hj
      · exact ⟨e,by simpa [K,bar,e] using hj⟩
    have nz : ∀ i ∈ S, x i ≠ 0 := by
      refine back_prop K Z _ obs ?_
      intro i hi j hj
      obtain ⟨ie,hj⟩ := he hj
      rcases (h i ie).resolve_left hi with h1|h2|h3
      · rw [h1.2.2 _ hj]; simp [a]; split <;> decide
      · rw [h2.2.2 _ hj]; decide
      · rw [h3.2.2 _ hj]; simp [c]; split <;> decide
    let OK (i : Fin n) (d : Fin 4) :=
      (i = p → i ∉ E → d ≠ 1) ∧ (i = q → d = 1 ∨ d = 3) ∧ (i = r → d ≠ 3) ∧
      ∀ j ∈ insert i (K i), (j ∉ R 3 → (d = 1 ↔ x j = 1)) ∧
                            (j ∉ R 2 → (d = 3 ↔ x j = 3))
    have ex (i) : ∃ d, i ∈ S → OK i d := by
      by_cases hi : i ∈ S
      case neg => exact ⟨0,fun h => (hi h).elim⟩
      by_cases ei : i ∈ E
      · refine ⟨1,fun _ => ⟨fun _ h => (h ei).elim,fun _ => Or.inl rfl,fun _ => by decide,?_⟩⟩
        intro j hj
        obtain rfl := (mem_insert.mp hj).resolve_right (fun h => (he h).1 ei)
        simp [(fix _ ei).1]
      have all (w : World n) (hw : fits w i x (x i)) (j) (hj : j ∈ insert i (K i)) :
          x j = w j := (mem_insert.mp hj).elim (by rintro rfl; exact hw.1)
            (fun e => hw.2 _ (he e).2)
      rcases (h _ ei).resolve_left (nz _ hi) with h1|h2|h3
      · refine ⟨1,fun _ => ⟨fun e => (h1.1 e).elim,fun _ => Or.inl rfl,fun _ => by decide,?_⟩⟩
        intro j hj
        rw [all _ h1.2 j hj]
        constructor
        · intro e; simp [a,e]
        · intro; unfold a; split <;> decide
      · refine ⟨2,fun _ => ⟨fun _ _ => by decide,fun e => (h2.1 e).elim,fun _ => by decide,?_⟩⟩
        intro j hj
        rw [all _ h2.2 j hj]
        simp [b]
      · refine ⟨3,fun _ => ⟨fun _ _ => by decide,fun _ => Or.inr rfl,fun e => (h3.1 e).elim,?_⟩⟩
        intro j hj
        rw [all _ h3.2 j hj]
        constructor
        · intro; unfold c; split <;> decide
        · intro e; simp [c,e]
    choose d hd using ex
    have base (i) (hi : i ∈ S) := (hd i hi).2.2.2 i (mem_insert_self _ _)
    refine ⟨fun i => d i = 1,fun i => d i = 3,⟨fun _ e => by rw [e]; decide,fun h => (hd _ h).1 rfl,
      fun h => (hd _ h).2.1 rfl,fun h => (hd _ h).2.2.1 rfl,?_,?_⟩,
      fun i h => (base _ (seed_mem_ancestors _ _ h)).1,
      fun i h => (base _ (seed_mem_ancestors _ _ h)).2⟩
    · intro i hi j hj e
      exact ((hd _ hi).2.2.2 _ (mem_insert_of_mem hj) |>.1 e).trans
        ((base j (ancestors_parent_closed K Z hi hj)).1 e).symm
    · intro i hi j hj e
      exact ((hd _ hi).2.2.2 _ (mem_insert_of_mem hj) |>.2 e).trans
        ((base j (ancestors_parent_closed K Z hi hj)).2 e).symm
  have zt : z t = 1 := by simp [z]
  have zy : z y = 3 := by simp [z,ty.symm]
  have zB (i) (hi : i ∈ R 3) : z i = 2 := by
    simp [z,ne_of_mem_of_not_mem hi tb,ne_of_mem_of_not_mem hi yb]
  have zA (i) (hi : i ∈ R 2) : z i = 2 := by
    simp [z,ne_of_mem_of_not_mem hi ta,ne_of_mem_of_not_mem hi ya]
  by_contra no
  refine rare_obstruction hr hv good ?_ (fun _ _ => Or.inl rfl) a b c z
    (by simp [a,zt,tb]) (by simp [c,zy,ya])
    (fun i hi => by simp [zB i hi,a,hi]) (fun i hi => (zB i hi).symm)
    zA (fun i hi => by simp [zA i hi,c,hi]) p q r
    (fun i h => Or.inr (Or.inl ⟨h,rfl,fun _ _ => rfl⟩))
    (fun i h => Or.inr (Or.inr (Or.inl ⟨h,rfl,fun _ _ => rfl⟩)))
    (fun i h => Or.inr (Or.inr (Or.inr ⟨h,rfl,fun _ _ => rfl⟩))) ?_ ?_ ?_ ?_
  · intro i x x' h
    funext v
    have e (w) : fits w i x v = fits w i x' v := by
      unfold fits
      congr 1
      exact propext (forall₂_congr fun j hj => by rw [h j hj])
    simp only [good,e]
  · intro x ht hx
    obtain ⟨L,U,h,hL,hU⟩ := mk {t} ∅ x (by simp) (by simp [ht,zt]) (fun i _ => hx i)
    exact no (.inl ⟨L,U,h,(hL _ (mem_singleton_self _) tb).mpr (ht.trans zt),by rw [hU _ (mem_singleton_self _) ta,ht,zt]; decide⟩)
  · intro x hb hx
    have e (i) (hi : i ∈ R 3) := (hb _ hi).trans (zB _ hi)
    obtain ⟨L,U,h,_,hU⟩ := mk (R 3) ∅ x (by simp)
      (fun i hi => by rw [e _ hi]; decide) (fun i _ => hx i)
    exact no (.inr (.inl ⟨L,U,h,fun i hi hu => by
      have E := (hU _ hi (disjoint_right.mp ab hi)).mp hu
      rw [e _ hi] at E; contradiction⟩))
  · intro x ha hx
    have e (i) (hi : i ∈ R 2) := (ha _ hi).trans (zA _ hi)
    obtain ⟨L,U,h,hL,_⟩ := mk (R 2) ∅ x (by simp)
      (fun i hi => by rw [e _ hi]; decide) (fun i _ => hx i)
    exact no (.inr (.inr (.inl ⟨L,U,h,fun i hi hl => by
      have E := (hL _ hi (disjoint_left.mp ab hi)).mp hl
      rw [e _ hi] at E; contradiction⟩)))
  · intro x ht hy hx
    obtain ⟨L,U,h,hL,hU⟩ := mk {y} {t} x (by simp [ht,zt,tb]) (by simp [hy,zy])
      (by simpa using hx)
    apply no
    right; right; right
    refine ⟨L,U,h,(hU _ (mem_singleton_self _) ya).mpr (hy.trans zy),?_⟩
    rw [hL _ (mem_singleton_self _) yb,hy,zy]; decide

private theorem incl {K : Graph (Fin n)} (sub : K.Sub G) :
    ancestors K Z ⊆ ancestors G Z := by
  intro i hi
  obtain ⟨k,hk,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨k,hk,reach_mono sub p⟩

private theorem barred {u : Fin n} (ht : t ∉ ancestors G Z) (h : u ∈ ancestors G Z) :
    u ∈ ancestors (bar G {t}) Z := by
  have a : ∀ i ∈ ancestors G Z, i ∈ ancestors G Z ∧ i ∈ ancestors (bar G {t}) Z := by
    apply back_prop
    · exact fun i hi => ⟨seed_mem_ancestors G _ hi,seed_mem_ancestors _ _ hi⟩
    intro i hi j hj
    have e : i ≠ t := ne_of_mem_of_not_mem hi.1 ht
    exact ⟨ancestors_parent_closed _ _ hi.1 hj,ancestors_parent_closed _ _ hi.2
      (by simpa [bar,e] using hj)⟩
  exact (a u h).2

private def ConstantAlong (G : Graph (Fin n)) (Z S : Finset (Fin n)) (P : Fin n → Prop) :=
  ∀ i ∈ ancestors G Z, ∀ j ∈ G i, j ∉ S → (P i ↔ P j)

private theorem transmit {P : Fin n → Prop} {S : Finset (Fin n)}
    (h : ConstantAlong G Z S P) (b : ∀ i ∈ Z, P i) :
    ∀ i ∈ ancestors (under G S) Z, P i := by
  have aux : ∀ i ∈ ancestors (under G S) Z, i ∈ ancestors G Z ∧ P i := by
    apply back_prop
    · exact fun i hi => ⟨seed_mem_ancestors G _ hi, b i hi⟩
    intro i hi j hj
    obtain ⟨e,o⟩ := mem_sdiff.mp hj
    exact ⟨ancestors_parent_closed G _ hi.1 e,(h i hi.1 j e o).mp hi.2⟩
  exact fun i hi => (aux i hi).2

private theorem ConstantAlong.neg {S : Finset (Fin n)} {P : Fin n → Prop}
    (h : ConstantAlong G Z S P) : ConstantAlong G Z S (fun i => ¬ P i) :=
  fun i hi j hj e => not_congr (h i hi j hj e)

private theorem ConstantAlong.closed {P : Fin n → Prop}
    (h : ConstantAlong G Z Z P) : ClosedOn G Z P := by
  intro c hc i hi ia j hj ja
  have e (u) (hu : u ∈ insert c (G c)) (ua : u ∉ Z) : P c ↔ P u := by
    rcases mem_insert.mp hu with rfl|he
    · rfl
    exact h _ hc _ he ua
  exact (e i hi ia).symm.trans (e j hj ja)

private def Contact (G : Graph (Fin n)) (Z : Finset (Fin n)) (v q : Fin n) :=
  q ∈ ancestors G Z ∧ ∃ p ∈ ancestors (under G Z) {v}, p ∈ ancestors G Z ∧
    ∀ P, P p → ConstantAlong G Z Z P → P q

private theorem Contact.self {v : Fin n} (hq : q ∈ ancestors G Z)
    (h : q ∈ ancestors (under G Z) {v}) : Contact G Z v q :=
  ⟨hq,q,h,hq,fun _ a _ => a⟩

private theorem paintL (h : Paint G A B Z ∅ p q r L U) :
    ConstantAlong G Z B L := by simpa only [ConstantAlong,bar_empty] using h.lstep

private theorem paintU (h : Paint G A B Z ∅ p q r L U) :
    ConstantAlong G Z A U := by simpa only [ConstantAlong,bar_empty] using h.ustep

private theorem paintMid (h : Paint G A B Z ∅ p q r L U) (hq : q ∈ ancestors G Z) :
    L q ∨ U q := h.mid (by simpa using hq)

private theorem paintLeft (h : Paint G A B Z ∅ p q r L U) (hp : p ∈ ancestors G Z) :
    ¬ L p := h.left (by simpa using hp) (notMem_empty _)

private theorem paintRight (h : Paint G A B Z ∅ p q r L U) (hr : r ∈ ancestors G Z) :
    ¬ U r := h.right (by simpa using hr)

private theorem leftContact (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (lb : Contact G (R 3) t q) (qa : q ∈ ancestors (under G (R 3)) (R 2))
    (qy : q ∈ ancestors (under G (R 3)) {y}) : False := by
  obtain ⟨qB,p,pt,pB,link⟩ := lb
  rcases alternatives hr hv p q q with ⟨L,U,h,hL,hu⟩|⟨L,U,h,_⟩|⟨L,U,h,hL⟩|⟨L,U,h,_,hy⟩
  · exact paintLeft h (incl (sub_under _ _) pt) (transmit (paintL h) (by simpa using hL) p pt)
  · exact (paintMid h qB).elim (link _ (paintLeft h pB) (paintL h).neg) (paintRight h qB)
  · have a := incl (sub_under _ _) qa
    exact (paintMid h a).elim (transmit (paintL h).neg hL q qa) (paintRight h a)
  · have e : under (bar G {t}) (R 3) = bar (under G (R 3)) {t} := by
      funext i; by_cases hi : i = t <;> simp [bar,under,hi]
    have a : q ∈ ancestors (under (bar G {t}) (R 3)) {y} := by
      rw [e]; exact barred (cuts hG hr hv _ (.inr rfl)) qy
    have b := incl (sub_under _ _) a
    have d : ConstantAlong (bar G {t}) {y} (R 3) L := h.lstep
    exact (h.mid b).elim (transmit d.neg (by simpa using hy) q a) (h.right b)

private theorem rightContact (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ua : Contact G (R 2) y q) (qb : q ∈ ancestors (under G (R 2)) (R 3))
    (qt : q ∈ ancestors (under G (R 2)) {t}) (hG : Acyclic G) : False := by
  obtain ⟨qA,r,ry,rA,join⟩ := ua
  rcases alternatives hr hv q q r with ⟨L,U,h,hL,hu⟩|⟨L,U,h,hU⟩|⟨L,U,h,_⟩|⟨L,U,h,hU,_⟩
  · have a := incl (sub_under _ _) qt
    exact (paintMid h a).elim (paintLeft h a) (transmit (paintU h).neg (by simpa using hu) q qt)
  · have a := incl (sub_under _ _) qb
    exact (paintMid h a).elim (paintLeft h a) (transmit (paintU h).neg hU q qb)
  · exact (paintMid h qA).elim (paintLeft h qA) (join _ (paintRight h rA) (paintU h).neg)
  · have e : under (bar G {t}) (R 2) = bar (under G (R 2)) {t} := by
      funext i; by_cases hi : i = t <;> simp [bar,under,hi]
    have a : r ∈ ancestors (under (bar G {t}) (R 2)) {y} := by
      rw [e]; exact barred (cuts hG hr hv _ (.inl rfl)) ry
    exact h.right (incl (sub_under _ _) a)
      (transmit (G := bar G {t}) (Z := {y}) (S := R 2) h.ustep (by simpa using hU) _ a)

private def Feeds (G : Graph (Fin n)) (S : Finset (Fin n)) (t q : Fin n) :=
  ∃ i ∈ ancestors (under G S) {t}, q ∈ G i

private theorem rightEnd (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ua : Contact G (R 2) y q) (qb : q ∈ R 3)
    (qt : Feeds G (R 3) t q) : False := by
  obtain ⟨qA,r,ry,rA,join⟩ := ua
  rcases alternatives hr hv q q r with ⟨L,U,h,hL,_⟩|⟨L,U,h,hU⟩|⟨L,U,h,_⟩|⟨L,U,h,hU,_⟩
  · obtain ⟨i,hi,qi⟩ := qt
    have a := incl (sub_under _ _) hi
    have e := transmit (paintL h) (by simpa using hL) i hi
    exact (paintMid h (ancestors_parent_closed _ _ a qi)).elim
      (paintLeft h (ancestors_parent_closed _ _ a qi))
      (fun f => h.dis i e ((paintU h i a q qi (disjoint_right.mp (apart hr).2.2.2.2.2 qb)).mpr f))
  · have a := seed_mem_ancestors G _ qb
    exact (paintMid h a).elim (paintLeft h a) (hU q qb)
  · exact (paintMid h qA).elim (paintLeft h qA) (join _ (paintRight h rA) (paintU h).neg)
  · have e : under (bar G {t}) (R 2) = bar (under G (R 2)) {t} := by
      funext i; by_cases hi : i = t <;> simp [bar,under,hi]
    have a : r ∈ ancestors (under (bar G {t}) (R 2)) {y} := by
      rw [e]; exact barred (cuts hG hr hv _ (.inl rfl)) ry
    exact h.right (incl (sub_under _ _) a)
      (transmit (G := bar G {t}) (Z := {y}) (S := R 2) h.ustep (by simpa using hU) _ a)

private theorem leftEnd (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (lb : Contact G (R 3) t q) (qa : q ∈ R 2)
    (qy : Feeds G (R 2) y q) : False := by
  obtain ⟨qB,p,pt,pB,link⟩ := lb
  rcases alternatives hr hv p q q with ⟨L,U,h,hL,_⟩|⟨L,U,h,_⟩|⟨L,U,h,hL⟩|⟨L,U,h,hy,_⟩
  · exact paintLeft h (incl (sub_under _ _) pt) (transmit (paintL h) (by simpa using hL) p pt)
  · exact (paintMid h qB).elim (link _ (paintLeft h pB) (paintL h).neg) (paintRight h qB)
  · have a := seed_mem_ancestors G _ qa
    exact (paintMid h a).elim (hL _ qa) (paintRight h a)
  · obtain ⟨i,hi,qi⟩ := qy
    have e : under (bar G {t}) (R 2) = bar (under G (R 2)) {t} := by
      funext i; by_cases hi : i = t <;> simp [bar,under,hi]
    have a : i ∈ ancestors (under (bar G {t}) (R 2)) {y} := by
      rw [e]; exact barred (cuts hG hr hv _ (.inl rfl)) hi
    have b := incl (sub_under _ _) a
    have it := ne_of_mem_of_not_mem hi (cuts hG hr hv _ (.inl rfl))
    have d : q ∈ bar G {t} i := by simpa [bar,it] using qi
    have u := transmit (G := bar G {t}) (Z := {y}) (S := R 2) h.ustep (by simpa using hy) _ a
    have m := ancestors_parent_closed _ _ b d
    exact h.dis i ((h.lstep i b q d (disjoint_left.mp (apart hr).2.2.2.2.2 qa)).mpr
      ((h.mid m).resolve_right (h.right m))) u

private theorem noCommon (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (qt : q ∈ ancestors G {t}) (qa : q ∈ ancestors G (R 2)) (qb : q ∈ ancestors G (R 3))
    (qy : q ∈ ancestors (bar G {t}) {y}) (ne : q ≠ t) : False := by
  have aux {Z : Finset (Fin n)} {L U} (h : Paint G (R 2) (R 3) Z ∅ q q q L U)
      (a : q ∈ ancestors G Z) := (paintMid h a).elim (paintLeft h a) (paintRight h a)
  rcases alternatives hr hv q q q with ⟨L,U,h,_⟩|⟨L,U,h,_⟩|⟨L,U,h,_⟩|⟨L,U,h,_⟩
  · exact aux h qt
  · exact aux h qb
  · exact aux h qa
  · exact (h.mid qy).elim (h.left qy (by simp [ne])) (h.right qy)

variable {S V : Finset (Fin n)} {i j c v w : Fin n}

private theorem along {i j : Fin n} (p : Reach G i j) (h : j ∈ ancestors G S) :
    i ∈ ancestors G S :=
  Relation.ReflTransGen.head_induction_on p h (fun e _ ih => ancestors_parent_closed _ _ ih e)

private theorem toSet (p : Reach G i j) (h : j ∈ S) : i ∈ ancestors G S :=
  along p (seed_mem_ancestors _ _ h)

private theorem constContact (G : Graph (Fin n)) (S : Finset (Fin n)) (v : Fin n) :
    ConstantAlong G S S (Contact G S v) := by
  intro c hc j hj js
  have ha := ancestors_parent_closed _ _ hc hj
  constructor
  · rintro ⟨_,p,hp,ps,link⟩
    exact ⟨ha,p,hp,ps,fun P h k => (k c hc j hj js).mp (link P h k)⟩
  · rintro ⟨_,p,hp,ps,link⟩
    exact ⟨hc,p,hp,ps,fun P h k => (k c hc j hj js).mpr (link P h k)⟩

private theorem outside (d : Disjoint S V) (h : i ∈ ancestors (under G S) V) : i ∉ S := by
  refine back_prop (under G S) V (fun j => j ∉ S) (fun _ e => disjoint_right.mp d e)
    (fun _ _ _ e => (mem_sdiff.mp e).2) i h

private theorem contactOfMem (hs : i ∈ ancestors G S)
    (h : i ∈ ancestors (under G S) V) : ∃ v ∈ V, Contact G S v i := by
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
  exact ⟨v,hv,Contact.self hs (toSet p (mem_singleton_self _))⟩

-- A remaining variable must touch the indicated component, either
-- through a parent, or through its own family.
private theorem touches (d : Disjoint S V) (hs : i ∈ S)
    (h : ¬ DSep G V {i} (S \ {i})) :
    ∃ v ∈ V, Feeds G S v i ∨ ∃ c, Contact G S v c ∧ i ∈ insert c (G c) := by
  classical
  by_contra hn
  let P (j : Fin n) := j ∉ S ∧ (j ∈ ancestors (under G S) V ∨ ∃ v ∈ V, Contact G S v j)
  apply h
  refine sep_coloring P (fun j hj => ⟨disjoint_right.mp d hj,
    Or.inl (seed_mem_ancestors _ _ hj)⟩) ?_ ?_
  · intro j hj e
    exact e.1 (by rwa [mem_singleton.mp hj])
  rw [union_assoc,singleton_union,← erase_eq,insert_erase hs,erase_eq]
  intro c hc j hj js k hk ks
  by_cases a : c ∈ ancestors G S
  · have iffC (u) (hu : u ∈ insert c (G c)) (us : u ∉ S \ {i}) :
        P u ↔ ∃ v ∈ V, Contact G S v c := by
      have m (nu : u ∉ S) (v : Fin n) : Contact G S v c ↔ Contact G S v u := by
        rcases mem_insert.mp hu with rfl|he
        · rfl
        exact constContact G S v c a u he nu
      constructor
      · rintro ⟨nu,e⟩
        have hcu : u ∈ ancestors G S := by
          rcases mem_insert.mp hu with rfl|he
          · exact a
          exact ancestors_parent_closed _ _ a he
        obtain ⟨v,hv,ct⟩ := e.elim (contactOfMem hcu) id
        exact ⟨v,hv,(m nu v).mpr ct⟩
      · rintro ⟨v,hv,ct⟩
        have nu : u ∉ S := by
          intro hh
          have e := mem_singleton.mp (by_contra fun h => us (mem_sdiff.mpr ⟨hh,h⟩) : u ∈ ({i} : Finset _))
          exact hn ⟨v,hv,.inr ⟨c,ct,e ▸ hu⟩⟩
        exact ⟨nu,.inr ⟨v,hv,(m nu v).mp ct⟩⟩
    exact (iffC _ hj js).trans (iffC _ hk ks).symm
  · obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    have vv := (mem_union.mp hv).resolve_right (fun e => a (toSet p e))
    have f := (reach_cut_last (Z := S) p).resolve_right a
    have ok (u) (hu : u ∈ insert c (G c)) (us : u ∉ S \ {i}) : P u := by
      rcases mem_insert.mp hu with rfl|he
      · exact ⟨fun e => a (seed_mem_ancestors _ _ e),.inl (toSet f vv)⟩
      have ne : u ≠ i := by
        rintro rfl
        exact hn ⟨v,vv,.inl ⟨c,toSet f (mem_singleton_self _),he⟩⟩
      have ns : u ∉ S := fun e => us (mem_sdiff.mpr ⟨e,by simp [ne]⟩)
      exact ⟨ns,.inl (toSet (f.head (mem_sdiff.mpr ⟨he,ns⟩)) vv)⟩
    exact iff_of_true (ok _ hj js) (ok _ hk ks)

private theorem touchesOne (hs : i ∈ S) (hv : v ∉ S)
    (h : ¬ DSep G {v} {i} (S \ {i})) :
    Feeds G S v i ∨ ∃ c, Contact G S v c ∧ i ∈ insert c (G c) := by
  simpa using touches (by simpa using hv) hs h

private theorem Contact.relay (h : Contact G S v i) (g : Contact G S w i) :
    ∃ q, Contact G S v q ∧ q ∈ ancestors (under G S) {w} := by
  obtain ⟨_,q,hq,qa,r⟩ := g
  refine ⟨q,?_,hq⟩
  by_contra hn
  exact r _ hn (constContact G S v).neg h

private def Crossing (G : Graph (Fin n)) (S V : Finset (Fin n)) (v : Fin n) :=
  ∃ q, Contact G S v q ∧ q ∈ ancestors (under G S) V

private def Essential (G : Graph (Fin n)) (S V : Finset (Fin n)) (v : Fin n) :=
  ∀ i ∈ S, ¬ DSep G V {i} (S \ {i}) ∧ ¬ DSep G {v} {i} (S \ {i})

private theorem Below (hG : Acyclic G) (d : Disjoint S V) (vs : v ∉ S)
    (red : Essential G S V v) (no : ¬ Crossing G S V v) :
    ∀ i ∈ S, i ∈ ancestors G V ∨ Reach G i v := by
  classical
  intro i hi
  by_contra hn
  obtain ⟨r,rank⟩ := hG
  let K := S.filter fun j => ¬ (j ∈ ancestors G V ∨ Reach G j v)
  obtain ⟨j,hj,mx⟩ := K.exists_max_image r ⟨i,mem_filter.mpr ⟨hi,hn⟩⟩
  obtain ⟨js,noJ⟩ := mem_filter.mp hj
  have noC {u} (a : j ∈ insert u (G u)) (b : u ∈ ancestors G S) : j = u := by
    rcases mem_insert.mp a with e|e
    · exact e
    obtain ⟨z,hz,f⟩ := (mem_ancestors_iff_reaches _ _ _).mp b
    have p : Reach G j z := f.head e
    exact ((not_lt_of_ge (mx z (mem_filter.mpr ⟨hz,fun h =>
      noJ (h.imp (along p) (p.trans ·))⟩))) ((rank _ _ e).trans_le (reach_rank rank f))).elim
  have ff {u} (f : Feeds G S u j) : Reach G j u := by
    obtain ⟨k,hk,e⟩ := f
    exact ((mem_ancestors_singleton_iff _ _ _).mp (incl (sub_under _ _) hk)).head e
  rcases touchesOne js vs (red j js).2 with f|⟨c,l,a⟩
  · exact noJ (.inr (ff f))
  obtain rfl := noC a l.1
  obtain ⟨w,hw,f|⟨k,m,b⟩⟩ := touches d js (red _ js).1
  · exact noJ (.inl (toSet (ff f) hw))
  have e := noC b m.1
  subst k
  obtain ⟨q,cq,hq⟩ := l.relay m
  exact no ⟨q,cq,toSet ((mem_ancestors_singleton_iff _ _ _).mp hq) hw⟩

-- Either encounter V before S or reach the destination without
-- using V on the way.
private theorem avoid (ns : i ∉ ancestors (under G S) V)
    (h : i ∈ ancestors G S) : i ∈ ancestors (under G V) S := by
  revert ns
  refine back_prop G S (fun j => j ∉ ancestors (under G S) V →
    j ∈ ancestors (under G V) S) (fun _ m _ => seed_mem_ancestors _ _ m) ?_ i h
  intro c hc j hj e
  by_cases a : j ∈ S
  · exact seed_mem_ancestors _ _ a
  have d : c ∉ ancestors (under G S) V :=
    fun f => e (ancestors_parent_closed _ _ f (mem_sdiff.mpr ⟨hj,a⟩))
  exact ancestors_parent_closed _ _ (hc d) (mem_sdiff.mpr
    ⟨hj,fun f => e (seed_mem_ancestors _ _ f)⟩)

private theorem avoidMore (ns : i ∉ ancestors (under G S) V)
    (h : i ∈ ancestors (under G S) Z) : i ∈ ancestors (under G V) Z := by
  obtain ⟨k,hk,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
  have f := (reach_cut_last (Z := V) p).resolve_right ns
  exact toSet (reach_mono (G := under (under G S) V) (H := under G V)
    (fun _ _ e => mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp e).1).1,(mem_sdiff.mp e).2⟩) f) hk

-- The two instances of these hypotheses are the two endpoint
-- obstructions furnished by the three assignments.
private theorem reverseCross (hG : Acyclic G) (d : Disjoint S V) (vs : v ∉ S)
    (red : Essential G S V v) (no : ¬ Crossing G S V v)
    (block : ∀ q, Contact G V w q → q ∈ ancestors (under G V) S →
      q ∈ ancestors (under G V) {v} → False)
    (direct : ∀ q, Contact G V w q → q ∈ S → Feeds G S v q → False) :
    ¬ Crossing G V S w := by
  have down := Below hG d vs red no
  -- An opposite contact cannot reach a member of S that has no path to V.
  have lift {q j} (f : Contact G V w q) (h : Reach (under G V) q j)
      (sj : j ∈ ancestors (under G V) S) : j ∈ ancestors G V := by
    by_contra n
    obtain ⟨s,hs,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp sj
    have ne : s ∉ ancestors G V := fun g => n (along (reach_mono (sub_under _ _) p) g)
    have e := (reach_cut_last (Z := V) ((down s hs).resolve_left ne)).resolve_right ne
    exact block q f (along h sj) (toSet ((h.trans p).trans e) (mem_singleton_self _))
  have opp {q j} (f : Contact G V w q) (a : q ∈ G j) (o : q ∉ V)
      (sj : j ∈ ancestors (under G V) S) : Contact G V w j :=
    (constContact G V w _ (lift f (.single (mem_sdiff.mpr ⟨a,o⟩)) sj) _ a o).mpr f
  have ns {j} (h : Contact G S v j) : j ∉ ancestors (under G S) V :=
    fun e => no ⟨_,h,e⟩
  have sv {j} (h : Contact G S v j) := avoid (ns h) h.1
  have nv {j} (h : Contact G S v j) : j ∉ V :=
    fun e => ns h (seed_mem_ancestors _ _ e)
  have dis (j) (h : Contact G S v j) (g : Contact G V w j) : False := by
    obtain ⟨p,hp,pa,k⟩ := h.2
    let P (i) := Contact G S v i → ¬ Contact G V w i
    have base : P p := fun a b => block p b (sv a) (avoidMore (ns a) hp)
    have cp : ConstantAlong G S S P := by
      intro c hc i hi os
      have eq := constContact G S v c hc i hi os
      constructor
      · exact fun x a b => x (eq.mpr a) (opp b hi (nv a) (sv (eq.mpr a)))
      · intro x a b
        exact x (eq.mp a) ((constContact G V w c b.1 i hi (nv (eq.mp a))).mp b)
    exact k P base cp h g
  have sb (s) (hs : s ∈ S) (g : Contact G V w s) : False := by
    rcases touchesOne hs vs (red _ hs).2 with a|⟨c,hc,e⟩
    · exact direct s g hs a
    rcases mem_insert.mp e with rfl|e
    · exact dis _ hc g
    exact dis _ hc (opp g e (disjoint_left.mp d hs) (sv hc))
  rintro ⟨q,g,e⟩
  obtain ⟨j,hj,h⟩ := (mem_ancestors_iff_reaches _ _ _).mp e
  have ja := lift g h (seed_mem_ancestors _ _ hj)
  apply sb j hj
  have prop : Contact G V w q ↔ Contact G V w j := by
    clear hj
    induction h with
    | refl => rfl
    | @tail i j p a ih =>
      obtain ⟨a,o⟩ := mem_sdiff.mp a
      exact (ih (ancestors_parent_closed G _ ja a)).trans
        (constContact G V w j ja i a o).symm
  exact prop.mp g

variable {S V : Finset (Fin n)} {i j c v w : Fin n}

private theorem via_noCross (h : ¬ Crossing G S V v) (_d : Disjoint S V)
    (a : v ∈ ancestors G S) : DSep G V {v} S := by
  have neg (i) (hi : i ∈ ancestors (under G S) V) : ¬ Contact G S v i :=
    fun e => h ⟨i,e,hi⟩
  apply DSep.symm
  refine sep_coloring (Contact G S v) ?_ (fun i hi => neg i (seed_mem_ancestors _ _ hi)) ?_
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact Contact.self a (seed_mem_ancestors _ _ (mem_singleton_self _))
  intro c hc j hj js k hk ks
  by_cases m : c ∈ ancestors G S
  · exact (constContact G S v).closed _ m j hj js k hk ks
  obtain ⟨u,hu,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  rcases mem_union.mp hu with hu|hu
  · rcases mem_union.mp hu with hu|hu
    · obtain rfl := mem_singleton.mp hu
      exact (m (along p a)).elim
    have g := (reach_cut_last (Z := S) p).resolve_right m
    have f (i) (hi : i ∈ insert c (G c)) (ni : i ∉ S) : ¬ Contact G S v i := by
      apply neg
      rcases mem_insert.mp hi with rfl|he
      · exact toSet g hu
      exact toSet (g.head (mem_sdiff.mpr ⟨he,ni⟩)) hu
    exact iff_of_false (f _ hj js) (f _ hk ks)
  exact (m (toSet p hu)).elim

private theorem descends (hG : Acyclic G) (d : Disjoint S V)
    (hs : ∀ i ∈ S, i ∈ ancestors G V ∨ Reach G i v)
    (hv : ∀ i ∈ V, i ∈ ancestors G S ∨ Reach G i w) :
    ∀ i ∈ S ∪ V, Reach G i v ∨ Reach G i w := by
  classical
  intro i hi
  by_contra hn
  obtain ⟨r,rank⟩ := hG
  let K := (S ∪ V).filter fun i => ¬ (Reach G i v ∨ Reach G i w)
  obtain ⟨j,hj,mx⟩ := K.exists_max_image r ⟨i,mem_filter.mpr ⟨hi,hn⟩⟩
  obtain ⟨jj,no⟩ := mem_filter.mp hj
  have f (U : Finset (Fin n)) (sub : U ⊆ S ∪ V) (nj : j ∉ U)
      (a : j ∈ ancestors G U) : False := by
    obtain ⟨u,hu,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp a
    have b := mx u (mem_filter.mpr ⟨sub hu,fun h => no (h.imp (p.trans ·) (p.trans ·))⟩)
    rcases p.cases_tail with e | ⟨k,hk,he⟩
    · exact nj (e ▸ hu)
    exact (not_lt_of_ge b) ((reach_rank rank hk).trans_lt (rank _ _ he))
  rcases mem_union.mp jj with hj|hj
  · exact f V subset_union_right (disjoint_left.mp d hj)
      ((hs _ hj).resolve_right (fun h => no (.inl h)))
  exact f S subset_union_left (disjoint_right.mp d hj)
    ((hv _ hj).resolve_right (fun h => no (.inr h)))

private theorem allUp (hG : Acyclic G) (vs : v ∉ S)
    (red : Essential G S V v)
    (hs : ∀ i ∈ S, i ∈ ancestors G V ∨ Reach G i v)
    (desc : ∀ i ∈ V, Reach G i w ∨ Reach G i v)
    (fork : ∀ i, Reach G i v → i ∈ ancestors G S → i ∈ ancestors G V → Reach G i w → False) :
    ∀ i ∈ S, Reach G i v := by
  classical
  intro i hi
  by_contra hn
  obtain ⟨r,rank⟩ := hG
  let K := S.filter fun u => ¬ Reach G u v
  obtain ⟨j,hj,mx⟩ := K.exists_max_image r ⟨i,mem_filter.mpr ⟨hi,hn⟩⟩
  obtain ⟨js,no⟩ := mem_filter.mp hj
  have jv := (hs j js).resolve_right no
  rcases touchesOne js vs (red j js).2 with ⟨k,hk,e⟩|⟨c,hc,a⟩
  · exact no (((mem_ancestors_singleton_iff _ _ _).mp (incl (sub_under _ _) hk)).head e)
  have eq : j = c := by
    rcases mem_insert.mp a with eq|e
    · exact eq
    obtain ⟨z,hz,f⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc.1
    have p : Reach G j z := f.head e
    exact ((not_lt_of_ge (mx z (mem_filter.mpr ⟨hz,fun h => no (p.trans h)⟩)))
      ((rank _ _ e).trans_le (reach_rank rank f))).elim
  subst c
  obtain ⟨z,hz,f⟩ := (mem_ancestors_iff_reaches _ _ _).mp jv
  have zw := (desc _ hz).resolve_right (fun e => no (f.trans e))
  -- In this component every family is upstream of one of the
  -- endpoints. Its ancestors of v cannot also lead to V and w.
  obtain ⟨p,pt,ps,link⟩ := hc.2
  have pv := (mem_ancestors_singleton_iff _ _ _).mp (incl (sub_under _ _) pt)
  have pp : ConstantAlong G S S (fun k => Reach G k v) := by
    intro k hk u e _
    refine ⟨fun h => h.head e,fun h => ?_⟩
    by_contra noK
    obtain ⟨b,hb,g⟩ := (mem_ancestors_iff_reaches _ _ _).mp hk
    have bv := (hs b hb).resolve_right (fun d => noK (g.trans d))
    obtain ⟨a,ha,vp⟩ := (mem_ancestors_iff_reaches _ _ _).mp bv
    have aw := (desc a ha).resolve_right (fun d => noK (g.trans (vp.trans d)))
    exact fork u h (ancestors_parent_closed _ _ hk e) (along (g.head e) bv)
      (((g.trans vp).trans aw).head e)
  exact no (link _ pv pp)

private theorem sepFork
    (h : ∀ i, i ∈ ancestors G S → i ∈ ancestors G V → False) :
    DSep G S V ∅ := by
  refine sep_coloring (fun i => i ∈ ancestors G S) (fun _ hi => seed_mem_ancestors _ _ hi)
    (fun i hi a => h i a (seed_mem_ancestors _ _ hi)) ?_
  rw [union_empty]
  intro c hc j hj _ k hk _
  have inc (U) (a : c ∈ ancestors G U) : insert c (G c) ⊆ ancestors G U :=
    insert_subset a (fun _ he => ancestors_parent_closed _ _ a he)
  obtain ⟨z,hz,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  rcases mem_union.mp hz with hz|hz
  · have a := inc S (toSet p hz)
    exact iff_of_true (a hj) (a hk)
  · have a := inc V (toSet p hz)
    exact iff_of_false (fun b => h _ b (a hj)) (fun b => h _ b (a hk))

private theorem noCrossCase (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G t y (R 2) (R 3))
    (left : ¬ Crossing G (R 3) (R 2) t)
    (right : ¬ Crossing G (R 2) (R 3) y) (a : t ∉ ancestors G (R 3)) : DSep G (R 3) (R 2) ∅ := by
  obtain ⟨_,_,tb,ya,_,ab⟩ := apart hr
  have ty : ¬ Reach G t y := fun p => cuts hG hr hv _ (.inr rfl)
    (toSet ((reach_cut_last (Z := R 3) p).resolve_right a) (mem_singleton_self _))
  have fork (i) (p : Reach G i t) (b : i ∈ ancestors G (R 3))
      (c : i ∈ ancestors G (R 2)) (f : Reach G i y) : False :=
    noCommon hr hv (toSet p (mem_singleton_self _)) c b
      (barred (fun h => ty ((mem_ancestors_singleton_iff _ _ _).mp h))
        (toSet f (mem_singleton_self _))) (ne_of_mem_of_not_mem b a)
  have db := Below hG ab.symm tb red.2 left
  have da := Below hG ab ya red.1 right
  have bt := allUp hG tb red.2 db (fun i hi =>
    descends hG ab da db i (mem_union_left _ hi)) fork
  have ay := allUp hG ya red.1 da (fun i hi => Or.inl (bt i hi))
    (fun i f c b p => fork i p b c f)
  have sep : DSep G (R 3) (R 2) ∅ := by
    apply sepFork
    intro i b c
    obtain ⟨u,hu,g⟩ := (mem_ancestors_iff_reaches _ _ _).mp b
    obtain ⟨v,hv,f⟩ := (mem_ancestors_iff_reaches _ _ _).mp c
    exact fork i (g.trans (bt u hu)) b c (f.trans (ay v hv))
  exact sep

private theorem ancestorsNested (h : S ⊆ ancestors G V) :
    ancestors G S ⊆ ancestors G V :=
  fun i hi => by
    obtain ⟨j,hj,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
    exact along p (h hj)

private theorem contactAlong (h : Reach (under G S) i j) (a : j ∈ ancestors G S) :
    Contact G S v i ↔ Contact G S v j := by
  induction h with
  | refl => rfl
  | @tail k u p e ih =>
    obtain ⟨e,o⟩ := mem_sdiff.mp e
    exact (ih (ancestors_parent_closed _ _ a e)).trans (constContact G S v u a k e o).symm

end Graph

section Zones
variable {n : ℕ} {G : Graph (Fin n)} {A B S V J : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)} {t y i j q b v w : Fin n}

private def Active (G : Graph (Fin n)) (S V : Finset (Fin n)) (v i : Fin n) :=
  Contact G S v i ∧ ∃ a ∈ V, Contact G S a i

private theorem activeConst : ConstantAlong G S S (Active G S V v) := by
  intro i hi j hj h
  exact and_congr (constContact G _ v _ hi _ hj h)
    (exists_congr fun a => and_congr Iff.rfl (constContact G _ a _ hi _ hj h))

private theorem activeOf (c : Contact G S v i) (a : i ∈ ancestors (under G S) V) :
    Active G S V v i := ⟨c,contactOfMem c.1 a⟩

-- The marked families are the ancestors of the two active regions.
private noncomputable def zone (G : Graph (Fin n)) (S V : Finset (Fin n)) (v w : Fin n) :=
  by classical exact ancestors G (univ.filter fun i => Active G S V v i ∨ Active G V S w i)

private theorem zone_flip : zone G S V v w = zone G V S w v := by
  classical
  unfold zone
  congr 1
  ext i; simp [or_comm]

private theorem zoneUp (c : i ∈ zone G S V v w) (e : j ∈ G i) : j ∈ zone G S V v w := by
  exact ancestors_parent_closed _ _ c e

private theorem inside (c : Active G S V v i) : i ∈ zone G S V v w := by
  classical
  exact seed_mem_ancestors _ _ (mem_filter.mpr ⟨mem_univ _,Or.inl c⟩)

private theorem inZone (c : i ∈ zone G S V v w) : i ∈ ancestors G (S ∪ V) := by
  classical
  refine ancestorsNested ?_ c
  intro a ha
  rcases (mem_filter.mp ha).2 with e|e
  · exact ancestorsNested (subset_union_left.trans (seed_mem_ancestors _ _)) e.1.1
  exact ancestorsNested (subset_union_right.trans (seed_mem_ancestors _ _)) e.1.1

private def LastIn (G : Graph (Fin n)) (J : Finset (Fin n)) (i : Fin n) :=
  i ∈ J ∧ ∀ j ∈ J, i ∉ G j

private theorem zoneLast (c : LastIn G (zone G S V v w) i) :
    (i ∈ S ∧ Active G S V v i) ∨ (i ∈ V ∧ Active G V S w i) := by
  classical
  have helper (S V : Finset (Fin n)) (v w : Fin n)
      (hi : Active G S V v i) (s : LastIn G (zone G S V v w) i) : i ∈ S := by
    by_contra ns
    obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi.1.1
    rcases p.cases_head with e|⟨j,e,f⟩
    · exact ns (e ▸ ha)
    exact s.2 _ (inside ((activeConst _ (toSet f ha) _ e ns).mpr hi)) e
  obtain ⟨j,hj,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp c.1
  rcases p.cases_head with e|⟨k,e,f⟩
  · subst j
    rcases (mem_filter.mp hj).2 with h|h
    · exact .inl ⟨helper S V v w h c,h⟩
    · exact .inr ⟨helper V S w v h (zone_flip ▸ c),h⟩
  exact (c.2 _ (toSet f hj) e).elim

-- A color propagating across the opposite region cannot witness
-- the middle family if the two endpoint tests both fail.
-- Pin the source of the V contact. The assertion about P is only
-- needed for this source.
private def Shield (G : Graph (Fin n)) (S V : Finset (Fin n)) (v w : Fin n) :=
  ∀ b ∈ V, ∀ c, b ∈ insert c (G c) → Contact G S v c → Contact G V w c →
    (∀ p ∈ ancestors (under G V) {w}, p ∈ ancestors G V →
      (∀ P, P p → ConstantAlong G V V P → P c) →
      ∀ P, ConstantAlong G S V P → (∀ a ∈ S, ¬ P a) →
        (p ∈ ancestors G S → ¬ P p) → ¬ P c) → False

private theorem shieldA (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    Shield G (R 2) (R 3) y t := by
  rintro b hb c bc ⟨ca,r,ry,ra,fr⟩ ⟨cb,p,pt,pb,fp⟩ force
  rcases alternatives hr hv p c r with ⟨L,U,h,hL,_⟩|⟨L,U,h,hU⟩|⟨L,U,h,hL⟩|⟨L,U,h,hU,_⟩
  · exact paintLeft h (incl (sub_under _ _) pt) (transmit (paintL h) (by simpa using hL) p pt)
  · have e := (paintMid h cb).resolve_left (fp _ (paintLeft h pb) (paintL h).neg)
    apply hU b hb
    rcases mem_insert.mp bc with rfl|a
    · exact e
    exact (paintU h c cb b a (disjoint_right.mp (apart hr).2.2.2.2.2 hb)).mp e
  · exact (paintMid h ca).elim (force _ pt pb fp L (paintL h) hL (paintLeft h))
      (fr _ (paintRight h ra) (paintU h).neg)
  · have e : under (bar G {t}) (R 2) = bar (under G (R 2)) {t} := by
      funext i; by_cases hi : i = t <;> simp [bar,under,hi]
    have a : r ∈ ancestors (under (bar G {t}) (R 2)) {y} := by
      rw [e]; exact barred (cuts hG hr hv _ (.inl rfl)) ry
    exact h.right (incl (sub_under _ _) a)
      (transmit (G := bar G {t}) (Z := {y}) (S := R 2) h.ustep (by simpa using hU) _ a)

private theorem shieldB (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    Shield G (R 3) (R 2) t y := by
  rintro a ha c ac ⟨cb,p,pt,pb,fp⟩ ⟨ca,r,ry,ra,fr⟩ force
  rcases alternatives hr hv p c r with ⟨L,U,h,hL,_⟩|⟨L,U,h,hU⟩|⟨L,U,h,hL⟩|⟨L,U,h,hU,_⟩
  · exact paintLeft h (incl (sub_under _ _) pt) (transmit (paintL h) (by simpa using hL) p pt)
  · exact (paintMid h cb).elim (fp _ (paintLeft h pb) (paintL h).neg)
      (force _ ry ra fr U (paintU h) hU (paintRight h))
  · have e := (paintMid h ca).resolve_right (fr _ (paintRight h ra) (paintU h).neg)
    apply hL a ha
    rcases mem_insert.mp ac with rfl|a
    · exact e
    exact (paintL h c ca _ a (disjoint_left.mp (apart hr).2.2.2.2.2 ha)).mp e
  · have e : under (bar G {t}) (R 2) = bar (under G (R 2)) {t} := by
      funext i; by_cases hi : i = t <;> simp [bar,under,hi]
    have a : r ∈ ancestors (under (bar G {t}) (R 2)) {y} := by
      rw [e]; exact barred (cuts hG hr hv _ (.inl rfl)) ry
    exact h.right (incl (sub_under _ _) a)
      (transmit (G := bar G {t}) (Z := {y}) (S := R 2) h.ustep (by simpa using hU) _ a)

private def ClosedZone (G : Graph (Fin n)) (J S : Finset (Fin n)) (P : Fin n → Prop) :=
  ∀ i ∈ J, ∀ j ∈ G i, j ∉ S → (P i ↔ P j)

private theorem zonePath {P : Fin n → Prop} (cl : ClosedZone G (zone G S V v w) S P)
    (p : Reach (under G S) i j) (h : j ∈ zone G S V v w) : P i ↔ P j := by
  induction p with
  | refl => rfl
  | @tail k u p e ih =>
    obtain ⟨a,o⟩ := mem_sdiff.mp e
    exact (ih (zoneUp h a)).trans (cl u h k a o).symm

-- Every active component has access to a terminal of the other role.
private theorem escapeZone (hG : Acyclic G) (d : Disjoint S V) (nw : w ∉ V)
    (red : Essential G V S w)
    (block : ∀ i, Contact G S v i → i ∈ ancestors (under G S) V →
      i ∈ ancestors (under G S) {w} → False)
    (direct : ∀ b, Contact G S v b → b ∈ V → Feeds G V w b → False)
    (shield : Shield G S V v w)
    (P : Fin n → Prop) (cl : ClosedZone G (zone G S V v w) S P)
    (start : Active G S V v i) (hp : P i) :
    ∃ j ∈ V, LastIn G (zone G S V v w) j ∧ P j := by
  classical
  by_contra hn
  -- Leaving the ancestry of S gives a terminal in V. Its links to
  -- both S and w follow from the two nonseparations at that terminal.
  have stay {q j} (cq : Contact G S v q) (pq : P q)
      (path : Reach (under G S) q j) (jv : j ∈ ancestors G V) : j ∈ ancestors G S := by
    by_contra out
    obtain ⟨r,rank⟩ := hG
    obtain ⟨k,hk,g⟩ := (mem_ancestors_iff_reaches _ _ _).mp jv
    let K := V.filter fun b => Reach G j b
    obtain ⟨z,hz,mx⟩ := K.exists_max_image r ⟨k,mem_filter.mpr ⟨hk,g⟩⟩
    obtain ⟨zv,jz⟩ := mem_filter.mp hz
    have zs : z ∉ ancestors G S := fun h => out (along jz h)
    have qz := path.trans ((reach_cut_last (Z := S) jz).resolve_right out)
    have cut (u) (hu : u ∈ ancestors G (S ∪ V)) (zu : z ∈ G u) : False := by
      obtain ⟨a,ha,f⟩ := (mem_ancestors_iff_reaches _ _ _).mp hu
      rcases mem_union.mp ha with e|e
      · exact zs (toSet (f.head zu) e)
      exact not_lt_of_ge (mx a (mem_filter.mpr ⟨e,jz.trans (f.head zu)⟩))
        ((rank u z zu).trans_le (reach_rank rank f))
    have one {a u} (c : Contact G V a u) (e : z ∈ insert u (G u)) : Contact G V a z := by
      have eq := (mem_insert.mp e).resolve_right (cut _ (ancestorsNested
        (subset_union_right.trans (seed_mem_ancestors _ _)) c.1))
      rwa [eq]
    have f {a} (e : Feeds G V a z) : Reach G z a := by
      obtain ⟨u,hu,zu⟩ := e
      exact ((mem_ancestors_singleton_iff _ _ _).mp (incl (sub_under _ _) hu)).head zu
    have cz : Contact G V w z := by
      rcases touchesOne zv nw (red z zv).2 with e|⟨u,cu,h⟩
      · exact (block q cq (toSet qz zv) (toSet
          (qz.trans ((reach_cut_last (Z := S) (f e)).resolve_right zs))
          (mem_singleton_self _))).elim
      exact one cu h
    obtain ⟨a,ha,e|⟨u,cu,h⟩⟩ := touches d.symm zv (red z zv).1
    · exact zs (toSet (f e) ha)
    have inz : z ∈ zone G S V v w := by
      rw [zone_flip]; exact inside ⟨cz,a,ha,one cu h⟩
    exact hn ⟨z,zv,⟨inz,fun u hu => cut u (inZone hu)⟩,(zonePath cl qz inz).mp pq⟩
  have nextP {q j} (cq : Active G S V v q) (pq : P q)
      (e : q ∈ G j) (o : q ∉ S) (jv : j ∈ ancestors G V) :
      Active G S V v j ∧ P j := by
    have a := (activeConst j (stay cq.1 pq (.single (mem_sdiff.mpr ⟨e,o⟩)) jv) q e o).mpr cq
    exact ⟨a,(cl j (inside a) q e o).mpr pq⟩
  obtain ⟨b,hb,c⟩ := start.2
  obtain ⟨q,qb,qa,link⟩ := c.2
  have lift : Active G S V v q ∧ P q := by
    by_contra neg
    apply link (fun j => ¬(Active G S V v j ∧ P j)) neg _ ⟨start,hp⟩
    intro j hj k kj os
    apply not_congr
    have e := activeConst (V := V) (v := v) j hj k kj os
    exact ⟨fun a => ⟨e.mp a.1,(cl _ (inside a.1) _ kj os).mp a.2⟩,
      fun a => ⟨e.mpr a.1,(cl _ (inside (e.mpr a.1)) _ kj os).mpr a.2⟩⟩
  have p := (mem_ancestors_singleton_iff _ _ _).mp qb
  have bs := stay lift.1.1 lift.2 p (seed_mem_ancestors _ _ hb)
  have cb := (contactAlong p bs).mp lift.1.1
  have ab := activeOf cb (seed_mem_ancestors _ _ hb)
  have pb := (zonePath cl p (inside ab)).mp lift.2
  obtain ⟨u,cu,bu⟩ := (touchesOne hb nw (red b hb).2).resolve_left (direct b cb hb)
  have au : Active G S V v u ∧ P u := by
    rcases mem_insert.mp bu with rfl|e
    · exact ⟨ab,pb⟩
    exact nextP ab pb e (disjoint_right.mp d hb) cu.1
  apply shield b hb u bu au.1.1 cu
  intro z _ _ path Q hQ noS noZ
  let T (j : Fin n) := Active G S V v j ∧ P j ∧ Q j
  intro h
  refine path (fun j => ¬ T j) (fun a => noZ a.1.1.1 a.2.2) ?_ ⟨au.1,au.2,h⟩
  intro j hj k kj ov
  apply not_congr
  constructor
  · rintro ⟨a,p,h⟩
    have e := (hQ _ a.1.1 _ kj ov).mp h
    have os : k ∉ S := fun g => noS _ g e
    exact ⟨(activeConst _ a.1.1 _ kj os).mp a,(cl _ (inside a) _ kj os).mp p,e⟩
  rintro ⟨a,p,h⟩
  obtain ⟨a',p'⟩ := nextP a p kj (fun g => noS _ g h) hj
  exact ⟨a',p',(hQ _ a'.1.1 _ kj ov).mpr h⟩
end Zones

-- A law-level consequence of validity. For any two numerical tests
-- on t and y, average their regressions on B and A against the joint
-- distribution, then compare with a randomized intervention.
section Moments
variable {n m : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
private abbrev Row (n m : ℕ) := Fin n → Fin m
private abbrev Net (G : Graph (Fin n)) (m : ℕ) := Model G (fun _ => Fin m)
private noncomputable def expectAt (P : Row n m → ℝ) (S : Finset (Fin n))
    (v : Fin n) (g : Fin m → ℝ) (x : Row n m) :=
  marg (fun w => g (w v) * P w) S x / marg P S x

private noncomputable def mixedTarget (M : Net G m) (t y : Fin n) (f g : Fin m → ℝ) :=
  ∑ z, (M.joint z * f (z t)) * ∑ w, g (w y) * M.doJoint {t} z w

private theorem groupBy (S : Finset (Fin n)) (x : Row n m) (P : Row n m → ℝ)
    (g : Row n m → ℝ) (hg : ∀ w z, (∀ i ∈ S, w i = z i) → g w = g z) :
    ∑ w ∈ off S x, marg P S w * g w = ∑ w, P w * g w := by
  have h (w) : marg P S w * g w = marg (fun v => P v * g v) S w := by
    rw [marg_eq_agree,marg_eq_agree,sum_mul]
    exact sum_congr rfl fun v hv => by rw [hg v w (mem_agree.mp hv)]
  have e := sumMargSet (fun v => P v * g v) (A := ∅) (B := S) (by simp) x
  simpa only [h,union_empty,marg_empty] using e

private theorem test_marginal {card : Fin n → ℕ} {A : Finset (Fin n)} (P : (∀ i, Fin (card i)) → ℝ)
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

private theorem weightedPoint (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Net G m) (x : Row n m) :
    (∑ z, M.joint z * (cond M.joint {t} (R 3) (Function.update z t (x t)) *
      cond M.joint {y} (R 2) (Function.update z y (x y)))) =
      marg M.joint {t} x * M.effect t y x := by
  obtain ⟨_,ta,tb,ya,yb,_⟩ := apart hr
  let S := R 2 ∪ R 3
  let g (z : Row n m) := cond M.joint {t} (R 3) (Function.update z t (x t)) *
      cond M.joint {y} (R 2) (Function.update z y (x y))
  have fix (z w : Row n m) (e : ∀ i ∈ S, z i = w i) :
      g z = g w := by
    unfold g
    congr 1
    · apply cond_congr
      intro i hi
      by_cases it : i = t
      · simp [it]
      have b := (mem_union.mp hi).resolve_left (fun h => it (mem_singleton.mp h))
      rw [Function.update_of_ne it,Function.update_of_ne it,e i (mem_union_right _ b)]
    · apply cond_congr
      intro i hi
      by_cases iy : i = y
      · simp [iy]
      have a := (mem_union.mp hi).resolve_left (fun h => iy (mem_singleton.mp h))
      rw [Function.update_of_ne iy,Function.update_of_ne iy,e i (mem_union_left _ a)]
  rw [← groupBy S x M.joint g fix,← hv (fun _ => m) M x,eval_score hr,score,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have e := offAgree hz
  have et : z t = x t := e t (by simp [ta,tb])
  have ey : z y = x y := e y (by simp [ya,yb])
  have a : marg M.joint {t} x = marg M.joint {t} z := marg_congr _ _ (by simpa using et.symm)
  unfold g
  rw [← et,← ey,Function.update_eq_self,Function.update_eq_self,a,cond,cond,cond,cond,
    union_comm {t}]
  unfold S
  have q := (positive_margin M {t} z).ne'
  generalize marg M.joint (R 2 ∪ R 3) z = a₁
  generalize marg M.joint (R 3 ∪ {t}) z = b₁
  generalize marg M.joint ({y} ∪ R 2) z / marg M.joint (R 2) z = c
  calc
    _ = a₁ / marg M.joint (R 3) z * (b₁ * c) := by ring
    _ = _ := by rw [mul_left_comm (marg M.joint {t} z),← mul_assoc (marg M.joint {t} z),
                      mul_div_cancel₀ _ q]

private theorem weightedValid (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Net G m) (f g : Fin m → ℝ) :
    ∑ z, M.joint z * (expectAt M.joint (R 3) t f z * expectAt M.joint (R 2) y g z) =
      mixedTarget M t y f g := by
  obtain ⟨ty,_,tb,ya,_,_⟩ := apart hr
  let h (t y : Fin n) (a b : Fin m) (z : Row n m) :=
    Function.update (Function.update z t a) y b
  have point (z : Row n m) (a b : Fin m) := weightedPoint hr hv M (h t y a b z)
  have ev (S) (v : Fin n) (e : v ∉ S) (k : Fin m → ℝ) (z : Row n m) :
      expectAt M.joint S v k z = ∑ u, k u * cond M.joint {v} S (Function.update z v u) := by
    have eq (u) : marg M.joint S (Function.update z v u) = marg M.joint S z :=
      marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi e) _ _
    rw [expectAt,← test_marginal M.joint v k e z,sum_div]
    simp only [cond,singleton_union,eq,mul_div_assoc]
  classical
  by_cases hm : Nonempty (Fin m)
  case neg =>
    have : IsEmpty (Row n m) := ⟨fun z => hm ⟨z t⟩⟩
    simp [mixedTarget]
  let x : Row n m := fun _ => Classical.choice hm
  have e (a b : Fin m) :
      (∑ z, M.joint z * (cond M.joint {t} (R 3) (Function.update z t a) *
        cond M.joint {y} (R 2) (Function.update z y b))) =
      marg M.joint {t} (Function.update x t a) *
        marg (M.doJoint {t} (Function.update x t a)) (insert y ∅) (h t y a b x) := by
    have p := point x a b
    have et : h t y a b x t = a := by simp [h,ty]
    have ey : h t y a b x y = b := by simp [h]
    rw [Model.effect,M.doJoint_congr {t} (x0' := Function.update x t a) (by simp [et]),
      marg_congr M.joint {t} (z' := Function.update x t a) (by simp [et])] at p
    simpa only [et,ey,insert_empty] using p
  have one (a) :
      (∑ z, M.joint z * (cond M.joint {t} (R 3) (Function.update z t a) *
        expectAt M.joint (R 2) y g z)) = marg M.joint {t} (Function.update x t a) *
        ∑ w, g (w y) * M.doJoint {t} (Function.update x t a) w := by
    rw [← marg_empty (fun w => g (w y) * M.doJoint {t} (Function.update x t a) w) (Function.update x t a), ← test_marginal (M.doJoint {t} (Function.update x t a)) y g (notMem_empty _) _,mul_sum]
    simp only [ev _ y ya, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    rw [mul_left_comm (marg M.joint {t} (Function.update x t a)),← e a b,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  let Q (z : Row n m) := ∑ w, g (w y) * M.doJoint {t} z w
  have aux := groupBy {t} x M.joint (fun z => f (z t) * Q z) (by
    intro z w h
    unfold Q
    rw [h t (mem_singleton_self _),M.doJoint_congr _ h])
  rw [← insert_empty_eq, sum_off_insert (notMem_empty _) x,off_empty,sum_singleton] at aux
  simp only [Function.update_self,insert_empty] at aux
  unfold mixedTarget
  simp only [ev _ t tb, sum_mul,mul_sum]
  rw [sum_comm]
  have hh (a : Fin m) :
      (∑ z, M.joint z * (f a * cond M.joint {t} (R 3) (Function.update z t a) *
        expectAt M.joint (R 2) y g z)) =
      marg M.joint {t} (Function.update x t a) * (f a * Q (Function.update x t a)) := by
    rw [mul_left_comm, show marg M.joint {t} (Function.update x t a) *
      Q (Function.update x t a) = _ from (one a).symm,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [sum_congr rfl (fun a _ => hh a),aux]
  exact sum_congr rfl fun z _ => by rw [← mul_sum, mul_assoc]

end Moments

-- Attach independent signs to shared variables of pairs of families.
-- We use the signs from SetShape06 on the parent and child families
-- of a connected component. Only the terminals need centered tests.
section Perturbation
variable {n m : ℕ} {G : Graph (Fin n)} {t y : Fin n}
  {A B S : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
private abbrev Pair (n : ℕ) := Fin n × Fin n
private abbrev Wire (n : ℕ) := Fin n × Pair n

private structure Patch (G : Graph (Fin n)) (A B : Finset (Fin n)) (t y : Fin n) where
  H : Finset (Fin n)
  E : Finset (Wire n)
  ne : H.Nonempty
  edge : ∀ e ∈ E, e.2.1 ∈ H ∧ e.2.2 ∈ H ∧ e.2.1 ≠ e.2.2 ∧
    e.1 ∈ insert e.2.1 (G e.2.1) ∧ e.1 ∈ insert e.2.2 (G e.2.2)
  connected : ∀ D ⊆ H, D.Nonempty → D ≠ H →
    ∃ e ∈ E, ¬ (e.2.1 ∈ D ↔ e.2.2 ∈ D)
  down : ∀ i ∈ H, ¬ LastIn G H i → ∃ j, (i,i,j) ∈ E ∧ i ∈ G j
  tips : ∀ i, LastIn G H i → (i ∈ A ∧ Contact G A y i) ∨ (i ∈ B ∧ Contact G B t i)
  hidden : ∀ Z, Z = A ∨ Z = B → ∀ D ⊆ H,
    (∃ i ∈ D, LastIn G H i) → (∀ i ∈ D, LastIn G H i → i ∈ Z) →
    ∃ e ∈ E, e.1 ∉ Z ∧ ¬ (e.2.1 ∈ D ↔ e.2.2 ∈ D)
private noncomputable def signs (E : Finset (Wire n))
    (bit : Fin n → Pair n → ℝ) (i : Fin n) :=
    ∏ e ∈ E, ((if i = e.2.1 then bit e.1 e.2 else (1 : ℝ)) *
               (if i = e.2.2 then bit e.1 e.2 else (1 : ℝ)))

private theorem signs_prod (E : Finset (Wire n))
    (bit : Fin n → Pair n → ℝ) (S : Finset (Fin n)) :
    (∏ i ∈ S, signs E bit i) =
    ∏ e ∈ E, ((if e.2.1 ∈ S then bit e.1 e.2 else (1 : ℝ)) *
               (if e.2.2 ∈ S then bit e.1 e.2 else (1 : ℝ))) := by
  unfold signs
  rw [prod_comm]
  simp only [prod_mul_distrib,prod_ite_eq']

private theorem sign_cut {E : Finset (Wire n)}
    {bit bit' : Fin n → Pair n → ℝ} {i : Fin n} {j : Pair n} (S : Finset (Fin n))
    (e : (i,j) ∈ E) (cut : ¬ (j.1 ∈ S ↔ j.2 ∈ S))
    (diff : bit' i j = -bit i j)
    (same : ∀ a b, (a,b) ≠ (i,j) → bit' a b = bit a b) :
    (∏ k ∈ S, signs E bit' k) = -(∏ k ∈ S, signs E bit k) := by
  rw [signs_prod,signs_prod,← mul_prod_erase _ _ e,← mul_prod_erase _ _ e]
  let z (b : Fin n → Pair n → ℝ) (u : Wire n) :=
    (if u.2.1 ∈ S then b u.1 u.2 else 1) * (if u.2.2 ∈ S then b u.1 u.2 else 1)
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

private abbrev Shade (n : ℕ) := Pair n → Bool
private abbrev Colors (n m : ℕ) := Fin (Fintype.card (Fin m × Shade n))

private noncomputable def paint (n m : ℕ) := Fintype.equivFin (Fin m × Shade n)
private noncomputable def core (v : Colors n m) : Fin m := ((paint n m).symm v).1
private noncomputable def tint (v : Colors n m) (j : Pair n) : ℝ :=
  if ((paint n m).symm v).2 j then 1 else -1
private noncomputable def toggle (v : Colors n m) (j : Pair n) : Colors n m :=
  let z := (paint n m).symm v
  paint n m (z.1, Function.update z.2 j (!z.2 j))
private theorem toggled (v : Colors n m) (j : Pair n) :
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

private noncomputable def reverseBit (w : Scene n m) (i : Fin n) (j : Pair n) : Scene n m :=
  Function.update w i (toggle (w i) j)

private theorem reverse_prop (w : Scene n m) (i : Fin n) (j : Pair n) :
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

variable (N : Patch G A B t y)
private noncomputable def marked (K : Fin n → Row n m → ℝ) (i : Fin n) (w : Scene n m) : ℝ :=
  if i ∈ N.H then K i (core ∘ w) * signs N.E (tint ∘ w) i else 0

private theorem markedProd (K : Fin n → Row n m → ℝ) (h : S ⊆ N.H) (w : Scene n m) :
    (∏ i ∈ S, marked N K i w) =
    (∏ i ∈ S, K i (core ∘ w)) * ∏ i ∈ S, signs N.E (tint ∘ w) i := by
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i hi => ite_eq_left (h hi)

private theorem marked_local {K : Fin n → Row n m → ℝ}
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (i : Fin n) (w w' : Scene n m) (h : ∀ j ∈ insert i (G i), w j = w' j) :
    marked N K i w = marked N K i w' := by
  have s : signs N.E (tint ∘ w) i = signs N.E (tint ∘ w') i := by
    apply prod_congr rfl
    intro e he
    obtain ⟨_,_,_,a,b⟩ := N.edge e he
    by_cases ei : i = e.2.1
    · subst i; rw [Function.comp_apply,Function.comp_apply,h e.1 a]
    by_cases ej : i = e.2.2
    · subst i; rw [Function.comp_apply,Function.comp_apply,h e.1 b]
    simp [ei,ej]
  unfold marked
  rw [s,loc i (core ∘ w) (core ∘ w') (fun j hj => congrArg core (h j hj))]
private theorem marked_bound {K : Fin n → (Fin n → Fin m) → ℝ}
    (bound : ∀ i w, |K i w| ≤ 1) (i : Fin n) (w : Scene n m) :
    -1 ≤ marked N K i w := by
  have abs (a : Fin n) (b : Pair n) : |tint (w a) b| = 1 := by
    unfold tint; split <;> norm_num
  apply (abs_le.mp (show |marked N K i w| ≤ 1 from ?_)).1
  unfold marked
  split
  · rw [abs_mul]
    have h : |signs N.E (tint ∘ w) i| = 1 := by
      unfold signs
      rw [show ∀ (s : Finset (Wire n)) (f : Wire n → ℝ), |∏ i ∈ s, f i| = ∏ i ∈ s, |f i| by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s h ih => rw [prod_insert h,prod_insert h,abs_mul,ih]]
      apply prod_eq_one
      intro e _
      rw [abs_mul]
      split_ifs <;> simp [abs]
    rw [h]
    simpa using bound i (core ∘ w)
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

private structure Probe (M : Net G m) (K : Fin n → Row n m → ℝ) : Prop where
  loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w'
  bound : ∀ i w, |K i w| ≤ 1
  norm : ∀ i ∈ N.H, (∀ e ∈ N.E, e.1 = i → e.2.1 ≠ i ∧ e.2.2 ≠ i) →
    ∀ z, ∑ v, M.cpt i z v * K i (Function.update z i v) = 0

variable {M : Net G m} {K : Fin n → Row n m → ℝ}

private theorem marked_norm (hk : Probe N M K) (i : Fin n) (w : Scene n m) :
    ∑ v, (wide M).cpt i w v * marked N K i (Function.update w i v) = 0 := by
  classical
  by_cases hi : i ∈ N.H
  case neg => simp [marked,hi]
  by_cases ha : ∀ e ∈ N.E, e.1 = i → e.2.1 ≠ i ∧ e.2.2 ≠ i
  · have sig (v) : signs N.E (tint ∘ Function.update w i v) i = signs N.E (tint ∘ w) i := by
      apply prod_congr rfl
      intro e he
      by_cases x : e.1 = i
      · simp [(ha _ he x).1.symm,(ha _ he x).2.symm]
      simp only [Function.comp_apply,Function.update_of_ne x]
    simp only [marked,ite_eq_left hi,sig,wide,core_update]
    rw [← (paint n m).sum_comp,Fintype.sum_prod_type]
    simp only [core,Equiv.symm_apply_apply,sum_const,card_univ,nsmul_eq_mul]
    have nn := hk.norm i hi ha (core ∘ w)
    have hs : (Fintype.card (Shade n) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    rw [← zero_mul (signs N.E (tint ∘ w) i),← nn,sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [← mul_assoc,← mul_assoc,mul_div_cancel₀ _ hs]
  push Not at ha
  obtain ⟨⟨u,j⟩,he,e,hj⟩ := ha
  change u = i at e
  subst u
  have ne : j.1 ≠ j.2 := (N.edge _ he).2.2.1
  have cut : ¬ (j.1 ∈ ({i} : Finset _) ↔ j.2 ∈ ({i} : Finset _)) := by
    simp only [mem_singleton]
    intro f
    have a := hj (fun h => ne (h.trans (f.mp h).symm))
    exact ne ((f.mpr a).trans a.symm)
  apply vanish _ _ (fun v => toggle v j) (fun v => (toggled v j).1) (fun _ _ => mem_univ _)
  intro v
  let z := Function.update w i v
  have eq : Function.update w i (toggle v j) = reverseBit z i j := by simp [reverseBit,z]
  have h := reverse_prop z i j
  have wideeq : (wide M).cpt i w (toggle v j) = (wide M).cpt i w v := by
    simp only [wide,(toggled v j).2.1]
  rw [wideeq,eq]
  change _ = -(_ * marked N K i z)
  have sig := sign_cut (bit' := tint ∘ reverseBit z i j) (bit := tint ∘ z) {i} he
    cut h.2.2.1 h.2.2.2
  rw [prod_singleton,prod_singleton] at sig
  simp [marked,hi,h.2.1,sig]

private noncomputable def tilt (hk : Probe N M K) : Model G (fun _ => Colors n m) where
  cpt i w v := (wide M).cpt i w v * (1 + marked N K i (Function.update w i v) / 2)
  local_ i w z e := by
    funext v
    rw [(wide M).local_ _ _ _ e,marked_local N hk.loc i _ (Function.update z i v) (by
      intro j hj
      by_cases a : j = i
      · simp [a]
      rw [Function.update_of_ne a, Function.update_of_ne a,e j ((mem_insert.mp hj).resolve_left a)])]
  pos i w v := mul_pos ((wide M).pos _ _ _) (by
    linarith only [marked_bound N hk.bound i (Function.update w i v)])
  norm i w := by
    simp only [mul_add,mul_one,← mul_div_assoc,sum_add_distrib,← sum_div,
      marked_norm N hk,(wide M).norm,zero_div,add_zero]

private theorem flipProduct (K : Fin n → Row n m → ℝ) (h : S ⊆ N.H) {i : Fin n} {j : Pair n}
    (he : (i,j) ∈ N.E) (cut : ¬ (j.1 ∈ S ↔ j.2 ∈ S)) (z : Scene n m) :
    (∏ k ∈ S, marked N K k (reverseBit z i j) / 2) =
      -(∏ k ∈ S, marked N K k z / 2) := by
  have r := reverse_prop z i j
  rw [prod_div_distrib,prod_div_distrib,markedProd N K h,markedProd N K h,r.2.1,
    sign_cut (bit' := tint ∘ reverseBit z i j) (bit := tint ∘ z) S he cut r.2.2.1 r.2.2.2]
  ring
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

private noncomputable def fixedLaw (M : Net G m) (D : Finset (Fin n)) (x : Row n m)
    (i : Fin n) (w : Row n m) (v : Fin m) :=
  if i ∈ D then (if v = x i then (1:ℝ) else 0) else M.cpt i w v

private theorem lawProd (M : Net G m) (D : Finset (Fin n)) (x w : Row n m) :
    M.doJoint D x w = ∏ i, fixedLaw M D x i w (w i) := by
  unfold Model.doJoint fixedLaw
  rw [← prod_sdiff (subset_univ D)]
  have e : (∏ i ∈ univ \ D, (if i ∈ D then (if w i = x i then 1 else 0)
      else M.cpt i w (w i))) = ∏ i ∈ univ \ D, M.cpt i w (w i) :=
    prod_congr rfl (fun _ hi => ite_eq_right (mem_sdiff.mp hi).2)
  rw [e]
  split
  next h =>
    rw [prod_eq_one (f := fun i => if i ∈ D then (if w i = x i then (1:ℝ) else 0)
          else M.cpt i w (w i)) (s := D) (fun i hi => by simp [hi,h i hi]),mul_one]
  next h =>
    push Not at h
    obtain ⟨i,hi,ne⟩ := h
    rw [prod_eq_zero hi (by simp [hi,ne]),mul_zero]

private noncomputable def partialTilt (hk : Probe N M K) (W : Finset (Fin n)) :
    Model G (fun _ => Colors n m) where
  cpt i := if i ∈ W then (tilt N hk).cpt i else (wide M).cpt i
  local_ i w w' e := by split <;> exact Model.local_ _ _ _ _ e
  pos i w v := by split <;> exact Model.pos _ _ _ _
  norm i w := by split; exact (tilt N hk).norm i w; exact (wide M).norm i w

private theorem partialLaw (hk : Probe N M K) (W D : Finset (Fin n)) (x w : Scene n m) :
    (partialTilt N hk W).doJoint D x w = (wide M).doJoint D x w *
      ∏ i ∈ (N.H ∩ W) \ D, (1 + marked N K i w / 2) := by
  rw [lawProd,lawProd]
  let S := (N.H ∩ W) \ D
  have eq : (∏ i ∈ S, (1 + marked N K i w / 2)) =
      ∏ i, if i ∈ S then (1 + marked N K i w / 2) else 1 := by
    rw [prod_ite_mem,univ_inter]
  rw [eq,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hd : i ∈ D
  · simp [fixedLaw,hd,S]
  by_cases hw : i ∈ W
  · by_cases hh : i ∈ N.H
    · simp [fixedLaw,hd,S,partialTilt,hw,hh,tilt]
    simp [fixedLaw,hd,S,partialTilt,hw,hh,tilt,marked]
  simp [fixedLaw,hd,S,partialTilt,hw]

private theorem existsPatch (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) (crossing : Crossing G (R 2) (R 3) y) :
    Nonempty (Patch G (R 2) (R 3) t y) := by
  classical
  let W := zone G (R 2) (R 3) y t
  let Cl (H : Finset (Fin n)) := ∀ i ∈ W, ∀ j ∈ G i, j ∈ H ↔ i ∈ H
  have here : W.Nonempty := by
    obtain ⟨j,e,f⟩ := crossing
    exact ⟨j,inside (activeOf e f)⟩
  let T := W.powerset.filter fun H => H.Nonempty ∧ Cl H
  have hw : W ∈ T := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,here,
    fun _ hi _ hj => iff_of_true (zoneUp hi hj) hi⟩
  obtain ⟨J,hj,mn⟩ := T.exists_min_image Finset.card ⟨W,hw⟩
  obtain ⟨s,ne,cl⟩ := mem_filter.mp hj
  have sub := mem_powerset.mp s
  let E := univ.filter fun e : Wire n => e.1 = e.2.1 ∧ e.2.2 ∈ J ∧ e.1 ∈ G e.2.2
  have edges {u i} (hi : i ∈ J) (hu : u ∈ G i) : (u,u,i) ∈ E :=
    mem_filter.mpr ⟨mem_univ _,rfl,hi,hu⟩
  have tips {i} (hi : i ∈ J) : LastIn G J i ↔ LastIn G W i :=
    ⟨fun h => ⟨sub hi,fun j hj e => h.2 j ((cl _ hj _ e).mp hi) e⟩,
     fun h => ⟨hi,fun j hj => h.2 j (sub hj)⟩⟩
  have closed {D Z : Finset (Fin n)} (d : D ⊆ J)
      (no : ¬ ∃ e ∈ E, e.1 ∉ Z ∧ ¬ (e.2.1 ∈ D ↔ e.2.2 ∈ D)) :
      ClosedZone G W Z (· ∈ D) := by
    intro i hi j he out
    by_cases a : i ∈ J
    · exact (by_contra fun f => no ⟨(j,j,i),edges a he,out,fun m => f m.symm⟩)
    exact iff_of_false (fun h => a (d h)) (fun h => a ((cl _ hi _ he).mp (d h)))
  obtain ⟨_,_,tb,ya,_,ab⟩ := apart hr
  refine ⟨⟨J,E,ne,?_,?_,?_,?_,?_⟩⟩
  · rintro ⟨u,i,j⟩ he
    obtain ⟨_,eq,h,e⟩ := mem_filter.mp he
    change u = i at eq
    subst u
    obtain ⟨r,rk⟩ := hG
    exact ⟨(cl _ (sub h) _ e).mpr h,h,fun a => (ne_of_lt (rk _ _ e)) (congrArg r a),
      mem_insert_self _ _,mem_insert_of_mem e⟩
  · intro D d nd neq
    by_contra no
    have c := closed (Z := ∅) d (by rintro ⟨e,h,_,f⟩; exact no ⟨e,h,f⟩)
    exact (not_lt_of_ge (mn D (mem_filter.mpr ⟨mem_powerset.mpr (d.trans sub), nd,
      fun i hi j he => (c i hi j he (notMem_empty _)).symm⟩)))
        (card_lt_card (ssubset_of_subset_of_ne d neq))
  · intro i hi nt
    by_contra no
    exact nt ⟨hi,fun j hj e => no ⟨j,edges hj e,e⟩⟩
  · intro i lt
    exact (zoneLast ((tips lt.1).mp lt)).imp (fun a => ⟨a.1,a.2.1⟩) (fun a => ⟨a.1,a.2.1⟩)
  · rintro Z z D d ⟨i,hi,ti⟩ one
    by_contra no
    have c := closed d no
    have h := zoneLast ((tips (d hi)).mp ti)
    rcases z with rfl|rfl
    · have a := h.resolve_right (fun b => disjoint_left.mp ab (one _ hi ti) b.1)
      obtain ⟨j,hj,lt,g⟩ := escapeZone hG ab tb red.2 (fun _ a b c => rightContact hr hv a b c hG)
        (fun _ => rightEnd hG hr hv) (shieldA hG hr hv) _ c a.2 hi
      exact disjoint_right.mp ab hj (one j g ((tips (d g)).mpr lt))
    · have b := h.resolve_left (fun a => disjoint_right.mp ab (one _ hi ti) a.1)
      unfold W at c
      rw [zone_flip] at c
      obtain ⟨j,hj,lt,g⟩ := escapeZone hG ab.symm ya red.1 (fun _ => leftContact hG hr hv)
        (fun _ => leftEnd hG hr hv) (shieldB hG hr hv) _ c b.2 hi
      rw [zone_flip] at lt
      exact disjoint_left.mp ab hj (one j g ((tips (d g)).mpr lt))

end Perturbation

section Signs
variable {n m : ℕ} {G : Graph (Fin n)} {t y : Fin n}
  {A B S : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
  (N : Patch G A B t y) {M : Net G m} {K : Fin n → Row n m → ℝ}

-- The test at i is centered even when the other tests are present.
-- This condition will be achieved on a separate coordinate for each i.
private def Balanced (M : Net G m) (K : Fin n → Row n m → ℝ) (i : Fin n) :=
  ∀ T : Finset (Fin n), i ∈ T → ∀ D : Finset (Fin n), i ∉ D →
    ∀ x z : Row n m, ∑ v, M.doJoint D x (Function.update z i v) *
      ∏ j ∈ T, K j (Function.update z i v) = 0

private structure Checks (M : Net G m) (K : Fin n → Row n m → ℝ) : Prop extends Probe N M K where
  flat : ∀ i ∈ N.H, ¬ LastIn G N.H i → ∀ w, K i w = 1
  bal : ∀ i, LastIn G N.H i → Balanced M K i

private theorem balancedZero {i v : Fin n} (bal : Balanced M K i)
    {T Z D : Finset (Fin n)} (it : i ∈ T) (iz : i ∉ Z) (id : i ∉ D) (iv : i ≠ v)
    (x z : Row n m) (g : Fin m → ℝ) :
    marg (fun w => g (w v) * M.doJoint D x w * ∏ j ∈ T, K j w) Z z = 0 := by
  let f (w : Row n m) := g (w v) * M.doJoint D x w * ∏ j ∈ T, K j w
  have e : marg f Z z = ∑ w ∈ off (insert i (Zᶜ.erase i)) z, f w := by
    rw [insert_erase (mem_compl.mpr iz)]
    simp [off,marg]
  change marg f Z z = 0
  rw [e,sum_off_insert (notMem_erase _ _)]
  apply sum_eq_zero
  intro w _
  simp only [f,Function.update_of_ne iv.symm,mul_assoc,← mul_sum,bal T it D id x w,mul_zero]

private noncomputable def tagOf (z : Scene n m) (i : Fin n) := ((paint n m).symm (z i)).2

private theorem splitZero (Z : Finset (Fin n)) (z : Scene n m) (F : Row n m → ℝ)
    (f : Scene n m → ℝ) (h : marg F Z (core ∘ z) = 0)
    (e : ∀ w w', tagOf w = tagOf w' → f w = f w') :
    (∑ w ∈ agree Z z, F (core ∘ w) * f w) = 0 := by
  classical
  let pack (a : Row n m) (b : Fin n → Shade n) (i : Fin n) := paint n m (a i,b i)
  let C := univ.filter fun b : Fin n → Shade n => ∀ i ∈ Z, b i = tagOf z i
  have a : ∑ b ∈ C, ∑ u ∈ agree Z (core ∘ z), F u * f (pack (core ∘ z) b) = 0 := by
    rw [marg_eq_agree] at h
    simp only [← sum_mul,h,zero_mul,sum_const_zero]
  rw [← a,← sum_product']
  apply sum_nbij' (fun w => (tagOf w,core ∘ w)) (fun p => pack p.2 p.1)
  · intro w hw
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_agree.mpr ?_⟩
    · intro i hi; simp only [tagOf,mem_agree.mp hw i hi]
    intro i hi; simp only [Function.comp_apply,mem_agree.mp hw i hi]
  · rintro ⟨b,u⟩ h
    obtain ⟨hb,hu⟩ := mem_product.mp h
    have eb : ∀ i ∈ Z, b i = tagOf z i := (mem_filter.mp hb).2
    apply mem_agree.mpr
    intro i hi
    have eu : u i = core (z i) := mem_agree.mp hu i hi
    simp only [pack,eu,eb i hi,core,tagOf,Prod.mk.eta,Equiv.apply_symm_apply]
  · intro w _; funext i; simp [tagOf,core,pack]
  · rintro ⟨b,u⟩ _
    apply Prod.ext <;> funext i <;> simp [tagOf,core,pack]
  · intro w _
    congr 1
    exact e _ _ (by funext i; simp [tagOf,pack])

private theorem wideFactor (D : Finset (Fin n)) (x : Scene n m) (M : Net G m) :
    ∃ f : Scene n m → ℝ, (∀ w w', tagOf w = tagOf w' → f w = f w') ∧
    ∀ w, (wide M).doJoint D x w = M.doJoint D (core ∘ x) (core ∘ w) * f w := by
  classical
  let f (w : Scene n m) := ∏ j, if j ∈ D then
    (if tagOf w j = tagOf x j then (1:ℝ) else 0) else 1 / (Fintype.card (Shade n):ℝ)
  refine ⟨f,by intro w w' h; unfold f; rw [h],?_⟩
  intro w
  rw [lawProd,lawProd]
  unfold f
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  have eq : w j = x j ↔ core (w j) = core (x j) ∧ tagOf w j = tagOf x j := by
    rw [← (paint n m).symm.injective.eq_iff,Prod.ext_iff]; rfl
  by_cases a : j ∈ D
  · simp only [fixedLaw,a,ite_true,Function.comp_apply,eq,ite_and]
    split_ifs <;> simp
  simp [fixedLaw,a,wide,div_eq_mul_inv]

private theorem zeroTerm {T Z D : Finset (Fin n)} (sub : T ⊆ N.H)
    (x z : Scene n m) (v : Fin n) (g : Fin m → ℝ)
    (h : marg (fun w => g (w v) * M.doJoint D (core ∘ x) w * ∏ j ∈ T, K j w)
      Z (core ∘ z) = 0) :
    ∑ w ∈ agree Z z, g (core (w v)) * (wide M).doJoint D x w *
      (∏ i ∈ T, marked N K i w / 2) = 0 := by
  obtain ⟨f,hf,mf⟩ := wideFactor D x M
  let R (w : Scene n m) := f w * (∏ i ∈ T, signs N.E (tint ∘ w) i) / 2^T.card
  have e (w w' : Scene n m) (eq : tagOf w = tagOf w') : R w = R w' := by
    have u : tint ∘ w = tint ∘ w' := by
      funext i j
      simp only [Function.comp_apply,tint,show ((paint n m).symm (w i)).2 =
        ((paint n m).symm (w' i)).2 from congrFun eq i]
    unfold R; rw [u,hf _ _ eq]
  refine Eq.trans ?_ (splitZero Z z _ R h e)
  apply sum_congr rfl
  intro w _
  rw [mf,prod_div_distrib,prod_const,markedProd N K sub]
  unfold R
  simp only [Function.comp_apply]
  ring

private theorem shiftedLaw (hk : Probe N M K) (D : Finset (Fin n)) (x w : Scene n m) :
    (tilt N hk).doJoint D x w = (wide M).doJoint D x w *
      ∏ i ∈ N.H \ D, (1 + marked N K i w / 2) := by
  have h := partialLaw N hk univ D x w
  rw [inter_univ] at h
  rw [← h,lawProd,lawProd]
  apply prod_congr rfl
  intro i _
  simp [fixedLaw,partialTilt]

private theorem zeroCut {T Z D : Finset (Fin n)} (s : T ⊆ N.H)
    (M : Net G m) (K : Fin n → Row n m → ℝ)
    (x z : Scene n m) (v : Fin n) (g : Fin m → ℝ)
    (cut : ∃ e ∈ N.E, e.1 ∉ Z ∧ e.1 ∉ D ∧ ¬ (e.2.1 ∈ T ↔ e.2.2 ∈ T)) :
    ∑ w ∈ agree Z z, g (core (w v)) * (wide M).doJoint D x w *
      (∏ i ∈ T, marked N K i w / 2) = 0 := by
  let P (w : Scene n m) := g (core (w v)) * (wide M).doJoint D x w
  obtain ⟨⟨i,j⟩,he,iz,di,cr⟩ := cut
  change ∑ w ∈ agree Z z, P w * (∏ i ∈ T, marked N K i w / 2) = 0
  apply vanish _ _ (fun w => reverseBit w i j) (fun w => (reverse_prop w i j).1)
  · intro w hw
    exact mem_agree.mpr fun k h => (Function.update_of_ne (ne_of_mem_of_not_mem h iz) _ _).trans
      (mem_agree.mp hw _ h)
  intro w
  have r := reverse_prop w i j
  have ew : P (reverseBit w i j) = P w := by
    have eg : ∀ a, core (reverseBit w i j a) = core (w a) := fun a => congrFun r.2.1 a
    have test : (∀ k ∈ D, reverseBit w i j k = x k) ↔ (∀ k ∈ D, w k = x k) :=
      forall₂_congr fun k h => by rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem h di)]
    simp only [P,Model.doJoint,test,wide,eg,r.2.1]
    split_ifs <;> rfl
  rw [ew,flipProduct N K s he cr,mul_neg]

-- Expand the perturbation over subsets of families. A term containing
-- a terminal outside Z sums to zero by centering. If all its terminals
-- are in Z, a sign outside Z changes its sign. For terms with no
-- terminals, the test is constant and the centered regression suffices.
private theorem tiltDiff (hk : Checks N M K)
    (Z D : Finset (Fin n)) (v : Fin n) (g : Fin m → ℝ) (x z : Scene n m)
    (hv : v ∉ A ∧ v ∉ B)
    (condZ : Z = ∅ ∨ ((Z = A ∨ Z = B) ∧ D = ∅ ∧
      marg (fun w => g (w v) * M.joint w) Z (core ∘ z) = 0))
    (hG : Acyclic G) :
    marg (fun w => g (core (w v)) * (tilt N hk.toProbe).doJoint D x w) Z z =
    marg (fun w => g (core (w v)) * (wide M).doJoint D x w) Z z := by
  rw [marg_eq_agree,marg_eq_agree]
  let J := N.H \ D
  let P (w : Scene n m) := g (core (w v)) * (wide M).doJoint D x w
  have e (w : Scene n m) : g (core (w v)) * (tilt N hk.toProbe).doJoint D x w =
      ∑ T ∈ J.powerset, P w * ∏ i ∈ T, marked N K i w / 2 := by
    rw [← mul_sum,← prod_one_add,shiftedLaw N hk.toProbe,← mul_assoc]
  simp only [e]
  rw [sum_comm,sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset J))]
  · simp [P]
  intro T hT ne
  have sub := mem_powerset.mp hT
  have s : T ⊆ N.H := sub.trans sdiff_subset
  by_cases out : ∃ i ∈ T, LastIn G N.H i ∧ i ∉ Z
  · obtain ⟨i,hi,lt,iz⟩ := out
    have iv : i ≠ v := by
      intro eq
      exact (N.tips i lt).elim (fun a => hv.1 (eq ▸ a.1)) (fun b => hv.2 (eq ▸ b.1))
    exact zeroTerm N s x z v g (balancedZero (hk.bal i lt) hi iz (mem_sdiff.mp (sub hi)).2 iv _ _ g)
  have all (i) (hi : i ∈ T) (lt : LastIn G N.H i) : i ∈ Z :=
    by_contra fun o => out ⟨i,hi,lt,o⟩
  rcases condZ with rfl|⟨hZ,rfl,ex⟩
  · obtain ⟨r,rank⟩ := hG
    obtain ⟨i,hi,hmax⟩ := T.exists_max_image r (ne_empty_iff_nonempty.mp ne)
    obtain ⟨j,hj,he⟩ := N.down i (s hi) (fun a => notMem_empty _ (all _ hi a))
    exact zeroCut N s M K x z v g ⟨(i,i,j),hj,notMem_empty _,(mem_sdiff.mp (sub hi)).2,
      fun h => not_lt_of_ge (hmax j (h.mp hi)) (rank j i he)⟩
  by_cases lt : ∃ i ∈ T, LastIn G N.H i
  · obtain ⟨e,he,ez,cr⟩ := N.hidden Z hZ T s lt all
    exact zeroCut N s M K x z v g ⟨e,he,ez,notMem_empty _,cr⟩
  have flat (w) : ∏ j ∈ T, K j w = 1 := prod_eq_one fun j hj =>
    hk.flat j (s hj) (fun a => lt ⟨j,hj,a⟩) w
  apply zeroTerm N s
  simp only [Model.doJoint_empty,flat,mul_one,ex]

private theorem regTilt (hG : Acyclic G) (hk : Checks N M K)
    {Z : Finset (Fin n)} {v : Fin n} (h : Z = A ∨ Z = B)
    (hv : v ∉ A ∧ v ∉ B) (g : Fin m → ℝ) (z : Scene n m) :
    expectAt (tilt N hk.toProbe).joint Z v (g ∘ core) z = expectAt M.joint Z v g (core ∘ z) ∧
    expectAt (wide M).joint Z v (g ∘ core) z = expectAt M.joint Z v g (core ∘ z) := by
  let d := expectAt M.joint Z v g (core ∘ z)
  have center {k : ℕ} (U : Net G k) (f : Fin k → ℝ) (x : Row n k) :
      expectAt U.joint Z v f x = d ↔
      marg (fun w => (f (w v) - d) * U.joint w) Z x = 0 := by
    rw [expectAt,div_eq_iff (positive_margin U _ _).ne',← sub_eq_zero]
    simp only [marg,sub_mul,sum_sub_distrib,mul_sum]
  have wh : expectAt (wide M).joint Z v (g ∘ core) z = d := by
    unfold d
    have a := wide_marg M Z z (fun w => g (w v))
    have b := wide_marg M Z z (fun _ => 1)
    simp only [mul_one] at b
    have ne : (tagSet Z).card / (Fintype.card (Shade n) : ℝ)^n ≠ 0 := by
      intro hs
      rw [hs,zero_mul] at b
      exact (positive_margin _ _ _).ne' b
    unfold expectAt
    simp only [Function.comp_apply,mul_comm (g _) _] at a ⊢
    rw [a,b,mul_div_mul_left _ _ ne]
  refine ⟨(center _ _ _).mpr ?_,wh⟩
  have e := tiltDiff N hk Z ∅ v (fun u => g u - d) z z hv
    (.inr ⟨h,rfl,(center M g _).mp rfl⟩) hG
  simp only [Model.doJoint_empty] at e
  exact e.trans ((center _ _ _).mp wh)

private theorem doTilt (hG : Acyclic G) (hk : Checks N M K) (hy : y ∉ A ∧ y ∉ B)
    (g : Fin m → ℝ) (z : Scene n m) :
    (∑ w, g (core (w y)) * (tilt N hk.toProbe).doJoint {t} z w) =
    (∑ w, g (core (w y)) * (wide M).doJoint {t} z w) := by
  simpa only [marg_empty] using tiltDiff N hk ∅ {t} y g z z hy (.inl rfl) hG
private theorem wideDo (M : Net G m) (g : Fin m → ℝ) {x z : Scene n m}
    (e : core (x t) = core (z t)) :
    (∑ w, g (core (w y)) * (wide M).doJoint {t} x w) =
    (∑ w, g (core (w y)) * (wide M).doJoint {t} z w) := by
  let P (w : Scene n m) :=
    g (core (w y)) * ∏ i ∈ univ \ {t}, (wide M).cpt i w (w i)
  have summ (x : Scene n m) :
      (∑ w, g (core (w y)) * (wide M).doJoint {t} x w) = marg P {t} x := by
    simp only [marg,sum_filter,Model.doJoint,P,mul_ite,mul_zero]
  rw [summ,summ,marg_eq_agree,marg_eq_agree]
  apply sum_nbij' (fun w => Function.update w t (z t)) (fun w => Function.update w t (x t))
  · intro w _; simp [agree]
  · intro w _; simp [agree]
  · intro w h
    rw [Function.update_idem,← mem_agree.mp h t (mem_singleton_self _),Function.update_eq_self]
  · intro w h
    rw [Function.update_idem,← mem_agree.mp h t (mem_singleton_self _),Function.update_eq_self]
  · intro w h
    have eq : core ∘ Function.update w t (z t) = core ∘ w := by
      rw [core_update,← e,← mem_agree.mp h t (mem_singleton_self _)]
      exact Function.update_eq_self _ _
    have ew (i) : core (Function.update w t (z t) i) = core (w i) := congrFun eq i
    simp only [P,wide,ew,eq]

private theorem targetTilt (hG : Acyclic G) (hk : Checks N M K) (ht : t ∉ A ∧ t ∉ B) (hy : y ∉ A ∧ y ∉ B)
    (f g : Fin m → ℝ) :
    mixedTarget (tilt N hk.toProbe) t y (f ∘ core) (g ∘ core) =
    mixedTarget (wide M) t y (f ∘ core) (g ∘ core) := by
  classical
  by_cases h : Nonempty (Scene n m)
  case neg =>
    have : IsEmpty (Scene n m) := ⟨fun z => h ⟨z⟩⟩
    simp [mixedTarget,Scene] at *
  obtain ⟨x⟩ := h
  let u (a : Fin m) : Scene n m := fun _ => paint n m (a,fun _ => false)
  let k (a : Fin m) := f a * ∑ w, g (core (w y)) * (wide M).doJoint {t} (u a) w
  have eq (z : Scene n m) : k (core (z t)) =
      f (core (z t)) * ∑ w, g (core (w y)) * (wide M).doJoint {t} z w := by
    unfold k
    rw [wideDo (t := t) (y := y) M g (x := u _) (z := z) (by simp [core,u])]
  have v := tiltDiff N hk ∅ ∅ t k x x ht (.inl rfl) hG
  simp only [Model.doJoint_empty] at v
  rw [marg_empty,marg_empty] at v
  simp only [eq] at v
  simp only [mixedTarget,Function.comp_apply,doTilt N hG hk hy g]
  simpa only [mul_assoc,mul_comm,mul_left_comm] using v

private theorem patchIdentity (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Patch G (R 2) (R 3) t y) (hk : Checks N M K) (f g : Fin m → ℝ) :
    ∑ w, M.joint w * (expectAt M.joint (R 3) t f w * expectAt M.joint (R 2) y g w) *
      ∏ i ∈ N.H, K i w = 0 := by
  classical
  by_cases hm : Nonempty (Fin m)
  case neg =>
    have : IsEmpty (Row n m) := ⟨fun z => hm ⟨z t⟩⟩
    simp
  let x : Scene n m := fun _ => paint _ _ (Classical.choice hm,fun _ => false)
  let F₀ (w : Row n m) := expectAt M.joint (R 3) t f w * expectAt M.joint (R 2) y g w
  let P (w : Scene n m) := (wide M).joint w * F₀ (core ∘ w)
  have e : (∑ w, (tilt N hk.toProbe).joint w * F₀ (core ∘ w)) = ∑ w, P w := by
    obtain ⟨_,ta,tb,ya,yb,_⟩ := apart hr
    have hf := regTilt N hG hk (v := t) (Or.inr rfl) ⟨ta,tb⟩ f
    have hg := regTilt N hG hk (v := y) (Or.inl rfl) ⟨ya,yb⟩ g
    have e := (weightedValid hr hv (tilt N hk.toProbe) (f ∘ core) (g ∘ core)).trans
      ((targetTilt N hG hk ⟨ta,tb⟩ ⟨ya,yb⟩ f g).trans (weightedValid hr hv (wide M) (f ∘ core) (g ∘ core)).symm)
    simp only [(fun w => (hf w).1),(fun w => (hg w).1),(fun w => (hf w).2),(fun w => (hg w).2)] at e
    exact e
  let val (S : Finset (Fin n)) := ∑ w, P w * ∏ i ∈ S, marked N K i w / 2
  have je (w : Scene n m) :
      (tilt N hk.toProbe).joint w * F₀ (core ∘ w) =
      ∑ S ∈ N.H.powerset, P w * ∏ i ∈ S, marked N K i w / 2 := by
    rw [← mul_sum,← prod_one_add]
    have ph := partialLaw N hk.toProbe univ ∅ x w
    rw [Model.doJoint_empty,Model.doJoint_empty,inter_univ,sdiff_empty] at ph
    have a : (partialTilt N hk.toProbe univ).joint w = (tilt N hk.toProbe).joint w := by
      simp [Model.joint,partialTilt]
    rw [a] at ph
    rw [ph]
    unfold P; ring
  have hv₀ : ∑ S ∈ N.H.powerset, val S = val ∅ := by
    simp only [je] at e
    rw [sum_comm] at e
    simpa only [val,prod_empty,mul_one] using e
  have hn : N.H ∈ N.H.powerset.erase ∅ := mem_erase.mpr
    ⟨N.ne.ne_empty,mem_powerset.mpr Subset.rfl⟩
  have z : val N.H = 0 := by
    have hh : (∑ S ∈ N.H.powerset.erase ∅, val S) = 0 := by
      rw [← add_left_cancel_iff (a := val ∅), add_zero,
        add_sum_erase _ val (mem_powerset.mpr (empty_subset _))]
      exact hv₀
    rw [sum_eq_single_of_mem N.H hn] at hh
    · exact hh
    intro S hs ne
    obtain ⟨no,hS⟩ := mem_erase.mp hs
    have sub := mem_powerset.mp hS
    obtain ⟨⟨i,j⟩,he,cut⟩ := N.connected S sub (ne_empty_iff_nonempty.mp no) ne
    unfold val
    apply vanish _ _ (fun w => reverseBit w i j) (fun w => (reverse_prop w i j).1)
      (fun _ _ => mem_univ _)
    intro w
    have r := reverse_prop w i j
    have ew : P (reverseBit w i j) = P w := by
      have eg : ∀ a, core (reverseBit w i j a) = core (w a) := fun a => congrFun r.2.1 a
      simp only [P,Model.joint,wide,eg,r.2.1]
    rw [ew,flipProduct N K sub he cut,mul_neg]
  have all (w : Scene n m) :
      (∏ i ∈ N.H, marked N K i w) = ∏ i ∈ N.H, K i (core ∘ w) := by
    rw [markedProd N K Subset.rfl,signs_prod]
    have one (e) (he : e ∈ N.E) :
        (if e.2.1 ∈ N.H then (tint ∘ w) e.1 e.2 else 1) *
        (if e.2.2 ∈ N.H then (tint ∘ w) e.1 e.2 else 1) = 1 := by
      rw [ite_eq_left (N.edge e he).1,ite_eq_left (N.edge e he).2.1]
      unfold Function.comp tint; split <;> norm_num
    rw [prod_eq_one one,mul_one]
  let Q (w : Row n m) := F₀ w * ∏ i ∈ N.H, K i w
  have a := wide_marg M ∅ x Q
  have b := wide_marg M ∅ x (fun _ => 1)
  simp only [mul_one] at b
  have c : (tagSet (∅ : Finset (Fin n))).card / (Fintype.card (Shade n) : ℝ)^n ≠ 0 := by
    intro h
    rw [h,zero_mul] at b
    exact (positive_margin _ _ _).ne' b
  rw [marg_empty,marg_empty] at a
  have eq : val N.H =
      (∑ w, (wide M).joint w * Q (core ∘ w)) / 2 ^ N.H.card := by
    unfold val
    rw [sum_div]
    apply sum_congr rfl
    intro w _
    rw [prod_div_distrib,all,prod_const,← mul_div_assoc]
    unfold P Q; rw [mul_assoc]
  rw [eq,a] at z
  have d := (mul_eq_zero.mp ((div_eq_zero_iff.mp z).resolve_right
    (pow_ne_zero _ (by norm_num : (2:ℝ) ≠ 0)))).resolve_left c
  simpa only [Q,F₀,← mul_assoc] using d
end Signs

section Tensor
variable {n m : ℕ} {G : Graph (Fin n)} {A B : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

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

private noncomputable def paired (f : Fin m → ℝ) (g : Fin k → ℝ) (v : Zip m k) :=
  f ((zipVal m k).symm v).1 * g ((zipVal m k).symm v).2

private theorem pair_val (P Q : Test G) (w : Fin n → Zip P.k Q.k) :
    (pairTest P Q).M.joint w = P.M.joint (fstV w) * Q.M.joint (sndV w) := by
  simp only [Model.joint,prod_mul_distrib,fstV,sndV]

private theorem zipReg (P Q : Test G) (S : Finset (Fin n)) (v : Fin n)
    (f : Fin P.k → ℝ) (g : Fin Q.k → ℝ) (w : Fin n → Zip P.k Q.k) :
    expectAt (pairTest P Q).M.joint S v (paired f g) w =
    expectAt P.M.joint S v f (fstV w) * expectAt Q.M.joint S v g (sndV w) := by
  unfold expectAt
  rw [div_mul_div_comm,← zipSum,← zipSum]
  congr 2
  · funext z
    rw [pair_val]; simp only [paired,fstV,sndV]; ring
  · exact funext (pair_val P Q)

private noncomputable def moment (H A B : Finset (Fin n)) (t y : Fin n) (P : Test G)
    (f g : Fin P.k → ℝ) :=
  ∑ w, P.M.joint w * (expectAt P.M.joint B t f w * expectAt P.M.joint A y g w) *
    ∏ i ∈ H, P.K i w

private theorem pair_moment (P Q : Test G) (H : Finset (Fin n))
    (f g : Fin P.k → ℝ) (u v : Fin Q.k → ℝ) :
    moment H A B t y (pairTest P Q) (paired f u) (paired g v) =
      moment H A B t y P f g * moment H A B t y Q u v := by
  unfold moment
  rw [← marg_empty _ (zipV P.x Q.x),← marg_empty _ P.x,← marg_empty _ Q.x]
  conv_rhs =>
    rw [← fz P.x Q.x]
    arg 2
    rw [← sz P.x Q.x]
  rw [← zipSum]
  refine congrArg (fun p => marg p ∅ (zipV P.x Q.x)) (funext fun z => ?_)
  rw [pair_val,zipReg,zipReg]
  simp only [prod_mul_distrib]
  ring

private theorem pair_do (P Q : Test G) (D : Finset (Fin n)) (x w : Fin n → Zip P.k Q.k) :
    (pairTest P Q).M.doJoint D x w =
      P.M.doJoint D (fstV x) (fstV w) * Q.M.doJoint D (sndV x) (sndV w) := by
  rw [lawProd,lawProd,lawProd,← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  by_cases e : j ∈ D
  · have eq : w j = x j ↔ fstV w j = fstV x j ∧ sndV w j = sndV x j := by
      rw [← (zipVal P.k Q.k).symm.injective.eq_iff,Prod.ext_iff]; rfl
    simp only [fixedLaw,e,ite_true,eq,ite_and]
    split_ifs <;> simp
  simp only [fixedLaw,e,ite_false]; rfl

private theorem pair_bal (P Q : Test G) (a)
    (h : Balanced P.M P.K a ∨ Balanced Q.M Q.K a) :
    Balanced (pairTest P Q).M (pairTest P Q).K a := by
  intro T ht D hd x z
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
  let F (U : Test G) (u w : Vec n U.k) (v : Fin U.k) :=
    U.M.doJoint D u (Function.update w a v) *
      ∏ j ∈ T, U.K j (Function.update w a v)
  refine Eq.trans ?_ ((zipOne (F P (fstV x) (fstV z)) (F Q (sndV x) (sndV z))).trans ?_)
  · apply sum_congr rfl
    intro v _
    rw [pair_do]
    simp only [F,ef,eg,prod_mul_distrib]
    ring
  rcases h with h|h
  · exact mul_eq_zero_of_left (h T ht D hd _ _) _
  · exact mul_eq_zero_of_right _ (h T ht D hd _ _)

private def ProperAt (P : Test G) (i : Fin n) := Center P i ∧ Balanced P.M P.K i

private def SingleTest (P : Test G) (i : Fin n) :=
  ProperAt P i ∧ ∀ j, j ≠ i → ∀ w, P.K j w = 1

private def Quiet (G : Graph (Fin n)) (H A B : Finset (Fin n)) (t y i : Fin n) :=
  ∀ (P : Test G) (f g : Fin P.k → ℝ), SingleTest P i → moment H A B t y P f g = 0

private theorem quietTip (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Patch G (R 2) (R 3) t y) :
    ∃ i, LastIn G N.H i ∧ Quiet G N.H (R 2) (R 3) t y i := by
  classical
  by_contra hn
  let S := N.H.filter (LastIn G N.H)
  have work (D : Finset (Fin n)) (hD : D ⊆ S) :
      ∃ (P : Test G) (f g : Fin P.k → ℝ), (∀ i ∈ D, ProperAt P i) ∧
        (∀ j ∉ D, ∀ w, P.K j w = 1) ∧ moment N.H (R 2) (R 3) t y P f g ≠ 0 := by
    induction D using Finset.induction_on with
    | empty =>
      let M : Net G 2 := SetTools.Binary.fair G
      let P : Test G := ⟨2,M,fun _ => 0,fun _ _ => 1,fun _ _ _ _ => rfl,by simp⟩
      refine ⟨P,fun _ => 1,fun _ => 1,by simp,by intros; rfl,?_⟩
      have e (A : Finset (Fin n)) (u : Fin n) (w : Vec n P.k) :
          expectAt P.M.joint A u (fun _ => 1) w = 1 := by
        simp only [expectAt,one_mul,div_self (positive_margin _ _ _).ne']
      have a := positive_margin P.M ∅ P.x
      rw [marg_empty] at a
      simp only [moment,e,P,prod_const_one,mul_one]; exact a.ne'
    | @insert i D _ ih =>
      obtain ⟨P,f,g,ch,fl,m⟩ := ih ((subset_insert _ _).trans hD)
      obtain ⟨_,he⟩ := mem_filter.mp (hD (mem_insert_self _ _))
      have nq : ¬ Quiet G N.H (R 2) (R 3) t y i := fun q => hn ⟨i,he,q⟩
      unfold Quiet at nq
      push Not at nq
      obtain ⟨Q,u,v,cq,hq⟩ := nq
      refine ⟨pairTest P Q,paired f u,paired g v,?_,?_,?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl|h
        · exact ⟨pair_center _ _ _ (.inr cq.1.1),pair_bal _ _ _ (.inr cq.1.2)⟩
        · exact ⟨pair_center _ _ _ (.inl (ch _ h).1),pair_bal _ _ _ (.inl (ch _ h).2)⟩
      · intro j hj w
        rw [mem_insert,not_or] at hj
        simp only [fl _ hj.2,cq.2 _ hj.1,one_mul]
      rw [pair_moment]; exact mul_ne_zero m hq
  obtain ⟨P,f,g,ch,fl,m⟩ := work S Subset.rfl
  have ck (i) (hi : LastIn G N.H i) := ch i (mem_filter.mpr ⟨hi.1,hi⟩)
  have o (i) (hi : i ∈ N.H) (he : ∀ e ∈ N.E, e.1 = i → e.2.1 ≠ i ∧ e.2.2 ≠ i) :
      LastIn G N.H i := by
    by_contra h
    obtain ⟨j,hj,_⟩ := N.down i hi h
    exact (he _ hj rfl).1 rfl
  exact m (patchIdentity hG hr hv N (M := P.M) (K := P.K)
    ⟨⟨P.loc,P.bd,fun i hi he => (ck i (o i hi he)).1⟩,
      fun i _ e => fl _ (fun h => e (mem_filter.mp h).2),fun i h => (ck i h).2⟩ f g)

private theorem sinkSingle (P : Test G) (i : Fin n) (sink : ∀ j, i ∉ G j)
    (cen : Center P i) (fl : ∀ j, j ≠ i → ∀ w, P.K j w = 1) : SingleTest P i := by
  refine ⟨⟨cen,?_⟩,fl⟩
  intro T ht D hd x z
  let R := ∏ j ∈ univ.erase i, fixedLaw P.M D x j z (z j)
  have e (v) : P.M.doJoint D x (Function.update z i v) *
        (∏ j ∈ T, P.K j (Function.update z i v)) =
      (P.M.cpt i z v * P.K i (Function.update z i v)) * R := by
    rw [prod_eq_single_of_mem i ht (fun j _ h => fl _ h _),lawProd,
      ← mul_prod_erase _ _ (mem_univ i),mul_right_comm]
    have eq (j) : P.M.cpt j (Function.update z i v) = P.M.cpt j z :=
      P.M.local_ _ _ _ fun k hk => Function.update_of_ne (ne_of_mem_of_not_mem hk (sink j)) _ _
    congr 1
    · simp [fixedLaw,hd,eq]
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (ne_of_mem_erase hj),fixedLaw,fixedLaw,eq]
  simp only [e,← sum_mul,show ∑ v, P.M.cpt i z v * P.K i (Function.update z i v) = 0 from cen z,zero_mul]

private theorem quietSub {U : Graph (Fin n)} (sub : U.Sub G)
    {H : Finset (Fin n)} {i : Fin n} (h : Quiet G H A B t y i) : Quiet U H A B t y i := by
  intro P f g ok
  let Q : Test G := ⟨P.k,P.M.lift sub,P.x,P.K,fun j w z e =>
    P.loc _ _ _ (fun k hk => e k ((insert_subset_insert j (sub j)) hk)),P.bd⟩
  exact h Q f g ok
end Tensor

section Stable
open SetTools.Binary
variable {n : ℕ} {G : Graph (Fin n)} {A B L J : Finset (Fin n)} {i t y : Fin n}

-- Stability means that changing just row i in the marginal of A
-- leaves the average of the old outcome regression unchanged.
private def Stable (G : Graph (Fin n)) (A : Finset (Fin n)) (y i : Fin n) :=
  ∀ M N : Net G 2, (∀ j, j ≠ i → M.cpt j = N.cpt j) →
    ∑ w, (if w y = 0 then M.joint w else 0) *
      (marg N.joint A w / marg M.joint A w) = mass M.joint {y}

private theorem momentStable (hG : Acyclic G) (sink : ∀ j, i ∉ G j) (hi : i ∈ J)
    (mu : ∀ P : Test G, SingleTest P i →
      ∑ w, P.M.joint w * expectAt P.M.joint A y
        (fun v => if v.val = 0 then 1 else 0) w * ∏ j ∈ J, P.K j w = 0) :
    Stable G A y i := by
  classical
  intro M N mn
  let k (w : Vec n 2) := N.cpt i w (w i) / M.cpt i w (w i) - 1
  obtain ⟨z,_,hz⟩ := univ.exists_max_image (fun w => |k w|) ⟨nil _,mem_univ _⟩
  let c := |k z| + 1
  have cp : 0 < c := by unfold c; positivity
  let P : Test G := {
    k := 2, M := M, x := z
    K := fun j w => if j = i then k w / c else 1
    loc := by
      intro j w u h
      by_cases e : j = i
      · subst j
        have p := fun a (ha : a ∈ G i) => h a (mem_insert_of_mem ha)
        simp only [k,M.local_ _ _ _ p,N.local_ _ _ _ p,h _ (mem_insert_self _ _)]
      simp [e]
    bd := by
      intro j w
      split
      · rw [abs_div,abs_of_pos cp,div_le_iff₀ cp,one_mul]
        exact (hz w (mem_univ _)).trans (le_add_of_nonneg_right zero_le_one)
      simp }
  have center : Center P i := by
    intro w
    have eq (v : Fin 2) :
        M.cpt i w v * P.K i (Function.update w i v) = (N.cpt i w v - M.cpt i w v) / c := by
      have e (j) (hj : j ∈ G i) : Function.update w i v j = w j := by
        apply Function.update_of_ne
        rintro rfl
        obtain ⟨r,hr⟩ := hG
        exact (lt_irrefl _ (hr _ _ hj))
      simp only [P,ite_true,k,M.local_ i _ _ e,N.local_ i _ _ e,Function.update_self]
      rw [← mul_div_assoc,mul_sub,mul_div_cancel₀ _ (M.pos _ _ _).ne',mul_one]
    change ∑ v, M.cpt i w v * P.K i (Function.update w i v) = 0
    rw [sum_congr rfl (fun v _ => eq v),← sum_div,sum_sub_distrib,N.norm,M.norm,sub_self,zero_div]
  let g (v : Fin 2) : ℝ := if v.val = 0 then 1 else 0
  let e := expectAt M.joint A y g
  have diff (w : Vec n 2) :
      M.joint w * e w * (∏ j ∈ J, P.K j w) = (N.joint w * e w - M.joint w * e w) / c := by
    have p : (∏ j ∈ J, P.K j w) = k w / c := by simp [P,prod_ite_eq',hi]
    have a : M.joint w * k w = N.joint w - M.joint w := by
      rw [decomp M i,decomp N i,show (∏ j ∈ univ.erase i, M.cpt j w (w j)) =
        ∏ j ∈ univ.erase i, N.cpt j w (w j) from
          prod_congr rfl (fun j hj => by rw [mn j (ne_of_mem_erase hj)])]
      unfold k
      rw [mul_right_comm,mul_sub,mul_div_cancel₀ _ (M.pos _ _ _).ne',mul_one,sub_mul]
    rw [p,← mul_div_assoc,mul_right_comm,a,sub_mul]
  have b : ∑ w, M.joint w * e w * (∏ j ∈ J, P.K j w) = 0 := mu P (sinkSingle P i sink center (by intro j hj w; simp [P,hj]))
  simp only [diff,← sum_div,sum_sub_distrib] at b
  have eq := sub_eq_zero.mp ((div_eq_zero_iff.mp b).resolve_right cp.ne')
  let f (w : Vec n 2) := if w y = 0 then M.joint w else 0
  have loop (O : Net G 2) :
      (∑ w, O.joint w * e w) =
        ∑ w, f w * (marg O.joint A w / marg M.joint A w) := by
    rw [← groupBy A z O.joint e (by
      intro w u h
      unfold e expectAt; rw [marg_congr _ _ h,marg_congr M.joint _ h]),
      ← groupBy A z f _ (by intro w u h; rw [marg_congr _ _ h,marg_congr M.joint _ h])]
    have fe : (fun w => g (w y) * M.joint w) = f := by
      funext w
      simp [f,g,ite_mul]
    apply sum_congr rfl
    intro w _
    unfold e expectAt
    rw [fe]; ring
  rw [loop,loop] at eq
  simp only [div_self (positive_margin M _ _).ne',mul_one] at eq
  rw [eq]
  simp [f,mass,marg,sum_filter]

private theorem quietStable (hG : Acyclic G) (sink : ∀ j, i ∉ G j) (hi : i ∈ J) (mu : Quiet G J A B t y i) :
    Stable G A y i := by
  apply momentStable hG sink hi
  intro P cen
  have e := mu P (fun _ => 1) (fun v => if v.val = 0 then 1 else 0) cen
  have one (w : Vec n P.k) : expectAt P.M.joint B t (fun _ => 1) w = 1 := by
    simp only [expectAt,one_mul,div_self (positive_margin _ _ _).ne']
  simpa only [moment,one,one_mul] using e

private theorem mirrorQuiet (mu : Quiet G J A B t y i) : Quiet G J B A y t i := by
  intro P f g h
  rw [← mu P g f h]
  unfold moment
  apply sum_congr rfl
  intro w _
  rw [mul_comm (expectAt _ A _ _ _)]

private theorem tipMarg (hG : Acyclic G) (ht : Tip G L i)
    (M N : Net G 2) (mn : ∀ j, j ≠ i → M.cpt j = N.cpt j)
    (ha : A ⊆ L) (na : i ∉ A) (w : Vec n 2) :
    marg M.joint A w = marg N.joint A w := by
  have c (j) (hj : j ∈ L.erase i) : G j ⊆ L.erase i := fun a h => mem_erase.mpr
    ⟨by rintro rfl; exact ht.last _ (mem_of_mem_erase hj) h,ht.closed _ (mem_of_mem_erase hj) h⟩
  have s : A ⊆ L.erase i := fun j hj => mem_erase.mpr ⟨ne_of_mem_of_not_mem hj na,ha hj⟩
  rw [SetTools.marginalAnc hG M c s,SetTools.marginalAnc hG N c s]
  exact sum_congr rfl (fun _ _ => prod_congr rfl (fun j hj => by rw [mn _ (ne_of_mem_erase hj)]))

private theorem dropStable (hG : Acyclic G) (ht : Tip G L i)
    (ha : A ⊆ L) (na : i ∉ A) {a} (ea : a ∈ A)
    (st : Stable G (insert i A) y i) (d : DSep G {i} {a} (A.erase a)) :
    Stable G (insert i (A.erase a)) y i := by
  intro M N mn
  rw [← st M N mn]
  apply sum_congr rfl
  intro w _
  have e (U : Net G 2) :
      marg U.joint (insert i (A.erase a)) w / marg U.joint (A.erase a) w =
      marg U.joint (insert i A) w / marg U.joint A w := by
    simpa only [cond,singleton_union,insert_erase ea] using (globalMarkov hG U d w).symm
  congr 1
  have b := (div_eq_div_iff (positive_margin N _ w).ne' (positive_margin N _ w).ne').mp (e N)
  rw [← tipMarg hG ht M N mn ha na,
    ← tipMarg hG ht M N mn ((erase_subset _ _).trans ha) (fun h => na (mem_of_mem_erase h))] at b
  have c := (div_eq_div_iff (positive_margin M _ w).ne' (positive_margin M _ w).ne').mp (e M)
  rw [div_eq_div_iff (positive_margin M _ _).ne' (positive_margin M _ _).ne']
  apply mul_right_cancel₀ (positive_margin M A w).ne'
  rw [mul_right_comm,b,mul_right_comm _ _ (marg M.joint A w),mul_assoc,mul_assoc,mul_comm (marg M.joint (A.erase a) w),← c]
  ring

private theorem dropSep (hG : Acyclic G) (hy : y ∉ A) {a} (ea : a ∈ A)
    (d : DSep G {i} {a} (A.erase a)) (dy : DSep G {i} {y} (A.erase a)) :
    DSep G {i} {y} A := by
  have u : DSep G {i} {y,a} (A.erase a) := by
    apply SetTools.Binary.complete hG
    intro k hk j hj M
    have eq := mem_singleton.mp hk; subst k
    have de : DSep G {i} {j} (A.erase a) := by
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl
      · exact dy
      exact d
    have p := globalMarkov hG M de (nil _)
    simp only [cond,singleton_union] at p
    rw [div_eq_div_iff (positive_margin _ _ _).ne' (positive_margin _ _ _).ne'] at p
    exact sub_eq_zero.mpr p
  have e := SetTools.sepMove u (mem_insert_self y _)
  simpa [erase_eq_of_notMem (show y ∉ ({a} : Finset _) by simp [(ne_of_mem_of_not_mem ea hy).symm]),insert_erase ea] using e

private theorem stableSum (st : Stable G A y i) (hy : y ∉ A)
    (M N : Net G 2) (mn : ∀ j, j ≠ i → M.cpt j = N.cpt j) :
    ∑ z ∈ off A (nil _), marg M.joint (insert y A) z *
      marg N.joint A z / marg M.joint A z = mass M.joint {y} := by
  rw [← st M N mn,← groupBy A (nil _) _ _ (by
    intro w z h; rw [marg_congr _ _ h,marg_congr M.joint _ h])]
  apply sum_congr rfl
  intro z hz
  have e : z y = 0 := offAgree hz y hy
  rw [mul_div_assoc]
  congr 1
  simp [marg,sum_filter,e,ite_and]
  apply sum_congr rfl
  intros; split_ifs <;> rfl

-- Reduce i's zero probability by a common factor. Only cells at i=1
-- can give an isolated zero of the denominator.
private theorem shrinkCell (hG : Acyclic G) (ht : Tip G L i)
    (ha : A ⊆ L) (na : i ∉ A) (M : Net G 2) (w : Vec n 2) (s : ℝ) :
    SetTools.blend s (marg M.joint (insert i A) w)
      (marg (shrink M i).joint (insert i A) w) =
      if w i = 0 then (1-s/2) * marg M.joint (insert i A) w
      else marg M.joint A w - (1-s/2) * marg M.joint (insert i A) (Function.update w i 0) := by
  have a := shrinkMass M (mem_insert_self i A) (Function.update w i 0)
  simp only [Function.update_self,ite_true,add_zero] at a
  by_cases e : w i = 0
  · rw [shrinkMass M (mem_insert_self i A),ite_eq_left e,ite_eq_left e,SetTools.blend]
    ring
  have j : w i = 1 := by omega
  have k (N : Net G 2) := sum_marg_insert N.joint na w
  have b := k M
  have c := k (shrink M i)
  have r : Function.update w i 1 = w := by rw [← j,Function.update_eq_self]
  rw [Fin.sum_univ_two,r] at b c
  rw [← tipMarg hG ht M (shrink M i) (by intro v hv; simp [shrink,toss,hv]) ha na,a] at c
  rw [ite_eq_right e,SetTools.blend,eq_sub_of_add_eq' b,eq_sub_of_add_eq' c]
  ring

private theorem poleTest (hG : Acyclic G) (ht : Tip G L i)
    (ha : A ⊆ L) (na : i ∉ A) (hy : y ∈ L) (ny : y ∉ insert i A)
    (st : Stable G (insert i A) y i)
    (active : ∀ a ∈ A, ¬ DSep G {i} {a} (A.erase a))
    (nd : ¬ DSep G {i} {y} A) : False := by
  classical
  obtain ⟨M,crossed,dist⟩ := SetTools.Binary.separate hG na active nd
  let N := shrink M i
  let z : Vec n 2 := nil _
  let w := Function.update z i 1
  let D (S : Finset (Fin n)) (v : Vec n 2) (s : ℝ) :=
    SetTools.blend s (marg M.joint S v) (marg N.joint S v)
  let Q (v : Vec n 2) (s : ℝ) := D (insert y (insert i A)) v s * marg M.joint (insert i A) v
  let d := mass M.joint A / mass M.joint (insert i A)
  let u := 2*(1-d)
  have pos (S) : 0 < mass M.joint S := positive_margin M S z
  have dp : 0 < d := div_pos (pos _) (pos _)
  have ed : 1-u/2 = d := by unfold u; ring
  have one : w i = 1 := Function.update_self _ _ _
  have wf : w ∈ off (insert i A) z := by
    simp only [off,mem_filter,mem_univ,true_and]
    intro j hj
    exact Function.update_of_ne (by rintro rfl; exact hj (mem_insert_self _ _)) _ _
  have es (S : Finset (Fin n)) (e : i ∉ S) (hs : S ⊆ L) :
      D (insert i S) w u = mass M.joint S - d * mass M.joint (insert i S) := by
    unfold D N
    rw [shrinkCell hG ht hs e,one,ite_eq_right (by decide : (1:Fin 2) ≠ 0),ed]
    have f : Function.update w i 0 = z := by
      unfold w; rw [Function.update_idem]; exact Function.update_eq_self _ _
    have b : marg M.joint S w = marg M.joint S z :=
      marg_congr _ _ (fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj e) _ _)
    rw [b,f]; rfl
  have zero : D (insert i A) w u = 0 := by
    rw [es _ na ha,show d * mass M.joint (insert i A) = mass M.joint A from
      div_mul_cancel₀ _ (pos _).ne',sub_self]
  have others (v) (hv : v ∈ (off (insert i A) z).erase w) : D (insert i A) v u ≠ 0 := by
    unfold D N
    rw [shrinkCell hG ht ha na,ed]
    split
    · exact mul_ne_zero dp.ne' (positive_margin _ _ _).ne'
    rename_i ne
    let r := Function.update v i 0
    have rin : r ∈ (off A z).erase z := by
      apply mem_erase.mpr
      constructor
      · intro e
        have a : v i = 1 := by omega
        apply ne_of_mem_erase hv
        unfold w; rw [← e]
        unfold r; rw [Function.update_idem,← a,Function.update_eq_self]
      simp only [off,mem_filter,mem_univ,true_and]
      intro j hj
      by_cases e : j = i
      · subst j; exact Function.update_self _ _ _
      rw [show r j = v j from Function.update_of_ne e _ _]
      exact offAgree (mem_of_mem_erase hv) j (by simp [e,hj])
    intro he
    have a : marg M.joint A v = marg M.joint A r :=
      marg_congr _ _ (fun j hj => (Function.update_of_ne (ne_of_mem_of_not_mem hj na) _ _).symm)
    rw [a] at he
    apply dist r rin
    simp only [cond,singleton_union]
    rw [div_eq_div_iff (positive_margin _ _ _).ne' (positive_margin _ _ _).ne']
    change mass M.joint (insert i A) * marg M.joint A r =
      marg M.joint (insert i A) r * mass M.joint A
    rw [sub_eq_zero.mp he,← mul_assoc,show mass M.joint (insert i A) * d =
      mass M.joint A from mul_div_cancel₀ _ (pos _).ne',mul_comm]
  have lin (S v) : SetTools.Lines.Poly (D S v) := SetTools.Lines.linear _ _
  have line (s : ℝ) (a : 0 ≤ s) (b : s ≤ 1) (S v) :
      marg (SetTools.mixedTable M N i s a b).joint S v = D S v s := by
    rw [SetTools.mixedLaw M N i s a b (by intro j hj; simp [N,shrink,toss,hj]),
      SetTools.margBlend]
  have out := SetTools.Lines.isolateRatio wf (D (insert i A)) Q (D {y} z) u
    (lin _ _) (lin _) (fun v => (lin _ _).mul (SetTools.Lines.const _))
    (by
      intro s a b
      have e := stableSum st ny (SetTools.mixedTable M N i s a b) M
        (by intro j hj; simp [SetTools.mixedTable,hj])
      simp only [mass,line] at e
      exact e)
    (by
      intro s a b v _
      rw [← line s a b]
      exact (positive_margin _ _ _).ne') zero others
  have r := (mul_eq_zero.mp out).resolve_right (positive_margin _ _ _).ne'
  have e : i ≠ y := by rintro rfl; exact ny (mem_insert_self _ _)
  rw [insert_comm y i,es _ (by simp [e,na]) (insert_subset hy ha)] at r
  apply crossed
  unfold cross
  rw [sub_eq_zero,sub_eq_zero.mp r,← mul_assoc,show mass M.joint (insert i A) * d =
    mass M.joint A from mul_div_cancel₀ _ (pos _).ne',mul_comm]

private theorem stableSep (hG : Acyclic G) (ht : Tip G L i)
    (ha : A ⊆ L) (na : i ∉ A) (hy : y ∈ L) (ny : y ∉ insert i A)
    (st : Stable G (insert i A) y i) : DSep G {i} {y} A := by
  induction A using Finset.strongInduction with
  | H A ih =>
    by_cases active : ∀ a ∈ A, ¬ DSep G {i} {a} (A.erase a)
    · exact by_contra (poleTest hG ht ha na hy ny st active)
    push Not at active
    obtain ⟨a,ea,hd⟩ := active
    apply dropSep hG (fun h => ny (mem_insert_of_mem h)) ea hd
    exact ih (A.erase a) (erase_ssubset ea) ((erase_subset _ _).trans ha)
      (fun h => na (mem_of_mem_erase h)) (fun h => ny ((insert_subset_insert _ (erase_subset _ _)) h))
      (dropStable hG ht ha na ea st hd)

-- Outgoing arrows at i play no part in the connection through A.
private theorem liveContact (hG : Acyclic G) (hi : i ∈ A) (ny : y ∉ A)
    (u : Contact G A y i) : ¬ DSep (under G {i}) {y} {i} (A.erase i) := by
  classical
  intro d
  let U := under G {i}
  let Z := A.erase i
  let S := ({y} : Finset _) ∪ {i} ∪ Z
  have hu : Acyclic U := SetTools.acyclic_subgraph hG (sub_under _ _)
  have ind : Indep U {y} {i} Z := by
    intro j hj k hk M
    have r := mem_singleton.mp hj
    have s := mem_singleton.mp hk
    subst j k
    have a := globalMarkov hu M d (nil _)
    simp only [cond,singleton_union] at a
    rw [div_eq_div_iff (positive_margin _ _ _).ne' (positive_margin _ _ _).ne'] at a
    exact sub_eq_zero.mpr a
  obtain ⟨P,hy,ni,eq⟩ := SetTools.Binary.paint hu rfl ind
  have as : A ⊆ S := by
    unfold S Z
    rw [union_assoc,singleton_union i,insert_erase hi]; exact subset_union_right
  have into : ancestors G A ⊆ ancestors U S := by
    apply back_prop
    · exact fun _ e => seed_mem_ancestors _ _ (as e)
    intro c hc j hj
    by_cases e : j = i
    · exact seed_mem_ancestors _ _ (as (e.symm ▸ hi))
    exact ancestors_parent_closed _ _ hc (mem_sdiff.mpr ⟨hj,by simp [e]⟩)
  let Q (c : Fin n) := ∀ j ∈ insert c (U c), j ∉ Z → P j
  have atNode {c j} (hc : c ∈ ancestors U S) (hj : j ∈ insert c (U c)) (o : j ∉ Z) :
      Q c ↔ P j :=
    ⟨fun h => h j hj o,fun h k hk e => (eq c hc j hj k hk o e).mp h⟩
  have cl : ConstantAlong G A A Q := by
    intro c hc j hj o
    have a : j ∈ U c := mem_sdiff.mpr ⟨hj,fun e => o ((mem_singleton.mp e).symm ▸ hi)⟩
    have e : j ∉ Z := fun h => o (mem_of_mem_erase h)
    exact (atNode (into hc) (mem_insert_of_mem a) e).trans
      (atNode (ancestors_parent_closed _ _ (into hc) a) (mem_insert_self _ _) e).symm
  have src : ∀ c ∈ ancestors (under G A) {y}, c ∈ ancestors U S ∧ Q c := by
    apply back_prop
    · intro c h
      have e := mem_singleton.mp h; subst c
      have a : y ∈ ancestors U S := seed_mem_ancestors _ _ (by simp [S])
      have o : y ∉ Z := fun h => ny (mem_of_mem_erase h)
      exact ⟨a,(atNode a (mem_insert_self _ _) o).mpr (hy _ h o)⟩
    intro c hc j hj
    obtain ⟨e,o⟩ := mem_sdiff.mp hj
    have a : j ∈ U c := mem_sdiff.mpr ⟨e,fun h => o ((mem_singleton.mp h).symm ▸ hi)⟩
    have m := ancestors_parent_closed _ _ hc.1 a
    have jz : j ∉ Z := fun h => o (mem_of_mem_erase h)
    exact ⟨m,(atNode m (mem_insert_self _ _) jz).mpr (hc.2 _ (mem_insert_of_mem a) jz)⟩
  obtain ⟨_,p,py,_,link⟩ := u
  exact ni i (mem_singleton_self _) (notMem_erase _ _)
    (link Q (src _ py).2 cl i (mem_insert_self _ _) (notMem_erase _ _))

private theorem noQuiet (hG : Acyclic G) (hi : i ∈ J) (ai : i ∈ A) (ny : y ∉ A)
    (u : Contact G A y i) (mu : Quiet G J A B t y i) : False := by
  let U := under G {i}
  have hu : Acyclic U := SetTools.acyclic_subgraph hG (sub_under _ _)
  have sink (j) : i ∉ U j := fun h => (mem_sdiff.mp h).2 (mem_singleton_self _)
  have tip : Tip U univ i := ⟨mem_univ _,fun _ _ => subset_univ _,fun _ _ => sink _⟩
  have s := quietStable hu sink hi (quietSub (sub_under G {i}) mu)
  apply liveContact hG ai ny u
  apply DSep.symm
  apply stableSep hu tip (subset_univ _) (notMem_erase _ _) (mem_univ y)
  · rwa [insert_erase ai]
  rwa [insert_erase ai]

end Stable

theorem close {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
    (hG : Acyclic G) (hs : Binding R t y) (val : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) (p : t ∈ ancestors G (R 2 ∪ R 3)) : DSep G (R 2) {t} (R 3) := by
  obtain ⟨_,_,tb,ya,_,ab⟩ := apart hs
  by_cases crossing : Crossing G (R 2) (R 3) y
  case neg =>
    have left := reverseCross hG ab ya red.1 crossing
      (fun _ => leftContact hG hs val) (fun _ => leftEnd hG hs val)
    by_cases a : t ∈ ancestors G (R 3)
    · exact via_noCross left ab.symm a
    have d := noCrossCase hG hs val red left crossing a
    obtain ⟨i,hi,r⟩ := SetTools.anc_iff_reaches.mp p
    rcases mem_union.mp hi with hi|hi
    · exact ((red.1 i hi).1 (by simpa only [union_empty,erase_eq] using SetTools.sepMove d hi)).elim
    exact (a (SetTools.anc_iff_reaches.mpr ⟨_,hi,r⟩)).elim
  obtain ⟨N⟩ := existsPatch hG hs val red crossing
  obtain ⟨i,lt,mu⟩ := quietTip hG hs val N
  rcases N.tips i lt with ⟨a,c⟩|⟨b,c⟩
  · exact (noQuiet hG lt.1 a ya c mu).elim
  exact (noQuiet hG lt.1 b tb c (mirrorQuiet mu)).elim

end Middle
section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
  {A B : Finset (Fin n)} {v : Fin n}

theorem separated_through (hv : v ∈ B) (ta : t ∈ ancestors G (A ∪ B))
    (d : DSep G A {v} (B \ {v})) (nt : ¬ DSep G {t} {v} (B \ {v})) :
    DSep G A {t} B := by
  rw [← erase_eq] at d nt
  obtain ⟨P,pa,pv,pe⟩ := Marginal.colors d
  rw [union_assoc,singleton_union v,insert_erase hv] at pe
  have sub : ∀ U, U ⊆ A → ancestors G (U ∪ {t} ∪ B) ⊆ ancestors G (A ∪ B) := by
    intro U hu i hi
    obtain ⟨j,hj,r⟩ := anc_iff_reaches.mp hi
    apply Marginal.ancAlong r
    rcases mem_union.mp hj with h|h
    · rcases mem_union.mp h with h|h
      · exact anc_iff_reaches.mpr ⟨_,mem_union_left _ (hu h),.refl⟩
      rwa [mem_singleton.mp h]
    exact anc_iff_reaches.mpr ⟨_,mem_union_right _ h,.refl⟩
  have pt : ¬ P t := by
    intro p
    apply nt
    apply Marginal.sepOfPaint
    refine ⟨P,fun i hi _ => (mem_singleton.mp hi).symm ▸ p,pv,?_⟩
    rw [union_assoc,singleton_union v,insert_erase hv]
    have e := sub ∅ (empty_subset _)
    rw [empty_union] at e
    exact fun k hk => pe k (e hk)
  apply Marginal.sepOfPaint
  refine ⟨P,fun i hi h => pa _ hi (fun p => h (mem_of_mem_erase p)),?_,?_⟩
  · intro i hi _
    rwa [mem_singleton.mp hi]
  exact fun k hk i hi j hj u w => pe k (sub A Subset.rfl hk) i hi j hj
    (fun p => u (mem_of_mem_erase p)) (fun p => w (mem_of_mem_erase p))

theorem not_sep_reach (p : Reaches G t v) (q : t ∉ ancestors G A) (va : v ∉ A) :
    ¬ DSep G {t} {v} A := by
  have h : Reaches (under G A) t v := by
    clear va
    induction p with
    | refl => exact .refl
    | @tail i j p e ih =>
      exact ih.tail (mem_sdiff.mpr ⟨e,fun m => q (anc_iff_reaches.mpr ⟨i,m,p⟩)⟩)
  exact not_sep_of_common_source G _ (Front.underSub _ _) t v A
    (fun m => q (anc_iff_reaches.mpr ⟨_,m,.refl⟩)) va
    (fun _ _ e => (mem_sdiff.mp e).2) t .refl h

theorem keepLink (hg : Acyclic G) (hv : v ∈ A)
    (h : ¬ DSep G {t} B A) (d : DSep G {t} {v} (A \ {v})) :
    ¬ DSep G {t} B (A \ {v}) := by
  intro e
  apply h
  apply Inactive.Tags.sepOne hg
  intro i hi j hj
  obtain rfl := mem_singleton.mp hi
  have w := restrictSep e (singleton_subset_iff.mpr hj) Subset.rfl subset_union_right
  simpa only [← erase_eq,insert_erase hv] using Front.addCond hg w (.inl d)

def Live (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) :=
  t ∈ ancestors G B ∨
  (t ∈ ancestors G A ∧ ¬ DSep G {t} B A ∧ ¬ DSep G {t} {y} A)

theorem Live.path (h : Live G t y A B) : t ∈ ancestors G (A ∪ B) :=
  h.elim (fun p => Marginal.ancMono subset_union_right p)
    (fun p => Marginal.ancMono subset_union_left p.1)

theorem Live.keep (h : Live G t y A B) (hg : Acyclic G) (hv : v ∈ A)
    (d : DSep G B {v} (A \ {v}) ∨ DSep G {y} {v} (A \ {v})) :
    Live G t y (A \ {v}) B := by
  rcases h with p|⟨p,eb,ey⟩
  · exact .inl p
  have w : DSep G {t} {v} (A \ {v}) := by
    by_contra e
    rcases d with d|d
    · exact eb (separated_through hv (Marginal.ancMono subset_union_right p) d e).symm
    exact ey (separated_through hv (Marginal.ancMono subset_union_right p) d e).symm
  refine .inr ⟨?_,keepLink hg hv eb w,keepLink hg hv ey w⟩
  by_contra q
  obtain ⟨i,hi,r⟩ := anc_iff_reaches.mp p
  by_cases e : i = v
  · subst i
    exact not_sep_reach r q (by simp) w
  exact q (anc_iff_reaches.mpr ⟨i,mem_sdiff.mpr ⟨hi,by simp [e]⟩,r⟩)

theorem middle_valid (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (h : DSep G (R 1) (R 3) (R 0 ∪ R 2)) :
    SetFormula.ValidAll G (Middle.F.bindSets R) t y := by
  intro card M x
  rw [← hv card M x,eval_expr M hr,expr]
  have q := cutProb M hg h
  rw [union_comm (R 3),union_assoc] at q
  rw [q,p_total M (hr.disjoint 0 1 (by decide)) (hr.disjoint 0 2 (by decide)),
    mix_flat M (hr.disjoint 3 2 (by decide)) (hr.disjoint 2 0 (by decide)),
    union_comm (R 3) (R 2)]
  simp only [Middle.F,Formula.bindSets,biUnion_insert,singleton_biUnion,SetFormula.eval_sum,
    SetFormula.eval_mul,SetFormula.eval_prob]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem middle_h (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Middle.F.bindSets R) t y)
    (path : Live G t y (R 2) (R 3))
    (links : ∀ v ∈ R 3, ¬ DSep G {t} {v} (R 3 \ {v})) :
    H_3 n G ![R 0,R 1,R 2,∅,R 3] := by
  induction hm : (R 2).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases a : ∃ v ∈ R 2, (Middle.D 0).HoldsSets G (isolateRole R 0 v)
    · obtain ⟨v,hvR,d⟩ := a
      let S : Fin 5 → Finset (Fin n) := ![R 0,R 1,R 2,∅,R 3]
      apply GraphCond.Pruned.step S 0 v hvR
      · simp [D_3,Crit.HoldsSets,Mut.graphSets,roleUnion]
        change DSep G (R 1) {v} ((R 2 \ {v}) ∪ ∅) ∨ DSep G {v} (R 3) ((R 2 \ {v}) ∪ ∅)
        rw [union_empty,hr.outcome]
        exact ((Middle.dropA_iff _ hr _).mp d).elim (fun q => .inr q.symm) Or.inl
      have eq : remove S 0 v = ![R 0,R 1,R 2 \ {v},∅,R 3] := by
        funext i
        rcases (show ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by decide) i with
          rfl|rfl|rfl|rfl|rfl <;> rfl
      rw [eq]
      have lt : (remove R 0 v 2).card < m := by
        change (R 2 \ {v}).card < m
        rw [← erase_eq]
        exact (card_erase_lt_of_mem hvR).trans_eq hm
      refine ih _ lt (binding_remove hr 0 v) ?_ (path.keep hg hvR ((Middle.dropA_iff _ hr _).mp d)) links rfl
      intro card M x
      rw [← Middle.removal_preserves hg hr 0 v hvR d,hv card M x]
    have s : DSep G (R 2) {t} (R 3) := by
      by_cases b : ∃ v ∈ R 3, DSep G (R 2) {v} (R 3 \ {v})
      · obtain ⟨v,hvR,d⟩ := b
        exact separated_through hvR path.path d (links v hvR)
      apply Middle.close hg hr hv _ path.path
      exact ⟨fun v h => not_or.mp (fun d => a ⟨_,h,(Middle.dropA_iff _ hr v).mpr d⟩),
        fun v h => ⟨fun p => b ⟨_,h,p⟩,links _ h⟩⟩
    apply GraphCond.Pruned.base
    refine Or.inr ⟨?_,?_⟩
    · simpa [W_3_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment] using s
    have e : regroup ![[0],[1],[2,3]] ![R 0,R 1,R 2,∅,R 3] =
        regroup ![[0],[1],[2]] R := by
      funext i
      rcases (show ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 by decide) i with rfl|rfl|rfl <;>
        simp [regroup,roleUnion]
    rw [e]
    exact Middle.viaA hg hr hv s

theorem viaMiddle (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G R) (path : Live G t y (R 2) (R 3))
    (h : DSep G {y} (R 3) (insert t (R 2))) : H n G R := by
  have links : ∀ v ∈ R 3, ¬ DSep G {t} {v} (R 3 \ {v}) := by
    intro v hvR d
    apply red 1 v hvR
    have q := sepMove h hvR
    rw [erase_eq,union_comm,← singleton_union,union_assoc,← hr.treatment,← hr.outcome] at q
    rw [← hr.treatment] at d
    simp [D,Crit.HoldsSets,Mut.graphSets,roleUnion]
    exact .inr (.inr (.inl ⟨d,q⟩))
  rw [← singleton_union,← hr.treatment,← hr.outcome] at h
  apply GraphCond.Pruned.base
  refine Or.inr (Or.inr (Or.inr ⟨R 3,Subset.rfl,?_,?_⟩))
  · simp [W_3,Crit.HoldsSets,Mut.graphSets,roleUnion]
    change DSep G (R 1) (R 3) (R 2 ∪ ((R 3 \ R 3) ∪ R 0)) ∧
      (DSep G (R 0) (R 3 \ R 3) (R 2) ∨ DSep G (R 0) (R 1) (R 2 ∪ (R 3 \ R 3)))
    rw [show R 3 \ R 3 = ∅ by simp,empty_union,union_comm (R 2)]
    exact ⟨h,.inl (sepEmpty _ _ _)⟩
  have e : regroup ![[0],[1],[2],[3],[3,4]] (isolateSet R 1 (R 3)) =
      ![R 0,R 1,R 2,∅,R 3] := by
    funext i
    rcases (show ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by decide) i with
      rfl|rfl|rfl|rfl|rfl <;> simp [regroup,roleUnion] <;> try rfl
    · change R 3 \ R 3 = ∅
      simp
    · change (R 3 \ R 3) ∪ R 3 = R 3
      simp
  rw [e]
  exact middle_h hg hr (middle_valid hg hr hv h) path links
end
section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
  {A B Z : Finset (Fin n)} {v : Fin n}

theorem Core.viaMiddle (h : Core G R t y)
    (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (d : DSep G {y} (R 3) (insert t (R 2))) : H n G R := by
  apply IdTheory.Discovered.Shape44.viaMiddle hg hr hv h.reduced _ d
  by_cases p : t ∈ ancestors G (R 2)
  · refine .inr ⟨p,h.tb,fun s => h.ty ?_⟩
    obtain ⟨ty,ta,tb,_,_,_⟩ := Inactive.Tags.apart hr
    rw [union_comm]
    exact (extraCond hg tb ta ty d s.symm).symm
  exact .inl (h.outgoing hg hr hv p).2

theorem sep_sub {K : Graph (Fin n)} (hs : K.Sub G) (d : DSep G A B Z) :
    DSep K A B Z := by
  obtain ⟨P,pa,pb,pe⟩ := Marginal.colors d
  apply Marginal.sepOfPaint
  refine ⟨P,pa,pb,?_⟩
  intro c hc i hi j hj
  obtain ⟨w,hw,r⟩ := anc_iff_reaches.mp hc
  exact pe c (anc_iff_reaches.mpr ⟨w,hw,reaches_sub hs r⟩) i (insert_subset_insert c (hs c) hi)
    j (insert_subset_insert c (hs c) hj)

-- Intersection for arbitrary sets. A conditional independent of each coordinate
-- with the others held fixed is constant over the whole block.
theorem all_sep (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (h : ∀ v ∈ A, DSep G {t} {v} (A.erase v ∪ B)) : DSep G {t} A B := by
  apply Inactive.Tags.sepOne hg
  intro i hi j hj
  obtain rfl := mem_singleton.mp hi
  apply Front.byCond hg
  intro M
  have e (x : Front.X n) : cond M.joint {i} (A ∪ B) x = cond M.joint {i} B x := by
    conv_rhs => rw [← IdTheory.Discovered.Shape44.total M (by simpa using ta : Disjoint A {i}) ab]
    conv_lhs => rw [← one_mul (cond _ _ _ _),← weights_one M ab x,sum_mul]
    refine sum_congr rfl fun z hz => congrArg (cond M.joint A B z * ·) ?_
    refine Inactive.Tags.moveAll (A := A) (cond M.joint {i} (A ∪ B)) ?_ _ _ (Front.memOff.mp hz)
    intro v hv w u hu
    have hd := markov hg M (h v hv)
    rw [singleton_union,← insert_union,insert_erase hv] at hd
    rw [hd,hd]
    apply cond_congr
    intro k hk
    exact (hu k (ne_of_mem_of_not_mem hk
      (by simp [ne_of_mem_of_not_mem hv ta,disjoint_left.mp ab hv]))).symm
  exact Conditional.nested M (by simp [ta,tb]) (subset_insert _ _)
    (insert_subset (mem_union_left _ hj) subset_union_right) e _

def Fed (G : Graph (Fin n)) (t : Fin n) (B : Finset (Fin n)) :=
  ∀ b ∈ B, Reaches (under G B) t b

theorem Fed.contact (f : Fed G t B) (na : t ∉ ancestors G A) (tb : t ∉ B)
    (ab : Disjoint A B) (hv : v ∈ B) :
    ¬ DSep (under G B) {t} {v} (B.erase v ∪ A) := by
  let K := under (under G B) A
  have r : Reaches K t v := by
    have r := f _ hv
    clear hv
    induction r with
    | refl => exact .refl
    | @tail i j p e ih =>
      exact ih.tail (mem_sdiff.mpr ⟨e,fun m => na (anc_iff_reaches.mpr
        ⟨i,m,reaches_sub (Front.underSub _ _) p⟩)⟩)
  have ta : t ∉ A := fun m => na (anc_iff_reaches.mpr ⟨t,m,.refl⟩)
  exact not_sep_of_common_source _ K (Front.underSub _ _) t v _
    (by simp [tb,ta]) (by simp [disjoint_right.mp ab hv])
    (fun i j e hi => (mem_union.mp hi).elim
      (fun m => (mem_sdiff.mp (mem_sdiff.mp e).1).2 (mem_of_mem_erase m)) (mem_sdiff.mp e).2) t .refl r

theorem Fed.screen (f : Fed G t B) (ab : Disjoint A B) (tb : t ∉ B)
    (s : DSep (under G B) A {t} B) : DSep (under G B) A B ∅ := by
  let K := under G B
  obtain ⟨P,pa,pt,pe⟩ := Marginal.colors s
  let L := ancestors K (A ∪ {t} ∪ B)
  have nt : ¬ P t := pt _ (mem_singleton_self _) tb
  have path (i : Fin n) (p : Reaches K t i) (hi : i ∈ L) (ib : i ∉ B) : ¬ P i := by
    induction p with
    | refl => exact nt
    | @tail j k p e ih =>
      have jb := (mem_sdiff.mp e).2
      exact fun u => ih (paClosed _ _ hi e) jb ((pe _ hi _ (mem_insert_self _ _)
        _ (mem_insert_of_mem e) ib jb).mp u)
  have sinks (k) (hk : k ∈ B) (j) (hj : j ∈ K k) : ¬ P j := by
    obtain ⟨i,r,e⟩ := parent_on_path (f k hk) (ne_of_mem_of_not_mem hk tb)
    have h : k ∈ L := ancSelf _ _ (mem_union_right _ hk)
    exact fun u => path _ r (paClosed _ _ h e) (mem_sdiff.mp e).2
      ((pe _ h _ (mem_insert_of_mem hj) _ (mem_insert_of_mem e)
        (mem_sdiff.mp hj).2 (mem_sdiff.mp e).2).mp u)
  apply Marginal.sepOfPaint
  refine ⟨fun i => P i ∧ i ∉ B,fun i hi _ =>
    ⟨pa _ hi (disjoint_left.mp ab hi),disjoint_left.mp ab hi⟩,fun i hi _ e => e.2 hi,?_⟩
  rw [union_empty]
  intro k hk i hi j hj _ _
  have u : k ∈ L := Marginal.ancMono (union_subset_union subset_union_left Subset.rfl) hk
  by_cases h : k ∈ B
  · have no (v) (e : v ∈ insert k (K k)) : ¬ (P v ∧ v ∉ B) := by
      rcases mem_insert.mp e with rfl|e
      · exact fun w => w.2 h
      exact fun w => sinks _ h _ e w.1
    exact iff_of_false (no _ hi) (no _ hj)
  have out (v) (e : v ∈ insert k (K k)) : v ∉ B := by
    rcases mem_insert.mp e with rfl|e
    · exact h
    exact (mem_sdiff.mp e).2
  simp only [out _ hi,out _ hj,not_false_eq_true,and_true]
  exact pe _ u _ hi _ hj (out _ hi) (out _ hj)

theorem Fed.outcome (f : Fed G t (R 3)) (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (na : t ∉ ancestors G (R 2)) :
    DSep (under G (R 3)) {y} (R 3) (insert t (R 2)) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := Inactive.Tags.apart hr
  apply all_sep (acyclic_subgraph hg (Front.underSub _ _)) yb
    (by simp [ya,ty.symm]) (by simpa using And.intro tb ab.symm)
  intro v hvR
  have sub : (under G (R 3)).Sub (under G {v}) :=
    fun _ => sdiff_subset_sdiff Subset.rfl (singleton_subset_iff.mpr hvR)
  rcases Conditional.individual hg hr hv hvR with h|h
  · rw [union_comm] at h
    exact (f.contact na tb ab hvR (sep_sub sub h)).elim
  rw [union_insert,union_comm ((R 3).erase v)]
  exact sep_sub sub h

theorem bar_avoid {D : Finset (Fin n)} (h : DSep (under G B) A Z D) :
    DSep (bar G B) A Z (D ∪ B) := by
  obtain ⟨P,pa,pz,pe⟩ := Marginal.colors h
  apply Marginal.sepOfPaint
  refine ⟨P,fun i hi e => pa i hi (fun m => e (mem_union_left _ m)),
    fun i hi e => pz i hi (fun m => e (mem_union_left _ m)),?_⟩
  rw [← union_assoc]
  intro c hc i hi j hj ib jb
  by_cases cb : c ∈ B
  · simp [bar,cb] at hi hj
    rw [hi,hj]
  have q : c ∈ ancestors (under G B) (A ∪ Z ∪ D) := by
    obtain ⟨k,hk,r⟩ := anc_iff_reaches.mp hc
    have lift : ∀ k, Reaches (bar G B) c k → k ∉ B ∧ Reaches (under G B) c k := by
      intro k p
      induction p with
      | refl => exact ⟨cb,.refl⟩
      | @tail i k _ e ih =>
        exact ⟨fun z => by simp [bar,z] at e,ih.2.tail
          (mem_sdiff.mpr ⟨Front.barSub _ _ _ e,ih.1⟩)⟩
    exact anc_iff_reaches.mpr ⟨k,(mem_union.mp hk).resolve_right (lift _ r).1,
      (lift _ r).2⟩
  have l (i) (hi : i ∈ insert c (bar G B c)) (ib : i ∉ B) : i ∈ insert c (under G B c) :=
    (mem_insert.mp hi).elim (fun e => mem_insert.mpr (.inl e))
      (fun e => mem_insert_of_mem (mem_sdiff.mpr ⟨Front.barSub _ _ _ e,ib⟩))
  exact pe _ q _ (l _ hi (fun h => ib (mem_union_right _ h))) _
    (l _ hj (fun h => jb (mem_union_right _ h)))
    (fun h => ib (mem_union_left _ h)) (fun h => jb (mem_union_left _ h))

theorem Fed.prune (f : Fed G t (R 3)) (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll (under G (R 3)) (Middle.F.bindSets R) t y)
    (path : t ∈ ancestors (under G (R 3)) (R 3))
    (finish : H_2 n G ![R 0,R 1,∅,R 3,∅,R 3]) :
    H_2 n G ![R 0,R 1,R 2,R 3,∅,R 3] := by
  induction hm : (R 2).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    let U := under G (R 3)
    have ac := acyclic_subgraph hg (Front.underSub G (R 3))
    by_cases a : ∃ v ∈ R 2, (Middle.D 0).HoldsSets U (isolateRole R 0 v)
    · obtain ⟨v,hvR,d⟩ := a
      let S : Fin 6 → Finset (Fin n) := ![R 0,R 1,R 2,R 3,∅,R 3]
      apply GraphCond.Pruned.step S 0 v hvR
      · simp [D_2,Crit.HoldsSets,Mut.graphSets,roleUnion]
        change DSep (bar G (R 3)) (R 1) {v} ((R 2 \ {v}) ∪ (R 3 ∪ ∅)) ∨
          (DSep G {v} (R 3) ((R 2 \ {v}) ∪ (R 3 ∪ ∅)) ∧
            DSep U {v} (R 3) ((R 2 \ {v}) ∪ ∅))
        rw [union_empty,union_empty,hr.outcome]
        rcases (Middle.dropA_iff _ hr _).mp d with q|q
        · exact .inr ⟨sepInside _ _ subset_union_right,q.symm⟩
        exact .inl (bar_avoid q)
      have eq : remove S 0 v = ![R 0,R 1,R 2 \ {v},R 3,∅,R 3] := by
        funext i
        rcases (show ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by decide) i with
          rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
      rw [eq]
      have lt : (remove R 0 v 2).card < m := by
        change (R 2 \ {v}).card < m
        rw [← erase_eq]
        exact (card_erase_lt_of_mem hvR).trans_eq hm
      refine ih _ lt (R := remove R 0 v) f (binding_remove hr 0 v) ?_ path finish rfl
      intro card M x
      exact (Middle.removal_preserves ac hr 0 v hvR d M x).symm.trans (hv card M x)
    obtain ⟨_,_,tb,_,_,ab⟩ := Inactive.Tags.apart hr
    have links (v) (h : v ∈ R 3) : ¬ DSep U {t} {v} (R 3 \ {v}) := by
      simpa only [union_empty,erase_eq] using f.contact (A := ∅)
        (by intro p; obtain ⟨i,hi,_⟩ := anc_iff_reaches.mp p; exact notMem_empty i hi)
        tb (by simp) h
    have s : DSep U (R 2) {t} (R 3) := by
      have p : t ∈ ancestors U (R 2 ∪ R 3) := Marginal.ancMono subset_union_right path
      by_cases b : ∃ v ∈ R 3, DSep U (R 2) {v} (R 3 \ {v})
      · obtain ⟨v,hvR,d⟩ := b
        exact separated_through hvR p d (links v hvR)
      apply Middle.close ac hr hv _ p
      exact ⟨fun v h => not_or.mp (fun d => a ⟨_,h,(Middle.dropA_iff _ hr v).mpr d⟩),
        fun v h => ⟨fun p => b ⟨_,h,p⟩,links _ h⟩⟩
    by_cases ne : (R 2).Nonempty
    · obtain ⟨v,hvR⟩ := ne
      have q := sepMove (f.screen ab tb s).symm hvR
      rw [union_empty,erase_eq] at q
      exact (a ⟨v,hvR,(Middle.dropA_iff _ hr _).mpr (.inl q)⟩).elim
    rw [not_nonempty_iff_eq_empty.mp ne]
    exact finish

theorem Fed.barSep (f : Fed G t B) (hg : Acyclic G) (na : t ∉ ancestors G A)
    (tb : t ∉ B) : DSep (bar G B) B (insert t A) ∅ := by
  apply Inactive.Tags.sepOne (acyclic_subgraph hg (Front.barSub _ _))
  intro b hb i hi
  by_contra h
  obtain ⟨c,p,q⟩ := common_source_of_not_sep_empty _ _ _ h
  obtain rfl := root_source (by simp [bar,hb]) p
  have r := reaches_sub (Front.underSub _ _) (f c hb)
  have w := reaches_sub (Front.barSub _ _) q
  rcases mem_insert.mp hi with rfl|hi
  · exact reaches_asymm_of_ne hg r (ne_of_mem_of_not_mem hb tb) w
  exact na (anc_iff_reaches.mpr ⟨_,hi,r.trans w⟩)

theorem Fed.controlled (f : Fed G t (R 3)) (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (na : t ∉ ancestors G (R 2)) :
    DSep (under (bar G {t}) (R 3)) {y} (R 3) {t} ∧
    DSep (bar G (insert t (R 3))) {t} {y} (R 3) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := Inactive.Tags.apart hr
  have s := (rootCuts hg hr hv na).2
  have e : under (bar G {t}) (R 3) = bar (under G (R 3)) {t} := by
    funext i
    by_cases a : i = t <;> simp [under,bar,a]
  have f' : Fed (bar G {t}) t (R 3) := by
    intro b hb
    rw [e]
    exact bar_reaches_from (acyclic_subgraph hg (Front.underSub _ _)) (f _ hb)
  have d := f'.screen (by simpa using yb) tb (sep_sub (Front.underSub _ _) s.symm)
  constructor
  · have r := sep_sub (Front.underSub (bar G {t}) (R 3)) s.symm
    have ac := acyclic_subgraph (acyclic_subgraph hg (Front.barSub G {t}))
      (Front.underSub _ (R 3))
    apply Inactive.Tags.sepOne ac
    intro i hi b hb
    obtain rfl := mem_singleton.mp hi
    have q := restrictSep d (singleton_subset_iff.mpr hb) Subset.rfl subset_union_right
    have u : DSep (under (bar G {t}) (R 3)) {i} {t} ∅ := by
      apply Front.byCond ac
      intro M
      have w := markov ac M d
      rw [union_empty] at w
      have g (z) : cond M.joint {i} (insert t (R 3)) z = cond M.joint {i} ∅ z := by
        rw [← singleton_union,markov ac M r,w]
      exact Conditional.nested M (by simp [ty.symm,yb]) (empty_subset _) (by simp) g _
    simpa only [insert_empty_eq] using (Front.addCond (c := t) ac q (.inl u))
  exact sep_sub (fun i => by
    by_cases p : i = t <;> by_cases b : i ∈ R 3 <;> simp [bar,p,b]) s

theorem prune21 {T Y : Finset (Fin n)}
    (d : DSep (under G T) T B ∅) :
    C_2_1.pruned D_2_1 n G ![T,Y,B,∅] := by
  induction B using Finset.strongInduction with
  | H B ih =>
    by_cases h : B.Nonempty
    · obtain ⟨v,hv⟩ := h
      let S : Fin 4 → Finset (Fin n) := ![T,Y,B,∅]
      apply Crit.Pruned.step S 0 v hv
      · simp [D_2_1,Crit.HoldsSets,Mut.graphSets,roleUnion]
        right
        change DSep (under G T) {v} T ((B \ {v}) ∪ ∅)
        rw [← erase_eq]
        exact (sepMove d hv).symm
      have eq : remove S 0 v = ![T,Y,B.erase v,∅] := by
        rw [erase_eq]
        funext i
        rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with
          rfl|rfl|rfl|rfl <;> rfl
      rw [eq]
      exact ih _ (erase_ssubset hv) (restrictSep d (erase_subset _ _) Subset.rfl subset_union_right)
    rw [not_nonempty_iff_eq_empty.mp h]
    apply Crit.Pruned.base
    simp [C_2_1,Crit.HoldsSets]

end
section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y b : Fin n}

theorem short_effect {S : Fin 3 → Finset (Fin n)} (hg : Acyclic G)
    (h : Crit.Pruned Short.C Short.D G S)
    (st : S 0 = {t}) (sy : S 1 = {y}) (p : Reaches G t y) :
    DSep (under G {t}) {t} {y} ∅ := by
  induction h with
  | base S d =>
    have q := not_sep_of_common_source (bar G {t}) (bar G {t}) (fun _ _ e => e) t y ∅
      (notMem_empty _) (notMem_empty _) (fun _ _ _ => notMem_empty _) t .refl (bar_reaches_from hg p)
    simp [Short.C,Crit.HoldsSets,Mut.graphSets,roleUnion,st,sy,q] at d
    exact d.1
  | step S i v _ _ _ ih =>
    obtain rfl := Subsingleton.elim i (0 : Fin 1)
    exact ih st sy

-- Restrict parents downstream of b so that every path from the treatment
-- to the outcome is blocked by b. All ancestors of b are retained.
theorem causal_clean (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hb : b ∈ R 3) (p : Reaches G t b) (q : Reaches G b y) :
    DSep (under G {t}) {t} {b} ∅ := by
  classical
  obtain ⟨_,_,tb,_,yb,_⟩ := Inactive.Tags.apart hr
  have bt := ne_of_mem_of_not_mem hb tb
  have by' := ne_of_mem_of_not_mem hb yb
  let D (i) := Reaches G b i ∧ i ≠ b
  let K : Graph (Fin n) := fun i => (G i).filter fun j => D i → Reaches G b j
  have sub : K.Sub G := fun _ => filter_subset _ _
  have ac := acyclic_subgraph hg sub
  have before {u i} (r : Reaches G u i) (a : Reaches G i b) : Reaches K u i := by
    induction r with
    | refl => exact .refl
    | @tail j i p e ih =>
      exact (ih (Relation.ReflTransGen.head e a)).tail (mem_filter.mpr ⟨e,fun h =>
        (reaches_asymm_of_ne hg h.1 h.2 a).elim⟩)
  have down {w} (r : Reaches G b w) : Reaches K b w := by
    induction r with
    | refl => exact .refl
    | tail r e ih => exact ih.tail (mem_filter.mpr ⟨e,fun _ => r⟩)
  have after := down q
  have sep : DSep K {t} {y} (R 2 ∪ R 3) := by
    apply DSep.symm
    apply Marginal.sepOfPaint
    refine ⟨D,fun i hi _ => ?_,fun i hi _ => ?_,?_⟩
    · rw [mem_singleton.mp hi]
      exact ⟨q,by'.symm⟩
    · rw [mem_singleton.mp hi]
      exact fun h => reaches_asymm_of_ne hg p bt h.1
    intro c _ i hi j hj ni nj
    have f (i) (hi : i ∈ insert c (K c)) (ni : i ∉ R 2 ∪ R 3) : D i ↔ D c := by
      rcases mem_insert.mp hi with rfl|hi
      · rfl
      obtain ⟨e,x⟩ := mem_filter.mp hi
      exact ⟨fun a => ⟨a.1.tail e, fun he => mem_parent_no_reverse hg e (he.symm ▸ a.1)⟩,
        fun a => ⟨x a,ne_of_mem_of_not_mem (mem_union_right _ hb) ni |>.symm⟩⟩
    exact (f _ hi ni).trans (f _ hj nj).symm
  have valid := short_criterion ac hr (fun c => (hv c).anti sub)
    (.inr (by rw [hr.treatment,hr.outcome]; exact sep))
  have d := short_effect ac valid hr.treatment hr.outcome ((before p .refl).trans after)
  by_contra e
  obtain ⟨c,pt,pb⟩ := common_source_of_not_sep_empty _ _ _ e
  have lift {i} (r : Reaches (under G {t}) c i) (a : Reaches G i b) :
      Reaches (under K {t}) c i := by
    induction r with
    | refl => exact .refl
    | @tail j i _ e ih =>
      obtain ⟨e,ne⟩ := mem_sdiff.mp e
      exact (ih (Relation.ReflTransGen.head e a)).tail (mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨e,fun h => (reaches_asymm_of_ne hg h.1 h.2 a).elim⟩,ne⟩)
  have reach : Reaches (under K {t}) b y := by
    apply reach_cut_out_of_no_reaches after
    exact fun h => reaches_asymm_of_ne hg p bt (reaches_sub sub h)
  exact not_sep_of_common_source _ _ (fun _ _ e => e) t y ∅ (notMem_empty _) (notMem_empty _)
    (fun _ _ _ => notMem_empty _) c (lift pt p) ((lift pb .refl).trans reach) d

end
section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y b : Fin n}
  {A B Z : Finset (Fin n)}

theorem lift_inactive (d : DSep (under G B) {y} B ∅)
    (tb : t ∈ ancestors (under G B) B)
    (s : A ⊆ B) (alive : ∀ b ∈ B, Reaches G b y → b ∈ A)
    (hb : b ∈ B) (e : ¬ Reaches G b y) :
    DSep G {y} {b} (insert t A) := by
  let K := under G B
  let P (i : Fin n) := i ∈ ancestors K {y}
  let Q (i : Fin n) := i ∈ ancestors K B
  have dis (i) (u : P i) (v : Q i) : False := by
    obtain ⟨j,hj,r⟩ := anc_iff_reaches.mp u
    obtain rfl := mem_singleton.mp hj
    obtain ⟨w,hw,q⟩ := anc_iff_reaches.mp v
    have a := restrictSep d (singleton_subset_iff.mpr hw) Subset.rfl subset_union_right
    exact not_sep_of_common_source K K (fun _ _ h => h) _ _ ∅ (notMem_empty _)
      (notMem_empty _) (fun _ _ _ => notMem_empty _) i r q a
  have closure (c) (hc : c ∈ ancestors G ({y} ∪ {b} ∪ insert t A)) : P c ∨ Q c := by
    obtain ⟨w,hw,r⟩ := anc_iff_reaches.mp hc
    have base : P w ∨ Q w := by
      rcases mem_union.mp hw with h|h
      · rcases mem_union.mp h with h|h
        · exact .inl (ancSelf _ _ h)
        rw [mem_singleton.mp h]
        exact .inr (ancSelf _ _ hb)
      rcases mem_insert.mp h with rfl|h
      · exact .inr tb
      exact .inr (ancSelf _ _ (s h))
    refine Relation.ReflTransGen.head_induction_on r base ?_
    intro i j ij _ u
    by_cases h : i ∈ B
    · exact .inr (ancSelf _ _ h)
    have k : i ∈ K j := mem_sdiff.mpr ⟨ij,h⟩
    exact u.imp (fun l => paClosed K _ l k) (fun l => paClosed K _ l k)
  apply Marginal.sepOfPaint
  refine ⟨P,fun _ h _ => ancSelf K _ h,?_,?_⟩
  · intro i hi _
    rw [mem_singleton.mp hi]
    exact fun h => dis _ h (ancSelf K _ hb)
  intro c hc i hi j hj ni nj
  have f (i) (hi : i ∈ insert c (G c)) (ni : i ∉ insert t A) : P i ↔ P c := by
    rcases mem_insert.mp hi with rfl|hi
    · exact Iff.rfl
    by_cases ib : i ∈ B
    · apply iff_of_false (fun u => dis _ u (ancSelf K _ ib))
      intro a
      obtain ⟨w,hw,r⟩ := anc_iff_reaches.mp a
      obtain rfl := mem_singleton.mp hw
      exact ni (mem_insert_of_mem (alive _ ib
        (.head hi (reaches_sub (Front.underSub _ _) r))))
    have k : i ∈ K c := mem_sdiff.mpr ⟨hi,ib⟩
    refine ⟨fun pi => ?_,fun pc => paClosed K _ pc k⟩
    exact (closure c hc).resolve_right fun q => dis _ pi (paClosed _ _ q k)
  exact (f _ hi ni).trans (f _ hj nj).symm

theorem Fed.prune_all (f : Fed G t (R 3)) (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (na : t ∉ ancestors G (R 2))
    (s : B ⊆ R 3) (alive : ∀ b ∈ R 3, Reaches G b y → b ∈ B) :
    C_2_1.pruned D_2_1 n G ![{t},{y},B,∅] := by
  induction B using Finset.strongInduction with
  | H B ih =>
    by_cases h : ∃ b ∈ B, ¬ Reaches G b y
    · obtain ⟨b,hb,e⟩ := h
      have tb := (Inactive.Tags.apart hr).2.2.1
      have yb := (Inactive.Tags.apart hr).2.2.2.2.1
      have comm : under (bar G {t}) (R 3) = bar (under G (R 3)) {t} := by
        funext i
        by_cases a : i = t <;> simp [under,bar,a]
      have f' : Fed (bar G {t}) t (R 3) := by
        intro b hb
        rw [comm]
        exact bar_reaches_from (acyclic_subgraph hg (Front.underSub _ _)) (f _ hb)
      have d := f'.screen (by simpa using yb) tb (sep_sub (Front.underSub _ _)
        (rootCuts hg hr hv na).2.symm)
      have a : ∀ v ∈ R 3, Reaches G v y → v ∈ B.erase b := by
        intro v hv p
        exact mem_erase.mpr ⟨by rintro rfl; contradiction,alive _ hv p⟩
      have ds := lift_inactive d (anc_iff_reaches.mpr ⟨b,s hb,f' _ (s hb)⟩)
        ((erase_subset b _).trans s) (fun i hi r => a i hi (reaches_sub (Front.barSub _ _) r))
        (s hb) (fun r => e (reaches_sub (Front.barSub _ _) r))
      let S : Fin 4 → Finset (Fin n) := ![{t},{y},B,∅]
      apply Crit.Pruned.step S 0 b hb
      · simp [D_2_1,Crit.HoldsSets,Mut.graphSets,roleUnion]
        left
        change DSep (bar G {t}) {y} {b} ((B \ {b}) ∪ (∅ ∪ {t}))
        rw [empty_union,union_comm,singleton_union,← erase_eq]
        exact ds
      have eq : remove S 0 b = ![{t},{y},B.erase b,∅] := by
        rw [erase_eq]
        funext i
        rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with
          rfl|rfl|rfl|rfl <;> rfl
      rw [eq]
      exact ih _ (erase_ssubset hb) ((erase_subset _ _).trans s) a
    apply prune21
    apply Inactive.Tags.sepOne (acyclic_subgraph hg (Front.underSub _ _))
    intro i hi j hj
    obtain rfl := mem_singleton.mp hi
    exact causal_clean hg hr hv (s hj) (reaches_sub (Front.underSub _ _) (f _ (s hj)))
      (by by_contra u; exact h ⟨_,hj,u⟩)

end
section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
theorem Fed.finishAll (f : Fed G t (R 3)) (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (na : t ∉ ancestors G (R 2))  :
    H_2 n G ![R 0,R 1,∅,R 3,∅,R 3] := by
  have ⟨s,u⟩ := f.controlled hg hr hv na
  apply GraphCond.Pruned.base
  refine Or.inr ⟨?_,?_⟩
  · simpa [W_2_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome] using
      And.intro s u
  have e : regroup ![[0],[1],[3],[4]] ![R 0,R 1,∅,R 3,∅,R 3] = ![R 0,R 1,R 3,∅] := by
    funext i
    rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with
      rfl|rfl|rfl|rfl <;> simp [regroup,roleUnion]
  rw [e,hr.treatment,hr.outcome]
  exact f.prune_all hg hr hv na Subset.rfl (fun _ h _ => h)

theorem Fed.complete (f : Fed G t (R 3)) (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (na : t ∉ ancestors G (R 2))
    (ne : (R 3).Nonempty) : H n G R := by
  obtain ⟨_,_,tb,_,_,_⟩ := Inactive.Tags.apart hr
  have h := f.outcome hg hr hv na
  have b := f.barSep hg na tb
  have u : DSep (bar G (R 3)) {t} (R 3) (R 2) := by
    apply DSep.symm
    exact restrictSep b (by simp) (empty_subset _) (by simp)
  let S := isolateSet (isolateSet R 1 ∅) (1 : Fin 2).castSucc ∅
  have eq : S = ![R 0,R 1,R 2,R 3,∅,∅] := by
    funext i
    rcases (show ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by decide) i with
      rfl|rfl|rfl|rfl|rfl|rfl <;> try rfl
    change (R 3 \ ∅) \ ∅ = R 3
    simp
  apply GraphCond.Pruned.base
  refine Or.inr (Or.inr (Or.inl ⟨∅,empty_subset _,∅,empty_subset _,?_,?_⟩))
  · change W_2.HoldsSets G S
    rw [eq]
    simp [W_2,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome]
    exact ⟨sepEmpty _ _ _,h,b,u⟩
  change H_2 n G (regroup ![[0],[1],[2],[3],[5],[3,4,5]] S)
  rw [eq]
  have e : regroup ![[0],[1],[2],[3],[5],[3,4,5]] ![R 0,R 1,R 2,R 3,∅,∅] =
      ![R 0,R 1,R 2,R 3,∅,R 3] := by
    funext i
    rcases (show ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by decide) i with
      rfl|rfl|rfl|rfl|rfl|rfl <;> simp [regroup,roleUnion]
  rw [e]
  obtain ⟨j,hj⟩ := ne
  exact f.prune hg hr (middle_valid (acyclic_subgraph hg (Front.underSub _ _)) hr
    (fun c => (hv c).anti (Front.underSub _ _)) (by rw [hr.treatment,hr.outcome,singleton_union]; exact h))
    (anc_iff_reaches.mpr ⟨_,hj,f _ hj⟩) (f.finishAll hg hr hv na)

end
section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/-- The second step and the pruning induction settle necessity when no
member of A is downstream of T and every member of B can be reached from
T on a path whose interior avoids B. -/
theorem necessary_fed (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (na : t ∉ ancestors G (R 2)) (f : Fed G t (R 3)) : H n G R := by
  refine reduce_in hg ?_ hr hv (Subset.refl (R 2)) (Subset.refl (R 3))
  intro S hs v h sa sb
  have a : t ∉ ancestors G (S 2) := fun p => na (Marginal.ancMono sa p)
  have fed : Fed G t (S 3) := fun b hb =>
    reaches_sub (show (under G (R 3)).Sub (under G (S 3)) from
      fun _ => sdiff_subset_sdiff Subset.rfl sb) (f _ (sb hb))
  obtain ⟨i,hi,_⟩ := anc_iff_reaches.mp (h.outgoing hg hs v a).2
  exact fed.complete hg hs v a ⟨i,hi⟩

theorem necessary_smallB (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (na : t ∉ ancestors G (R 2)) (size : (R 3).card ≤ 1) : H n G R := by
  by_cases h : t ∈ ancestors G (R 3)
  · obtain ⟨i,hi,r⟩ := anc_iff_reaches.mp h
    apply necessary_fed hg hr hv na
    intro b hb
    have equal := card_le_one.mp size i hi b hb
    subst i
    have eq : R 3 = {b} := Subset.antisymm
      (fun j hj => mem_singleton.mpr (card_le_one.mp size j hj b hb)) (singleton_subset_iff.mpr hb)
    rw [eq]
    exact reach_cut_out r (fun j e q => mem_parent_no_reverse hg e q)
  apply necessary_pre hg hr hv
  intro p
  obtain ⟨i,hi,r⟩ := anc_iff_reaches.mp p
  rcases mem_union.mp hi with a|b
  · exact na (anc_iff_reaches.mpr ⟨_,a,r⟩)
  exact h (anc_iff_reaches.mpr ⟨_,b,r⟩)
end
namespace Inactive.Tags
section
variable {n m : ℕ} {G : Graph (Fin n)} {A B Z V : Finset (Fin n)} {t b : Fin n}

-- When the visible members of B screen the treatment from all the
-- others, the outer treatment distribution factors out of the cell.
theorem ratio_external (hg : Acyclic G) (M : Net G m) (tb : t ∉ B) (vz : V ⊆ Z)
    (vb : V ⊆ B) (d : DSep G {t} (B \ V) V) (x : Vec n m) :
    ratio M A B Z t b (x t) x =
      cond M.joint {t} V x * ∑ i, ratio M A B Z t b i x := by
  have tv := fun ht => tb (vb ht)
  have e := markov hg M d
  rw [sdiff_union_of_subset vb] at e
  let S := insert t (A ∪ B) \ Z
  have k (z) (hz : z ∈ off S x) (i) :
      marg M.joint (B ∪ {t}) (Function.update z t i) =
        cond M.joint {t} V (Function.update x t i) * marg M.joint B z := by
    have c : cond M.joint {t} V (Function.update x t i) =
        cond M.joint {t} V (Function.update z t i) := by
      apply cond_congr
      intro j hj
      by_cases a : j = t
      · simp [a]
      rw [Function.update_of_ne a,Function.update_of_ne a]
      exact (off_eq hz j (fun h => (mem_sdiff.mp h).2
        (vz ((mem_union.mp hj).resolve_left (by simpa using a))))).symm
    rw [c,← e,cond,union_comm {t},marg_congr M.joint B (z := Function.update z t i) (z' := z)
      (fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj tb) _ _),
      div_mul_cancel₀ _ (positive_margin M _ _).ne']
  simp only [ratio,← sum_mul,← mul_assoc]
  congr 1
  unfold cell
  rw [sum_comm (s := univ) (t := off _ _),mul_sum]
  refine sum_congr rfl fun z hz => ?_
  simp only [k z hz,Function.update_eq_self,← sum_mul,← mul_sum,
    sum_cond_one M.joint tv x (positive_margin _ _ _),one_mul]
  ring

theorem Stable.external (st : Stable G A B Z t b) (hg : Acyclic G) (tb : t ∉ B)
    (vz : V ⊆ Z) (vb : V ⊆ B) (bv : b ∈ V)
    (d : DSep G {t} (B \ V) V) : DSep G {t} {b} (V \ {b}) := by
  apply vary_sep hg (by simpa using fun h => tb (vb h)) bv
  intro M x u hx
  have e (i) := st 2 M i x u hx
  have s (z) : ratio M A B Z t b (z t) z =
      cond M.joint {t} V z * ∑ i, ratio M A B Z t b i z :=
    ratio_external hg M tb vz vb d z
  have q := s u
  simp only [hx t (ne_of_mem_of_not_mem (vb bv) tb).symm,← e, s x] at q
  have p : 0 < ∑ i, ratio M A B Z t b i x :=
    sum_pos (fun i _ => mul_pos (cell_pos M _ _ _ _ _ _)
      (div_pos (M.marg_doJoint_pos _ _ _) (positive_margin M _ _))) univ_nonempty
  exact mul_right_cancel₀ p.ne' q

theorem Stable.noReach (st : Stable G A B Z t b) (hg : Acyclic G)
    (tb : t ∉ B) (bb : b ∈ B) (bz : b ∈ Z) :
    ¬ Reaches (under G B) t b := by
  let V := B ∩ Z
  let K := bar (under G B) (B \ V)
  have bv : b ∈ V := mem_inter.mpr ⟨bb,bz⟩
  have kv : K.Sub (under G B) := Front.barSub _ _
  have sub : K.Sub G := fun i => (kv i).trans (Front.underSub _ _ i)
  have st' : Stable K A B Z t b := fun m M => st m (M.lift sub)
  have ac := acyclic_subgraph hg sub
  have d : DSep K {t} (B \ V) V := by
    apply sepOne ac
    intro i hi j hj
    obtain rfl := mem_singleton.mp hi
    obtain ⟨jb,jv⟩ := mem_sdiff.mp hj
    exact sepDetached ⟨by simp [K,bar,jb,jv],fun k e => (mem_sdiff.mp (kv k e)).2 jb⟩
      (ne_of_mem_of_not_mem jb tb).symm (fun h => tb (inter_subset_left h)) jv
  have w := st'.external ac tb inter_subset_right inter_subset_left bv d
  intro r
  have lift {j} (p : Reaches (under G B) t j) (hj : j ∉ B \ V) : Reaches K t j := by
    induction p with
    | refl => exact .refl
    | @tail i j _ e ih =>
      exact (ih (fun h => (mem_sdiff.mp e).2 (sdiff_subset h))).tail
        (by simpa only [K,bar,ite_eq_right hj] using e)
  exact not_sep_of_common_source K K (fun _ _ e => e) t b _
    (fun h => tb (inter_subset_left (sdiff_subset h))) (by simp)
    (fun i j e h => (mem_sdiff.mp (kv j e)).2 (inter_subset_left (sdiff_subset h))) t
    .refl (lift r (by simp [bv])) w
end
end Inactive.Tags
namespace Inactive.Tags
section
variable {n : ℕ} {G : Graph (Fin n)} {t a i : Fin n}
  {A B Z J : Finset (Fin n)}

theorem collectMean (S : Finset (Fin n)) (x : Vec n 2) (P : Vec n 2 → ℝ)
    (g : Vec n 2 → ℝ) (hg : ∀ w z, (∀ i ∈ S, w i = z i) → g w = g z) :
    ∑ w ∈ off S x, marg P S w * g w = ∑ w, P w * g w := by
  have h (w) : marg P S w * g w = marg (fun v => P v * g v) S w := by
    rw [marg_eq_agree,marg_eq_agree,sum_mul]
    exact sum_congr rfl fun v hv => by rw [hg v w (mem_agree.mp hv)]
  have e := sum_marg_set (fun v => P v * g v) (S := ∅) (A := S) (by simp) x
  simpa only [h,union_empty,marg_empty] using e

-- Mixing over the external treatment restores both the (A,B) and (T,A)
-- marginal of the simulated law, even when the whole joint law changes.
theorem mean_zero (M : Net G 2) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (x : Vec n 2) (g : Vec n 2 → ℝ)
    (reads : (∀ w z, (∀ i ∈ A ∪ B, w i = z i) → g w = g z) ∨
      (∀ w z, (∀ i ∈ insert t A, w i = z i) → g w = g z))
    (h : ∀ u, ∑ z ∈ off (insert t (A ∪ B)) u, wt M.joint A B t u z * g z = 0) :
    ∑ w, M.joint w * g w = 0 := by
  have ht : t ∉ A ∪ B := by simp [ta,tb]
  let S := insert t (A ∪ B)
  have e (z : Vec n 2) :
      ∑ v, marg M.joint {t} (Function.update x t v) *
        wt M.joint A B t (Function.update x t v) z =
        marg M.joint (A ∪ B) z * cond M.joint {t} A z := by
    have prod (v) : marg M.joint {t} (Function.update x t v) *
        wt M.joint A B t (Function.update x t v) z =
        cond M.joint A B z * marg M.joint (insert t B) (Function.update z t v) *
          cond M.joint {t} A z := by
      have q : marg M.joint {t} (Function.update x t v) =
          marg M.joint {t} (Function.update z t v) :=
        marg_congr _ _ (by simp)
      rw [wt,Function.update_self,q]
      have l : marg M.joint {t} (Function.update z t v) *
          cond M.joint B {t} (Function.update z t v) =
          marg M.joint (insert t B) (Function.update z t v) := by
        rw [cond,union_comm,singleton_union,mul_div_cancel₀ _ (positive_margin M _ _).ne']
      rw [← l]
      ring
    simp only [prod,← sum_mul,← mul_sum,sum_marg_insert M.joint tb]
    rw [cond,div_mul_cancel₀ _ (positive_margin M _ _).ne']
  have z : ∑ w ∈ off S x, marg M.joint (A ∪ B) w * cond M.joint {t} A w * g w = 0 := by
    have u (v) : ∑ z ∈ off S x, wt M.joint A B t (Function.update x t v) z * g z = 0 := by
      have eq : off S (Function.update x t v) = off S x := by
        ext w
        simp only [off,mem_filter,mem_univ,true_and]
        apply forall_congr'
        intro j
        apply forall_congr'
        intro hj
        rw [Function.update_of_ne (show j ≠ t from fun p => hj (p.symm ▸ mem_insert_self _ _))]
      rw [← eq]
      exact h _
    simp only [← e,sum_mul]
    rw [sum_comm]
    apply sum_eq_zero
    intro v _
    simp only [mul_assoc,← mul_sum,u,mul_zero]
  rcases reads with r|r
  · rw [← collectMean _ x _ g r]
    unfold S at z
    rw [sum_off_insert ht] at z
    have eq (w : Vec n 2) (v : Fin 2) : g (Function.update w t v) = g w :=
      r _ _ (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi ht) _ _)
    have q (w : Vec n 2) (v : Fin 2) : marg M.joint (A ∪ B) (Function.update w t v) =
        marg M.joint (A ∪ B) w :=
      marg_congr _ _ (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi ht) _ _)
    simpa only [eq,q,← sum_mul,← mul_sum,sum_cond_one _ ta _ (positive_margin M _ _),mul_one] using z
  rw [← collectMean _ x _ g r]
  have j : Disjoint (insert t A) B := by simpa using And.intro tb ab
  rw [show S = insert t A ∪ B by rw [insert_union],splitSum j] at z
  refine Eq.trans (sum_congr rfl ?_) z
  intro w _
  have f (u : Vec n 2) (hu : u ∈ off B w) : g u = g w := r _ _ (fixed_off j.symm hu)
  have k (u : Vec n 2) (hu : u ∈ off B w) : cond M.joint {t} A u = cond M.joint {t} A w :=
    cond_congr _ _ _ (by rw [singleton_union]; exact fixed_off j.symm hu)
  have q :
    ∀ u ∈ off B w, marg M.joint (A ∪ B) u * cond M.joint {t} A u * g u =
      marg M.joint (A ∪ B) u * cond M.joint {t} A w * g w := fun u hu => by rw [f u hu,k u hu]
  rw [sum_congr rfl q,
    ← sum_mul,← sum_mul,union_comm A B,sum_marg_set _ ab.symm,cond,singleton_union,
    mul_div_cancel₀ _ (positive_margin M _ _).ne']

theorem Silent.noPath (u : Silent G J Z A B t a) (hg : Acyclic G)
    (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B) (aj : a ∈ J) (az : a ∈ Z)
    (cover : ∀ i ∈ Z, ∃ c ∈ J, i ∈ insert c (G c))
    (iz : i ∈ Z) (ia : i ≠ a)
    (side : (a ∈ A ∪ B ∧ i ∈ A ∪ B) ∨ (a ∈ insert t A ∧ i ∈ insert t A)) :
    ¬ Reaches G a i := by
  intro r
  obtain ⟨c,cj,ic⟩ := cover i iz
  have ne : c ≠ a := by
    rintro rfl
    exact mem_parent_no_reverse hg ((mem_insert.mp ic).resolve_left ia) r
  obtain ⟨M,x,d,fair,big⟩ := fair_copy G a
  let s (v : Fin n) (w : Vec n 2) : ℝ := if w v = x 0 v then 1 else -1
  let f (w : Vec n 2) := s a w * s i w
  let K (j) (w : Vec n 2) := if j = a then s a w else if j = c then s i w else 1
  have loc (j : Fin n) (z w : Vec n 2) (h : ∀ k ∈ insert j (G j), z k = w k) : K j z = K j w := by
    by_cases p : j = a
    · subst j; simp [K,s,h _ (mem_insert_self _ _)]
    by_cases q : j = c
    · subst j; simp [K,s,h _ ic,p]
    simp [K,p,q]
  let P (z : Vec n 2) : Test G :=
    ⟨2,M,z,K,loc,by intros; unfold K s; split_ifs <;> simp⟩
  have center (z) : Center (P z) a := by
    intro w
    change ∑ v, M.cpt a w v * K a (Function.update w a v) = 0
    rcases (show ∀ v : Fin 2, v = 0 ∨ v = 1 by decide) (x 0 a) with e|e <;>
      norm_num [Fin.sum_univ_two,K,s,e,fair]
  have prod (w) : ∏ j ∈ J, K j w = f w := by
    rw [← mul_prod_erase J _ aj,← mul_prod_erase (J.erase a) _ (mem_erase.mpr ⟨ne,cj⟩)]
    have l : ∏ j ∈ (J.erase a).erase c, K j w = 1 := by
      apply prod_eq_one
      intro j hj
      simp [K,ne_of_mem_erase hj,ne_of_mem_erase (mem_of_mem_erase hj)]
    simp [l,f,K,ne]
  have read {S : Finset (Fin n)} (p : a ∈ S ∧ i ∈ S) (w z : Vec n 2)
      (h : ∀ j ∈ S, w j = z j) : f w = f z := by
    simp only [f,s,h _ p.1,h _ p.2]
  have zero : ∑ w, M.joint w * f w = 0 := by
    refine mean_zero M ta tb ab (x 0) f (side.imp read read) ?_
    intro z
    have e := u (P z) (center z)
    have l (w : Vec n 2) :
        marg (fun q => M.joint q * f q) Z w / marg M.joint Z w = f w := by
      rw [div_eq_iff (positive_margin M _ _).ne',marg_eq_agree,marg_eq_agree,mul_sum]
      exact sum_congr rfl fun q hq => by rw [read ⟨az,iz⟩ q w (mem_agree.mp hq),mul_comm]
    simpa only [left3,P,prod,l] using e
  have val (k) : f (x k) = 1 := by
    rcases (show ∀ v : Fin 2, v = 0 ∨ v = 1 by decide) k with rfl|rfl
    · simp [f,s]
    simp [f,s,(d a .refl).symm,(d i r).symm]
  have hn : ∑ w, M.joint w = 1 := by
    rw [← M.doJoint_empty (x 0),M.sum_doJoint hg]
  have nn (w) : 0 ≤ M.joint w * f w + M.joint w := by
    have p := joint_pos M w
    unfold f s
    split_ifs <;> linarith
  have le := sum_le_sum_of_subset_of_nonneg (subset_univ ({x 0,x 1} : Finset (Vec n 2)))
    (fun w _ _ => nn w)
  rw [sum_pair (by intro e; exact d a .refl (congrFun e a)),val,val,sum_add_distrib,zero,hn] at le
  linarith [big 0,big 1]
end
end Inactive.Tags
namespace Inactive.Tags
section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
  {t y a : Fin n} {A B J Z : Finset (Fin n)}

-- A fair treatment copied to both sets gives one resampled cell more
-- than half the total mass. A centered treatment test rules this out.
theorem silent_treatment (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (tj : t ∈ J) (tz : t ∈ Z) (u : Silent G J Z A B t t)
    (ha : t ∈ ancestors G A) (hb : t ∈ ancestors G B) : False := by
  obtain ⟨a,ha,pa⟩ := anc_iff_reaches.mp ha
  obtain ⟨b,hb,pb⟩ := anc_iff_reaches.mp hb
  obtain ⟨M,x,d,fair,big⟩ := fair_copy G t
  have hn : ∑ w, M.joint w = 1 := by
    rw [← M.doJoint_empty (x 0),M.sum_doJoint hg]
  have lower (S D : Finset (Fin n)) (i) (hi : i ∈ D) (pi : Reaches G t i) :
      (7/8 : ℝ) ≤ cond M.joint S D (x 1) := by
    have out := marginal_lt_of_outside M.joint (fun w => (joint_pos M w).le) hn D (x 1) (x 0)
      (fun e => d i pi (e i hi)) (big 0)
    have le : M.joint (x 1) ≤ marg M.joint (S ∪ D) (x 1) := by
      exact single_le_sum (fun v _ => (joint_pos M v).le) (by simp)
    rw [cond,le_div_iff₀ (positive_margin M _ _)]
    linarith [big 1]
  let r (z) := wt M.joint A B t (x 1) z
  have high : 1 < 2 * r (x 1) := by
    simp only [r,wt,Function.update_eq_self]
    have l := lower A B b hb pb
    have m := lower B {t} t (mem_singleton_self _) .refl
    have h := lower {t} A a ha pa
    have w := mul_le_mul (mul_le_mul l m (by norm_num) (condPos M _ _ _).le) h
      (by norm_num) (mul_nonneg (condPos M _ _ _).le (condPos M _ _ _).le)
    linarith
  let sign (v : Fin 2) : ℝ := if v = x 1 t then 1 else -1
  let K (i : Fin n) (z : Vec n 2) := if i = t then sign (z t) else 1
  let P : Test G := ⟨2,M,x 1,K,by
    intro i z w h
    by_cases e : i = t
    · subst i
      simp [K,h t (mem_insert_self _ _)]
    simp [K,e],by intros; unfold K sign; split_ifs <;> simp⟩
  have c : Center P t := by
    intro z
    change ∑ v, M.cpt t z v * K t (Function.update z t v) = 0
    rcases (show ∀ v : Fin 2, v = 0 ∨ v = 1 by decide) (x 1 t) with e|e <;>
      norm_num [Fin.sum_univ_two,K,sign,e,fair]
  have law (z : Vec n 2) :
      marg (fun w => M.joint w * ∏ i ∈ J, K i w) Z z / marg M.joint Z z = sign (z t) := by
    rw [div_eq_iff (positive_margin M _ _).ne',marg_eq_agree,marg_eq_agree,mul_sum]
    refine sum_congr rfl fun w hw => ?_
    simp only [K,prod_ite_eq',ite_eq_left tj,mem_agree.mp hw t tz,mul_comm]
  have h := u P c
  change (∑ z ∈ off (insert t (A ∪ B)) (x 1), r z *
    (marg (fun w => M.joint w * ∏ i ∈ J, K i w) Z z / marg M.joint Z z)) = 0 at h
  simp only [law] at h
  let S := off (insert t (A ∪ B)) (x 1)
  have lo : r (x 1) * sign (x 1 t) + r (x 1) ≤ ∑ z ∈ S, (r z * sign (z t) + r z) := by
    refine single_le_sum (f := fun z => r z * sign (z t) + r z) ?_ (show x 1 ∈ S by simp [S,off])
    intro z _
    have p : 0 < r z := wt_pos M _ _
    unfold sign
    split <;> linarith
  rw [sum_add_distrib,h,show ∑ z ∈ S, r z = 1 from wt_sum M ta tb ab _] at lo
  simp [sign] at lo
  linarith

def Witness (G : Graph (Fin n)) (R : Fin 4 → Finset (Fin n)) (t y : Fin n) : Prop :=
  ∃ Z ⊆ insert t (R 2 ∪ R 3), t ∈ Z ∧ Screens G y (insert t (R 2 ∪ R 3)) Z ∧
    (∀ i ∈ Z, ¬ DSep G {y} {i} (Z \ {i})) ∧
    ∃ (N : Group3 G Z t y) (a : Fin n), a ∈ N.H ∩ Z ∧
      (∀ i ∈ Z, ∃ c ∈ N.H, i ∈ insert c (G c)) ∧
      (∀ c ∈ N.H, ∀ j ∈ G c, j ∉ Z → j ∈ N.H) ∧
      (∀ i ∈ N.H, a ∉ G i) ∧ Silent G N.H Z (R 2) (R 3) t a ∧
      Stable G (R 2) (R 3) Z t a ∧
      (a ∈ R 3 → ¬ Reaches (under G (R 3)) t a) ∧
      (∀ i ∈ Z, i ≠ a →
        ((a ∈ R 2 ∪ R 3 ∧ i ∈ R 2 ∪ R 3) ∨ (a ∈ insert t (R 2) ∧ i ∈ insert t (R 2))) →
        ¬ Reaches G a i) ∧
      (a = t → t ∈ ancestors G (R 2) → t ∉ ancestors G (R 3))

theorem witness44 (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (IdTheory.Discovered.Shape44.F.bindSets R) t y)
    (h : ¬ DSep G {t} {y} (R 2 ∪ R 3)) : Witness G R t y := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have hy : y ∉ insert t (R 2 ∪ R 3) := by simp [ty.symm,ya,yb]
  obtain ⟨Z,z,s,r⟩ := minimal hg hy
  have hz : y ∉ Z := fun p => hy (z p)
  have tz : t ∈ Z := by
    by_contra p
    have u := missed hg s z (mem_insert_self _ _) p ty
    rw [← erase_eq,erase_insert (by simp [ta,tb])] at u
    exact h u.symm
  obtain ⟨N,cov,cl⟩ := group t hz r
  obtain ⟨a,ha,mu⟩ := hasSilent hg hr (score44 hr hv) s hz tz N (cov _ tz)
  obtain ⟨ah,az⟩ := mem_inter.mp ha
  have st := silent_stable hg cov ah az z mu
  refine ⟨Z,z,tz,s,r,N,a,ha,cov,cl,silent_leaf hg ta tb ab ah mu,mu,st,
    fun hb => st.noReach hg tb hb az,fun _ hi ne => mu.noPath hg ta tb ab ah az cov hi ne,?_⟩
  rintro rfl
  exact silent_treatment hg ta tb ab ah az mu

end
end Inactive.Tags
namespace Inactive.Tags
section
variable {n : ℕ} {G : Graph (Fin n)} {t a : Fin n}
  {A B Z : Finset (Fin n)}

theorem do_no_change (hg : Acyclic G) (M : Net G 2)
    (az : a ∈ Z) (nd : a ∉ ancestors G (Z.erase a))
    (x : Vec n 2) : marg (M.doJoint {a} x) Z x = marg M.joint (Z.erase a) x := by
  rw [← marg_no_source hg M nd,← sum_marg_insert _ (notMem_erase _ _) x,
      insert_erase az,sum_eq_single (x a)]
  · rw [Function.update_eq_self]
  · intro i _ hi
    apply sum_eq_zero
    intro w hw
    have e := (mem_agree.mp (by simpa only [agree] using hw : w ∈ agree Z (Function.update x a i))) _ az
    rw [Function.update_self] at e
    simp [Model.doJoint,e,hi]
  · simp

theorem full_cell (M : Net G 2) (x : Vec n 2) :
    ratio M A B (insert t (A ∪ B)) t a (x t) x =
    (cond M.joint {t} A x / cond M.joint {t} (A ∪ B) x) *
      (cond M.joint {t} B x * marg (M.doJoint {a} x) (insert t (A ∪ B)) x) := by
  have e (S : Finset (Fin n)) : S \ S = ∅ := by simp
  rw [ratio,cell,e,off_empty,sum_singleton,Function.update_eq_self,union_comm B {t}]
  simp only [cond,singleton_union]
  rw [div_div_eq_mul_div]
  simp only [div_eq_mul_inv]
  ring

theorem Stable.compare (st : Stable G A B (insert t (A ∪ B)) t a)
    (hg : Acyclic G) (at' : a ≠ t)
    (az : a ∈ insert t (A ∪ B)) (nd : a ∉ ancestors G ((insert t (A ∪ B)).erase a))
    (M : Net G 2) (x z : Vec n 2) (h : ∀ i, i ≠ a → z i = x i)
    (e : cond M.joint {t} B x = cond M.joint {t} B z) :
    cond M.joint {t} A x / cond M.joint {t} (A ∪ B) x =
      cond M.joint {t} A z / cond M.joint {t} (A ∪ B) z := by
  have w := st 2 M (x t) x z h
  rw [full_cell,← h t at'.symm,full_cell,do_no_change hg M az nd,do_no_change hg M az nd,e] at w
  rw [marg_congr M.joint ((insert t (A ∪ B)).erase a) (z := z) (z' := x)
    (fun i hi => h i (ne_of_mem_erase hi))] at w
  exact mul_right_cancel₀ (mul_pos (condPos _ _ _ _) (positive_margin _ _ _)).ne' w

theorem Stable.dropB (st : Stable G A B (insert t (A ∪ B)) t a)
    (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (ha : a ∈ B) (nd : ∀ i ∈ A ∪ B, i ≠ a → ¬ Reaches G a i) :
    DSep G {t} {a} (A ∪ (B \ {a})) ∧ DSep G {t} {a} (B \ {a}) := by
  have d : DSep G {t} {a} (B \ {a}) := st.external hg tb
    (subset_union_right.trans (subset_insert _ _)) Subset.rfl ha
    (sepInside G _ (by simp))
  refine ⟨?_,d⟩
  have nt : ¬ Reaches G a t := by
    intro r
    apply not_sep_reach r _ (fun m => tb (sdiff_subset m)) d.symm
    intro p
    obtain ⟨i,hi,h⟩ := anc_iff_reaches.mp p
    exact nd _ (mem_union_right _ (sdiff_subset hi)) (by simpa using (mem_sdiff.mp hi).2) h
  have an : a ∉ ancestors G ((insert t (A ∪ B)).erase a) := by
    intro p
    obtain ⟨i,hi,h⟩ := anc_iff_reaches.mp p
    rcases mem_insert.mp (mem_of_mem_erase hi) with rfl|u
    · exact nt h
    exact nd _ u (ne_of_mem_erase hi) h
  have at' := ne_of_mem_of_not_mem ha tb
  have aa := disjoint_right.mp ab ha
  rw [show A ∪ (B \ {a}) = (A ∪ B) \ {a} by
    ext i
    by_cases h : i = a <;> simp [h,aa]]
  apply vary_sep hg (by simp [ta,tb]) (mem_union_right _ ha)
  intro M x z h
  have q := markov hg M d
  rw [singleton_union,← erase_eq,insert_erase ha] at q
  have u : cond M.joint {t} B x = cond M.joint {t} B z := by
    rw [q,q]
    apply cond_congr
    exact fun i hi => (h i (ne_of_mem_of_not_mem hi (by simp [at']))).symm
  have w := st.compare hg at' (mem_insert_of_mem (mem_union_right _ ha)) an M x z h u
  have e : cond M.joint {t} A z = cond M.joint {t} A x :=
    cond_congr _ _ _ (fun i hi => h i (ne_of_mem_of_not_mem hi (by simp [aa,at'])))
  rw [e,div_eq_div_iff (condPos M _ _ _).ne' (condPos M _ _ _).ne'] at w
  exact (mul_left_cancel₀ (condPos M _ _ _).ne' w).symm

open SetTools.Binary

theorem Stable.dropA (st : Stable G A B (insert t (A ∪ B)) t a)
    (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (ha : a ∈ A) (nd : ∀ i ∈ insert t (A ∪ B), i ≠ a → ¬ Reaches G a i)
    (fail : ¬ DSep G {t} B A) :
    DSep G {t} {a} (A \ {a}) ∧ DSep G {t} {a} ((A \ {a}) ∪ B) := by
  have an : a ∉ ancestors G ((insert t (A ∪ B)).erase a) := by
    intro p
    obtain ⟨i,hi,h⟩ := anc_iff_reaches.mp p
    exact nd _ (mem_of_mem_erase hi) (ne_of_mem_erase hi) h
  have at' := ne_of_mem_of_not_mem ha ta
  have ba := disjoint_left.mp ab ha
  have ts : t ∉ A ∪ B := by simp [ta,tb]
  have diff : ∃ M : Net G 2, cond M.joint {t} (A ∪ B) (nil _) ≠ cond M.joint {t} A (nil _) := by
    by_contra! e
    apply fail
    apply all_sep hg tb ta ab.symm
    intro i hi
    have is : i ∈ A ∪ B := mem_union_right _ hi
    have h : DSep G {t} {i} ((A ∪ B).erase i) := by
      by_contra d
      exact (Conditional.differs hg ts is (disjoint_right.mp ab hi) d).elim fun M p => p (e M)
    have eq : (A ∪ B).erase i = B.erase i ∪ A := by
      ext j
      by_cases p : j = i <;> simp [p,disjoint_right.mp ab hi,or_comm]
    rwa [eq] at h
  let x := nil (Fin n)
  let z := Function.update x a 1
  have force (M : Net G 2)
      (hne : cond M.joint {t} (A ∪ B) x ≠ cond M.joint {t} A x) :
      cond M.joint {t} A x = cond M.joint {t} A z ∧
      cond M.joint {t} (A ∪ B) x = cond M.joint {t} (A ∪ B) z := by
    let c (U : Finset (Fin n)) (w : Vec n 2) := cond M.joint {t} U w
    have ratioeq (w u : Vec n 2) (h : ∀ i, i ≠ a → u i = w i) :
        c A w * c (A ∪ B) u = c A u * c (A ∪ B) w := by
      apply (div_eq_div_iff (condPos M {t} (A ∪ B) w).ne' (condPos M {t} (A ∪ B) u).ne').mp
      apply st.compare hg at' (mem_insert_of_mem (mem_union_left _ ha)) an M w u h
      exact cond_congr _ _ _ (fun i hi => (h i (ne_of_mem_of_not_mem hi (by simp [ba,at']))).symm)
    have e := ratioeq x z (fun _ hi => Function.update_of_ne hi _ _)
    have r := ratioeq (Function.update x t 1) (Function.update z t 1) (by
      intro i hi
      by_cases h : i = t
      · simp [h]
      simp [h,z,hi])
    have one (U) (tu : t ∉ U) (w : Vec n 2) (hw : w t = 0) :
        c U (Function.update w t 1) = 1 - c U w := by
      have g := sum_cond_one M.joint tu w (positive_margin M _ _)
      have k : Function.update w t 0 = w := by rw [← hw,Function.update_eq_self]
      rw [Fin.sum_univ_two,k] at g
      unfold c
      linarith
    have xt : x t = 0 := rfl
    have zt : z t = 0 := Function.update_of_ne at'.symm _ _
    rw [one _ ta _ xt,one _ ts _ zt,one _ ta _ zt,one _ ts _ xt] at r
    have u : c (A ∪ B) x - c (A ∪ B) z = c A x - c A z := by linarith
    have l : (c (A ∪ B) x - c A x) * (c A x - c A z) = 0 := by
      rw [mul_sub]
      have q := congrArg (fun p => c A x * p) u
      linarith
    have v := (mul_eq_zero.mp l).resolve_left (sub_ne_zero.mpr hne)
    exact ⟨sub_eq_zero.mp v,sub_eq_zero.mp (u.trans v)⟩
  have test (U : Finset (Fin n)) (tu : t ∉ U) (au : a ∈ U) (l : U = A ∨ U = A ∪ B) :
      DSep G {t} {a} (U.erase a) := by
    apply distinguish hg tu au (z := z) (by simp [z])
    intro M
    by_contra h
    obtain ⟨N,d,p⟩ := meet (genDiff G U t z) (Conditional.genCond G t A (A ∪ B)) ⟨M,h⟩ diff
    exact d (by rcases l with rfl|rfl; exact (force N p).1; exact (force N p).2)
  have eq : (A ∪ B).erase a = (A \ {a}) ∪ B := by
    ext i
    by_cases e : i = a <;> simp [e,ba]
  rw [← eq,← erase_eq]
  exact ⟨test _ ta ha (.inl rfl),test _ ts (mem_union_left _ ha) (.inr rfl)⟩

end
end Inactive.Tags

section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
  {t y : Fin n}
open Inactive.Tags

-- With no redundant conditioning variables in the outcome factor,
-- a stable coordinate in A or B would allow a removal. Hence the stable
-- coordinate is the treatment, which cannot be upstream of A.
theorem Core.fullScreen (h : Core G R t y) (hg : Acyclic G)
    (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (full : ∀ i ∈ insert t (R 2 ∪ R 3),
      ¬ DSep G {y} {i} (insert t (R 2 ∪ R 3) \ {i})) :
    t ∉ ancestors G (R 2) ∧
      Stable G (R 2) (R 3) (insert t (R 2 ∪ R 3)) t t := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := Inactive.Tags.apart hr
  let S := insert t (R 2 ∪ R 3)
  have ys : y ∉ S := by simp [S,ty.symm,ya,yb]
  obtain ⟨N,cov,_⟩ := group t ys full
  have ss : Screens G y S S := fun _ _ _ => rfl
  obtain ⟨a,ha,mu⟩ := hasSilent hg hr (score44 hr hv) ss ys (mem_insert_self _ _) N
    (cov t (mem_insert_self _ _))
  obtain ⟨ah,az⟩ := mem_inter.mp ha
  have st := silent_stable hg cov ah az Subset.rfl mu
  rcases mem_insert.mp az with rfl|au
  · refine ⟨?_,st⟩
    intro p
    obtain ⟨i,hi,r⟩ := anc_iff_reaches.mp p
    exact mu.noPath hg ta tb ab ah (mem_insert_self _ _) cov
      (mem_insert_of_mem (mem_union_left _ hi)) (ne_of_mem_of_not_mem hi ta)
      (.inr ⟨mem_insert_self _ _,mem_insert_of_mem hi⟩) r
  have nd (i) (hi : i ∈ R 2 ∪ R 3) (ia : i ≠ a) : ¬ Reaches G a i :=
    mu.noPath hg ta tb ab ah az cov (mem_insert_of_mem hi) ia (.inl ⟨au,hi⟩)
  rcases mem_union.mp au with q|q
  · have d := st.dropA hg ta tb ab q (by
      intro i hi ia
      rcases mem_insert.mp hi with rfl|m
      · exact mu.noPath hg ta tb ab ah az cov (mem_insert_self _ _) ia
          (.inr ⟨mem_insert_of_mem q,mem_insert_self _ _⟩)
      exact nd _ m ia) h.tb
    exfalso
    apply h.reduced 0 a q
    simp [D,Crit.HoldsSets,Mut.graphSets,roleUnion]
    rw [← hr.treatment] at d
    exact .inr (.inr (.inl d))
  · have d := st.dropB hg ta tb ab q nd
    exfalso
    apply h.reduced 1 a q
    simp [D,Crit.HoldsSets,Mut.graphSets,roleUnion]
    rw [← hr.treatment] at d
    exact .inr (.inl d)
end
section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
  {t y : Fin n}

/-- A binding left after pruning and the reductions above. -/
structure Remaining (G : Graph (Fin n)) (R : Fin 4 → Finset (Fin n)) (t y : Fin n)
    : Prop extends Core G R t y where
  yb : ¬ DSep G {y} (R 3) (insert t (R 2))
  witness : Inactive.Tags.Witness G R t y
  full : (∀ i ∈ insert t (R 2 ∪ R 3),
      ¬ DSep G {y} {i} (insert t (R 2 ∪ R 3) \ {i})) →
      t ∉ ancestors G (R 2) ∧ Inactive.Tags.Stable G (R 2) (R 3) (insert t (R 2 ∪ R 3)) t t
  intercept : t ∉ ancestors (under G (R 3)) {y}
  clean : ∀ b ∈ R 3, Reaches G t b → Reaches G b y → DSep (under G {t}) {t} {b} ∅
  contact : ∀ b ∈ R 3,
    let Z := R 2 ∪ (R 3).erase b
    DSep (under G {b}) {t} {b} Z ∨ DSep (under G {b}) {y} {b} (insert t Z)
  split :
    (t ∈ ancestors G (R 2) ∧ ∃ v ∈ R 2 ∪ R 3,
      DSep G {y} {v} (insert t (R 2 ∪ R 3) \ {v})) ∨
    (t ∉ ancestors G (R 2) ∧ DSep (under G {t}) {t} (R 3) (R 2) ∧
     t ∈ ancestors G (R 3) ∧ DSep (bar G {t}) {t} {y} (R 2 ∪ R 3) ∧
     DSep (bar G {t}) {t} {y} (R 3) ∧ ¬ Fed G t (R 3) ∧ 2 ≤ (R 3).card)

theorem final_reduction (hg : Acyclic G) {A B : Finset (Fin n)}
    (main : ∀ (S : Fin 4 → Finset (Fin n)), Binding S t y →
      SetFormula.ValidAll G (F.bindSets S) t y → Remaining G S t y →
      S 2 ⊆ A → S 3 ⊆ B → H n G S)
    (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ra : R 2 ⊆ A) (rb : R 3 ⊆ B) : H n G R := by
  refine reduce_in hg ?_ hr hv ra rb
  intro S hs v h sa sb
  by_cases yb : DSep G {y} (S 3) (insert t (S 2))
  · exact h.viaMiddle hg hs v yb
  have finish (sp) := main S hs v
    ⟨h,yb,Inactive.Tags.witness44 hg hs v h.ty,h.fullScreen hg hs v,
      Conditional.intercept hg hs v,fun _ hb => causal_clean hg hs v hb,
      fun _ hb => Conditional.individual hg hs v hb,sp⟩ sa sb
  by_cases a : t ∈ ancestors G (S 2)
  · refine finish (.inl ⟨a,?_⟩)
    by_contra! n
    apply (h.fullScreen hg hs v ?_).1 a
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · obtain ⟨_,ta,tb,_,_,_⟩ := Inactive.Tags.apart hs
      rw [← erase_eq,erase_insert (by simp [ta,tb])]
      exact fun d => h.ty d.symm
    exact n _ hi
  obtain ⟨d,p⟩ := h.outgoing hg hs v a
  by_cases f : Fed G t (S 3)
  · obtain ⟨i,hi,_⟩ := anc_iff_reaches.mp p
    exact f.complete hg hs v a ⟨_,hi⟩
  by_cases size : (S 3).card ≤ 1
  · exact necessary_smallB hg hs v a size
  obtain ⟨s,u⟩ := rootCuts hg hs v a
  exact finish (.inr ⟨a,d,p,s,u,f,by omega⟩)

theorem necessary_of_remaining
    (main : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y → Remaining G R t y → H n G R) :
    Formula.SetNecessary F H := by
  intro n G hg R t y hr hv
  exact final_reduction hg (fun S hs v h _ _ => main n G hg S t y hs v h)
    hr hv (Subset.refl (R 2)) (Subset.refl (R 3))

/-- In particular this recovers the singleton result and permits either
summed set to be empty. -/
theorem necessary_small (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (a : (R 2).card ≤ 1) (b : (R 3).card ≤ 1) : H n G R := by
  refine final_reduction hg ?_ hr hv (Subset.refl (R 2)) (Subset.refl (R 3))
  intro S hs _ h sa sb
  have atMostA := (card_le_card sa).trans a
  have atMostB := (card_le_card sb).trans b
  obtain ⟨_,ta,tb,_,_,ab⟩ := Inactive.Tags.apart hs
  exfalso
  rcases h.split with ⟨_,i,hi,d⟩|⟨_,_,_,_,_,_,size⟩
  · rcases mem_union.mp hi with ia|ib
    · have eq : S 2 = {i} := Subset.antisymm
        (fun j hj => mem_singleton.mpr (card_le_one.mp atMostA j hj i ia)) (singleton_subset_iff.mpr ia)
      apply h.ya
      rw [eq] at d ⊢
      rwa [singleton_union,insert_comm,← erase_eq,erase_insert (by
        simp [ne_of_mem_of_not_mem ia ta,disjoint_left.mp ab ia])] at d
    · have eq : S 3 = {i} := Subset.antisymm
        (fun j hj => mem_singleton.mpr (card_le_one.mp atMostB j hj i ib)) (singleton_subset_iff.mpr ib)
      apply h.yb
      rw [eq] at d ⊢
      rwa [union_comm,singleton_union,insert_comm,← erase_eq,erase_insert (by
        simp [ne_of_mem_of_not_mem ib tb,disjoint_right.mp ab ib])] at d
  omega
end
open IdTheory Finset IdTheory.SetTools
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

namespace Residual
open SetTools.Binary SetTools.Lines Front
section
variable {n : ℕ} {G : Graph (Fin n)} {t y k : Fin n} {A Z : Finset (Fin n)}

def Exact (G : Graph (Fin n)) (A : Finset (Fin n)) (t y : Fin n) :=
  ∀ (M : Binary.Net G) (x : X n),
    (∑ z ∈ off A x, marg M.joint (insert t A) z * marg M.joint (insert y A) z /
      marg M.joint A z) = marg M.joint {t,y} x

theorem cross_gen (G : Graph (Fin n)) (A : Finset (Fin n)) (i j : Fin n) :
    Generic G (fun M => cross M.joint A i j ≠ 0) :=
  genLaw _ (fun P => cross P A i j) (fun _ => Iff.rfl) (fun M N => crossPoly M N _ _ _)

theorem cross_ex (hg : Acyclic G) (d : ¬ DSep G {k} {t} Z) :
    ∃ M : Binary.Net G, cross M.joint Z k t ≠ 0 := by
  by_contra! h
  apply d
  apply complete hg
  intro i hi j hj M
  rwa [mem_singleton.mp hi,mem_singleton.mp hj,h]

theorem both (hg : Acyclic G) (ht : t ∉ Z) (hy : y ∉ Z) (hk : k ∉ Z)
    (ho : ∀ i, k ∉ G i) (kt : k ≠ t) (ky : k ≠ y)
    (full : ∀ v ∈ Z, ¬ DSep G {k} {v} (Z.erase v)) (hv : Exact G (insert k Z) t y)
    (nt : ¬ DSep G {k} {t} Z) (ny : ¬ DSep G {k} {y} Z) : False := by
  obtain ⟨M₀,hc₀,hd₀⟩ := separate hg hk full nt
  obtain ⟨gen,_⟩ := genMany ((off Z (nil (Fin n))).erase (nil _))
    (Different (G := G) Z k) (fun _ _ => genDiff _ _ _ _) (fun i hi => ⟨M₀,hd₀ i hi⟩)
  obtain ⟨M,⟨hc,hd⟩,hyc⟩ := meet (genAnd (cross_gen G Z k t) gen) (cross_gen G Z k y)
    ⟨M₀,hc₀,hd₀⟩ (cross_ex hg ny)
  let x := nil (Fin n)
  let r := cond M.joint {k} Z x
  have er : r = marg M.joint (insert k Z) x / marg M.joint Z x := by
    simp only [r,cond,singleton_union]
  have hr : 0 < r := er ▸ div_pos (pos _ _ _) (pos _ _ _)
  obtain ⟨N,u,hs,hu⟩ := shift M ho r
  have zx : x k = 0 := rfl
  have h₀ : mass (line M N u) (insert k Z) = 0 := by
    change marg _ _ x = _
    rw [hs _ hk,ite_eq_left zx,er,div_mul_cancel₀ _ (massPos M _ _),sub_self]
  have h₁ (z : X n) (hz : z ∈ off (insert k Z) x) (hn : z ≠ x) :
      marg (line M N u) (insert k Z) z ≠ 0 := by
    rw [hs _ hk]
    by_cases e : z k = 0
    · rw [ite_eq_left e]
      have h : z ∈ (off Z x).erase x := by
        refine mem_erase.mpr ⟨hn,memOff.mpr fun i hi => ?_⟩
        by_cases p : i = k
        · subst i; exact e
        · exact memOff.mp hz _ (by simp [hi,p])
      intro eq
      apply hd _ h
      change r = _
      rw [cond,singleton_union,eq_div_iff (massPos M _ _)]
      exact (sub_eq_zero.mp eq).symm
    · rw [ite_eq_right e,neg_mul,sub_neg_eq_add]
      exact (add_pos (pos M _ _) (mul_pos hr (pos M _ _))).ne'
  have out := isolateRatio (show x ∈ off (insert k Z) x by simp [off])
    (fun z s => marg (line M N s) (insert k Z) z)
    (fun z s => marg (line M N s) (insert t (insert k Z)) z *
      marg (line M N s) (insert y (insert k Z)) z)
    (fun s => marg (line M N s) {t,y} x) u
    (margPoly M N _ _) (fun _ => margPoly M N _ _)
    (fun _ => (margPoly M N _ _).mul (margPoly M N _ _))
    (fun s a b => hv (along M N s a b) x)
    (fun s a b i _ => massPos (along M N s a b) _ i) h₀
    (fun _ h => h₁ _ (mem_of_mem_erase h) (ne_of_mem_erase h))
  have non (v) (kv : k ≠ v) (c : cross M.joint Z k v ≠ 0) :
      marg (line M N u) (insert v (insert k Z)) x ≠ 0 := by
    intro he
    rw [insert_comm v k,hs _ (by simp [kv,hk]),ite_eq_left zx,er,sub_eq_zero,
      div_mul_eq_mul_div,eq_div_iff (massPos M _ _)] at he
    exact c (sub_eq_zero.mpr he)
  exact mul_ne_zero (non t kt hc) (non y ky hyc) out

theorem shrink (hg : Acyclic G) (ht : t ∉ Z) (hy : y ∉ Z)
    (kt : k ≠ t) (ky : k ≠ y) (hk : k ∉ Z) (ho : ∀ i, k ∉ G i)
    (hv : Exact G (insert k Z) t y) : Exact G Z t y := by
  intro M x
  let N := reset M k
  have e (S : Finset (Fin n)) (h : k ∉ S) (w) :
      marg N.joint S w = marg M.joint S w :=
    sameMarginSink hg ho M N (fun i hi => by simp [N,reset,toss,hi]) S h w
  have f (S : Finset (Fin n)) (h : k ∉ S) (w) (v : Fin 2) :
      marg N.joint (insert k S) (Function.update w k v) = marg M.joint S w / 2 := by
    have p : ∀ v : Fin 2, marg N.joint (insert k S) (Function.update w k v) =
        marg N.joint (insert k S) (Function.update w k 0) := by
      intro v
      rw [Front.margFix N h,Front.margFix N h]
      refine sum_congr rfl fun a _ => ?_
      have l (i) (v : Fin 2) : N.cpt i (Function.update a k v) = N.cpt i a :=
        N.local_ _ _ _ fun j hj => Function.update_of_ne (by rintro rfl; exact ho _ hj) _ _
      unfold Model.joint
      refine prod_congr rfl fun i _ => ?_
      rw [l,l]
      by_cases p : i = k
      · subst i; norm_num [N,reset,toss]
      rw [Function.update_of_ne p,Function.update_of_ne p]
    have b := sum_marg_insert N.joint h w
    rw [Fin.sum_univ_two,p 1,e S h] at b
    rw [p v]; linarith
  have u := hv N x
  rw [e _ (by simp [kt,ky]),sum_off_insert hk] at u
  refine Eq.trans ?_ u
  refine sum_congr rfl fun z _ => ?_
  simp only [insert_comm t k,insert_comm y k,Fin.sum_univ_two,
    f (insert t Z) (by simp [kt,hk]),f (insert y Z) (by simp [ky,hk]),f Z hk]
  ring

theorem choice (hg : Acyclic G) (kt : k ≠ t) (ky : k ≠ y) (ho : ∀ i, k ∉ G i)
    (ht : t ∉ Z) (hy : y ∉ Z) (hk : k ∉ Z) (hs : Sinks G Z)
    (hv : Exact G (insert k Z) t y) : DSep G {k} {t} Z ∨ DSep G {k} {y} Z := by
  induction Z using Finset.strongInduction with
  | H Z ih =>
    by_cases h : ∃ v ∈ Z, DSep G {k} {v} (Z.erase v)
    · obtain ⟨v,m,d⟩ := h
      have e : insert v (insert k (Z.erase v)) = insert k Z := by rw [insert_comm,insert_erase m]
      have v' := shrink hg (Z := insert k (Z.erase v)) (by simp [kt.symm,ht])
        (by simp [ky.symm,hy]) (ne_of_mem_of_not_mem m ht) (ne_of_mem_of_not_mem m hy)
        (by simp [ne_of_mem_of_not_mem m hk]) (hs v m) (by rwa [e] : Exact G _ t y)
      exact (ih _ (erase_ssubset m) (fun p => ht (mem_of_mem_erase p))
        (fun p => hy (mem_of_mem_erase p)) (fun p => hk (mem_of_mem_erase p))
        (fun _ hi => hs _ (mem_of_mem_erase hi)) v').imp
          (fun q => by simpa only [insert_erase m] using addCond hg q (.inl d))
          (fun q => by simpa only [insert_erase m] using addCond hg q (.inl d))
    exact or_iff_not_imp_left.mpr fun nt => by_contra
      (both hg ht hy hk ho kt ky (fun _ hv d => h ⟨_,hv,d⟩) hv nt)

theorem sink (hg : Acyclic G) (ht : t ∉ A) (hy : y ∉ A)
    (hs : Sinks G A) (hv : Exact G A t y) : DSep G {t} {y} A := by
  induction A using Finset.induction_on with
  | empty =>
    apply Front.byCond hg
    intro M
    have e := hv M (nil _)
    simp only [off_empty,sum_singleton,insert_empty_eq,Front.total hg,div_one] at e
    rw [cond,cond,singleton_union,union_empty,Front.total hg,div_one,insert_empty_eq,← e,
      mul_div_cancel_right₀ _ (massPos _ _ _)]
  | @insert k A hk ih =>
    simp only [mem_insert,not_or] at ht hy
    have ho := hs _ (mem_insert_self _ _)
    have s : Sinks G A := fun _ hi => hs _ (mem_insert_of_mem hi)
    have d := ih ht.2 hy.2 s (shrink hg ht.2 hy.2 (Ne.symm ht.1) (Ne.symm hy.1) hk ho hv)
    rcases choice hg (Ne.symm ht.1) (Ne.symm hy.1) ho ht.2 hy.2 hk s hv with p|p
    · exact addCond hg d (.inl p.symm)
    exact (addCond hg d.symm (.inl p.symm)).symm

theorem sep (hg : Acyclic G) (ht : t ∉ A) (hy : y ∉ A)
    (hv : Exact G A t y) : DSep G {t} {y} A :=
  restore _ Subset.rfl (sink (acyclic_subgraph hg (underSub G _)) ht hy
    (fun _ h _ m => (mem_sdiff.mp m).2 h) (fun M => hv (M.lift (underSub _ _))))
end
end Residual

namespace Inactive.Tags
noncomputable section
variable {n m : ℕ} {G : Graph (Fin n)} {t a i : Fin n}
  {A B U W : Finset (Fin n)}

theorem averaged_ratio (M : Net G m)
    (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B) (ua : U ⊆ A) (wb : W ⊆ B)
    (x : Vec n m) :
    (∑ d, ratio M A B (insert t (W ∪ U)) t a d x) =
    (smooth M W A U t x / cond M.joint {t} (W ∪ U) x) *
      marg (M.doJoint {a} x) (insert t (W ∪ U)) x := by
  have e : insert t (A ∪ B) \ insert t (W ∪ U) = (A \ U) ∪ (B \ W) := by
    ext i
    by_cases it : i = t
    · simp [it,ta,tb]
    by_cases ia : i ∈ A
    · have ib := disjoint_left.mp ab ia
      simp [it,ia,ib,show i ∉ W from fun h => ib (wb h)]
    simp [it,ia,show i ∉ U from fun h => ia (ua h)]
  have ed : Disjoint (A \ U) (B \ W) := ab.mono sdiff_subset sdiff_subset
  have dq : Disjoint (A \ U) (W ∪ U) :=
    disjoint_union_right.mpr ⟨ab.mono sdiff_subset wb,sdiff_disjoint⟩
  have eq (z : Vec n m) :
      ∑ d, marg M.joint (B ∪ {t}) (Function.update z t d) = marg M.joint B z := by
    rw [union_comm,singleton_union,sum_marg_insert M.joint tb]
  have joint (z : Vec n m) : cond M.joint A B z * marg M.joint B z =
      marg M.joint (A ∪ B) z := div_mul_cancel₀ _ (massPos _ _ _)
  have main : ∑ d, cell M A B (insert t (W ∪ U)) t d x =
      smooth M W A U t x * marg M.joint (W ∪ U) x := by
    unfold cell
    rw [sum_comm,e,splitSum ed,smooth,sum_mul]
    refine sum_congr rfl fun z hz => ?_
    simp only [← sum_mul,← mul_sum,eq,joint]
    have du : Disjoint (B \ W) ({t} ∪ A) := disjoint_union_right.mpr
      ⟨disjoint_singleton_right.mpr (fun h => tb (sdiff_subset h)),ab.symm.mono_left sdiff_subset⟩
    have q (w) (hw : w ∈ off (B \ W) z) :
        cond M.joint {t} A w = cond M.joint {t} A z := cond_congr _ _ _ (fixed_off du hw)
    rw [sum_congr rfl (fun w hw => congrArg (marg M.joint (A ∪ B) w * ·) (q w hw)),
      ← sum_mul,← marg_congr M.joint _ (fixed_off dq hz),mul_right_comm _ (cond _ _ _ _),
      cond,cond,div_mul_cancel₀ _ (massPos _ _ _),union_left_comm,sdiff_union_of_subset ua,
      union_comm W A,← sumMargSet M.joint (disjoint_union_right.mpr
        ⟨ab.symm.mono_left (sdiff_subset (s := B) (t := W)),sdiff_disjoint⟩),
      union_left_comm,sdiff_union_of_subset wb]
  rw [show (∑ d, ratio M A B (insert t (W ∪ U)) t a d x) =
      (∑ d, cell M A B (insert t (W ∪ U)) t d x) *
      (marg (M.doJoint {a} x) (insert t (W ∪ U)) x / marg M.joint (insert t (W ∪ U)) x)
      by rw [sum_mul]; rfl,main,cond,singleton_union,div_div_eq_mul_div]
  ring

theorem Stable.avg (st : Stable G A B (insert t (W ∪ U)) t a)
    (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B) (ua : U ⊆ A) (wb : W ⊆ B)
    (ha : a ∈ insert t (W ∪ U)) (nd : a ∉ ancestors G ((insert t (W ∪ U)).erase a))
    (M : Net G m) (x z : Vec n m) (h : ∀ i, i ≠ a → z i = x i) :
    smooth M W A U t x / cond M.joint {t} (W ∪ U) x =
      smooth M W A U t z / cond M.joint {t} (W ∪ U) z := by
  have q := sum_congr (s₁ := univ) rfl (fun d _ => st m M d x z h)
  have no (x : Vec n m) :
      marg (M.doJoint {a} x) (insert t (W ∪ U)) x =
      marg M.joint ((insert t (W ∪ U)).erase a) x := by
    rw [← marg_no_source hg M nd,← sum_marg_insert _ (notMem_erase _ _) x,
      insert_erase ha,sum_eq_single (x a)]
    · rw [Function.update_eq_self]
    · intro i _ hi
      apply sum_eq_zero
      intro w hw
      have e := (mem_agree.mp (by simpa only [agree] using hw : w ∈ agree (insert t (W ∪ U)) (Function.update x a i))) a ha
      rw [Function.update_self] at e
      simp [Model.doJoint,e,hi]
    · simp
  rw [averaged_ratio M ta tb ab ua wb,averaged_ratio M ta tb ab ua wb,no,no,
    marg_congr M.joint ((insert t (W ∪ U)).erase a) (z := z) (z' := x)
    (fun i hi => h i (ne_of_mem_erase hi))] at q
  exact mul_right_cancel₀ (massPos _ _ _) q

theorem smooth_sum (M : Net G m) (ta : t ∉ A) (tb : t ∉ W)
    (ab : Disjoint A W) (ua : U ⊆ A) (x : Vec n m) :
    ∑ j, smooth M W A U t (Function.update x t j) = 1 := by
  have d : Disjoint (A \ U) (W ∪ U) :=
    disjoint_union_right.mpr ⟨ab.mono_left sdiff_subset,sdiff_disjoint⟩
  simp only [smooth,offUpdate (show t ∉ A \ U from fun h => ta (sdiff_subset h)),
    condEq M.joint (show t ∉ (A \ U) ∪ (W ∪ U) by simp [ta,tb,show t ∉ U from fun h => ta (ua h)])]
  rw [sum_comm]
  simp only [← mul_sum,sum_cond_one _ ta _ (positive_margin M _ _),mul_one,weights_one M d]

end
end Inactive.Tags

namespace Inactive.Tags
noncomputable section
open SetTools.Lines SetTools.Binary
variable {n : ℕ} {G : Graph (Fin n)} {t a i : Fin n}
  {A B U W : Finset (Fin n)}

theorem genPredict (G : Graph (Fin n)) (t : Fin n) (W A U : Finset (Fin n)) (x : Vec n 2) :
    Generic G (fun M => smooth M W A U t x ≠ cond M.joint {t} (W ∪ U) x) := by
  let S := off (A \ U) x
  let D (P : Law (Fin n)) (z : Vec n 2) := marg P (W ∪ U) z * marg P A z
  let N (P : Law (Fin n)) (z : Vec n 2) :=
    marg P ((A \ U) ∪ (W ∪ U)) z * marg P ({t} ∪ A) z
  let L (P : Law (Fin n)) := ∑ z ∈ S, N P z * ∏ w ∈ S.erase z, D P w
  let R (P : Law (Fin n)) := ∏ z ∈ S, D P z
  refine genLaw _ (fun P => L P * marg P (W ∪ U) x - marg P ({t} ∪ (W ∪ U)) x * R P) ?_ ?_
  · intro M
    have d (z) : D M.joint z ≠ 0 := mul_ne_zero (massPos _ _ _) (massPos _ _ _)
    have e : smooth M W A U t x = L M.joint / R M.joint := by
      rw [eq_div_iff (show R M.joint ≠ 0 from prod_ne_zero_iff.mpr fun z _ => d z),
        smooth,sum_mul]
      apply sum_congr rfl
      intro z hz
      rw [cond,cond,div_mul_div_comm]
      change N M.joint z / D M.joint z * R M.joint = _
      unfold R
      rw [← mul_prod_erase S _ hz,← mul_assoc,div_mul_cancel₀ _ (d _)]
    rw [e,cond,ne_eq,div_eq_div_iff (show R M.joint ≠ 0 from
      prod_ne_zero_iff.mpr fun z _ => d z) (massPos _ _ _),ne_eq,sub_eq_zero]
  intro M K
  have dp (s : Finset (Vec n 2)) : Poly (fun r => ∏ z ∈ s, D (line M K r) z) :=
    prodP s (fun z r => D (line M K r) z) (fun _ _ => (margPoly _ _ _ _).mul (margPoly _ _ _ _))
  have lp : Poly (fun r => L (line M K r)) := sumP S
    (fun z r => N (line M K r) z * ∏ w ∈ S.erase z, D (line M K r) w)
    (fun z _ => ((margPoly M K _ _).mul (margPoly M K _ _)).mul (dp (S.erase z)))
  exact (lp.mul (margPoly _ _ _ _)).sub ((margPoly _ _ _ _).mul (dp S))

theorem flipPredict (M : Binary.Net G) (x : Vec n 2) (t : Fin n) (A U W : Finset (Fin n))
    (h : ∀ N : Binary.Net G, smooth N W A U t (nil _) = cond N.joint {t} (W ∪ U) (nil _)) :
    smooth M W A U t x = cond M.joint {t} (W ∪ U) x := by
  let e := fun i => Equiv.swap (x i) (0 : Fin 2)
  let N := Relay.convertModel M e
  let E := Relay.changeSpace e
  have eq (z w : Vec n 2) (i) : E z i = E w i ↔ z i = w i := (e i).injective.eq_iff
  have ct (z : Vec n 2) (i) : N.cpt i (E z) (E z i) = M.cpt i z (z i) := by
    change M.cpt i (E.symm (E z)) ((e i).symm (e i (z i))) = _
    simp
  have hm (S : Finset (Fin n)) (w) : marg M.joint S w = marg N.joint S (E w) := by
    have d (z) : N.joint (E z) = M.joint z := prod_congr rfl fun i _ => ct z i
    rw [marg,marg,sum_filter,sum_filter]
    conv_rhs => rw [← E.sum_comp]
    refine sum_congr rfl fun z _ => ?_
    simp only [eq,d]; split_ifs <;> rfl
  have p := h N
  rw [show nil (Fin n) = E x from funext fun i => (Equiv.swap_apply_left _ _).symm] at p
  rw [cond,hm,hm]; refine Eq.trans ?_ p
  rw [smooth,smooth,off,off,sum_filter,sum_filter]
  conv_rhs => rw [← E.sum_comp]
  exact sum_congr rfl fun z _ => by simp only [eq,cond,hm]

theorem predict_sep (hg : Acyclic G) (ta : t ∉ A) (tw : t ∉ W)
    (aw : Disjoint A W) (ua : U ⊆ A)
    (h : ∀ N : Binary.Net G, smooth N W A U t (nil _) = cond N.joint {t} (W ∪ U) (nil _)) :
    DSep G {t} W A := by
  have d : Disjoint (A \ U) (W ∪ U) :=
    disjoint_union_right.mpr ⟨aw.mono_left sdiff_subset,sdiff_disjoint⟩
  have sum (M : Binary.Net G) (x : Vec n 2) :
      ∑ z ∈ off (A \ U) x, marg M.joint (W ∪ A) z * cond M.joint {t} A z =
      marg M.joint (insert t (W ∪ U)) x := by
    have p := congrArg (· * marg M.joint (W ∪ U) x) (flipPredict M x _ _ _ _ h)
    rw [smooth,sum_mul,cond,singleton_union,div_mul_cancel₀ _ (massPos _ _ _)] at p
    refine Eq.trans ?_ p
    refine sum_congr rfl fun z hz => ?_
    rw [← marg_congr M.joint _ (fixed_off d hz),mul_right_comm _ (cond _ _ _ _),
      cond,cond,div_mul_cancel₀ _ (massPos _ _ _),union_left_comm,sdiff_union_of_subset ua]
  apply sepOne hg
  intro k hk i hi
  obtain rfl := mem_singleton.mp hk
  have ia := disjoint_right.mp aw hi
  have ik := ne_of_mem_of_not_mem hi tw
  apply Residual.sep hg ta ia
  intro M x
  have hd : Disjoint (W.erase i) (A ∪ {k,i}) :=
    disjoint_union_right.mpr ⟨aw.symm.mono_left (erase_subset _ _),by simp [tw]⟩
  have da : Disjoint (W.erase i) A := aw.symm.mono_left (erase_subset _ _)
  have du : Disjoint U {k,i} := by
    simp [show k ∉ U from fun h => ta (ua h),show i ∉ U from fun h => ia (ua h)]
  have be : W.erase i ∪ U ∪ {k,i} = insert k (W ∪ U) := by
    rw [union_right_comm,union_insert,union_comm (W.erase i) {i},singleton_union,
      insert_erase hi,insert_union]
  have eq := sumMargSet M.joint (disjoint_union_left.mpr
    ⟨(disjoint_union_right.mp hd).2,du⟩) x
  rw [be] at eq
  simp only [← sum M] at eq
  rw [← splitSum (disjoint_union_left.mpr ⟨da.mono_right sdiff_subset,
      (sdiff_disjoint : Disjoint (A \ U) U).symm⟩), union_assoc,union_comm U (A \ U),
      sdiff_union_of_subset ua,union_comm,splitSum da.symm] at eq
  refine Eq.trans ?_ eq
  refine sum_congr rfl fun z _ => ?_
  have dd : Disjoint (W.erase i) ({k} ∪ A) := disjoint_union_right.mpr
    ⟨disjoint_singleton_right.mpr (fun h => tw (mem_of_mem_erase h)),da⟩
  have de : Disjoint (W.erase i) (insert i A) := disjoint_insert_right.mpr ⟨notMem_erase _ _,da⟩
  rw [sum_congr rfl (fun w hw => congrArg (marg M.joint (W ∪ A) w * ·)
      (cond_congr M.joint {k} A (fixed_off dd hw))),← sum_mul,
      ← sumMargSet M.joint de z,union_insert,← insert_union,insert_erase hi]
  rw [cond,singleton_union]; ring
end
end Inactive.Tags

namespace Inactive.Tags
noncomputable section
open SetTools.Lines SetTools.Binary
variable {n : ℕ} {G : Graph (Fin n)} {t a i : Fin n}
  {A B U W Z : Finset (Fin n)}

theorem Stable.screenT (st : Stable G A B (insert t (W ∪ U)) t t)
    (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B) (ua : U ⊆ A) (wb : W ⊆ B)
    (nd : t ∉ ancestors G ((insert t (W ∪ U)).erase t)) : DSep G {t} W A := by
  have tw : t ∉ W := fun h => tb (wb h)
  have aw := ab.mono_right wb
  have ts : t ∉ W ∪ U := by simp [tw,show t ∉ U from fun h => ta (ua h)]
  apply predict_sep hg ta tw aw ua
  intro M
  let x := nil (Fin n)
  let q := smooth M W A U t
  let p := cond M.joint {t} (W ∪ U)
  have e (i : Fin 2) : q x * p (Function.update x t i) = q (Function.update x t i) * p x :=
    (div_eq_div_iff (condPos M _ _ _).ne' (condPos M _ _ _).ne').mp
      (st.avg hg ta tb ab ua wb (mem_insert_self _ _) nd M x _ (fun j hj => Function.update_of_ne hj _ _))
  have eq := sum_congr (s₁ := univ) rfl (fun i _ => e i)
  simpa only [← mul_sum,← sum_mul,q,p,smooth_sum M ta tw aw ua,
    sum_cond_one M.joint ts x (positive_margin M _ _),mul_one,one_mul] using eq

theorem Stable.fixed (st : Stable G A B (insert t (W ∪ U)) t a)
    (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B) (ua : U ⊆ A) (wb : W ⊆ B)
    (ha : a ∈ W ∪ U) (nd : a ∉ ancestors G ((insert t (W ∪ U)).erase a))
    (link : ¬ DSep G {t} W A) :
    DSep G {t} {a} ((W ∪ U) \ {a}) ∧
    ∀ (m : ℕ) (M : Net G m) (x z : Vec n m), (∀ i, i ≠ a → z i = x i) →
      smooth M W A U t x = smooth M W A U t z := by
  have tw : t ∉ W := fun h => tb (wb h)
  have aw := ab.mono_right wb
  have ts : t ∉ W ∪ U := by simp [tw,show t ∉ U from fun h => ta (ua h)]
  have at' := ne_of_mem_of_not_mem ha ts
  let x := nil (Fin n)
  let z := Function.update x a 1
  have diff : ∃ M : Binary.Net G, smooth M W A U t x ≠ cond M.joint {t} (W ∪ U) x :=
    by_contra fun e => link (predict_sep hg ta tw aw ua (by push Not at e; exact e))
  have force (M : Net G 2)
      (hne : smooth M W A U t x ≠ cond M.joint {t} (W ∪ U) x) :
      cond M.joint {t} (W ∪ U) x = cond M.joint {t} (W ∪ U) z := by
    let q := smooth M W A U t
    let p := cond M.joint {t} (W ∪ U)
    have ratioeq (w u : Vec n 2) (h : ∀ i, i ≠ a → u i = w i) :
        q w * p u = q u * p w :=
      (div_eq_div_iff (condPos M _ _ _).ne' (condPos M _ _ _).ne').mp
        (st.avg hg ta tb ab ua wb (mem_insert_of_mem ha) nd M w u h)
    have e := ratioeq x z (fun _ hi => Function.update_of_ne hi _ _)
    have r := ratioeq (Function.update x t 1) (Function.update z t 1) (by
      intro i hi
      by_cases h : i = t
      · simp [h]
      simp [h,z,hi])
    have one (w : Vec n 2) (hw : w t = 0) :
        p (Function.update w t 1) = 1 - p w ∧ q (Function.update w t 1) = 1 - q w := by
      have g := sum_cond_one M.joint ts w (positive_margin M _ _)
      have f := smooth_sum M ta tw aw ua w
      have k : Function.update w t 0 = w := by rw [← hw,Function.update_eq_self]
      rw [Fin.sum_univ_two,k] at g f
      unfold p q
      constructor <;> linarith
    have xt : x t = 0 := rfl
    have zt : z t = 0 := Function.update_of_ne at'.symm _ _
    rw [(one x xt).1,(one z zt).1,(one x xt).2,(one z zt).2] at r
    have u : p x - p z = q x - q z := by linarith
    have l : (q x - p x) * (p x - p z) = 0 := by
      have j := congrArg (fun b => p x * b) u
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp l).resolve_left (sub_ne_zero.mpr hne))
  have d : DSep G {t} {a} ((W ∪ U) \ {a}) := by
    rw [← erase_eq]
    apply distinguish hg ts ha (z := z) (by simp [z])
    intro M
    by_contra h
    obtain ⟨N,dc,p⟩ := meet (genDiff G (W ∪ U) t z) (genPredict G t W A U x) ⟨M,h⟩ diff
    exact dc (force N p)
  refine ⟨d,?_⟩
  intro m M w u h
  have p : cond M.joint {t} (W ∪ U) w = cond M.joint {t} (W ∪ U) u := by
    have e := markov hg M d
    rw [singleton_union,← erase_eq,insert_erase ha] at e
    rw [e,e]
    exact cond_congr _ _ _ fun i hi => (h i (ne_of_mem_of_not_mem hi (by simp [at']))).symm
  have e := st.avg hg ta tb ab ua wb (mem_insert_of_mem ha) nd M w u h
  rw [p] at e
  exact (div_left_inj' (condPos _ _ _ _).ne').mp e

theorem detect_hidden (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B) (sub : Z ⊆ B)
    (both : ∀ i ∈ B, i ∉ Z → ¬ DSep G {t} {i} (B \ {i}) ∧ ¬ DSep G A {i} (B \ {i}))
    (an : a ∉ B \ Z) (ne : a ≠ t)
    (hs : ∀ (m : ℕ) (M : Net G m) (x u : Vec n m), (∀ i, i ≠ a → u i = x i) →
      smooth M A B Z t x = smooth M A B Z t u) :
    (∀ (m : ℕ) (M : Net G m) (x u : Vec n m), (∀ i, i ≠ a → u i = x i) →
      cond M.joint (B \ Z) (A ∪ Z) x = cond M.joint (B \ Z) (A ∪ Z) u) ∧
    (a ∈ B → DSep G {t} {a} (B \ {a})) := by
  have d : Disjoint (B \ Z) (A ∪ Z) :=
    disjoint_union_right.mpr ⟨ab.symm.mono_left sdiff_subset,sdiff_disjoint⟩
  have p : Flow.Plan (B \ Z) ∅ (A ∪ Z) ∅ B :=
    ⟨by simp,d,by simp,by simp,sdiff_subset,by simp⟩
  have r (i) (hi : i ∈ B \ Z) := (both _ (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2).1
  have v : Flow.Same G t a (B \ Z) ∅ (A ∪ Z) ∅ B := by
    intro m M x u hx j
    have q := hs m M (Function.update x t j) (Function.update u t j) (by
      intro i hi
      by_cases ht : i = t
      · simp [ht]
      rw [Function.update_of_ne ht,Function.update_of_ne ht,hx _ hi])
    have nn : t ∉ (B \ Z) ∪ (A ∪ Z) := by
      simp [ta,tb,show t ∉ Z from fun e => tb (sub e)]
    simpa only [smooth,offUpdate (show t ∉ B \ Z from fun e => tb (sdiff_subset e)),
      condEq M.joint nn,emptyMass] using q
  rcases Flow.detect hg p tb (by simpa using an) v r with ⟨i,hi,st⟩|⟨e,g⟩
  · obtain ⟨ib,iz⟩ := mem_sdiff.mp hi
    exfalso
    apply (both i ib iz).2
    apply vary_sep hg ab.symm ib
    intro M x u hx
    refine (strip M ab.symm ib ?_ x u hx).2
    intro w z hz
    have eq (w : Vec n 2) :
        Flow.mass M (B \ Z) ∅ (A ∪ Z) ∅ w *
          (marg (M.doJoint {i} w) B w / marg M.joint B w) * marg M.joint (A ∪ Z) w =
        cond M.joint A B w * marg (M.doJoint {i} w) B w := by
      rw [emptyMass,cond,union_left_comm,sdiff_union_of_subset sub,mul_right_comm,div_mul_cancel₀ _ (massPos _ _ _),cond,
        ← mul_div_assoc,div_mul_eq_mul_div]
    rw [← eq,← eq,st 2 M w z hz,marg_congr M.joint (A ∪ Z) (z := z) (z' := w)
      (fun j hj => hz j (ne_of_mem_of_not_mem hj (disjoint_left.mp d hi)))]
  exact ⟨fun m M x u hx => by simpa only [emptyMass] using e m M x u hx,fun hh => g hh⟩
end
end Inactive.Tags

section
open Inactive.Tags
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
  {t y a : Fin n} {A B U : Finset (Fin n)}

theorem expandSep (hg : Acyclic G) (h : DSep G {a} {t} A) (d : DSep G {a} B A) :
    DSep G {a} {t} (B ∪ A) := by
  have u : DSep G {a} (insert t B) A := by
    apply sepOne hg
    intro i hi j hj
    obtain rfl := mem_singleton.mp hi
    rcases mem_insert.mp hj with rfl|p
    · exact h
    exact restrictSep d (singleton_subset_iff.mpr p) Subset.rfl subset_union_right
  exact restrictSep u (by simp) subset_union_right
    (union_subset_union (subset_insert _ _) Subset.rfl)

theorem hidden_again (hg : Acyclic G) (ab : Disjoint A B) (ua : U ⊆ A) (ha : a ∈ B ∪ U)
    (h : DSep G {t} {a} ((B ∪ U) \ {a}))
    (e : ∀ (M : Net G 2) (x z : Vec n 2), (∀ i, i ≠ a → z i = x i) →
      cond M.joint (A \ U) (B ∪ U) x = cond M.joint (A \ U) (B ∪ U) z) :
    DSep G {t} {a} ((A ∪ B) \ {a}) := by
  have dis : Disjoint (A \ U) (B ∪ U) :=
    disjoint_union_right.mpr ⟨ab.mono_left sdiff_subset,sdiff_disjoint⟩
  have d := vary_sep hg dis.symm ha e
  have l : (A \ U) ∪ ((B ∪ U) \ {a}) = (A ∪ B) \ {a} := by
    have main : A \ U ∪ (B ∪ U) = A ∪ B := by
      rw [union_left_comm,sdiff_union_of_subset ua,union_comm]
    conv_rhs => rw [← main]
    ext i
    by_cases ia : i = a
    · simp [ia,disjoint_right.mp dis ha]
    simp [ia]
  rw [← l]
  exact (expandSep hg h.symm d.symm).symm

theorem Remaining.cover (r : Remaining G R t y)
    (hg : Acyclic G) (hr : Binding R t y)
    (needed : ∀ b ∈ R 3, ¬ DSep G {y} {b} (insert t (R 2 ∪ R 3) \ {b})) :
    t ∉ ancestors G (R 2) := by
  intro down
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  obtain ⟨Z,z,tz,s,_,N,a,ha,_,_,_,_,st,_,nd,ts⟩ := r.witness
  have az := (mem_inter.mp ha).2
  let U := R 2 ∩ Z
  have ua : U ⊆ R 2 := inter_subset_left
  have bz : R 3 ⊆ Z := by
    intro b hb
    by_contra h
    exact needed _ hb (missed hg s z (mem_insert_of_mem (mem_union_right _ hb)) h
      (ne_of_mem_of_not_mem hb yb))
  have eq : Z = insert t (R 3 ∪ U) := by
    apply Subset.antisymm _ (insert_subset tz (union_subset bz inter_subset_right))
    intro i hi
    rcases mem_insert.mp (z hi) with rfl|p
    · exact mem_insert_self _ _
    rcases mem_union.mp p with h|h
    · exact mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨h,hi⟩))
    exact mem_insert_of_mem (mem_union_left _ h)
  have hidden : ∀ i ∈ R 2, i ∉ U →
      ¬ DSep G {t} {i} (R 2 \ {i}) ∧ ¬ DSep G (R 3) {i} (R 2 \ {i}) := by
    intro i hi out
    have d := missed hg s z (mem_insert_of_mem (mem_union_left _ hi))
      (fun q => out (mem_inter.mpr ⟨hi,q⟩)) (ne_of_mem_of_not_mem hi ya)
    have e : insert t (R 2 ∪ R 3) \ {i} = {t} ∪ ((R 2 \ {i}) ∪ R 3) := by
      ext j
      by_cases ji : j = i <;> simp [ji,ne_of_mem_of_not_mem hi ta,disjoint_left.mp ab hi]
    rw [e,← hr.outcome,← hr.treatment] at d
    constructor
    · intro p
      apply r.reduced 0 i hi
      simp [D,Crit.HoldsSets,Mut.graphSets,roleUnion]
      rw [← hr.treatment] at p
      exact .inr (.inr (.inr (.inl ⟨p,d⟩)))
    intro p
    apply r.reduced 0 i hi
    simp [D,Crit.HoldsSets,Mut.graphSets,roleUnion]
    exact .inr (.inl ⟨p,d⟩)
  rw [eq] at st
  by_cases at' : a = t
  · subst a
    apply r.tb
    refine st.screenT hg ta tb ab ua Subset.rfl ?_
    intro p
    obtain ⟨i,hi,q⟩ := anc_iff_reaches.mp p
    have m := (mem_insert.mp (mem_of_mem_erase hi)).resolve_left (ne_of_mem_erase hi)
    rcases mem_union.mp m with b|u
    · exact ts rfl down (anc_iff_reaches.mpr ⟨_,b,q⟩)
    exact nd _ (mem_inter.mp u).2 (ne_of_mem_erase hi)
      (.inr ⟨mem_insert_self _ _,mem_insert_of_mem (ua u)⟩) q
  have au : a ∈ R 3 ∪ U := (mem_insert.mp (eq ▸ az : a ∈ insert t (R 3 ∪ U))).resolve_left at'
  have ha' := (mem_insert.mp (z az)).resolve_left at'
  have veto (p : a ∈ R 3) : DSep G {t} {a} (R 3 \ {a}) :=
    st.external hg tb (subset_union_left.trans (subset_insert _ _)) Subset.rfl p
      (sepInside G _ (by simp))
  have nd' (i) (hi : i ∈ Z) (ia : i ≠ a) : ¬ Reaches G a i := by
    rcases mem_insert.mp (z hi) with rfl|h
    · rcases mem_union.mp ha' with h|h
      · exact nd _ hi ia (.inr ⟨mem_insert_of_mem h,mem_insert_self _ _⟩)
      intro p
      apply not_sep_reach p _ (fun e => tb (sdiff_subset e)) (veto h).symm
      intro w
      obtain ⟨j,hj,q⟩ := anc_iff_reaches.mp w
      exact nd _ (bz (sdiff_subset hj)) (by simpa using (mem_sdiff.mp hj).2)
        (.inl ⟨ha',mem_union_right _ (sdiff_subset hj)⟩) q
    exact nd _ hi ia (.inl ⟨ha',h⟩)
  have ns : a ∉ ancestors G ((insert t (R 3 ∪ U)).erase a) := by
    rw [← eq]
    intro e
    obtain ⟨i,hi,p⟩ := anc_iff_reaches.mp e
    exact nd' _ (mem_of_mem_erase hi) (ne_of_mem_erase hi) p
  obtain ⟨d,f⟩ := st.fixed hg ta tb ab ua Subset.rfl au ns r.tb
  have an : a ∉ R 2 \ U := fun h => (mem_union.mp au).elim
    (disjoint_left.mp ab (sdiff_subset h)) (mem_sdiff.mp h).2
  obtain ⟨e,g⟩ := detect_hidden hg tb ta ab.symm ua hidden an at' f
  have q := hidden_again hg ab ua au d (e 2)
  rcases mem_union.mp ha' with h|h
  · have p := g h
    rw [show (R 2 ∪ R 3) \ {a} = R 2 \ {a} ∪ R 3 by
      ext j; by_cases ja : j = a <;> simp [ja,disjoint_left.mp ab h]] at q
    rw [← hr.treatment] at p q
    apply r.reduced 0 a h
    simp [D,Crit.HoldsSets,Mut.graphSets,roleUnion]
    exact .inr (.inr (.inl ⟨p,q⟩))
  have p := veto h
  rw [show (R 2 ∪ R 3) \ {a} = R 2 ∪ (R 3 \ {a}) by
    ext j; by_cases ja : j = a <;> simp [ja,disjoint_right.mp ab h]] at q
  rw [← hr.treatment] at p q
  apply r.reduced 1 a h
  simp [D,Crit.HoldsSets,Mut.graphSets,roleUnion]
  exact .inr (.inl ⟨q,p⟩)
end
section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem Remaining.large (r : Remaining G R t y)
    (hg : Acyclic G) (hr : Binding R t y) : 2 ≤ (R 3).card := by
  by_contra! h
  rcases r.split with ⟨p,_⟩|⟨_,_,_,_,_,_,c⟩
  · apply r.cover hg hr _ p
    intro b hb d
    have eq : R 3 = {b} := Subset.antisymm
      (fun j hj => mem_singleton.mpr (card_le_one.mp (by omega) j hj b hb)) (singleton_subset_iff.mpr hb)
    obtain ⟨_,_,tb,_,_,ab⟩ := Inactive.Tags.apart hr
    apply r.yb
    rw [eq] at d ⊢
    rwa [union_comm,singleton_union,insert_comm,← erase_eq,erase_insert (by
        simp [ne_of_mem_of_not_mem hb tb,disjoint_right.mp ab hb])] at d
  omega

/-- No restriction on the size of the first summed set. -/
theorem necessary_oneB (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (b : (R 3).card ≤ 1) : H n G R := by
  refine final_reduction hg ?_ hr hv (Subset.refl (R 2)) (Subset.refl (R 3))
  intro S hs _ h _ sb
  exact (Nat.not_le.mpr (show (1:ℕ) < 2 by decide)
    (((h.large hg hs).trans (card_le_card sb)).trans b)).elim
end

namespace Inactive.Tags
namespace Weighted
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y i a : Fin n} {A B S J I Z H : Finset (Fin n)}

structure Plan (A B S J I Z : Finset (Fin n)) : Prop where
  ab : Disjoint A B
  az : A ⊆ Z
  bz : Disjoint B Z

noncomputable def mass (M : Net G m) (A B S J I : Finset (Fin n)) (x : Vec n m) :=
    ∑ z ∈ off B x, cond M.joint (A ∪ B) S z * cond M.joint I J z

theorem positive (p : Plan A B S J I Z) (M : Net G m) (x : Vec n m) :
    0 < ∑ z ∈ off (A ∪ B) x, cond M.joint (A ∪ B) S z * cond M.joint I J z :=
  sum_pos (fun _ _ => mul_pos (condPos M _ _ _) (condPos M _ _ _)) ⟨x,by simp [off]⟩

theorem flatten (p : Plan A B S J I Z) (M : Net G m) (x : Vec n m) (f : Vec n m → ℝ)
    (hf : ∀ w z, (∀ i ∈ Z, w i = z i) → f w = f z) :
    (∑ z ∈ off (A ∪ B) x, (cond M.joint (A ∪ B) S z * cond M.joint I J z) * f z) =
    ∑ w ∈ off A x, mass M A B S J I w * f w := by
  rw [splitSum p.ab]
  refine sum_congr rfl fun w _ => ?_
  rw [mass,sum_mul]
  exact sum_congr rfl fun z hz => by rw [hf z w (fixed_off p.bz hz)]

def Same (G : Graph (Fin n)) (y a : Fin n) (A B S J I Z : Finset (Fin n)) :=
  ∀ m (M : Net G m) (x u : Vec n m), (∀ i, i ≠ a → u i = x i) → ∀ v,
    (∑ z ∈ off A x, mass M A B S J I z * cond M.joint {y} Z (Function.update z y v)) =
    ∑ z ∈ off A u, mass M A B S J I z * cond M.joint {y} Z (Function.update z y v)

theorem expect (p : Plan A B S J I Z) (hy : y ∉ Z) (hv : Same G y a A B S J I Z)
    (M : Net G m) (x u : Vec n m) (hx : ∀ i, i ≠ a → u i = x i) (g : Fin m → ℝ) :
    (∑ z ∈ off (A ∪ B) x, (cond M.joint (A ∪ B) S z * cond M.joint I J z) *
      (marg (fun w => g (w y) * M.joint w) Z z / marg M.joint Z z)) =
    ∑ z ∈ off (A ∪ B) u, (cond M.joint (A ∪ B) S z * cond M.joint I J z) *
      (marg (fun w => g (w y) * M.joint w) Z z / marg M.joint Z z) := by
  have e (r : Vec n m) :
      (∑ z ∈ off (A ∪ B) r, (cond M.joint (A ∪ B) S z * cond M.joint I J z) *
        (marg (fun w => g (w y) * M.joint w) Z z / marg M.joint Z z)) =
      ∑ v, g v * ∑ z ∈ off A r, mass M A B S J I z * cond M.joint {y} Z (Function.update z y v) := by
    rw [flatten p M _ _ (by intros w z h; rw [marg_congr _ Z h,marg_congr _ Z h])]
    simp only [mul_sum]
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun z _ => ?_
    rw [← test_marginal _ _ _ hy _,sum_div,mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [cond,singleton_union,marg_congr M.joint Z (z := Function.update z y v)
      (z' := z) (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi hy) _ _)]
    ring
  rw [e,e]
  simp only [hv m M x u hx]

theorem transfer (p : Plan A B S J I Z) (hy : y ∉ Z) (an : a ∉ A ∪ B)
    (hv : Same G y a A B S J I Z)
    (M : Model G (fun _ => Fin m)) (g : Fin m → ℝ)
    (x : Vec n m) (v : Fin m) (H : Finset (Fin n))
    (L : (i : Fin n) → (∀ j, Fin m) → Fin m → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w')
    (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0)
    (small : ∀ i w v, -1 ≤ L i w v)
    (zero : ∀ S : Finset (Fin n), S ≠ H → ∀ z,
      marg (fun w => g (w y) * M.joint w * ∏ i ∈ S, L i w (w i)) Z z = 0) :
    (∑ z ∈ off (A ∪ B) x, (cond M.joint (A ∪ B) S z * cond M.joint I J z) *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) Z z /
        marg M.joint Z z)) =
    ∑ z ∈ off (A ∪ B) (Function.update x a v), (cond M.joint (A ∪ B) S z * cond M.joint I J z) *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) Z z /
        marg M.joint Z z) := by
  classical
  let f (w : ∀ i, Fin m) (i : Fin n) := L i w (w i)
  let K (s : ℝ) (w : ∀ i, Fin m) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : ∀ i, Fin m) := M.joint w * ∏ i, K s w i
  let q (z : ∀ i, Fin m) :=
    marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, f w i) Z z
  have expn (s : ℝ) (w : ∀ i, Fin m) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : ∀ i, Fin m) :
      marg (fun w => g (w y) * P s w) Z z = (1-s)^H.card * q z := by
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
      ∃ N : Model G (fun _ => Fin m), N.joint = P s := by
    let N : Model G (fun _ => Fin m) := {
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
    refine ⟨N,?_⟩
    · funext w
      simp only [N, P, Model.joint,prod_mul_distrib]
      rfl
  have pol (S : Finset (Fin n)) (z : ∀ i, Fin m) :
      Pol (fun s => marg (P s) S z) := by
    apply pol_sum _ (fun w s => P s w)
    intro w
    refine pol_mul ⟨0,deg_const 0 _⟩ (pol_prod _ (fun i s => K s w i) ?_)
    intro i
    refine ⟨1,fun u => ⟨_,deg_const 0 (-f w i),?_⟩⟩
    intro s
    unfold K
    ring


  let u (z : Vec n m) := Function.update z a v
  let r (z : Vec n m) (s : ℝ) := marg (P s) (A ∪ B ∪ S) z * marg (P s) (I ∪ J) z * q z
  let d (z : Vec n m) (s : ℝ) := marg (P s) S z * marg (P s) J z * marg (P s) Z z
  let num (z : Vec n m) (s : ℝ) := r z s * d (u z) s - r (u z) s * d z s
  let den (z : Vec n m) (s : ℝ) := d z s * d (u z) s
  have dp (z s) (hs : 0 < s) (he : s ≤ 1) : 0 < d z s := by
    obtain ⟨W,e⟩ := ex s hs he
    unfold d
    rw [← e]
    exact mul_pos (mul_pos (positive_margin _ _ _) (positive_margin _ _ _)) (positive_margin _ _ _)
  have frac (z s) (hs : 0 < s) (he : s ≤ 1) : num z s / den z s =
      (cond (P s) (A ∪ B) S z * cond (P s) I J z) * (q z / marg (P s) Z z) -
      (cond (P s) (A ∪ B) S (u z) * cond (P s) I J (u z)) * (q (u z) / marg (P s) Z (u z)) := by
    simp only [cond,div_mul_div_comm]
    change _ = r z s / d z s - r (u z) s / d (u z) s
    rw [div_sub_div _ _ (dp _ _ hs he).ne' (dp _ _ hs he).ne',mul_comm (d z s) (r (u z) s)]
  have pr (z) : Pol (r z) := pol_mul (pol_mul (pol _ _) (pol _ _)) ⟨0,deg_const 0 _⟩
  have pd (z) : Pol (d z) := pol_mul (pol_mul (pol _ _) (pol _ _)) (pol _ _)
  have pn (z) : Pol (num z) := by
    have hn := pol_mul (show Pol (fun _ => (-1:ℝ)) from ⟨0,deg_const 0 _⟩) (pol_mul (pr (u z)) (pd z))
    simpa only [num,sub_eq_add_neg,neg_one_mul] using pol_add (pol_mul (pr z) (pd (u z))) hn
  have h : ∑ z ∈ off (A ∪ B) x, num z 1 / den z 1 = 0 := by
    apply interpolate_sum _ num den (fun _ => 0) pn
      (fun z => pol_mul (pd z) (pd (u z)))
      ⟨0,deg_const 0 _⟩ _ zero_lt_one le_rfl
    · intro s hs he
      obtain ⟨N,e⟩ := ex s hs he.le
      have eq := expect p hy hv N x (u x) (fun i hi => Function.update_of_ne hi _ _) g
      unfold u at eq
      rw [e,offUpdate an] at eq
      apply mul_left_cancel₀ (pow_pos (sub_pos.mpr he) H.card).ne'
      rw [mul_zero,← sub_eq_zero.mpr eq,← sum_sub_distrib,mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [frac z s hs he.le,signed,signed]
      unfold u
      ring
    exact fun z s hs he => mul_pos (dp z s hs he) (dp (u z) s hs he)
  have ep : P 1 = M.joint := by funext w; simp [P,K]
  simp only [fun z => frac z 1 zero_lt_one le_rfl,ep,sum_sub_distrib,sub_eq_zero] at h
  rw [offUpdate an]
  exact h
end
end Weighted
namespace Weighted
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y i a : Fin n} {A B S J I Z H : Finset (Fin n)}
noncomputable def scale (A B S J I : Finset (Fin n)) :=
  let r (S : Finset (Fin n)) := (tagSet S).card / (Fintype.card (Shade n) : ℝ)^n
  let c := ((r (A ∪ B ∪ S) / r S) * (r (I ∪ J) / r J)) *
    (tagSet (A ∪ B)ᶜ).card
  c

theorem projected_adjust (M : Model G (fun _ => Fin m))
    (x : Scene n m) (p : Plan A B S J I Z) (f : Vec n m → ℝ) :
    0 < scale A B S J I ∧
    (∑ z ∈ off (A ∪ B) x, (cond (wide M).joint (A ∪ B) S z * cond (wide M).joint I J z) * f (core ∘ z)) =
    scale A B S J I * ∑ z ∈ off (A ∪ B) (core ∘ x), (cond M.joint (A ∪ B) S z * cond M.joint I J z) * f z := by
  let r (S : Finset (Fin n)) := (tagSet S).card / (Fintype.card (Shade n) : ℝ)^n
  let c := ((r (A ∪ B ∪ S) / r S) * (r (I ∪ J) / r J)) *
    (tagSet (A ∪ B)ᶜ).card
  have wc (z : Scene n m) (U V : Finset (Fin n)) :
      cond (wide M).joint U V z = r (U ∪ V) / r V * cond M.joint U V (core ∘ z) := by
    have e (S : Finset (Fin n)) : marg (wide M).joint S z = r S * marg M.joint S (core ∘ z) := by
      simpa only [mul_one] using wide_marg M S z (fun _ => 1)
    rw [cond,cond,e,e,div_mul_div_comm]
  have expand (g : Vec n m → ℝ) :
      (∑ z ∈ off (A ∪ B) x, (cond (wide M).joint (A ∪ B) S z * cond (wide M).joint I J z) * g (core ∘ z)) =
      c * ∑ z ∈ off (A ∪ B) (core ∘ x), (cond M.joint (A ∪ B) S z * cond M.joint I J z) * g z := by
    unfold c
    rw [mul_assoc _ ((tagSet (A ∪ B)ᶜ).card : ℝ),← expand_off, mul_sum]
    apply sum_congr rfl
    intro z _
    simp only [wc]
    ring
  refine ⟨?_,expand f⟩
  have e := expand (fun _ => 1)
  simp only [mul_one] at e
  have h := positive p (wide M) x
  rw [e] at h
  exact pos_of_mul_pos_left h (positive p M _).le

noncomputable def left3 (H Z A B S J I : Finset (Fin n)) (P : Test G) (x : Vec n P.k) :=
  ∑ z ∈ off (A ∪ B) x, (cond P.M.joint (A ∪ B) S z * cond P.M.joint I J z) *
    (marg (fun w => P.M.joint w * ∏ i ∈ H, P.K i w) Z z / marg P.M.joint Z z)

theorem pair3 (P Q : Test G) (H : Finset (Fin n)) (x : Vec n P.k) (u : Vec n Q.k) :
    left3 H Z A B S J I (pairTest P Q) (zipV x u) = left3 H Z A B S J I P x * left3 H Z A B S J I Q u := by
  let f (U : Test G) (z : Vec n U.k) :=

    (cond U.M.joint (A ∪ B) S z * cond U.M.joint I J z) *
      (marg (fun w => U.M.joint w * ∏ i ∈ H, U.K i w) Z z / marg U.M.joint Z z)
  have e (U : Test G) (z : Vec n U.k) : left3 H Z A B S J I U z = marg (f U) (A ∪ B)ᶜ z := by
    unfold left3 marg off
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
      marg (fun z => (pairTest P Q).M.joint z * ∏ i ∈ H, (pairTest P Q).K i z) Z w =
      marg (fun z => P.M.joint z * ∏ i ∈ H, P.K i z) Z (fstV w) *
      marg (fun z => Q.M.joint z * ∏ i ∈ H, Q.K i z) Z (sndV w) := by
    rw [← zipSum]
    refine congrArg (fun g => marg g Z w) (funext fun z => ?_)

    rw [val]
    simp only [prod_mul_distrib]
    ring


  have eq : f (pairTest P Q) = fun z => f P (fstV z) * f Q (sndV z) := by
    funext z
    simp only [f,cond,mv,mk,← div_mul_div_comm]
    ring
  rw [e,e,e,eq,zipSum]
  simp [fz,sz]

def Muted (G : Graph (Fin n)) (H Z A B S J I : Finset (Fin n)) (i : Fin n) :=
  ∀ P : Test G, Center P i → left3 H Z A B S J I P P.x = 0

theorem identity (hG : Acyclic G) (p : Plan A B S J I Z) (hy : y ∉ Z)
    (an : a ∉ A ∪ B) (hv : Same G y a A B S J I Z)
    (N : Group3 G Z t y) (P : Test G) (v : Fin P.k)
    (cen : ∀ i ∈ N.H ∩ Z, Center P i) :
    left3 N.H Z A B S J I P P.x = left3 N.H Z A B S J I P (Function.update P.x a v) := by
  classical
  let m := P.k
  let M := P.M
  let x := P.x
  let K := P.K
  have loc := P.loc
  have bound := P.bd
  have nn := fun i hi ha => cen i (mem_inter.mpr ⟨hi,ha⟩)
  let z : Scene n m := fun i => paint n m (x i,fun _ => false)
  have zx : core ∘ z = x := by funext i; simp [core,z]
  let L (i : Fin n) (w : Scene n m) (v : Colors n m) := flag3 N K i (Function.update w i v)
  let g (v : Colors n m) := tint v y
  have ll : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w' := by
    intro i w w' h
    funext v
    apply flag3_local N loc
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
      marg (fun w => g (w y) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) Z v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]
    apply flag3_zero hG hy N K S ne
    · intro i hi _ j w hw
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ j w
    exact prod_congr rfl (fun a _ => inv i j w a)
  let u := paint n m (v,fun _ => false)
  have e := transfer p hy an hv (wide M) g z u N.H L ll (flag3_norm hG N M K nn)
    (fun i w v => flag3_bound N bound i _) zero
  let k (w : Fin n → Fin m) := ∏ i ∈ N.H, K i w
  have e' (P : Scene n m → ℝ) (w : Scene n m) :
      g (w y) * P w * ∏ i ∈ N.H, L i w (w i) = P w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,mul_assoc]
    rw [mul_left_comm,flag3_all]
  have ratio (u : Scene n m) :
      marg (fun w => (wide M).joint w * k (core ∘ w)) Z u / marg (wide M).joint Z u =
        marg (fun w => M.joint w * k w) Z (core ∘ u) / marg M.joint Z (core ∘ u) := by
    have h := wide_marg M Z u (fun _ => 1)
    simp only [mul_one] at h
    rw [wide_marg,h]
    apply mul_div_mul_left
    intro hz
    rw [hz,zero_mul] at h
    exact (positive_margin _ _ _).ne' h

  have ez : core ∘ Function.update z a u = Function.update x a v := by
    rw [core_update,zx];simp [u,core]
  simp only [e',ratio] at e
  let f (v : Vec n m) := marg (fun w => M.joint w * k w) Z v / marg M.joint Z v
  rw [(projected_adjust M z p f).2,(projected_adjust M _ p f).2,zx,ez] at e
  exact mul_left_cancel₀ (projected_adjust M z p f).1.ne' e

theorem lift (hg : Acyclic G) (p : Plan A B S J I Z) (hy : y ∉ Z)
    (an : a ∉ A ∪ B) (hv : Same G y a A B S J I Z)
    (N : Group3 G Z t y)
    (hn : ∀ i ∈ N.H ∩ Z, ¬ Muted G N.H Z A B S J I i)
    (P : Test G) (u : Vec n P.k) (hx : ∀ i, i ≠ a → u i = P.x i) :
    left3 N.H Z A B S J I P P.x = left3 N.H Z A B S J I P u := by
  let L (Q : Test G) := left3 N.H Z A B S J I Q Q.x
  have work (S : Finset (Fin n)) (hs : S ⊆ N.H ∩ Z) :
      ∃ Q : Test G, L Q ≠ 0 ∧ ∀ a ∈ S, Center Q a := by
    induction S using Finset.induction_on with
    | empty =>
      let P : Test G := ⟨2,Binary.fair G,fun _ => 0,fun _ _ => 1,by intros; rfl,by intros; simp⟩
      refine ⟨P,?_,by simp⟩
      have h (x : Vec n 2) : marg P.M.joint Z x / marg P.M.joint Z x = 1 :=
        div_self (positive_margin _ _ _).ne'
      simp only [L,left3,show ∀ i w, P.K i w = 1 from fun _ _ => rfl,prod_const_one,mul_one,h]
      exact (positive p P.M P.x).ne'
    | @insert a S _ ih =>
      obtain ⟨ha,hS⟩ := insert_subset_iff.mp hs
      obtain ⟨Q,hQ,cQ⟩ := ih hS
      obtain ⟨U,hu⟩ := not_forall.mp (hn a ha)
      obtain ⟨cu,nu⟩ := not_imp.mp hu
      refine ⟨pairTest U Q,?_,?_⟩
      · unfold L; rw [show (pairTest U Q).x = zipV U.x Q.x from rfl]; rw [pair3]; exact mul_ne_zero nu hQ
      intro i hi
      apply pair_center
      rcases mem_insert.mp hi with rfl | hi
      · exact Or.inl cu
      exact Or.inr (cQ _ hi)
  obtain ⟨Q,nq,cq⟩ := work _ Subset.rfl

  have e := identity hg p hy an hv N (pairTest P Q) (zipV u Q.x a)
    (fun i hi => pair_center P Q i (Or.inr (cq i hi)))
  have eq : Function.update (pairTest P Q).x a (zipV u Q.x a) = zipV u Q.x := by
    funext j
    by_cases h : j = a
    · simp [h]
    rw [Function.update_of_ne h]
    simp [pairTest,zipV,hx j h]
  rw [eq,show (pairTest P Q).x = zipV P.x Q.x from rfl,pair3,pair3] at e
  exact mul_right_cancel₀ nq e
end
end Weighted
namespace Weighted
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y i a : Fin n} {A B S J I Z H : Finset (Fin n)}

theorem collapse (p : Plan A B S J I Z) (P : Test G) (x : Vec n P.k) :
    left3 H Z A B S J I P x =
      ∑ z ∈ off A x, mass P.M A B S J I z *
        (marg (fun w => P.M.joint w * ∏ i ∈ H, P.K i w) Z z / marg P.M.joint Z z) :=
  flatten p P.M x _ (by intro w z e; rw [marg_congr _ _ e,marg_congr _ _ e])

theorem muted_mem (p : Plan A B S J I Z) (ah : a ∈ H) (ha : a ∈ Z)
    (mu : Muted G H Z A B S J I a) : a ∈ A := by
  by_contra h
  let M := Binary.fair G
  let K (j : Fin n) (w : Vec n 2) : ℝ :=
    if j = a then if w a = 0 then 1 else -1 else 1
  have loc (j z w) (hj : ∀ k ∈ insert j (G j), z k = w k) : K j z = K j w := by
    by_cases e : j = a
    · subst j; simp [K,hj _ (mem_insert_self _ _)]
    simp [K,e]
  let P : Test G := ⟨2,M,fun _ => 0,K,loc,by intros; unfold K; split_ifs <;> norm_num⟩
  have cen : Center P a := by
    intro z
    change (∑ v : Fin 2, (1/2 : ℝ) * K a (Function.update z a v)) = 0
    norm_num [Fin.sum_univ_two,K]
  apply (positive p P.M P.x).ne'
  refine Eq.trans ?_ (mu P cen)
  refine sum_congr rfl fun z hz => ?_
  have e : marg (fun w => P.M.joint w * ∏ i ∈ H, P.K i w) Z z = marg P.M.joint Z z := by
    rw [marg_eq_agree,marg_eq_agree]
    refine sum_congr rfl fun w hw => ?_
    have eq : w a = 0 := (mem_agree.mp hw a ha).trans (off_eq hz a
      (by simp [h,disjoint_right.mp p.bz ha]))
    simp [P,K,eq]
  rw [e,div_self (massPos _ _ _),mul_one]

theorem eval (p : Plan A B S J I Z) (ha : a ∈ A) (M : Net G m)
    (x u : Vec n m) (hx : ∀ i ∉ A, u i = x i) :
    (∑ z ∈ off A x, mass M A B S J I z *
        (marg (pinned M A a u) Z z / marg M.joint Z z)) =
    mass M A B S J I u * (marg (M.doJoint {a} u) Z u / marg M.joint Z u) := by
  rw [sum_eq_single_of_mem u (by simpa [off] using hx)]
  · have e : marg (pinned M A a u) Z u = marg (M.doJoint {a} u) Z u := by
      rw [marg_eq_agree,marg_eq_agree]
      refine sum_congr rfl fun w hw => ?_
      have g : ∀ i ∈ A, w i = u i := fun i hi => mem_agree.mp hw _ (p.az hi)
      rw [pinned,ite_eq_left g,Model.doJoint,ite_eq_left (by simpa using g _ ha),
        ← erase_eq, Model.joint,← mul_prod_erase univ _ (mem_univ a),
        mul_div_cancel_left₀ _ (M.pos _ _ _).ne']
    rw [e]
  intro z hz ne
  have e : marg (pinned M A a u) Z z = 0 := by
    rw [marg_eq_agree]
    refine sum_eq_zero fun w hw => ite_eq_right fun g => ne ?_
    funext i
    by_cases hi : i ∈ A
    · exact (mem_agree.mp hw _ (p.az hi)).symm.trans (g i hi)
    exact (off_eq hz i hi).trans (hx i hi).symm
  rw [e,zero_div,mul_zero]

def Still (G : Graph (Fin n)) (A B S J I Z : Finset (Fin n)) (a : Fin n) :=
  ∀ (m : ℕ) (M : Net G m) (x u : Vec n m), (∀ i, i ≠ a → u i = x i) →
    mass M A B S J I x * (marg (M.doJoint {a} x) Z x / marg M.joint Z x) =
    mass M A B S J I u * (marg (M.doJoint {a} u) Z u / marg M.joint Z u)

theorem invariant (hG : Acyclic G) (p : Plan A B S J I Z)
    (cover : ∀ i ∈ A, ∃ c ∈ H, i ∈ insert c (G c))
    (ah : a ∈ H) (ha : a ∈ A)
    (mu : Muted G H Z A B S J I a) : Still G A B S J I Z a := by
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
  have mm (z) : C * marg (fun w => M.joint w * ∏ i ∈ H, K i w) Z z =
      marg (f x) Z z - marg (f u) Z z := by
    simp only [marg,mul_sum,eq,sum_sub_distrib]

  apply sub_eq_zero.mp
  rw [← eval p ha M x x (fun _ _ => rfl), ← eval p ha M x u (fun i hi =>
    hx i (ne_of_mem_of_not_mem ha hi).symm), ← sum_sub_distrib]
  refine Eq.trans ?_ ((congrArg (C * ·) (mu P cen)).trans (mul_zero _))
  rw [collapse p,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  dsimp only [P]
  rw [mul_left_comm C,← mul_div_assoc C,mm]
  unfold f pinned
  ring

end
end Weighted
namespace Weighted
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y a : Fin n} {A B S J I Z H : Finset (Fin n)}

theorem marker (p : Plan A B S J I Z) (M : Net G m) (x : Vec n m)
    (sub : A ⊆ H) (hz : H ⊆ Z) {D : Finset (Fin n)}
    (cov : ∀ i ∈ H, ∃ c ∈ D, i ∈ insert c (G c)) :
    ∃ P : Test G, ∃ e : P.k = m, P.x = (fun i => Fin.cast e.symm (x i)) ∧
      ∀ u : Vec n m, (∀ i, i ≠ a → u i = x i) → a ∉ A →
        left3 D Z A B S J I P (fun i => Fin.cast e.symm (u i)) =
          if ∀ i ∈ H, u i = x i then mass M A B S J I u else 0 := by
  classical
  let K (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ H, j ∈ insert i (G i) → w j = x j then 1 else 0
  have loc (i z w) (h : ∀ j ∈ insert i (G i), z j = w j) : K i z = K i w := by
    have hh : (∀ j ∈ H, j ∈ insert i (G i) → z j = x j) ↔
        (∀ j ∈ H, j ∈ insert i (G i) → w j = x j) :=
      ⟨fun g j hj e => (h j e).symm.trans (g _ hj e),
        fun g j hj e => (h j e).trans (g _ hj e)⟩
    simp only [K,hh]
  let P : Test G := ⟨m,M,x,K,loc,by intros; unfold K; split <;> simp⟩
  refine ⟨P,rfl,rfl,?_⟩
  intro u hu an
  have val (z : Vec n m) :
      marg (fun w => M.joint w * ∏ i ∈ D, K i w) Z z / marg M.joint Z z =
        if ∀ i ∈ H, z i = x i then 1 else 0 := by
    by_cases h : ∀ i ∈ H, z i = x i
    · rw [ite_eq_left h,div_eq_iff (massPos M _ _),one_mul,marg_eq_agree,marg_eq_agree]
      refine sum_congr rfl fun w hw => ?_
      have g : ∏ i ∈ D, K i w = 1 := prod_eq_one fun i _ => ite_eq_left fun j hj _ =>
        (mem_agree.mp hw _ (hz hj)).trans (h j hj)
      rw [g,mul_one]
    rw [ite_eq_right h,div_eq_iff (massPos M _ _),zero_mul,marg_eq_agree]
    push Not at h
    obtain ⟨j,hj,ne⟩ := h
    obtain ⟨i,hi,he⟩ := cov j hj
    refine sum_eq_zero fun w hw => ?_
    have g : K i w = 0 := ite_eq_right fun hh => ne
      ((mem_agree.mp hw _ (hz hj)).symm.trans (hh j hj he))
    rw [prod_eq_zero hi g,mul_zero]
  rw [collapse p]
  simp only [P,Fin.cast_refl,val]
  rw [sum_eq_single_of_mem u (by simp [off])]
  · split <;> simp
  intro z hz' ne
  have no : ¬ ∀ i ∈ H, z i = x i := by
    intro eq
    apply ne
    funext i
    by_cases hi : i ∈ A
    · exact (eq i (sub hi)).trans (hu i (ne_of_mem_of_not_mem hi an)).symm
    exact off_eq hz' i hi
  rw [ite_eq_right no,mul_zero]

def Constant (G : Graph (Fin n)) (A B S J I : Finset (Fin n)) (a : Fin n) :=
  ∀ (m : ℕ) (M : Net G m) (x u : Vec n m), (∀ i, i ≠ a → u i = x i) →
    mass M A B S J I x = mass M A B S J I u

theorem detect (hg : Acyclic G) (p : Plan A B S J I Z) (hy : y ∉ Z)
    (an : a ∉ A ∪ B) (hv : Same G y a A B S J I Z)
    (red : ∀ i ∈ A, ¬ DSep G {y} {i} (Z \ {i})) :
    (∃ i ∈ A, Still G A B S J I Z i) ∨
    (Constant G A B S J I a ∧ (a ∈ Z → DSep G {y} {a} (Z \ {a}))) := by
  obtain ⟨N,cov,_⟩ := Flow.group y hy (G := G)
  have c : ∀ i ∈ A, ∃ j ∈ N.H, i ∈ insert j (G j) :=
    fun i hi => cov _ (p.az hi) (red _ hi)
  by_cases h : ∃ i ∈ N.H ∩ Z, Muted G N.H Z A B S J I i
  · obtain ⟨i,hi,mu⟩ := h
    obtain ⟨ih,iz⟩ := mem_inter.mp hi
    have ia := muted_mem p ih iz mu
    exact .inl ⟨i,ia,invariant hg p c ih ia mu⟩
  push Not at h
  have test {m : ℕ} (M : Net G m) (x u : Vec n m) (hx : ∀ i, i ≠ a → u i = x i)
      (D : Finset (Fin n)) (sub : A ⊆ D) (dz : D ⊆ Z)
      (dc : ∀ i ∈ D, ∃ j ∈ N.H, i ∈ insert j (G j)) :
      mass M A B S J I x = if ∀ i ∈ D, u i = x i then mass M A B S J I u else 0 := by
    have na : a ∉ A := fun e => an (mem_union_left _ e)
    obtain ⟨P,e,ex,v⟩ := marker (a := a) p M x sub dz dc
    have eq := lift hg p hy an hv N h P (fun i => Fin.cast e.symm (u i)) (by
      intro i hi; rw [ex]; simp only [hx i hi])
    rw [ex,v x (fun _ _ => rfl) na,v u hx na,ite_eq_left (fun _ _ => rfl)] at eq
    exact eq
  right
  constructor
  · intro m M x u hx
    rw [test M x u hx A Subset.rfl p.az c,ite_eq_left]
    exact fun i hi => hx i (ne_of_mem_of_not_mem (mem_union_left _ hi) an)
  intro az
  by_contra ns
  let x : Vec n 2 := fun _ => 0
  let M := Binary.fair G
  have e := test M x (Function.update x a 1) (fun _ hi => Function.update_of_ne hi _ _)
    (insert a A) (subset_insert _ _) (insert_subset_iff.mpr ⟨az,p.az⟩) (by
      intro i hi
      rcases mem_insert.mp hi with rfl|h'
      · exact cov _ az ns
      exact c i h')
  rw [ite_eq_right (by intro h'; have q := h' a (mem_insert_self _ _); simp [x] at q)] at e
  have pos (U V z) : 0 < cond M.joint U V z :=
    div_pos (positive_margin _ _ _) (positive_margin _ _ _)
  exact (sum_pos (s := off B x) (fun z _ => mul_pos (pos (A ∪ B) S z) (pos I J z))
    ⟨x,by simp [off]⟩).ne' e

end
end Weighted
end Inactive.Tags

namespace Inactive.Tags
noncomputable section
variable {n m : ℕ} {G : Graph (Fin n)} {t a i : Fin n} {A B U W : Finset (Fin n)}

structure Split (G : Graph (Fin n)) (A B U W : Finset (Fin n)) (t : Fin n) : Prop where
  ta : t ∉ A
  tb : t ∉ B
  ab : Disjoint A B
  ua : U ⊆ A
  wb : W ⊆ B
  left : ∀ i ∈ A, i ∉ U → ¬ DSep G {t} {i} (A \ {i}) ∧ ¬ DSep G B {i} (A \ {i})
  right : ∀ i ∈ B, i ∉ W → ¬ DSep G {t} {i} (B \ {i}) ∧ ¬ DSep G A {i} (B \ {i})

namespace Split
variable (s : Split G A B U W t)
include s

theorem disA : Disjoint (A \ U) (W ∪ U) :=
  disjoint_union_right.mpr ⟨s.ab.mono sdiff_subset s.wb,sdiff_disjoint⟩
theorem disB : Disjoint (B \ W) (W ∪ U) :=
  disjoint_union_right.mpr ⟨sdiff_disjoint,s.ab.symm.mono sdiff_subset s.ua⟩
theorem disAB : Disjoint (A \ U ∪ (B \ W)) (W ∪ U) :=
  disjoint_union_left.mpr ⟨s.disA,s.disB⟩
theorem join : A \ U ∪ (W ∪ U) = A ∪ W := by
  rw [union_left_comm,sdiff_union_of_subset s.ua,union_comm]
theorem blocks : A \ U ∪ (B \ W) ∪ (W ∪ U) = A ∪ B := by
  rw [union_comm (A \ U),union_assoc,s.join,union_left_comm,sdiff_union_of_subset s.wb]
theorem tv : t ∉ W ∪ U := fun e => (mem_union.mp e).elim
  (fun h => s.tb (s.wb h)) (fun h => s.ta (s.ua h))

theorem mass (M : Net G m) (x : Vec n m) :
    Weighted.mass M (A \ U) (B \ W) (W ∪ U) B {t} x =
      cond M.joint (A \ U) (W ∪ U) x * smooth M A B W t x := by
  have d := disjoint_union_right.mpr ⟨s.ab.symm.mono_left
      (sdiff_subset (s := B) (t := W)),sdiff_disjoint⟩
  rw [Weighted.mass,smooth,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have e := cond_congr M.joint (A \ U) (W ∪ U)
    (z := z) (z' := x) (fixed_off (by rw [s.join]; exact d) hz)
  rw [← e,← mul_assoc,← s.join,chain]

theorem massSum (M : Net G m) (x : Vec n m) :
    ∑ d, Weighted.mass M (A \ U) (B \ W) (W ∪ U) B {t} (Function.update x t d) =
    cond M.joint (A \ U) (W ∪ U) x := by
  have h : t ∉ (A \ U) ∪ (W ∪ U) := by
    rw [s.join]; exact fun e =>
      (mem_union.mp e).elim s.ta (fun p => s.tb (s.wb p))
  simp only [s.mass M,condEq M.joint h,← mul_sum,smooth_sum M s.tb s.ta s.ab.symm s.wb,mul_one]

theorem noStill (hg : Acyclic G) (ha : a ∈ A \ U)
    (st : Weighted.Still G (A \ U) (B \ W) (W ∪ U) B {t} A a) : False := by
  have aa := sdiff_subset ha
  have aw := s.ab.mono_right s.wb
  have an := disjoint_left.mp s.disA ha
  have inv {m} (M : Net G m) (x z : Vec n m) (h : ∀ i, i ≠ a → z i = x i) :
      smooth M A B W t x * (cond M.joint W A x * marg (M.doJoint {a} x) A x) =
      smooth M A B W t z * (cond M.joint W A z * marg (M.doJoint {a} z) A z) := by
    have e (w : Vec n m) :
        Weighted.mass M (A \ U) (B \ W) (W ∪ U) B {t} w *
          (marg (M.doJoint {a} w) A w / marg M.joint A w) * marg M.joint (W ∪ U) w =
        smooth M A B W t w * (cond M.joint W A w * marg (M.doJoint {a} w) A w) := by
      rw [s.mass,cond,cond,s.join,union_comm W A]
      rw [mul_right_comm _ (_ / _),mul_right_comm (_ / _) (smooth _ _ _ _ _ _),div_mul_cancel₀ _ (massPos M _ _)]
      ring
    rw [← e,← e,st m M x z h,marg_congr M.joint _ (z := z) (z' := x)
      (fun j hj => h j (ne_of_mem_of_not_mem hj an))]
  have eq {m} (M : Net G m) (x z : Vec n m) (h : ∀ i, i ≠ a → z i = x i) :
      cond M.joint W A x * marg (M.doJoint {a} x) A x =
      cond M.joint W A z * marg (M.doJoint {a} z) A z := by
    have sum (w : Vec n m) :
        (∑ v, let j := Function.update w t v
              smooth M A B W t j * (cond M.joint W A j * marg (M.doJoint {a} j) A j)) =
        cond M.joint W A w * marg (M.doJoint {a} w) A w := by
      have d (v) : M.doJoint {a} (Function.update w t v) = M.doJoint {a} w :=
        M.doJoint_congr _ (by simpa using
          (Function.update_of_ne (ne_of_mem_of_not_mem aa s.ta) v w))
      have r (v) := marg_congr (M.doJoint {a} w) A (z := Function.update w t v) (z' := w)
        (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi s.ta) _ _)
      have tn : t ∉ W ∪ A := fun e => (mem_union.mp e).elim (fun b => s.tb (s.wb b)) s.ta
      simp only [d,r,condEq M.joint tn,← sum_mul,smooth_sum M s.tb s.ta s.ab.symm s.wb,one_mul]
    rw [← sum,← sum]
    refine sum_congr rfl fun v _ => inv M _ _ ?_
    intro i hi
    by_cases it : i = t
    · simp [it]
    rw [Function.update_of_ne it,Function.update_of_ne it,h i hi]
  have sm (m) (M : Net G m) (x z : Vec n m) (h : ∀ i, i ≠ a → z i = x i) :
      smooth M A B W t x = smooth M A B W t z := by
    have g := inv M x z h
    rw [eq M x z h] at g
    exact mul_right_cancel₀ (mul_pos (condPos _ _ _ _) (M.marg_doJoint_pos _ _ _)).ne' g
  obtain ⟨e,_⟩ := detect_hidden hg s.ta s.tb s.ab s.wb s.right
    (fun h => disjoint_left.mp s.ab aa (sdiff_subset h)) (ne_of_mem_of_not_mem aa s.ta) sm
  apply (s.left _ aa (mem_sdiff.mp ha).2).2
  apply vary_sep hg s.ab aa
  intro M x z h
  have c (w) : cond M.joint B A w =
      cond M.joint W A w * cond M.joint (B \ W) (A ∪ W) w := by
    rw [union_comm A W,chain,union_comm W,sdiff_union_of_subset s.wb]
  rw [c,c,e 2 M x z h,(strip M aw aa (eq M) x z h).2]

end Split
end
end Inactive.Tags

namespace Inactive.Tags
noncomputable section
variable {n m : ℕ} {G : Graph (Fin n)} {t a i : Fin n} {A B U W : Finset (Fin n)}

namespace Split
variable (s : Split G A B U W t)
include s
theorem read (M : Net G m) (x : Vec n m) (v : Fin m) :
    (∑ z ∈ off (A \ U) x, Weighted.mass M (A \ U) (B \ W) (W ∪ U) B {t} z *
       cond M.joint {t} A (Function.update z t v)) =
    cell M A B (insert t (W ∪ U)) t (x t) (Function.update x t v) /
      marg M.joint (W ∪ U) x := by
  have h : insert t (A ∪ B) \ insert t (W ∪ U) = A \ U ∪ (B \ W) := by
    ext i
    by_cases it : i = t
    · simp [it,s.ta,s.tb]
    by_cases ia : i ∈ A
    · have ib := disjoint_left.mp s.ab ia
      simp [it,ia,ib,show i ∉ W from fun h => ib (s.wb h)]
    simp [it,ia,show i ∉ U from fun h => ia (s.ua h)]
  have d : Disjoint (A \ U) (B \ W) := s.ab.mono sdiff_subset sdiff_subset
  have out : t ∉ A \ U ∪ (B \ W) := by simp [s.ta,s.tb]
  rw [cell,h,offUpdate out,splitSum d,sum_div]
  refine sum_congr rfl fun z hz => ?_
  rw [Weighted.mass,sum_mul,sum_div]
  refine sum_congr rfl fun w hw => ?_
  have vfix : marg M.joint (W ∪ U) w = marg M.joint (W ∪ U) x :=
    (marg_congr _ _ (fixed_off s.disB hw)).trans (marg_congr _ _ (fixed_off s.disA hz))
  have tf : w t = x t := (off_eq hw t (fun h => out (mem_union_right _ h))).trans
    (off_eq hz t (fun h => out (mem_union_left _ h)))
  have cc : cond M.joint {t} A (Function.update z t v) =
      cond M.joint {t} A (Function.update w t v) := by
    apply cond_congr
    intro j hj
    by_cases e : j = t
    · simp [e]
    rw [Function.update_of_ne e,Function.update_of_ne e]
    exact (off_eq hw j (fun h => disjoint_left.mp s.ab
      ((mem_union.mp hj).resolve_left (by simpa using e)) (sdiff_subset h))).symm
  rw [cc,Function.update_idem,← tf,Function.update_eq_self,
    condEq M.joint (show t ∉ A ∪ B by simp [s.ta,s.tb]),← vfix,cond,cond,cond,cond,
    s.blocks,union_comm B {t}]
  ring

theorem same (hg : Acyclic G) (ha : a ∈ W ∪ U)
    (st : Stable G A B (insert t (W ∪ U)) t a)
    (nd : a ∉ ancestors G ((insert t (W ∪ U)).erase a))
    (link : ¬ DSep G {t} W A) :
    Weighted.Same G t a (A \ U) (B \ W) (W ∪ U) B {t} A := by
  intro m M x z h v
  have at' := ne_of_mem_of_not_mem ha s.tv
  have ht := h t at'.symm
  rw [s.read,s.read,ht]
  have u (j) (hj : j ≠ a) : Function.update z t v j = Function.update x t v j := by
    by_cases jt : j = t
    · simp [jt]
    rw [Function.update_of_ne jt,Function.update_of_ne jt,h j hj]
  let S := insert t (W ∪ U)
  have az : a ∈ S := mem_insert_of_mem ha
  have aux (x : Vec n m) : marg (M.doJoint {a} x) S x = marg M.joint (S.erase a) x := by
    rw [← marg_no_source hg M nd,← sum_marg_insert _ (notMem_erase _ _) x,
      insert_erase az,sum_eq_single (x a)]
    · rw [Function.update_eq_self]
    · intro i _ hi
      apply sum_eq_zero
      intro w hw
      have e := (mem_agree.mp (by simpa only [agree] using hw : w ∈ agree S (Function.update x a i))) a az
      rw [Function.update_self] at e
      simp [Model.doJoint,e,hi]
    · simp
  have e := st m M (x t) _ _ u
  unfold ratio at e
  rw [aux,aux,marg_congr M.joint _ (z := Function.update z t v) (z' := Function.update x t v)
      (fun i hi => u i (ne_of_mem_erase hi)),← mul_div_assoc,← mul_div_assoc,
      mul_div_right_comm,mul_div_right_comm (cell _ _ _ _ _ _ (Function.update z t v))] at e
  have b := mul_right_cancel₀ (massPos _ _ _) e
  have d := (st.fixed hg s.ta s.tb s.ab s.ua s.wb ha nd link).1
  have k := markov hg M d
  rw [singleton_union,← erase_eq,insert_erase ha] at k
  have q : cond M.joint {t} (W ∪ U) (Function.update x t v) =
      cond M.joint {t} (W ∪ U) (Function.update z t v) := by
    rw [k,k]
    exact cond_congr _ _ _ fun i hi => (u i (ne_of_mem_of_not_mem hi (by simp [at']))).symm
  have w (z : Vec n m) : marg M.joint (W ∪ U) (Function.update z t v) = marg M.joint (W ∪ U) z :=
    marg_congr _ _ (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi s.tv) _ _)
  have f := congrArg₂ (· * ·) b q
  rw [cond,cond,singleton_union,w,w,div_mul_div_cancel₀ (massPos _ _ _),
    div_mul_div_cancel₀ (massPos _ _ _)] at f
  exact f

theorem read_const (hg : Acyclic G) (ha : a ∈ W ∪ U)
    (st : Stable G A B (insert t (W ∪ U)) t a)
    (nd : a ∉ ancestors G ((insert t (W ∪ U)).erase a))
    (link : ¬ DSep G {t} W A) :
    DSep G {t} {a} ((A ∪ B) \ {a}) ∧
    (a ∈ A → DSep G {t} {a} (A \ {a})) ∧ (a ∈ B → DSep G {t} {a} (B \ {a})) := by
  have an := disjoint_right.mp s.disAB ha
  have p : Weighted.Plan (A \ U) (B \ W) (W ∪ U) B {t} A :=
    ⟨s.ab.mono sdiff_subset sdiff_subset,sdiff_subset,s.ab.symm.mono_left sdiff_subset⟩
  rcases Weighted.detect hg p s.ta an (s.same hg ha st nd link)
      (fun i hi => (s.left i (sdiff_subset hi) (mem_sdiff.mp hi).2).1) with ⟨i,hi,u⟩|⟨c,sa⟩
  · exact (s.noStill hg hi u).elim
  have e {m} (M : Net G m) (x z : Vec n m) (h : ∀ i, i ≠ a → z i = x i) :
      cond M.joint (A \ U) (W ∪ U) x = cond M.joint (A \ U) (W ∪ U) z := by
    rw [← s.massSum,← s.massSum]
    refine sum_congr rfl fun j _ => c m M _ _ ?_
    intro i hi
    by_cases it : i = t
    · simp [it]
    rw [Function.update_of_ne it,Function.update_of_ne it,h i hi]
  have f (m) (M : Net G m) (x z : Vec n m) (h : ∀ i, i ≠ a → z i = x i) :
      smooth M A B W t x = smooth M A B W t z := by
    have g := c m M x z h
    rw [s.mass,s.mass,e M x z h] at g
    exact mul_left_cancel₀ (condPos _ _ _ _).ne' g
  obtain ⟨b,sb⟩ := detect_hidden hg s.ta s.tb s.ab s.wb s.right
    (fun h => an (mem_union_right _ h)) (ne_of_mem_of_not_mem ha s.tv) f
  refine ⟨?_,sa,sb⟩
  have d := (st.fixed hg s.ta s.tb s.ab s.ua s.wb ha nd link).1
  have dis := s.ab.symm.mono_left (sdiff_subset (s := B) (t := W))
  have da := hidden_again hg (s.ab.mono_right s.wb) s.ua ha d e
  have h : a ∈ A ∪ W := s.join ▸ (mem_union_right _ ha : a ∈ A \ U ∪ (W ∪ U))
  rw [union_comm A B]
  exact hidden_again hg s.ab.symm s.wb h da (b 2)
end Split
end
end Inactive.Tags

namespace Inactive.Tags
section
variable {n : ℕ} {G : Graph (Fin n)} {t a : Fin n} {A B J Z : Finset (Fin n)}

theorem Silent.noBack (u : Silent G J Z A B t a) (hg : Acyclic G)
    (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B) (aj : a ∈ J) (az : a ∈ Z)
    (ha : a ∈ B) (path : Reaches G a t) : False := by
  obtain ⟨M,x,d,fair,big⟩ := fair_copy G a
  have hn : ∑ w, M.joint w = 1 := by
    rw [← M.doJoint_empty (x 0),M.sum_doJoint hg]
  have lower (S D : Finset (Fin n)) (i) (hi : i ∈ D) (pi : Reaches G a i) :
      (7/8 : ℝ) ≤ cond M.joint S D (x 1) := by
    have out := marginal_lt_of_outside M.joint (fun w => (joint_pos M w).le) hn D (x 1) (x 0)
      (fun e => d i pi (e i hi)) (big 0)
    have le : M.joint (x 1) ≤ marg M.joint (S ∪ D) (x 1) := by
      exact single_le_sum (fun v _ => (joint_pos M v).le) (by simp)
    rw [cond,le_div_iff₀ (positive_margin M _ _)]
    linarith [big 1]
  let sign (v : Fin 2) : ℝ := if v = x 1 a then 1 else -1
  let K (i : Fin n) (z : Vec n 2) := if i = a then sign (z a) else 1
  let P : Test G := ⟨2,M,x 1,K,by
    intro i z w h
    by_cases e : i = a
    · subst i
      simp [K,h a (mem_insert_self _ _)]
    simp [K,e],by intros; unfold K sign; split_ifs <;> simp⟩
  have c : Center P a := by
    intro z
    change ∑ v, M.cpt a z v * K a (Function.update z a v) = 0
    rcases (show ∀ v : Fin 2, v = 0 ∨ v = 1 by decide) (x 1 a) with e|e <;>
      norm_num [Fin.sum_univ_two,K,sign,e,fair]
  have law (z : Vec n 2) :
      marg (fun w => M.joint w * ∏ i ∈ J, K i w) Z z / marg M.joint Z z = sign (z a) := by
    rw [div_eq_iff (positive_margin M _ _).ne',marg_eq_agree,marg_eq_agree,mul_sum]
    refine sum_congr rfl fun w hw => ?_
    simp only [K,prod_ite_eq',ite_eq_left aj,mem_agree.mp hw a az,mul_comm]
  have h := u P c
  change (∑ z ∈ off (insert t (A ∪ B)) (x 1), wt M.joint A B t (x 1) z *
    (marg (fun w => M.joint w * ∏ i ∈ J, K i w) Z z / marg M.joint Z z)) = 0 at h
  simp only [law] at h
  rw [flat (card := fun _ => 2) M.joint ta tb (x 1) (fun z => sign (z a)),union_comm A B,splitSum ab.symm] at h
  have zro : ∑ z ∈ off B (x 1), cond M.joint B {t} z * sign (z a) = 0 := by
    refine Eq.trans ?_ h
    refine sum_congr rfl fun z _ => ?_
    conv_lhs => rw [← one_mul (_ * _),← weights_one M ab z,sum_mul]
    refine sum_congr rfl fun w hw => ?_
    have e : cond M.joint B {t} w = cond M.joint B {t} z :=
      cond_congr _ _ _ (fixed_off (disjoint_union_right.mpr
        ⟨ab,disjoint_singleton_right.mpr ta⟩) hw)
    simp only [e,Function.update_of_ne (ne_of_mem_of_not_mem ha tb),
      off_eq hw a (disjoint_right.mp ab ha),← sum_mul,
      sum_cond_one _ ta _ (positive_margin M _ _),one_mul]
  let r := cond M.joint B {t}
  have lo : r (x 1) * sign (x 1 a) + r (x 1) ≤
      ∑ z ∈ off B (x 1), (r z * sign (z a) + r z) := by
    refine single_le_sum (f := fun z => r z * sign (z a) + r z) ?_ (show x 1 ∈ off B (x 1) by simp [off])
    intro z _
    have p : 0 < r z := condPos _ _ _ _
    unfold sign
    split <;> linarith
  unfold r at lo
  rw [sum_add_distrib,zro,weights_one M (disjoint_singleton_right.mpr tb)] at lo
  simp [sign] at lo
  linarith [lower B {t} t (mem_singleton_self _) path]
end
end Inactive.Tags

section
open Inactive.Tags
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
  {t y a : Fin n} {A B U W Z : Finset (Fin n)}

theorem Core.makeSplit (r : Core G R t y) (hg : Acyclic G) (hr : Binding R t y)
    (ua : U ⊆ R 2) (wb : W ⊆ R 3)
    (s : Screens G y (insert t (R 2 ∪ R 3)) (insert t (W ∪ U))) :
    Split G (R 2) (R 3) U W t := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have z : insert t (W ∪ U) ⊆ insert t (R 2 ∪ R 3) :=
    insert_subset_insert _ (union_subset (wb.trans subset_union_right) (ua.trans subset_union_left))
  refine ⟨ta,tb,ab,ua,wb,?_,?_⟩
  · intro i hi out
    have d := missed hg s z (mem_insert_of_mem (mem_union_left _ hi))
      (by simp [ne_of_mem_of_not_mem hi ta,out,
        show i ∉ W from fun m => disjoint_left.mp ab hi (wb m)]) (ne_of_mem_of_not_mem hi ya)
    have e : insert t (R 2 ∪ R 3) \ {i} = {t} ∪ ((R 2 \ {i}) ∪ R 3) := by
      ext j
      by_cases ji : j = i <;> simp [ji,ne_of_mem_of_not_mem hi ta,disjoint_left.mp ab hi]
    rw [e,← hr.outcome,← hr.treatment] at d
    constructor
    · intro p
      apply r.reduced 0 i hi
      simp [D,Crit.HoldsSets,Mut.graphSets,roleUnion]
      rw [← hr.treatment] at p
      exact .inr (.inr (.inr (.inl ⟨p,d⟩)))
    intro p
    apply r.reduced 0 i hi
    simp [D,Crit.HoldsSets,Mut.graphSets,roleUnion]
    exact .inr (.inl ⟨p,d⟩)
  intro i hi out
  have d := missed hg s z (mem_insert_of_mem (mem_union_right _ hi))
    (by simp [ne_of_mem_of_not_mem hi tb,out,
      show i ∉ U from fun m => disjoint_right.mp ab hi (ua m)]) (ne_of_mem_of_not_mem hi yb)
  have e : insert t (R 2 ∪ R 3) \ {i} = {t} ∪ (R 2 ∪ (R 3 \ {i})) := by
    ext j
    by_cases ji : j = i <;> simp [ji,ne_of_mem_of_not_mem hi tb,disjoint_right.mp ab hi]
  rw [e,← hr.outcome,← hr.treatment] at d
  constructor
  · intro p
    apply r.reduced 1 i hi
    simp [D,Crit.HoldsSets,Mut.graphSets,roleUnion]
    rw [← hr.treatment] at p
    exact .inr (.inr (.inl ⟨p,d⟩))
  intro p
  apply r.reduced 1 i hi
  simp [D,Crit.HoldsSets,Mut.graphSets,roleUnion]
  exact .inl ⟨p,d⟩

theorem Core.silent (r : Core G R t y) (hg : Acyclic G) (hr : Binding R t y)
    (s : Split G (R 2) (R 3) U W t) (ha : a ∈ W ∪ U)
    (st : Stable G (R 2) (R 3) (insert t (W ∪ U)) t a)
    (nd : a ∉ ancestors G ((insert t (W ∪ U)).erase a)) : DSep G {t} W (R 2) := by
  by_contra link
  obtain ⟨q,ga,gb⟩ := s.read_const hg ha st nd link
  have ha' : a ∈ R 2 ∪ R 3 :=
    union_subset (s.wb.trans subset_union_right) (s.ua.trans subset_union_left) ha
  have ab := s.ab
  rcases mem_union.mp ha' with h|h
  · have p := ga h
    rw [show (R 2 ∪ R 3) \ {a} = R 2 \ {a} ∪ R 3 by
      ext j; by_cases ja : j = a <;> simp [ja,disjoint_left.mp ab h]] at q
    rw [← hr.treatment] at p q
    apply r.reduced 0 a h
    simp [D,Crit.HoldsSets,Mut.graphSets,roleUnion]
    exact .inr (.inr (.inl ⟨p,q⟩))
  have p := gb h
  rw [show (R 2 ∪ R 3) \ {a} = R 2 ∪ (R 3 \ {a}) by
    ext j; by_cases ja : j = a <;> simp [ja,disjoint_right.mp ab h]] at q
  rw [← hr.treatment] at p q
  apply r.reduced 1 a h
  simp [D,Crit.HoldsSets,Mut.graphSets,roleUnion]
  exact .inr (.inl ⟨q,p⟩)
end

section
open Inactive.Tags
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y : Fin n} {U W : Finset (Fin n)}

structure Stage (G : Graph (Fin n)) (R : Fin 4 → Finset (Fin n))
    (t y : Fin n) (U W : Finset (Fin n)) : Prop extends Split G (R 2) (R 3) U W t where
  screens : Screens G y (insert t (R 2 ∪ R 3)) (insert t (W ∪ U))
  minimal : ∀ i ∈ insert t (W ∪ U), ¬ DSep G {y} {i} (insert t (W ∪ U) \ {i})

theorem Remaining.stage (r : Remaining G R t y) (hg : Acyclic G) (hr : Binding R t y) :
    ∃ U W, Stage G R t y U W ∧
      (DSep G {t} W (R 2) ∨
        (t ∉ ancestors G (R 2) ∧ t ∈ ancestors G W ∧
         Stable G (R 2) (R 3) (insert t (W ∪ U)) t t)) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  obtain ⟨Z,z,tz,s,m,N,a,ha,_,_,_,mu,st,_,nd,ts⟩ := r.witness
  obtain ⟨aj,az⟩ := mem_inter.mp ha
  let U := R 2 ∩ Z
  let W := R 3 ∩ Z
  have ua : U ⊆ R 2 := inter_subset_left
  have wb : W ⊆ R 3 := inter_subset_left
  have eq : Z = insert t (W ∪ U) := by
    apply Subset.antisymm _ (insert_subset tz (union_subset inter_subset_right inter_subset_right))
    intro i hi
    rcases mem_insert.mp (z hi) with rfl|p
    · exact mem_insert_self _ _
    apply mem_insert_of_mem
    exact (mem_union.mp p).elim (fun h => mem_union_right _ (mem_inter.mpr ⟨h,hi⟩))
      (fun h => mem_union_left _ (mem_inter.mpr ⟨h,hi⟩))
  have p := r.makeSplit hg hr ua wb (by rwa [← eq])
  refine ⟨U,W,⟨p,by rwa [← eq],by rwa [← eq]⟩,?_⟩
  rw [eq] at st
  by_cases at' : a = t
  · subst a
    by_cases f : t ∈ ancestors G W
    · exact .inr ⟨fun d => ts rfl d (Marginal.ancMono wb f),f,st⟩
    left
    refine st.screenT hg ta tb ab ua wb ?_
    intro e
    obtain ⟨i,hi,q⟩ := anc_iff_reaches.mp e
    have h := (mem_insert.mp (mem_of_mem_erase hi)).resolve_left (ne_of_mem_erase hi)
    rcases mem_union.mp h with b|u
    · exact f (anc_iff_reaches.mpr ⟨_,b,q⟩)
    exact nd _ (mem_inter.mp u).2 (ne_of_mem_erase hi)
      (.inr ⟨mem_insert_self _ _,mem_insert_of_mem (ua u)⟩) q
  have au := (mem_insert.mp (eq ▸ az : a ∈ insert t (W ∪ U))).resolve_left at'
  have ha' := (mem_insert.mp (z az)).resolve_left at'
  refine .inl (r.silent hg hr p au st ?_)
  rw [← eq]
  intro e
  obtain ⟨i,hi,q⟩ := anc_iff_reaches.mp e
  have iz := mem_of_mem_erase hi
  have ia := ne_of_mem_erase hi
  rcases mem_insert.mp (z iz) with rfl|h
  · rcases mem_union.mp ha' with h|h
    · exact nd _ iz ia (.inr ⟨mem_insert_of_mem h,mem_insert_self _ _⟩) q
    exact mu.noBack hg ta tb ab aj az h q
  exact nd _ iz ia (.inl ⟨ha',h⟩) q

end

section
open Inactive.Tags
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
  {t y : Fin n} {M V A B : Finset (Fin n)}

/-- The vertices of B that can be reached before leaving any vertex of B. -/
def FirstBlock (G : Graph (Fin n)) (t : Fin n) (B M : Finset (Fin n)) :=
  ∀ i, i ∈ M ↔ i ∈ B ∧ Reaches (under G B) t i

theorem first_exists (G : Graph (Fin n)) (t : Fin n) (B : Finset (Fin n)) :
    ∃ M, FirstBlock G t B M := by
  classical
  exact ⟨B.filter (fun i => Reaches (under G B) t i),fun _ => mem_filter⟩

namespace FirstBlock
variable (p : FirstBlock G t B M)
include p

theorem sub : M ⊆ B := fun i hi => ((p i).mp hi).1

theorem fed : Fed G t M := fun i hi =>
  reaches_sub (fun _ => sdiff_subset_sdiff Subset.rfl p.sub) ((p i).mp hi).2

theorem lift {i} (r : Reaches (under G M) t i) : Reaches (under G B) t i := by
  induction r with
  | refl => exact .refl
  | @tail j k r e ih =>
    exact ih.tail (mem_sdiff.mpr ⟨(mem_sdiff.mp e).1,fun jb =>
      (mem_sdiff.mp e).2 ((p _).mpr ⟨jb,ih⟩)⟩)

theorem stops (na : t ∉ ancestors G A) :
    t ∉ ancestors (under G M) ((B \ M) ∪ A) := by
  intro h
  obtain ⟨i,hi,r⟩ := anc_iff_reaches.mp h
  rcases mem_union.mp hi with ib|ia
  · exact (mem_sdiff.mp ib).2 ((p _).mpr ⟨sdiff_subset ib,p.lift r⟩)
  exact na (anc_iff_reaches.mpr ⟨i,ia,reaches_sub (Front.underSub _ _) r⟩)

theorem stops_bar (na : t ∉ ancestors G A) (tb : t ∉ B) :
    t ∉ ancestors (bar G M) ((B \ M) ∪ A) := by
  intro h
  obtain ⟨i,hi,r⟩ := anc_iff_reaches.mp h
  have tr : i ∉ M ∧ Reaches (under G M) t i := by
    clear hi
    induction r with
    | refl => exact ⟨fun h => tb (p.sub h),.refl⟩
    | @tail j k _ e ih => exact ⟨fun h => by simp [bar,h] at e,
        ih.2.tail (mem_sdiff.mpr ⟨Front.barSub _ _ _ e,ih.1⟩)⟩
  exact p.stops na (anc_iff_reaches.mpr ⟨i,hi,tr.2⟩)

theorem block (hg : Acyclic G) (na : t ∉ ancestors G A) (tb : t ∉ B)
    (d : DSep (under G {t}) {t} B A) :
    DSep (under G M) {t} (B \ M) A ∧ DSep (bar G M) {t} (M ∪ (B \ M)) A := by
  have q := restrictSep d (sdiff_subset (t := M)) Subset.rfl subset_union_right
  refine ⟨uncutTreatment (acyclic_subgraph hg (Front.underSub _ _)) (p.stops na)
    (sep_sub (fun i => sdiff_subset_sdiff (Front.underSub _ _ i) Subset.rfl) q),?_⟩
  have ac := acyclic_subgraph hg (Front.barSub G M)
  have e := uncutTreatment ac (p.stops_bar na tb)
    (sep_sub (fun i => sdiff_subset_sdiff (Front.barSub _ _ i) Subset.rfl) q)
  have b := p.fed.barSep hg na (fun h => tb (p.sub h))
  have z : DSep (bar G M) {t} M A :=
    (restrictSep b (by simp) (empty_subset _) (by simp)).symm
  apply sepOne ac
  intro i hi j hj
  obtain rfl := mem_singleton.mp hi
  rcases mem_union.mp hj with h|h
  · exact restrictSep z (singleton_subset_iff.mpr h) Subset.rfl subset_union_right
  exact restrictSep e (singleton_subset_iff.mpr h) Subset.rfl subset_union_right

end FirstBlock

theorem Remaining.firstY (r : Remaining G R t y) (hg : Acyclic G)
    (hr : Binding R t y) (na : t ∉ ancestors G (R 2)) (p : FirstBlock G t (R 3) M) :
    DSep (under G M) {y} M (insert t (R 2 ∪ (R 3 \ M))) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have tm : t ∉ M := fun h => tb (p.sub h)
  have am := ab.mono_right p.sub
  have ym : y ∉ M := fun h => yb (p.sub h)
  have cut := p.stops na
  rw [union_comm] at cut
  apply all_sep (acyclic_subgraph hg (Front.underSub _ _)) ym
    (by simp [ya,yb,ty.symm]) (by simp [tm,am.symm,disjoint_sdiff])
  intro i hi
  have s : (under G M).Sub (under G {i}) :=
    fun _ => sdiff_subset_sdiff Subset.rfl (singleton_subset_iff.mpr hi)
  have q : M.erase i ∪ (R 2 ∪ (R 3 \ M)) = R 2 ∪ (R 3).erase i := by
    rw [union_left_comm]
    congr 1
    ext j
    by_cases ji : j = i
    · simp [ji,hi]
    by_cases jm : j ∈ M
    · simp [ji,jm,p.sub jm]
    simp [ji,jm]
  rcases r.contact i (p.sub hi) with h|h
  · have reach := p.fed _ hi
    have u := not_sep_of_common_source (under G M)
      (under (under G M) (R 2 ∪ (R 3 \ M))) (Front.underSub _ _) t i
      (M.erase i ∪ (R 2 ∪ (R 3 \ M))) (by simp [tm,ta,tb])
      (by simp [disjoint_right.mp am hi,hi])
      (fun j k e m => (mem_union.mp m).elim
        (fun jh => (mem_sdiff.mp (mem_sdiff.mp e).1).2 (mem_of_mem_erase jh))
        (mem_sdiff.mp e).2) t .refl
    rw [q] at u
    apply (u _ (sep_sub s h)).elim
    clear h hi q s u
    induction reach with
    | refl => exact .refl
    | @tail j k v e ih =>
      exact ih.tail (mem_sdiff.mpr ⟨e,fun a => cut (anc_iff_reaches.mpr ⟨j,a,v⟩)⟩)
  rw [union_insert,q]
  exact sep_sub s h

end

section
open Inactive.Tags
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
  {t y : Fin n} {M U W : Finset (Fin n)}

theorem Stage.rest (h : Stage G R t y U W) (hg : Acyclic G) (hr : Binding R t y) :
    DSep G {y} (R 3 \ W) (insert t (R 2 ∪ W)) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have out : y ∉ insert t (R 2 ∪ R 3) := by simp [ty.symm,ya,yb]
  apply sepOne hg
  intro i hi j hj
  obtain rfl := mem_singleton.mp hi
  apply Front.byCond hg
  intro N
  have e := h.screens _ N
  have a : insert t (W ∪ U) ⊆ insert t (R 2 ∪ W) :=
    insert_subset_insert _ (union_subset subset_union_right (h.ua.trans subset_union_left))
  have b := insert_subset_insert t (union_subset_union (Subset.refl (R 2)) h.wb)
  have c : {j} ⊆ insert t (R 2 ∪ R 3) := singleton_subset_iff.mpr (mem_insert_of_mem (mem_union_right (R 2) (sdiff_subset hj)))
  let x := Binary.nil (Fin n)
  exact (Conditional.nested N out (a.trans subset_union_right) (union_subset c b) e x).trans
    (Conditional.nested N out a b e x).symm

theorem scoredLess (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (wb : W ⊆ R 3)
    (s : DSep G {y} (R 3 \ W) (insert t (R 2 ∪ W)))
    (p : DSep G {t} W (R 2)) :
    Scored G R t y (R 2 ∪ W) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have tw : t ∉ W := fun h => tb (wb h)
  intro card N x
  rw [← score44 hr hv card N x,flat _ ta tb,flat _ ta tb]
  have ycut := markov hg N s
  rw [union_insert,union_left_comm,sdiff_union_of_subset wb] at ycut
  have tcut := markov hg N p
  rw [union_comm] at tcut
  refine sum_congr rfl fun z _ => congrArg (cond N.joint (R 2) (R 3) z * ·) (congrArg (cond N.joint (R 3) {t} z * ·) ?_)
  have q := total N (show Disjoint ({t} : Finset (Fin n)) {y} by simp [ty])
    (show Disjoint ({t} : Finset (Fin n)) (R 2 ∪ W) by simp [ta,tw]) z
  rw [← insert_empty_eq,sum_off_insert (notMem_empty _)] at q
  simp only [off_empty,sum_singleton,insert_empty_eq,singleton_union,tcut] at q
  simp only [ycut,condEq N.joint (show t ∉ ({y} ∪ (R 2 ∪ W)) by simp [ty,ta,tw]),
    ← sum_mul,sum_cond_one _ ta _ (positive_margin N _ _),one_mul]
  exact q.symm

theorem Stage.via3 (h : Stage G R t y U W) (hg : Acyclic G) (hr : Binding R t y)
    (d : DSep G {t} W (R 2))
    (finish : H_3 n G ![R 0,R 1,R 2,W,R 3]) : H n G R := by
  let S := isolateSet R 1 (R 3 \ W)
  have eq : S = ![R 0,R 1,R 2,W,R 3 \ W] := by
    funext i
    rcases (show ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by decide) i with
      rfl|rfl|rfl|rfl|rfl <;> try rfl
    exact Finset.sdiff_sdiff_eq_self h.wb
  apply GraphCond.Pruned.base
  refine Or.inr (Or.inr (Or.inr ⟨R 3 \ W,sdiff_subset,?_,?_⟩))
  · change W_3.HoldsSets G S
    rw [eq]
    simp [W_3,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome]
    exact ⟨h.rest hg hr,.inl d⟩
  change H_3 n G (regroup ![[0],[1],[2],[3],[3,4]] S)
  rw [eq]
  have e : regroup ![[0],[1],[2],[3],[3,4]] ![R 0,R 1,R 2,W,R 3 \ W] =
      ![R 0,R 1,R 2,W,R 3] := by
    funext i
    rcases (show ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by decide) i with
      rfl|rfl|rfl|rfl|rfl <;> simp [regroup,roleUnion,union_sdiff_of_subset h.wb]
  rwa [e]

theorem Remaining.via2 (r : Remaining G R t y) (hg : Acyclic G) (hr : Binding R t y)
    (na : t ∉ ancestors G (R 2)) (p : FirstBlock G t (R 3) M)
    (finish : H_2 n G ![R 0,R 1,R 2,M,R 3 \ M,R 3]) : H n G R := by
  obtain ⟨_,_,tb,_,_,_⟩ := apart hr
  have b := p.fed.barSep hg na (fun h => tb (p.sub h))
  have d := (r.split.resolve_left (fun a => na a.1)).2.1
  have u := (p.block hg na tb d).2
  rw [union_sdiff_self_eq_union] at u
  let S := isolateSet (isolateSet R 1 ∅) (1 : Fin 2).castSucc (R 3 \ M)
  have eq : S = ![R 0,R 1,R 2,M,∅,R 3 \ M] := by
    funext i
    rcases (show ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by decide) i with
      rfl|rfl|rfl|rfl|rfl|rfl <;> try rfl
    change (R 3 \ ∅) \ (R 3 \ M) = M
    simp [Finset.sdiff_sdiff_eq_self p.sub]
  apply GraphCond.Pruned.base
  refine Or.inr (Or.inr (Or.inl ⟨∅,empty_subset _,R 3 \ M,?_,?_,?_⟩))
  · change R 3 \ M ⊆ R 3 \ ∅
    simpa using (sdiff_subset : R 3 \ M ⊆ R 3)
  · change W_2.HoldsSets G S
    rw [eq]
    simp [W_2,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome]
    exact ⟨sepEmpty _ _ _,r.firstY hg hr na p,b,u⟩
  change H_2 n G (regroup ![[0],[1],[2],[3],[5],[3,4,5]] S)
  rw [eq]
  have e : regroup ![[0],[1],[2],[3],[5],[3,4,5]] ![R 0,R 1,R 2,M,∅,R 3 \ M] =
      ![R 0,R 1,R 2,M,R 3 \ M,R 3] := by
    funext i
    rcases (show ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by decide) i with
      rfl|rfl|rfl|rfl|rfl|rfl <;> simp [regroup,roleUnion,union_sdiff_of_subset p.sub]
  rwa [e]
end

namespace Inactive.Tags
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y : Fin n} {card : Fin n → ℕ}
  {A B Z : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

-- Compare two perturbations differing only at the treatment. Their
-- intervention laws coincide. The one missing the treatment has zero
-- signed marginal, since all its terms omit a required vertex.
theorem zeroTransfer (hr : Binding R t y) {U : Finset (Fin n)} (hv : Scored G R t y U)
    (sc : Screens G y U Z) (hy : y ∉ Z)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ)
    (x : ∀ i, Fin (card i)) (H : Finset (Fin n))
    (L : (i : Fin n) → (∀ j, Fin (card j)) → Fin (card i) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w')
    (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0)
    (small : ∀ i w v, -1 ≤ L i w v)
    (th : t ∈ H)
    (zero : ∀ S : Finset (Fin n), S ≠ H → ∀ z,
      marg (fun w => g (w y) * M.joint w * ∏ i ∈ S, L i w (w i)) Z z = 0) :
    (∑ z ∈ off (insert t (R 2 ∪ R 3)) x, wt M.joint (R 2) (R 3) t x z *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) Z z /
        marg M.joint Z z)) =
      0 := by
  classical
  let D : Finset (Fin n) := {t}
  let f (w : ∀ i, Fin (card i)) (i : Fin n) := L i w (w i)
  let U := univ \ D
  let K (s : ℝ) (w : ∀ i, Fin (card i)) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : ∀ i, Fin (card i)) := M.joint w * ∏ i, K s w i
  let q (z : ∀ i, Fin (card i)) :=
    marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, f w i) Z z
  let goal : ℝ := 0
  have expn (s : ℝ) (w : ∀ i, Fin (card i)) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : ∀ i, Fin (card i)) :
      marg (fun w => g (w y) * P s w) Z z = (1-s)^H.card * q z := by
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
    let Q : Model G (fun i => Fin (card i)) := {
      cpt := fun i => if i = t then M.cpt i else N.cpt i
      local_ := by intro i; split; exact M.local_ i; exact N.local_ i
      pos := by intro i; split; exact M.pos i; exact N.pos i
      norm := by intro i; split; exact M.norm i; exact N.norm i
    }
    have inter : N.doJoint D x = Q.doJoint D x := by
      funext w
      unfold Model.doJoint
      split
      · exact prod_congr rfl (fun i hi => by
          have it : i ≠ t := by simpa [D] using (mem_sdiff.mp hi).2
          simp [Q,it])
      rfl
    have jnt (w) : Q.joint w = M.joint w * ∏ i ∈ U, K s w i := by
      have h : Q.joint w = M.joint w * ∏ i, if i = t then (1:ℝ) else K s w i := by
        unfold Model.joint
        rw [← prod_mul_distrib]
        exact prod_congr rfl (fun i _ => by by_cases it : i = t <;> simp [Q,N,it,K,f])
      rw [h,← prod_erase_mul _ _ (mem_univ t)]
      simp [U,D,erase_eq,prod_ite]
      left
      apply prod_congr _ (fun _ _ => rfl)
      ext i
      simp
    rw [inter,← wvalid hr hv sc hy Q g x]
    simp only [goal,mul_zero]
    apply sum_eq_zero
    intro z _
    suffices marg (fun w => g (w y) * Q.joint w) Z z = 0 by rw [this,zero_div,mul_zero]
    simp only [jnt,expn,marg,mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun J hJ => ?_
    have ne : J ≠ H := fun eq =>
      (mem_sdiff.mp (mem_powerset.mp hJ (eq.symm ▸ th : t ∈ J))).2 (mem_singleton_self _)
    have h := congrArg ((1-s)^J.card * ·) (zero J ne z)
    simp only [marg,mul_sum,mul_zero] at h
    rw [← h]
    apply sum_congr rfl
    intro w _
    change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
    ring
  let a := R 2
  let b := R 3
  let u (z : ∀ i, Fin (card i)) := Function.update z t (x t)
  let numer (z : ∀ i, Fin (card i)) (s : ℝ) :=
    ((marg (P s) (a ∪ b) z * marg (P s) (b ∪ {t}) (u z)) * marg (P s) ({t} ∪ a) z) * q z
  let denom (z : ∀ i, Fin (card i)) (s : ℝ) :=
    ((marg (P s) b z * marg (P s) {t} (u z)) * marg (P s) a z) * marg (P s) Z z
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
      numer z s / denom z s = wt (P s) a b t x z * (q z / marg (P s) Z z) := by
    simp only [numer,denom,u,wt,cond,div_mul_div_comm]
  have h : ∑ z ∈ off (insert t (a ∪ b)) x, numer z 1 / denom z 1 = goal := by
    apply interpolate_sum _ numer denom (fun _ => goal)
      (fun z => pol_mul (pol_mul (pol_mul (pol _ _) (pol _ _)) (pol _ _)) ⟨0,deg_const _ _⟩)
      (fun z => pol_mul (pol_mul (pol_mul (pol _ _) (pol _ _)) (pol _ _)) (pol _ _))
      ⟨0,deg_const 0 _⟩ _ zero_lt_one le_rfl
    · intro s hs hs'
      obtain ⟨N,e,he⟩ := ex s hs hs'.le
      have eq := wvalid hr hv sc hy N g x
      rw [he,e] at eq
      apply mul_left_cancel₀ (pow_pos (sub_pos.mpr hs') H.card).ne'
      rw [← eq,mul_sum]
      apply sum_congr rfl
      intro z _
      rw [frac,signed]
      ring
    · intro z s hs hs'
      obtain ⟨N,e,_⟩ := ex s hs hs'
      unfold denom
      rw [← e]

      exact mul_pos (mul_pos (mul_pos (positive_margin _ _ _) (positive_margin _ _ _))
        (positive_margin _ _ _)) (positive_margin _ _ _)
  have ep : P 1 = M.joint := by funext w; simp [P,K]
  simp only [frac,ep] at h
  exact h
theorem zeroIdentity (hG : Acyclic G) (hr : Binding R t y)
    {U : Finset (Fin n)} (hv : Scored G R t y U)
    (sc : Screens G y U Z) (hy : y ∉ Z)
    (N : Group3 G Z t y) (th : t ∈ N.H) 
    (M : Model G (fun _ => Fin m)) (x : Fin n → Fin m)
    (K : Fin n → (Fin n → Fin m) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (bound : ∀ i w, |K i w| ≤ 1)
    (norm : ∀ i ∈ N.H, i ∈ Z → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0) :

    (∑ z ∈ off (insert t (R 2 ∪ R 3)) x, wt M.joint (R 2) (R 3) t x z *
      (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w) Z z /
        marg M.joint Z z)) =
      0 := by
  classical
  obtain ⟨_,ta,_,_,ya,ab⟩ := apart hr
  let z : Scene n m := fun i => paint n m (x i,fun _ => false)
  have zx : core ∘ z = x := by funext i; simp [core,z]
  let L (i : Fin n) (w : Scene n m) (v : Colors n m) := flag3 N K i (Function.update w i v)
  let g (v : Colors n m) := tint v y
  have ll : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w' := by
    intro i w w' h
    funext v
    apply flag3_local N loc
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
      marg (fun w => g (w y) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) Z v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]
    apply flag3_zero hG hy N K S ne
    · intro i hi _ j w hw
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ j w
    exact prod_congr rfl (fun a _ => inv i j w a)
  have e := zeroTransfer hr hv sc hy (wide M) g z N.H L ll (flag3_norm hG N M K norm)
    (fun i w v => flag3_bound N bound i _) th zero
  let k (w : Fin n → Fin m) := ∏ i ∈ N.H, K i w
  have e' (P : Scene n m → ℝ) (w : Scene n m) :
      g (w y) * P w * ∏ i ∈ N.H, L i w (w i) = P w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,mul_assoc]
    rw [mul_left_comm,flag3_all]
  have ratio (u : Scene n m) :
      marg (fun w => (wide M).joint w * k (core ∘ w)) Z u / marg (wide M).joint Z u =
        marg (fun w => M.joint w * k w) Z (core ∘ u) / marg M.joint Z (core ∘ u) := by
    have h := wide_marg M Z u (fun _ => 1)
    simp only [mul_one] at h
    rw [wide_marg,h]
    apply mul_div_mul_left
    intro hz
    rw [hz,zero_mul] at h
    exact (positive_margin _ _ _).ne' h
  simp only [e',ratio] at e
  rw [projected_adjust M z ta (apart hr).2.2.1 ab (fun v => marg (fun w => M.joint w * k w) Z v /
    marg M.joint Z v),zx] at e
  exact e

theorem zeroSilent (hG : Acyclic G) (hr : Binding R t y)
    {U : Finset (Fin n)} (hv : Scored G R t y U)
    (sc : Screens G y U Z) (hy : y ∉ Z)
    (N : Group3 G Z t y)
    (th : t ∈ N.H) :
    ∃ a ∈ N.H ∩ Z, Silent G N.H Z (R 2) (R 3) t a := by
  by_contra! hn
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  let L := left3 (G := G) N.H Z (R 2) (R 3) t
  let J := rhsV (G := G) N.H {t}
  have work (S : Finset (Fin n)) (hs : S ⊆ N.H ∩ Z) :
      ∃ Q : Test G, L Q ≠ 0 ∧ ∀ a ∈ S, Center Q a := by
    induction S using Finset.induction_on with
    | empty =>
      let P : Test G := ⟨2,Binary.fair G,fun _ => 0,fun _ _ => 1,by intros; rfl,by intros; simp⟩
      refine ⟨P,?_,by simp⟩
      have h (x : Vec n 2) : marg P.M.joint Z x / marg P.M.joint Z x = 1 :=
        div_self (positive_margin _ _ _).ne'
      simp only [L,left3,show ∀ i w, P.K i w = 1 from fun _ _ => rfl,prod_const_one,mul_one,h,
        wt_sum P.M ta tb ab]
      exact one_ne_zero
    | @insert a S _ ih =>
      obtain ⟨ha,hS⟩ := insert_subset_iff.mp hs
      obtain ⟨Q,hQ,cQ⟩ := ih hS
      obtain ⟨U,hu⟩ := not_forall.mp (hn a ha)
      obtain ⟨cu,nu⟩ := not_imp.mp hu
      refine ⟨pairTest U Q,?_,?_⟩
      · unfold L; rw [pair3]; exact mul_ne_zero nu hQ
      intro i hi
      apply pair_center
      rcases mem_insert.mp hi with rfl | hi
      · exact Or.inl cu
      exact Or.inr (cQ _ hi)
  obtain ⟨Q,nq,cq⟩ := work _ Subset.rfl
  exact nq (zeroIdentity hG hr hv sc hy N th Q.M Q.x Q.K Q.loc Q.bd
    (fun i hi ha => cq i (mem_inter.mpr ⟨hi,ha⟩)))
end
end Inactive.Tags

namespace Inactive.Tags
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y : Fin n}
  {A B Z : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
theorem liveGroup (ta : t ∈ ancestors G A) (ty : ¬ DSep G {t} {y} A) (hy : y ∉ A) (red : ∀ a ∈ A, ¬ DSep G {y} {a} (A \ {a})) :
    ∃ N : Group3 G A t y, (∀ a ∈ A, ∃ c ∈ N.H, a ∈ insert c (G c)) ∧
      t ∈ N.H := by
  classical
  let U := ancestors G (insert y A)
  let L (v : Fin n) := ∀ P : Fin n → Prop, P y →
    (∀ c ∈ U, ∀ j ∈ G c, j ∉ A → (P j ↔ P c)) → P v
  let H := univ.filter L
  have mem (v) : v ∈ H ↔ L v := by simp [H]
  have ym : y ∈ H := (mem _).mpr fun _ h _ => h
  have sub : H ⊆ U := by
    intro i hi
    refine (mem _).mp hi (fun i => i ∈ U) (ancSelf _ _ (mem_insert_self _ _)) ?_
    exact fun _ hc _ e _ => iff_of_true (paClosed _ _ hc e) hc
  have edge {c j} (hu : c ∈ U) (e : j ∈ G c) (nj : j ∉ A) : j ∈ H ↔ c ∈ H := by
    rw [mem,mem]
    exact ⟨fun l P hy h => (h c hu j e nj).mp (l P hy h),
      fun l P hy h => (h c hu j e nj).mpr (l P hy h)⟩
  let E := (univ : Finset (Fin n × Fin n)).filter fun e =>
    e.2 ∈ H ∧ e.1 ∉ A ∧ e.1 ∈ G e.2
  have em (i j) : (i,j) ∈ E ↔ j ∈ H ∧ i ∉ A ∧ i ∈ G j := by simp [E]

  have yA := hy
  have out (i) (hi : i ∈ H) (ni : i ∉ A) (ny : i ≠ y) : ∃ j, (i,j) ∈ E := by
    obtain ⟨d,hd,q⟩ := anc_iff_reaches.mp (sub hi)
    rcases q.cases_head with rfl | ⟨j,e,r⟩
    · exact ((mem_insert.mp hd).elim ny ni).elim
    have uj := anc_iff_reaches.mpr ⟨d,hd,r⟩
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
  let N : Group3 G A t y := {
    H := H, E := E, start := ym, exit := out, connected := conn
    edge := by
      rintro ⟨i,j⟩ he
      obtain ⟨hj,ni,e⟩ := (em _ _).mp he
      exact ⟨(edge (sub hj) e ni).mpr hj,hj,ni,e⟩
  }

  have cover (a) (ha : a ∈ A) (bad : ¬ DSep G {y} {a} (A \ {a})) :
      ∃ c ∈ N.H, a ∈ insert c (G c) := by
    by_contra hn
    apply bad
    have hu : {y} ∪ {a} ∪ (A \ {a}) = insert y A := by
      rw [union_assoc, ← insert_eq, ← insert_eq, ← erase_eq, insert_erase ha]
    apply sep_coloring (fun i => i ∈ H ∧ i ∉ A)
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      exact ⟨ym,yA⟩
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      exact fun h => h.2 ha
    rw [hu]
    intro c hc i hi ni j hj nj
    have prop (k) (hk : k ∈ insert c (G c)) (nk : k ∉ A \ {a}) :
        (k ∈ H ∧ k ∉ A) ↔ c ∈ H := by
      have ne (h : c ∈ H) : k ∉ A := by
        intro m
        have e : k = a := by_contra fun h => nk (mem_sdiff.mpr ⟨m,by simp [h]⟩)
        exact hn ⟨c,h,e ▸ hk⟩
      rcases mem_insert.mp hk with rfl|e
      · exact ⟨And.left,fun h => ⟨h,ne h⟩⟩
      exact ⟨fun h => (edge hc e h.2).mp h.1,fun h => ⟨(edge hc e (ne h)).mpr h,ne h⟩⟩
    exact (prop i hi ni).trans (prop j hj nj).symm

  refine ⟨N,fun a ha => cover a ha (red _ ha),?_⟩
  by_contra nh
  apply ty
  apply DSep.symm
  apply sep_coloring (fun i => i ∈ H ∧ i ∉ A)
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact ⟨ym,yA⟩
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact fun h => nh h.1
  intro c hc i hi ni j hj nj
  have m : c ∈ U := by
    obtain ⟨k,hk,q⟩ := anc_iff_reaches.mp hc
    apply Marginal.ancAlong q
    rcases mem_union.mp hk with h|h
    · rcases mem_union.mp h with h|h
      · rw [mem_singleton.mp h]; exact sub ym
      rw [mem_singleton.mp h]; exact Marginal.ancMono (subset_insert y _) ta
    exact ancSelf _ _ (mem_insert_of_mem h)
  have u (k) (hk : k ∈ insert c (G c)) (nk : k ∉ A) : (k ∈ H ∧ k ∉ A) ↔ c ∈ H := by
    rw [and_iff_left nk]
    rcases mem_insert.mp hk with rfl|e
    · rfl
    exact edge m e nk
  exact (u _ hi ni).trans (u _ hj nj).symm

theorem liveStable (hg : Acyclic G) (hr : Binding R t y) (hv : Scored G R t y Z)
    (hy : y ∉ Z) (sub : Z ⊆ R 2 ∪ R 3)
    (ta : t ∈ ancestors G Z) (ty : ¬ DSep G {t} {y} Z)
    (red : ∀ i ∈ Z, ¬ DSep G {y} {i} (Z \ {i})) :
    ∃ a ∈ Z, a ∉ ancestors G (Z.erase a) ∧ Stable G (R 2) (R 3) Z t a := by
  obtain ⟨_,rt,rb,_,_,ab⟩ := apart hr
  obtain ⟨N,cov,th⟩ := liveGroup ta ty hy red
  obtain ⟨a,ha,mu⟩ := zeroSilent hg hr hv (fun _ _ _ => rfl) hy N th
  obtain ⟨aj,az⟩ := mem_inter.mp ha
  refine ⟨a,az,?_,silent_stable hg cov aj az (sub.trans (subset_insert _ _)) mu⟩
  intro h
  obtain ⟨i,hi,q⟩ := anc_iff_reaches.mp h
  exact mu.noPath hg rt rb ab aj az cov (mem_of_mem_erase hi) (ne_of_mem_erase hi)
    (.inl ⟨sub az,sub (mem_of_mem_erase hi)⟩) q
end
end Inactive.Tags

namespace Inactive.Tags
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y a : Fin n} {A B W : Finset (Fin n)}

theorem cellLess (M : Net G m) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (wb : W ⊆ B) (x : Vec n m) :
    cell M A B (A ∪ W) t (x t) x =
      smooth M A B W t x * marg M.joint (A ∪ W) x := by
  have e : insert t (A ∪ B) \ (A ∪ W) = insert t (B \ W) := by
    ext i
    by_cases it : i = t
    · simp [it,ta,tb,show t ∉ W from fun h => tb (wb h)]
    by_cases ib : i ∈ B
    · simp [it,ib,disjoint_right.mp ab ib]
    simp [it,ib]; tauto
  have nt : t ∉ B \ W := by simp [tb]
  have d : Disjoint (B \ W) (A ∪ W) :=
    disjoint_union_right.mpr ⟨ab.symm.mono_left sdiff_subset,sdiff_disjoint⟩
  rw [cell,e,sum_off_insert nt,smooth,sum_mul]
  refine sum_congr rfl fun z hz => ?_
  have tz := off_eq hz t nt
  simp only [condEq M.joint (show t ∉ A ∪ B by simp [ta,tb]),Function.update_idem,
    ← tz,Function.update_eq_self,← mul_sum,sum_cond_one _ ta _ (positive_margin M _ _),mul_one]
  rw [← marg_congr M.joint _ (fixed_off d hz),mul_right_comm _ (cond _ _ _ _),
    cond,cond,union_left_comm,sdiff_union_of_subset wb,
    div_mul_cancel₀ _ (massPos _ _ _),cond,union_comm B {t}]
  ring

theorem Stable.less (st : Stable G A B (A ∪ W) t a)
    (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (wb : W ⊆ B) (ha : a ∈ A ∪ W) (nd : a ∉ ancestors G ((A ∪ W).erase a))
    (M : Net G m) (x z : Vec n m) (h : ∀ i, i ≠ a → z i = x i) :
    smooth M A B W t x = smooth M A B W t z := by
  have q := st m M (x t) x z h
  have no (x : Vec n m) :
      marg (M.doJoint {a} x) (A ∪ W) x =
      marg M.joint ((A ∪ W).erase a) x := by
    rw [← marg_no_source hg M nd,← sum_marg_insert _ (notMem_erase _ _) x,
      insert_erase ha,sum_eq_single (x a)]
    · rw [Function.update_eq_self]
    · intro i _ hi
      apply sum_eq_zero
      intro w hw
      have e := (mem_agree.mp (by simpa only [agree] using hw : w ∈ agree (A ∪ W) (Function.update x a i))) a ha
      rw [Function.update_self] at e
      simp [Model.doJoint,e,hi]
    · simp
  have tz := h t (ne_of_mem_of_not_mem ha (by
    simp [ta,show t ∉ W from fun h => tb (wb h)])).symm
  have eq (x : Vec n m) :
      ratio M A B (A ∪ W) t a (x t) x =
      smooth M A B W t x * marg M.joint ((A ∪ W).erase a) x := by
    rw [ratio,cellLess M ta tb ab wb,no,mul_assoc,mul_div_cancel₀ _ (massPos _ _ _)]
  rw [eq,← tz,eq,marg_congr M.joint ((A ∪ W).erase a) (z := z) (z' := x)
    (fun i hi => h i (ne_of_mem_erase hi))] at q
  exact mul_right_cancel₀ (massPos _ _ _) q
end
end Inactive.Tags

namespace Overlap
open Inactive.Tags
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {t y a : Fin n}
  {A B V W : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)} {card : Fin n → ℕ}

def integral (N : Model G (fun i => Fin (card i))) (t y : Fin n) (V B : Finset (Fin n))
    (x : ∀ i, Fin (card i)) : ℝ :=
  ∑ z ∈ off (V ∪ B) x, marg N.joint (V ∪ B) z *
      cond N.joint {t} B z * cond N.joint {y} V z

def Valid (G : Graph (Fin n)) (t y : Fin n) (V B : Finset (Fin n)) : Prop :=
  ∀ (card : Fin n → ℕ) (N : Model G (fun i => Fin (card i))) x,
    integral N t y V B x = marg N.joint {t} x * N.effect t y x

theorem score (hr : Binding R t y) (sub : V ∪ R 3 = R 2 ∪ R 3) (tv : t ∉ V) :
    Valid G t y V (R 3) ↔ Scored G R t y V := by
  obtain ⟨ty,ta,tb,_,_,_⟩ := apart hr
  suffices ∀ (card : Fin n → ℕ) (N : Model G (fun i => Fin (card i))) x,
      integral N t y V (R 3) x = marg N.joint {t} x *
        (∑ z ∈ off (insert t (R 2 ∪ R 3)) x, wt N.joint (R 2) (R 3) t x z *
         cond N.joint {y} V z) by
    exact ⟨fun h c N x => mul_left_cancel₀ (positive_margin N _ _).ne'
      ((this c N x).symm.trans (h c N x)),fun h c N x => by rw [this,h c N x]⟩
  intro c N x
  rw [integral,sub,flat _ ta tb,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  simp only [condEq N.joint (show t ∉ ({y} ∪ V) by simp [ty,tv]),← sum_mul,
    sum_cond_one _ ta _ (positive_margin N _ _),one_mul]
  have tx : marg N.joint {t} x = marg N.joint {t} z :=
    (marg_congr _ _ (fixed_off (disjoint_singleton_right.mpr (by simp [ta,tb])) hz)).symm
  unfold cond
  rw [tx,union_comm (R 3) {t},
    mul_left_comm (marg _ _ _),← mul_assoc (marg _ {t} z),mul_div_cancel₀ _ (positive_margin N _ _).ne']
  ring

theorem Valid.scored (v : Valid G t y V B) (ty : t ≠ y) (tv : t ∉ V) (yv : y ∉ V)
    (tb : t ∉ B) (yb : y ∉ B) :
    ∃ S : Fin 4 → Finset (Fin n), Binding S t y ∧ S 2 = V \ B ∧ S 3 = B ∧ Scored G S t y V := by
  let S : Fin 4 → Finset (Fin n) := ![{t},{y},V \ B,B]
  have h : Binding S t y := by
    refine ⟨rfl,rfl,?_⟩
    intro i j e
    have f : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases f i with rfl|rfl|rfl|rfl <;> rcases f j with rfl|rfl|rfl|rfl <;>
      simp [S,ty,ty.symm,tv,yv,tb,yb,sdiff_disjoint,disjoint_sdiff] at e ⊢
  refine ⟨S,h,rfl,rfl,(score h ?_ tv).mp v⟩
  exact sdiff_union_self_eq_union.symm

theorem Valid.trimT (v : Valid G t y V B) (hg : Acyclic G) (ha : a ∈ V)
    (e : a ∈ B → DSep G {t} {a} (B \ {a})) : Valid G t y V (B \ {a}) := by
  by_cases h : a ∈ B
  · intro c N x
    have d := markov hg N (e h)
    rw [singleton_union,← erase_eq,insert_erase h] at d
    have u : V ∪ (B \ {a}) = V ∪ B := by
      ext i; by_cases eq : i = a <;> simp [eq,ha]
    rw [← v c N x,integral,integral,u]
    exact sum_congr rfl fun z _ => by rw [d,erase_eq]
  rwa [← erase_eq,erase_eq_of_notMem h]

theorem Valid.trimRead (v : Valid G t y V B) (hg : Acyclic G) (ha : a ∈ V)
    (yb : y ∉ V) (ta : a ≠ t) (ab : a ∉ B)
    (d : DSep G {y} {a} (V \ {a}) ∨ DSep G B {a} (V \ {a})) :
    Valid G t y (V \ {a}) B := by
  intro c N x
  let U := V \ {a}
  have au : a ∉ U := by simp [U]
  have vu : insert a U = V := by rw [show U = V.erase a by rw [erase_eq],insert_erase ha]
  have av : a ∉ U ∪ B := by simp [au,ab]
  change integral N t y U B x = _
  rw [← v c N x,integral,integral,← vu,insert_union,sum_off_insert av]
  refine sum_congr rfl fun z _ => ?_
  change marg N.joint (U ∪ B) z * _ * cond _ _ U _ = _
  have cte := condEq N.joint (show a ∉ ({t} ∪ B) by simp [ta,ab])
  rcases d with h|h
  · have q := markov hg N h
    rw [singleton_union] at q
    simp only [q,cte,U,condEq N.joint (show a ∉ ({y} ∪ (V \ {a})) by
      simp [ne_of_mem_of_not_mem ha yb]),← sum_mul]
    exact congrArg (fun m => m * cond N.joint {t} B z * cond N.joint {y} U z) (sum_marg_insert N.joint av z).symm
  have f := markov hg N h
  rw [singleton_union] at f
  have step (i : Fin (c a)) :
      marg N.joint (insert a (U ∪ B)) (Function.update z a i) =
      marg N.joint (U ∪ B) z * cond N.joint {a} U (Function.update z a i) := by
    have q := f (Function.update z a i)
    change cond N.joint B (insert a U) _ = cond N.joint B U _ at q
    rw [condEq N.joint (show a ∉ B ∪ U by simp [au,ab]),cond,cond,union_insert,union_comm B U,
      div_eq_div_iff (positive_margin N _ _).ne' (positive_margin N _ _).ne'] at q
    rw [cond,singleton_union,← mul_div_assoc,← q,marg_congr N.joint U (z := Function.update z a i) (z' := z) (fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj au) _ _)]
    exact (mul_div_cancel_right₀ _ (positive_margin N _ _).ne').symm
  have total' := total N (show Disjoint ({a} : Finset (Fin n)) {y} by
    simp [ne_of_mem_of_not_mem ha yb]) (show Disjoint ({a} : Finset (Fin n)) U by simp [au]) z
  rw [← insert_empty_eq,sum_off_insert (notMem_empty _)] at total'
  simp only [off_empty,sum_singleton,insert_empty_eq,singleton_union] at total'
  rw [← total',mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [step,cte]
  ring

end
end Overlap

namespace Overlap
open Inactive.Tags
section
variable {n : ℕ} {G : Graph (Fin n)} {t y a : Fin n}
  {A B V W : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

theorem Valid.short (v : Valid G t y V B) (hg : Acyclic G) (tv : t ∉ V)
    (tb : t ∉ B) (yb : y ∉ B) (s : DSep G {t} (V \ B) B) :
    SetFormula.ValidAll G (Short.F.bindSets ![{t},{y},V]) t y := by
  intro c N x
  have p := v c N x
  have q := markov hg N s
  rw [sdiff_union_self_eq_union] at q
  have d := disjoint_union_right.mpr
    ⟨disjoint_singleton_right.mpr (show y ∉ B \ V by simp [yb]),
      (sdiff_disjoint : Disjoint (B \ V) V)⟩
  have dt : Disjoint (V ∪ B) {t} := by simp [tv,tb]
  have e : V ∪ B = (B \ V) ∪ V := by rw [sdiff_union_self_eq_union,union_comm]
  have f : V ∪ B = V ∪ (B \ V) := by rw [union_sdiff_self_eq_union]
  have j (z) : marg N.joint (V ∪ B) z * cond N.joint {t} B z =
      marg N.joint ((B \ V) ∪ (V ∪ {t})) z := by
    rw [← q,cond,mul_div_cancel₀ _ (positive_margin N _ _).ne',← union_assoc (B \ V),← e,union_comm]
  unfold integral at p
  simp only [j] at p
  rw [f] at p
  rw [splitSum sdiff_disjoint.symm] at p
  simp only [Short.F,Formula.bindSets,SetFormula.eval_sum,SetFormula.eval_mul,SetFormula.eval_prob,
    singleton_biUnion,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_fin_one]
  apply mul_left_cancel₀ (positive_margin N {t} x).ne'
  rw [← p,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have fix (u) (hu : u ∈ off (B \ V) z) : cond N.joint {y} V u = cond N.joint {y} V z :=
    cond_congr _ _ _ (fixed_off d hu)
  rw [sum_congr rfl (fun u hu => congrArg (marg N.joint ((B \ V) ∪ (V ∪ {t})) u * ·)
    (fix u hu)),← sum_mul,← mul_assoc,cond,
    marg_congr N.joint {t} (z := z) (z' := x)
      (fixed_off (disjoint_singleton_right.mpr tv) hz),
    mul_div_cancel₀ _ (positive_margin N _ _).ne',
    sumMargSet N.joint (disjoint_union_right.mpr
      ⟨sdiff_disjoint,disjoint_singleton_right.mpr (by simp [tb])⟩)]
  rfl

theorem Valid.live (v : Valid G t y V B) (hg : Acyclic G)
    (ty : t ≠ y) (tv : t ∉ V) (yv : y ∉ V) (tb : t ∉ B) (yb : y ∉ B)
    (p : t ∈ ancestors G V) (u : ¬ DSep G {t} {y} V) :
    ¬ DSep G {t} (V \ B) B := by
  intro d
  have h : Binding ![{t},{y},V] t y := by
    refine ⟨rfl,rfl,?_⟩
    intro i j ne
    have f : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases f i with rfl|rfl|rfl <;> rcases f j with rfl|rfl|rfl <;>
      simp [ty,ty.symm,tv,yv] at ne ⊢
  exact Short.noBridge h (v.short hg tv tb yb d) p u
end
end Overlap

namespace Overlap
open Inactive.Tags
section
variable {n : ℕ} {G : Graph (Fin n)} {t y a : Fin n}
  {A B V W : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

def Reads (G : Graph (Fin n)) (t : Fin n) (V B : Finset (Fin n)) : Prop :=
  ∀ i ∈ B, i ∉ V → ¬ DSep G {t} {i} (B \ {i})

theorem Reads.trim (r : Reads G t V B) (hg : Acyclic G) (tb : t ∉ B)
    (ha : a ∈ V) (s : a ∈ B → DSep G {t} {a} (B \ {a})) :
    Reads G t (V \ {a}) (B \ {a}) := by
  intro i hi no d
  obtain ⟨ib,ia⟩ := mem_sdiff.mp hi
  apply r i ib (fun p => no (mem_sdiff.mpr ⟨p,ia⟩))
  by_cases h : a ∈ B
  · have q := s h
    rw [← erase_eq (s := B) (a := a)] at d q
    have e : insert i (B.erase a \ {i}) = B.erase a := by
      rw [← erase_eq,insert_erase (by rwa [erase_eq])]
    rw [← e] at q
    have k := extraCond hg ia (by simp) (ne_of_mem_of_not_mem ib tb) q d
    rw [show {a} ∪ (B.erase a \ {i}) = B \ {i} by
      ext j; by_cases p : j = a <;> simp [p,h,show a ≠ i from (ne_of_mem_of_not_mem
        (mem_singleton_self a) ia)]] at k
    exact k
  rwa [← erase_eq (s := B) (a := a),erase_eq_of_notMem h] at d

theorem Valid.indifferent (v : Valid G t y V B) (hg : Acyclic G)
    (ty : t ≠ y) (tv : t ∉ V) (yv : y ∉ V) (tb : t ∉ B) (yb : y ∉ B)
    (p : t ∈ ancestors G V) (u : ¬ DSep G {t} {y} V) (r : Reads G t V B)
    (red : ∀ i ∈ V, ¬ DSep G {y} {i} (V \ {i})) :
    ∃ a ∈ V, DSep G (B \ V) {a} (V \ {a}) ∧ (a ∈ B → DSep G {t} {a} (B \ {a})) := by
  obtain ⟨S,hs,sa,sb,w⟩ := v.scored ty tv yv tb yb
  have sub : V ⊆ S 2 ∪ S 3 := by rw [sa,sb,sdiff_union_self_eq_union]; exact subset_union_left
  obtain ⟨a,ha,nd,st⟩ := liveStable hg hs w yv sub p u red
  rw [sa,sb] at st
  let W := B ∩ V
  have wb : W ⊆ B := inter_subset_left
  have eq : V \ B ∪ W = V := by
    ext i; by_cases h : i ∈ B <;> simp [W,h]
  have dw : B \ W = B \ V := by ext i; by_cases h : i ∈ B <;> simp [W,h]
  have both (i) (hi : i ∈ B) (out : i ∉ W) :
      ¬ DSep G {t} {i} (B \ {i}) ∧ ¬ DSep G (V \ B) {i} (B \ {i}) := by
    have l := r i hi (fun x => out (mem_inter.mpr ⟨hi,x⟩))
    refine ⟨l,fun d => v.live hg ty tv yv tb yb p u (separated_through hi
      (Marginal.ancMono ?_ p) d l).symm⟩
    rw [sdiff_union_self_eq_union]
    exact subset_union_left
  have an : a ∉ B \ W := by rw [dw]; simp [ha]
  have nt := ne_of_mem_of_not_mem ha tv
  have tv' : t ∉ V \ B := by simp [tv]
  have q : Stable G (V \ B) B ((V \ B) ∪ W) t a := by rwa [eq]
  obtain ⟨d,h⟩ := detect_hidden hg tv' tb sdiff_disjoint wb both an nt
    (fun _ => q.less hg tv' tb sdiff_disjoint wb (by rwa [eq]) (by rwa [eq]))
  rw [eq,dw] at d
  exact ⟨a,ha,vary_sep hg sdiff_disjoint.symm ha (d 2),h⟩

theorem lose (hg : Acyclic G) (h : DSep G (B \ V) {a} (V \ {a})) :
    DSep G (B \ {a}) {a} (V \ {a}) := by
  apply sepOne hg
  intro i hi j hj
  obtain rfl := mem_singleton.mp hj
  by_cases m : i ∈ V
  · exact (sepInside _ _ (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨m,(mem_sdiff.mp hi).2⟩))).symm
  exact (restrictSep h.symm (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨sdiff_subset hi,m⟩))
    Subset.rfl subset_union_right).symm

end
end Overlap

namespace Overlap
open Inactive.Tags
section
variable {n : ℕ} {G : Graph (Fin n)} {t y a : Fin n}
  {A B V W : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

theorem Valid.upstream (v : Valid G t y V B) (hg : Acyclic G)
    (ty : t ≠ y) (tv : t ∉ V) (yv : y ∉ V) (tb : t ∉ B) (yb : y ∉ B)
    (p : t ∈ ancestors G V) (u : ¬ DSep G {t} {y} V) (r : Reads G t V B)
    (l : ¬ DSep G {t} (B \ V) V) : False := by
  induction V using Finset.strongInduction generalizing B with
  | H V ih =>
    have step : ∃ a ∈ V, DSep G {y} {a} (V \ {a}) ∨
        DSep G (B \ V) {a} (V \ {a}) ∧ (a ∈ B → DSep G {t} {a} (B \ {a})) := by
      by_cases w : ∃ a ∈ V, DSep G {y} {a} (V \ {a})
      · obtain ⟨a,ha,d⟩ := w
        exact ⟨a,ha,.inl d⟩
      obtain ⟨a,ha,d⟩ := v.indifferent hg ty tv yv tb yb p u r (fun i hi h => w ⟨i,hi,h⟩)
      exact ⟨a,ha,.inr d⟩
    obtain ⟨a,ha,h⟩ := step
    have d : DSep G {t} {a} (V \ {a}) := by
      by_contra e
      rcases h with d|⟨d,_⟩
      · exact u (separated_through ha (Marginal.ancMono subset_union_right p) d e).symm
      exact l (separated_through ha (Marginal.ancMono subset_union_right p) d e).symm
    have pa : t ∈ ancestors G (V \ {a}) := by
      by_contra np
      obtain ⟨i,hi,q⟩ := anc_iff_reaches.mp p
      by_cases e : i = a
      · subst i
        exact not_sep_reach q np (by simp) d
      exact np (anc_iff_reaches.mpr ⟨i,mem_sdiff.mpr ⟨hi,by simp [e]⟩,q⟩)
    have less : V \ {a} ⊂ V := by rw [← erase_eq]; exact erase_ssubset ha
    have cont (D : Finset (Fin n)) (sub : D ⊆ B) (big : B \ V ⊆ D)
        (v' : Valid G t y (V \ {a}) D) (r' : Reads G t (V \ {a}) D) : False := by
      apply ih _ less v' (fun h => tv (sdiff_subset h)) (fun h => yv (sdiff_subset h))
        (fun h => tb (sub h)) (fun h => yb (sub h)) pa (keepLink hg ha u d) r'
      intro no
      apply keepLink hg ha l d
      exact restrictSep no (fun i hi => mem_sdiff.mpr ⟨big hi,fun h => (mem_sdiff.mp hi).2 (sdiff_subset h)⟩)
        Subset.rfl subset_union_right
    by_cases s : a ∈ B → DSep G {t} {a} (B \ {a})
    · apply cont (B \ {a}) sdiff_subset (sdiff_subset_sdiff Subset.rfl (singleton_subset_iff.mpr ha))
        _ (r.trim hg tb ha s)
      exact (v.trimT hg ha s).trimRead hg ha yv (ne_of_mem_of_not_mem ha tv) (by simp)
        (h.imp_right fun q => lose hg q.1)
    have z := h.resolve_right (fun q => s q.2)
    have ab := (not_imp.mp s).1
    apply cont B Subset.rfl sdiff_subset
    · intro c N x
      have eq := markov hg N z
      rw [singleton_union,← erase_eq,insert_erase ha,erase_eq] at eq
      have k : (V \ {a}) ∪ B = V ∪ B := by
        ext i; by_cases e : i = a <;> simp [e,ab]
      rw [← v c N x,integral,integral,k]
      exact sum_congr rfl fun w _ => by rw [eq]
    intro i hi w
    by_cases e : i = a
    · subst i
      exact (not_imp.mp s).2
    exact r _ hi (fun m => w (mem_sdiff.mpr ⟨m,by simp [e]⟩))

end
end Overlap

section
open Inactive.Tags
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n} {R : Fin 4 → Finset (Fin n)}

theorem Remaining.pre (r : Remaining G R t y) (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    t ∉ ancestors G (R 2) := by
  intro p
  obtain ⟨U,W,h,q⟩ := r.stage hg hr
  have d := q.resolve_right (fun a => a.1 p)
  have g := h.rest hg hr
  have s := scoredLess hg hr hv h.wb g d
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have w := h.wb
  have eq : R 2 ∪ W ∪ R 3 = R 2 ∪ R 3 := by rw [union_assoc,union_eq_right.mpr w]
  have tv : t ∉ R 2 ∪ W := by simp [ta,show t ∉ W from fun e => tb (w e)]
  have yv : y ∉ R 2 ∪ W := by simp [ya,show y ∉ W from fun e => yb (w e)]
  have cut : R 3 \ (R 2 ∪ W) = R 3 \ W := by
    ext i
    by_cases m : i ∈ R 3
    · simp [m,disjoint_right.mp ab m]
    simp [m]
  have stack : R 3 \ W ∪ (R 2 ∪ W) = R 2 ∪ R 3 := by
    rw [union_left_comm,sdiff_union_of_subset w]
  refine ((Overlap.score hr eq tv).mpr s).upstream hg ty tv yv tb yb
    (Marginal.ancMono subset_union_left p) ?_ ?_ ?_
  · intro bad
    apply r.ty
    have j := extraCond hg (show t ∉ R 3 \ W by simp [tb]) tv ty g bad.symm
    rw [stack] at j
    exact j.symm
  · exact fun i hi h' => (h.right i hi (fun e => h' (mem_union_right _ e))).1
  rw [cut]
  intro bad
  apply r.tb
  apply sepOne hg
  intro i hi j hj
  obtain rfl := mem_singleton.mp hi
  apply Front.byCond hg
  intro M
  have m := markov hg M bad
  rw [stack] at m
  have b := markov hg M d
  rw [union_comm] at b
  exact Conditional.nested M (by simp [ta,tb] : i ∉ R 2 ∪ R 3) (subset_insert j _)
    (insert_subset (mem_union_right _ hj) subset_union_left) (fun x => (m x).trans (b x)) _
end

section
open Inactive.Tags
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n} {R : Fin 4 → Finset (Fin n)}
    {M B A E : Finset (Fin n)}

theorem Fed.screenMore (f : Fed G t B) (ab : Disjoint A B) (tb : t ∉ B)
    (np : t ∉ ancestors (under G B) E)
    (s : DSep (under G B) A {t} (B ∪ E)) :
    DSep (under G B) A (insert t B) E := by
  let K := under G B
  obtain ⟨P,pa,pt,pe⟩ := Marginal.colors s
  let L := ancestors K (A ∪ {t} ∪ (B ∪ E))
  have ne (i) (p : Reaches K t i) : i ∉ E := fun h => np (anc_iff_reaches.mpr ⟨_,h,p⟩)
  have nt : ¬ P t := pt _ (mem_singleton_self _) (by simp [tb,ne t .refl])
  have path (i : Fin n) (p : Reaches K t i) (hi : i ∈ L) (ib : i ∉ B) : ¬ P i := by
    induction p with
    | refl => exact nt
    | @tail j k p e ih =>
      have jb := (mem_sdiff.mp e).2
      exact fun u => ih (paClosed _ _ hi e) jb ((pe _ hi _ (mem_insert_self _ _)
        _ (mem_insert_of_mem e) (by simp [ib,ne _ (p.tail e)]) (by simp [jb,ne _ p])).mp u)
  have sinks (k) (hk : k ∈ B) (j) (hj : j ∈ K k) (je : j ∉ E) : ¬ P j := by
    obtain ⟨i,r,e⟩ := parent_on_path (f k hk) (ne_of_mem_of_not_mem hk tb)
    have h : k ∈ L := ancSelf _ _ (mem_union_right _ (mem_union_left _ hk))
    exact fun u => path _ r (paClosed _ _ h e) (mem_sdiff.mp e).2
      ((pe _ h _ (mem_insert_of_mem hj) _ (mem_insert_of_mem e)
        (by simp [(mem_sdiff.mp hj).2,je]) (by simp [(mem_sdiff.mp e).2,ne i r])).mp u)
  apply Marginal.sepOfPaint
  refine ⟨fun i => P i ∧ i ∉ B,fun i hi he =>
    ⟨pa _ hi (by simp [disjoint_left.mp ab hi,he]),disjoint_left.mp ab hi⟩,?_,?_⟩
  · intro i hi _ u
    rcases mem_insert.mp hi with rfl|hi
    · exact nt u.1
    exact u.2 hi
  rw [← singleton_union,← union_assoc,union_assoc (A ∪ {t})]
  intro k hk i hi j hj ie je
  by_cases h : k ∈ B
  · have no (v) (e : v ∈ insert k (K k)) (ve : v ∉ E) : ¬ (P v ∧ v ∉ B) := by
      rcases mem_insert.mp e with rfl|e
      · exact fun w => w.2 h
      exact fun w => sinks _ h _ e ve w.1
    exact iff_of_false (no _ hi ie) (no _ hj je)
  have out (v) (e : v ∈ insert k (K k)) : v ∉ B := by
    rcases mem_insert.mp e with rfl|e
    · exact h
    exact (mem_sdiff.mp e).2
  simp only [out _ hi,out _ hj,not_false_eq_true,and_true]
  exact pe _ hk _ hi _ hj (by simp [out _ hi,ie]) (by simp [out _ hj,je])

theorem FirstBlock.control (p : FirstBlock G t B M) (hg : Acyclic G)
    (tb : t ∉ B) (yb : y ∉ B) (s : DSep (bar G {t}) {t} {y} B) :
    DSep (under (bar G {t}) M) {y} M (insert t (B \ M)) ∧
    DSep (bar G (insert t M)) {t} {y} (M ∪ (B \ M)) := by
  have eq : under (bar G {t}) M = bar (under G M) {t} := by
    funext i
    by_cases it : i = t <;> simp [it,bar,under]
  have f : Fed (bar G {t}) t M := by
    intro i hi
    rw [eq]
    exact bar_reaches_from (acyclic_subgraph hg (Front.underSub _ _)) (p.fed _ hi)
  have no : t ∉ ancestors (under (bar G {t}) M) (B \ M) := by
    rw [eq]
    intro h
    obtain ⟨i,hi,r⟩ := anc_iff_reaches.mp h
    exact (mem_sdiff.mp hi).2 ((p i).mpr
      ⟨sdiff_subset hi,p.lift (reaches_sub (Front.barSub _ _) r)⟩)
  have q := f.screenMore (A := {y}) (by simp [show y ∉ M from fun h => yb (p.sub h)])
    (fun h => tb (p.sub h)) no (by
      rw [union_sdiff_of_subset p.sub]
      exact sep_sub (Front.underSub _ _) s.symm)
  rw [union_sdiff_of_subset p.sub]
  refine ⟨restrictSep q (subset_insert _ _) (subset_insert _ _) ?_,?_⟩
  · rw [insert_union]; exact insert_subset_insert _ subset_union_right
  exact sep_sub (fun i => by
    by_cases z : i = t <;> by_cases b : i ∈ M <;> simp [bar,z,b]) s
end

section
open Inactive.Tags
variable {n : ℕ} {G : Graph (Fin n)} {t y i : Fin n} {R : Fin 4 → Finset (Fin n)}
    {M E : Finset (Fin n)}

theorem step21 (dis : Disjoint M E) (hi : i ∈ M ∪ E)
    (d : DSep (under G {t}) {t} {i} ((M ∪ E) \ {i}) ∨
         DSep (under G {t}) {y} {i} ((M ∪ E) \ {i}))
    (h : C_2_1.pruned D_2_1 n G ![{t},{y},M \ {i},E \ {i}]) :
    C_2_1.pruned D_2_1 n G ![{t},{y},M,E] := by
  have u : DSep (bar G {t}) {y} {i} (((M ∪ E) \ {i}) ∪ {t}) ∨
      DSep (under G {t}) {i} {t} ((M ∪ E) \ {i}) :=
    d.elim (fun e => .inr e.symm) (fun e => .inl (bar_avoid e))
  let S : Fin 4 → Finset (Fin n) := ![{t},{y},M,E]
  have q : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rw [union_sdiff_distrib,union_assoc] at u
  rcases mem_union.mp hi with a|a
  · have z : E \ {i} = E := by rw [← erase_eq,erase_eq_of_notMem (disjoint_left.mp dis a)]
    rw [z] at u h
    apply Crit.Pruned.step S 0 i a
    · simp [D_2_1,Crit.HoldsSets,Mut.graphSets,roleUnion]
      exact u
    have e : remove S 0 i = ![{t},{y},M \ {i},E] := by
      funext k; rcases q k with rfl|rfl|rfl|rfl <;> rfl
    rwa [e]
  have z : M \ {i} = M := by rw [← erase_eq,erase_eq_of_notMem (disjoint_right.mp dis a)]
  rw [z] at u h
  apply Crit.Pruned.step S 1 i a
  · simp [D_2_1,Crit.HoldsSets,Mut.graphSets,roleUnion]
    exact u
  have e : remove S 1 i = ![{t},{y},M,E \ {i}] := by
    funext k; rcases q k with rfl|rfl|rfl|rfl <;> rfl
  rwa [e]

theorem sink21 (hg : Acyclic G) (dis : Disjoint M E)
    (hr : Binding ![{t},{y},M ∪ E] t y)
    (hv : SetFormula.ValidAll (under G {t}) (Short.F.bindSets ![{t},{y},M ∪ E]) t y) :
    C_2_1.pruned D_2_1 n G ![{t},{y},M,E] := by
  induction hm : (M ∪ E).card using Nat.strong_induction_on generalizing M E with
  | ind m ih =>
    by_cases ne : (M ∪ E).Nonempty
    · have ac := acyclic_subgraph hg (Front.underSub G {t})
      have h : t ∉ ancestors (under G {t}) (M ∪ E) := by
        intro p
        obtain ⟨i,hi,q⟩ := anc_iff_reaches.mp p
        obtain rfl := no_out_reaches (by simp [under]) q
        exact disjoint_left.mp (hr.disjoint 0 2 (by decide)) (mem_singleton_self _) hi
      have more (e : DSep (under G {t}) {t} (M ∪ E) ∅) :
          C_2_1.pruned D_2_1 n G ![{t},{y},M,E] := by
        clear hr hv ih hm h ne
        induction hm : (M ∪ E).card using Nat.strong_induction_on generalizing M E with
        | ind m ih =>
          by_cases ne : (M ∪ E).Nonempty
          · obtain ⟨i,hi⟩ := ne
            have d := sepMove e hi
            rw [union_empty,erase_eq] at d
            apply step21 dis hi (.inl d)
            have lt : ((M \ {i}) ∪ (E \ {i})).card < m := by
              rw [← union_sdiff_distrib,← erase_eq]
              exact (card_erase_lt_of_mem hi).trans_eq hm
            apply ih _ lt (dis.mono sdiff_subset sdiff_subset) _ rfl
            exact restrictSep e (union_subset_union sdiff_subset sdiff_subset) Subset.rfl subset_union_right
          apply Crit.Pruned.base
          have u := not_nonempty_iff_eq_empty.mp ne
          simp at u
          simp [C_2_1,Crit.HoldsSets,u]
      rcases Short.sinkStep ac hr hv h with q|⟨i,hi,d,v⟩
      · exact more q
      apply step21 dis hi d
      have lt : ((M \ {i}) ∪ (E \ {i})).card < m := by
        rw [← union_sdiff_distrib,← erase_eq]
        exact (card_erase_lt_of_mem hi).trans_eq hm
      apply ih _ lt (dis.mono sdiff_subset sdiff_subset) _ _ rfl
      · rw [← union_sdiff_distrib]
        refine ⟨rfl,rfl,fun j k jk => (hr.disjoint j k jk).mono ?_ ?_⟩
        all_goals
          have sub : ∀ j : Fin 3, ![{t},{y},(M ∪ E) \ {i}] j ⊆ ![{t},{y},M ∪ E] j := by
            intro j
            rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) j with rfl|rfl|rfl
            · exact Subset.rfl
            · exact Subset.rfl
            exact sdiff_subset
          exact sub _
      rwa [← union_sdiff_distrib]
    apply Crit.Pruned.base
    have u := not_nonempty_iff_eq_empty.mp ne
    simp at u
    simp [C_2_1,Crit.HoldsSets,u]
end

section
open Inactive.Tags
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n} {R : Fin 4 → Finset (Fin n)}
    {M B A E : Finset (Fin n)}

theorem Remaining.emptyA (r : Remaining G R t y) (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (p : FirstBlock G t (R 3) M) :
    H_2 n G ![R 0,R 1,∅,M,R 3 \ M,R 3] := by
  obtain ⟨_,_,tb,_,yb,_⟩ := apart hr
  have nt := r.pre hg hr hv
  have c := (r.split.resolve_left (fun a => nt a.1)).2
  have ⟨s,u⟩ := p.control hg tb yb c.2.2.2.1
  have a := p.stops_bar nt tb
  have b : t ∉ ancestors (bar G M) (R 3 \ M) :=
    fun q => a (Marginal.ancMono subset_union_left q)
  apply GraphCond.Pruned.base
  refine Or.inr ⟨?_,?_⟩
  · simp [W_2_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome]
    refine ⟨?_,s,?_⟩
    · simpa using b
    simpa only [union_sdiff_self_eq_union] using u
  have e : regroup ![[0],[1],[3],[4]] ![R 0,R 1,∅,M,R 3 \ M,R 3] =
      ![R 0,R 1,M,R 3 \ M] := by
    funext i
    rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with
      rfl|rfl|rfl|rfl <;> simp [regroup,roleUnion]
  rw [e,hr.treatment,hr.outcome]
  have v : SetFormula.ValidAll (under G {t}) (F.bindSets R) t y :=
    fun card => (hv card).anti (Front.underSub _ _)
  obtain ⟨h,k⟩ := short_valid (acyclic_subgraph hg (Front.underSub _ _)) hr v
    (.inl (by rw [hr.treatment]; exact c.1))
  rw [hr.treatment,hr.outcome] at h k
  apply sink21 hg disjoint_sdiff <;> rwa [union_sdiff_of_subset p.sub]

theorem sweepA {T Y : Finset (Fin n)} (mb : M ⊆ B)
    (finish : H_2 n G ![T,Y,∅,M,B \ M,B])
    (q : DSep (under G M) Y A (B \ M) ∨ DSep (under G M) M A (B \ M)) :
    H_2 n G ![T,Y,A,M,B \ M,B] := by
  induction A using Finset.strongInduction with
  | H A ih =>
    by_cases nA : A.Nonempty
    · obtain ⟨i,hi⟩ := nA
      let S : Fin 6 → Finset (Fin n) := ![T,Y,A,M,B \ M,B]
      apply GraphCond.Pruned.step S 0 i hi
      · simp [D_2,Crit.HoldsSets,Mut.graphSets,roleUnion]
        change DSep (bar G M) Y {i} ((A \ {i}) ∪ (M ∪ (B \ M))) ∨
          (DSep G {i} B ((A \ {i}) ∪ (M ∪ (B \ M))) ∧
           DSep (under G M) {i} M ((A \ {i}) ∪ (B \ M)))
        rcases q with d|d
        · left
          have h := bar_avoid (sepMove d hi)
          rwa [erase_eq,union_assoc,union_comm (B \ M) M] at h
        right
        have h := sepMove d hi
        rw [erase_eq] at h
        refine ⟨sepInside _ _ ?_,h.symm⟩
        rw [union_sdiff_of_subset mb]
        exact subset_union_right
      have eq : remove S 0 i = ![T,Y,A.erase i,M,B \ M,B] := by
        rw [erase_eq]
        funext k
        rcases (show ∀ k : Fin 6, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by decide) k with
          rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
      rw [eq]
      apply ih _ (erase_ssubset hi)
      exact q.imp (fun h => restrictSep h (erase_subset _ _) Subset.rfl subset_union_right)
        (fun h => restrictSep h (erase_subset _ _) Subset.rfl subset_union_right)
    rwa [not_nonempty_iff_eq_empty.mp nA]
end

namespace Inactive.Tags
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y : Fin n} {card : Fin n → ℕ}
  {A B Z H : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

theorem test_no_source (hg : Acyclic G) (nt : t ∉ ancestors G {y})
    (M : Net G m) (x : Vec n m) (g : Fin m → ℝ) :
    ∑ w, g (w y) * M.doJoint {t} x w = ∑ w, g (w y) * M.doJoint ∅ x w := by
  have q (i) : marg (M.doJoint {t} x) {y} (Function.update x y i) =
      marg M.joint {y} (Function.update x y i) := by
    have ne : t ≠ y := fun e => nt (ancSelf _ _ (mem_singleton.mpr e))
    rw [← marg_no_source hg M nt (Function.update x y i)]
    rw [M.doJoint_congr {t} (x0 := Function.update x y i) (x0' := x)
      (by simp [ne])]
  have r (f : Vec n m → ℝ) : ∑ w, g (w y) * f w = ∑ v, g v * marg f {y} (Function.update x y v) := by
    simpa only [insert_empty_eq,marg_empty] using
      (test_marginal f y g (notMem_empty _) x).symm
  rw [M.doJoint_empty,r,r]
  simp only [q]

theorem meanIdentity (hG : Acyclic G) (hr : Binding R t y)
    {U : Finset (Fin n)} (hv : Scored G R t y U)
    (sc : Screens G y U Z) (hy : y ∉ Z) (ht : t ∉ ancestors G {y})
    (N : Group3 G Z t y) 
    (M : Model G (fun _ => Fin m)) (x : Fin n → Fin m)
    (K : Fin n → (Fin n → Fin m) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (bound : ∀ i w, |K i w| ≤ 1)
    (norm : ∀ i ∈ N.H, i ∈ Z → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0) :

    (∑ z ∈ off (insert t (R 2 ∪ R 3)) x, wt M.joint (R 2) (R 3) t x z *
      (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w) Z z /
        marg M.joint Z z)) =
      ∑ w, M.doJoint ∅ x w * ∏ i ∈ N.H, K i w := by
  classical
  obtain ⟨_,ta,_,_,ya,ab⟩ := apart hr
  let z : Scene n m := fun i => paint n m (x i,fun _ => false)
  have zx : core ∘ z = x := by funext i; simp [core,z]
  let L (i : Fin n) (w : Scene n m) (v : Colors n m) := flag3 N K i (Function.update w i v)
  let g (v : Colors n m) := tint v y
  have ll : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w' := by
    intro i w w' h
    funext v
    apply flag3_local N loc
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
      marg (fun w => g (w y) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) Z v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]
    apply flag3_zero hG hy N K S ne
    · intro i hi _ j w hw
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ j w
    exact prod_congr rfl (fun a _ => inv i j w a)
  let D : Finset (Fin n) := ∅
  have target (S : Finset (Fin n)) (_ : Disjoint S D) (ne : S ≠ N.H) :
      ∑ w, g (w y) * (wide M).doJoint D z w * ∏ i ∈ S, L i w (w i) = 0 := by
    simp only [L,Function.update_eq_self]
    apply flag3_zero hG hy N K S ne _ _ (fun _ _ _ _ _ _ => mem_univ _)
    intro i hi it j w
    have h : (∀ a ∈ D, reverseBit w i j a = z a) ↔ ∀ a ∈ D, w a = z a :=
      forall₂_congr fun a ha => by
        rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem ha (show i ∉ D from fun e => hi (by simp [D] at e)))]
    simp only [Model.doJoint,h,inv]
    split <;> rfl
  have e := fullTransfer hr hv sc hy (wide M) g z N.H L ll (flag3_norm hG N M K norm)
    (fun i w v => flag3_bound N bound i _) D (fun X => test_no_source hG ht X z g) zero target
  let k (w : Fin n → Fin m) := ∏ i ∈ N.H, K i w
  have e' (P : Scene n m → ℝ) (w : Scene n m) :
      g (w y) * P w * ∏ i ∈ N.H, L i w (w i) = P w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,mul_assoc]
    rw [mul_left_comm,flag3_all]
  have ratio (u : Scene n m) :
      marg (fun w => (wide M).joint w * k (core ∘ w)) Z u / marg (wide M).joint Z u =
        marg (fun w => M.joint w * k w) Z (core ∘ u) / marg M.joint Z (core ∘ u) := by
    have h := wide_marg M Z u (fun _ => 1)
    simp only [mul_one] at h
    rw [wide_marg,h]
    apply mul_div_mul_left
    intro hz
    rw [hz,zero_mul] at h
    exact (positive_margin _ _ _).ne' h
  simp only [e',ratio,projected_do hG] at e
  rw [projected_adjust M z ta (apart hr).2.2.1 ab (fun v => marg (fun w => M.joint w * k w) Z v /
    marg M.joint Z v),zx] at e
  simpa only [D,disjoint_empty_right,ite_true] using e
theorem meanSilent (hG : Acyclic G) (hr : Binding R t y)
    {U : Finset (Fin n)} (hv : Scored G R t y U)
    (sc : Screens G y U Z) (hy : y ∉ Z) (ht : t ∉ ancestors G {y})
    (N : Group3 G Z t y)
    (hn : ∀ a ∈ N.H ∩ Z, ¬ Silent G N.H Z (R 2) (R 3) t a)
    (P : Test G) : left3 N.H Z (R 2) (R 3) t P = rhsV N.H ∅ P := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  let L := left3 (G := G) N.H Z (R 2) (R 3) t
  let J := rhsV (G := G) N.H ∅
  have work (S : Finset (Fin n)) (hs : S ⊆ N.H ∩ Z) :
      ∃ Q : Test G, L Q ≠ 0 ∧ ∀ a ∈ S, Center Q a := by
    induction S using Finset.induction_on with
    | empty =>
      let P : Test G := ⟨2,Binary.fair G,fun _ => 0,fun _ _ => 1,by intros; rfl,by intros; simp⟩
      refine ⟨P,?_,by simp⟩
      have h (x : Vec n 2) : marg P.M.joint Z x / marg P.M.joint Z x = 1 :=
        div_self (positive_margin _ _ _).ne'
      simp only [L,left3,show ∀ i w, P.K i w = 1 from fun _ _ => rfl,prod_const_one,mul_one,h,
        wt_sum P.M ta tb ab]
      exact one_ne_zero
    | @insert a S _ ih =>
      obtain ⟨ha,hS⟩ := insert_subset_iff.mp hs
      obtain ⟨Q,hQ,cQ⟩ := ih hS
      obtain ⟨U,hu⟩ := not_forall.mp (hn a ha)
      obtain ⟨cu,nu⟩ := not_imp.mp hu
      refine ⟨pairTest U Q,?_,?_⟩
      · unfold L; rw [pair3]; exact mul_ne_zero nu hQ
      intro i hi
      apply pair_center
      rcases mem_insert.mp hi with rfl | hi
      · exact Or.inl cu
      exact Or.inr (cQ _ hi)
  obtain ⟨Q,nq,cq⟩ := work _ Subset.rfl

  have ok (U : Test G) (c : ∀ a ∈ N.H ∩ Z, Center U a) :
      L U = J U :=
    meanIdentity hG hr hv sc hy ht N U.M U.x U.K U.loc U.bd
      (fun i hi ha => c i (mem_inter.mpr ⟨hi,ha⟩))
  have eq := ok Q cq
  have e := ok (pairTest P Q) (fun a ha => pair_center _ _ _ (.inr (cq a ha)))
  unfold L J at e eq
  rw [pair3,pair_rhs,← eq] at e
  exact mul_right_cancel₀ nq e
end
end Inactive.Tags

namespace Inactive.Tags
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y : Fin n}
  {A B Z H W : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

theorem marker_cell (cov : ∀ i ∈ Z, ∃ c ∈ H, i ∈ insert c (G c))
    (eq : ∀ P : Test G, left3 H Z A B t P = rhsV H ∅ P)
    (M : Net G m) (x : Vec n m) :
    cell M A B Z t (x t) x = marg M.joint {t} x * marg M.joint Z x := by
  classical
  let K (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ Z, j ∈ insert i (G i) → w j = x j then 1 else 0
  have loc (i z w) (he : ∀ j ∈ insert i (G i), z j = w j) : K i z = K i w := by
    have hh : (∀ j ∈ Z, j ∈ insert i (G i) → z j = x j) ↔
        (∀ j ∈ Z, j ∈ insert i (G i) → w j = x j) :=
      ⟨fun h j hj e => (he j e).symm.trans (h j hj e),
       fun h j hj e => (he j e).trans (h j hj e)⟩
    simp only [K,hh]
  let P : Test G := ⟨m,M,x,K,loc,by intros; unfold K; split <;> simp⟩
  let f (w : Vec n m) := M.joint w * ∏ i ∈ H, K i w
  have val (w) : f w = if ∀ j ∈ Z, w j = x j then M.joint w else 0 := by
    unfold f
    split
    · next h =>
      rw [prod_eq_one (fun i _ => ite_eq_left (fun j hj _ => h j hj)),mul_one]
    next h =>
      push Not at h
      obtain ⟨j,hj,ne⟩ := h
      obtain ⟨i,hi,e⟩ := cov j hj
      rw [prod_eq_zero hi (show K i w = 0 from ite_eq_right fun q => ne (q j hj e)),mul_zero]
  have rh : rhsV H ∅ P = marg M.joint Z x := by
    change (∑ w, M.doJoint ∅ x w * ∏ i ∈ H, K i w) = _
    rw [M.doJoint_empty]
    change (∑ w, f w) = _
    simp only [val,marg,sum_filter]
  rw [← rh,← eq]
  let S := insert t (A ∪ B)
  have sub : off (S \ Z) x ⊆ off S x := by
    intro z hz
    simp only [off,mem_filter,mem_univ,true_and]
    exact fun i hi => off_eq hz _ (fun h => hi (sdiff_subset h))
  change _ = _ * ∑ z ∈ off S x, wt M.joint A B t x z * (marg f Z z / marg M.joint Z z)
  rw [cell,mul_sum]
  refine Eq.trans ?_ (sum_subset sub ?_)
  · refine sum_congr rfl fun z hz => ?_
    have e : ∀ i ∈ Z, z i = x i := fun i hi => off_eq hz i (by simp [hi])
    have em : marg f Z z = marg M.joint Z z := by
      rw [marg_eq_agree,marg_eq_agree]
      apply sum_congr rfl
      exact fun w hw => (val w).trans (ite_eq_left (fun i hi => (mem_agree.mp hw i hi).trans (e i hi)))
    rw [em,div_self (positive_margin _ _ _).ne',wt]
    have ec : cond M.joint B {t} (Function.update z t (x t)) * marg M.joint {t} x =
        marg M.joint (B ∪ {t}) (Function.update z t (x t)) := by
      rw [cond,marg_congr M.joint {t} (z' := x) (z := Function.update z t (x t)) (by simp),
        div_mul_cancel₀ _ (massPos _ _ _)]
    rw [← ec]
    ring
  intro z hz hn
  have ne : ¬ ∀ i ∈ Z, z i = x i := by
    intro e
    apply hn
    simp only [off,mem_filter,mem_univ,true_and]
    intro i hi
    by_cases h : i ∈ Z
    · exact e i h
    exact off_eq hz i (fun h' => hi (mem_sdiff.mpr ⟨h',h⟩))
  have ep : marg f Z z = 0 := by
    rw [marg_eq_agree]
    apply sum_eq_zero
    intro w hw
    rw [val]
    exact ite_eq_right fun e => ne fun i hi => ((mem_agree.mp hw) _ hi).symm.trans (e _ hi)
  rw [ep,zero_div,mul_zero,mul_zero]

theorem smoothSome (hg : Acyclic G) (hr : Binding R t y) (hv : Scored G R t y (R 2 ∪ W))
    (hy : y ∉ R 2 ∪ W) (wb : W ⊆ R 3) (ne : (R 2).Nonempty)
    (nt : t ∉ ancestors G {y})
    (red : ∀ i ∈ R 2 ∪ W, ¬ DSep G {y} {i} ((R 2 ∪ W) \ {i})) :
    ∃ a ∈ R 2 ∪ W, ∀ (m : ℕ) (M : Net G m) (x u : Vec n m), (∀ i, i ≠ a → u i = x i) →
      smooth M (R 2) (R 3) W t x = smooth M (R 2) (R 3) W t u := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  obtain ⟨N,cov,_⟩ := group t hy red
  by_cases h : ∃ a ∈ N.H ∩ (R 2 ∪ W), Silent G N.H (R 2 ∪ W) (R 2) (R 3) t a
  · obtain ⟨a,ha,mu⟩ := h
    obtain ⟨aj,az⟩ := mem_inter.mp ha
    have sub := union_subset_union (Subset.refl (R 2)) wb
    have st := silent_stable hg cov aj az (sub.trans (subset_insert _ _)) mu
    have nd : a ∉ ancestors G ((R 2 ∪ W).erase a) := by
      intro u
      obtain ⟨i,hi,q⟩ := anc_iff_reaches.mp u
      exact mu.noPath hg ta tb ab aj az cov (mem_of_mem_erase hi) (ne_of_mem_erase hi)
        (.inl ⟨sub az,sub (mem_of_mem_erase hi)⟩) q
    exact ⟨a,az,fun _ => st.less hg ta tb ab wb az nd⟩
  push Not at h
  have eq := meanSilent hg hr hv (fun _ _ _ => rfl) hy nt N h
  obtain ⟨a,ha⟩ := ne
  refine ⟨a,mem_union_left _ ha,?_⟩
  intro m M x u hx
  have f (z) : smooth M (R 2) (R 3) W t z = marg M.joint {t} z := by
    have l := marker_cell cov eq M z
    rw [cellLess M ta tb ab wb] at l
    exact mul_right_cancel₀ (massPos _ _ _) l
  rw [f,f]
  exact marg_congr _ _ (fun i hi => (hx i (ne_of_mem_of_not_mem hi (by
    simp [ne_of_mem_of_not_mem ha ta]))).symm)
end
end Inactive.Tags

namespace Overlap
open Inactive.Tags
section
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
    {A W B M : Finset (Fin n)}

theorem blockElim (hg : Acyclic G) (ty : t ≠ y) (ta : t ∉ A) (ya : y ∉ A)
    (tb : t ∉ B) (yb : y ∉ B) (ab : Disjoint A B) (wb : W ⊆ B)
    (v : Valid G t y (A ∪ W) B) (nt : t ∉ ancestors G {y})
    (p : t ∈ ancestors G B) (ne : A.Nonempty)
    (red : ∀ i ∈ A ∪ W, ¬ DSep G {y} {i} ((A ∪ W) \ {i}))
    (r : ∀ i ∈ B, i ∉ W → ¬ DSep G {t} {i} (B \ {i})) :
    DSep G A {t} B ∨
    ∃ a ∈ A ∪ W, DSep G (B \ W) {a} ((A ∪ W) \ {a}) ∧
      (a ∈ B → DSep G {t} {a} (B \ {a})) := by
  have tv : t ∉ A ∪ W := by simp [ta,show t ∉ W from fun h => tb (wb h)]
  have yv : y ∉ A ∪ W := by simp [ya,show y ∉ W from fun h => yb (wb h)]
  obtain ⟨R,hr,ra,rb,hv⟩ := v.scored ty tv yv tb yb
  have e : (A ∪ W) \ B = A := by
    ext i
    by_cases h : i ∈ B
    · simp [h,disjoint_right.mp ab h]
    simp [h,show i ∉ W from fun g => h (wb g)]
  rw [e] at ra
  rw [← ra] at hv red yv ne
  have sub : W ⊆ R 3 := by rwa [rb]
  obtain ⟨a,ha,s⟩ := smoothSome hg hr hv yv sub ne nt red
  rw [ra] at ha
  rw [ra,rb] at s
  by_cases q : DSep G A {t} B
  · exact .inl q
  have both (i) (hi : i ∈ B) (no : i ∉ W) :
      ¬ DSep G {t} {i} (B \ {i}) ∧ ¬ DSep G A {i} (B \ {i}) :=
    ⟨r _ hi no,fun d => q (separated_through hi (Marginal.ancMono subset_union_right p) d (r _ hi no))⟩
  have dis : Disjoint (B \ W) (A ∪ W) :=
    disjoint_union_right.mpr ⟨ab.symm.mono_left sdiff_subset,sdiff_disjoint⟩
  obtain ⟨f,g⟩ := detect_hidden hg ta tb ab wb both
    (disjoint_right.mp dis ha) (ne_of_mem_of_not_mem ha tv) s
  exact .inr ⟨a,ha,vary_sep hg dis.symm ha (f 2),g⟩

theorem Valid.screen (v : Valid G t y (A ∪ M) B)
    (ta : t ∉ A) (tb : t ∉ B) (mb : M ⊆ B) (wb : W ⊆ M)
    (h : Screens G y (A ∪ M) (A ∪ W)) :
    Valid G t y (A ∪ W) B := by
  intro c N x
  have e : A ∪ W ∪ B = A ∪ M ∪ B := by
    rw [union_assoc,union_assoc,union_eq_right.mpr mb,union_eq_right.mpr (wb.trans mb)]
  rw [← v c N x,integral,integral,e]
  exact sum_congr rfl fun z _ => by rw [h c N z]

theorem nestedSep (hg : Acyclic G) (hy : y ∉ B) (h : Screens G y B W)
    (u : W ⊆ A) (v : A ⊆ B) (m : M ⊆ B) :
    DSep G {y} M A := by
  apply sepOne hg
  intro i hi j hj
  obtain rfl := mem_singleton.mp hi
  apply Front.byCond hg
  intro N
  exact (Conditional.nested N hy (u.trans (subset_insert j _))
    (insert_subset (m hj) v) (h _ N) _).trans (Conditional.nested N hy u v (h _ N) _).symm

theorem extendCond (hg : Acyclic G) {i : Fin n} (hy : y ∉ A) (ha : i ∈ A)
    (d : DSep G {y} {i} (A \ {i})) (h : DSep G {y} M A) :
    DSep G {y} {i} ((A ∪ M) \ {i}) ∨ i ∈ M := by
  by_cases e : i ∈ M
  · exact .inr e
  left
  rw [show (A ∪ M) \ {i} = M ∪ (A \ {i}) by
    ext j; by_cases p : j = i <;> simp [p,e,or_comm]]
  apply extraCond hg e (by simp) (ne_of_mem_of_not_mem ha hy) _ d
  rwa [← erase_eq,insert_erase ha]
end
end Overlap

namespace Overlap
open Inactive.Tags
section
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
    {A W B M E : Finset (Fin n)}

def Delete (G : Graph (Fin n)) (y : Fin n) (A M E : Finset (Fin n)) (i : Fin n) :=
  DSep G {y} {i} ((A \ {i}) ∪ E) ∨ DSep G M {i} ((A \ {i}) ∪ E)

theorem choice (hg : Acyclic G) (ty : t ≠ y) (ta : t ∉ A) (ya : y ∉ A)
    (tb : t ∉ B) (yb : y ∉ B) (ab : Disjoint A B) (mb : M ⊆ B)
    (v : Valid G t y (A ∪ (B \ M)) B) (nt : t ∉ ancestors G {y})
    (p : t ∈ ancestors G B) (ne : A.Nonempty)
    (r : ∀ i ∈ B, DSep G {t} {i} (B \ {i}) →
      i ∈ B \ M ∧ ¬ DSep G {y} {i} ((A ∪ (B \ M)) \ {i}) ∧
        ¬ DSep G M {i} ((A ∪ (B \ M)) \ {i})) :
    DSep G A {t} B ∨ ∃ i ∈ A, Delete G y A M (B \ M) i := by
  let E := B \ M
  have eb : E ⊆ B := sdiff_subset
  have hy : y ∉ A ∪ E := by simp [ya,show y ∉ E from fun m => yb (eb m)]
  obtain ⟨Z,z,s,f⟩ := minimal hg hy
  by_cases u : A ⊆ Z
  case neg =>
    obtain ⟨i,hi,iz⟩ := not_subset.mp u
    have h := missed hg s z (mem_union_left _ hi) iz (ne_of_mem_of_not_mem hi ya)
    rw [show (A ∪ E) \ {i} = A \ {i} ∪ E by
      ext j; by_cases ji : j = i <;> simp [ji,disjoint_left.mp (ab.mono_right eb) hi]] at h
    exact .inr ⟨i,hi,.inl h⟩
  let W := E ∩ Z
  have we : W ⊆ E := inter_subset_left
  have eq : Z = A ∪ W :=
    Subset.antisymm (fun i hi => (mem_union.mp (z hi)).elim
      (fun a => mem_union_left _ a) (fun b => mem_union_right _ (mem_inter.mpr ⟨b,hi⟩)))
      (union_subset u inter_subset_right)
  rw [eq] at f
  have l (i) (hi : i ∈ B) (no : i ∉ W) : ¬ DSep G {t} {i} (B \ {i}) := by
    intro d
    obtain ⟨e,h,_⟩ := r i hi d
    exact h (missed hg s z (mem_union_right _ e) (fun iz => no (mem_inter.mpr ⟨e,iz⟩))
      (ne_of_mem_of_not_mem hi yb))
  rcases blockElim hg ty ta ya tb yb ab (we.trans eb)
    (v.screen ta tb eb we (by rwa [← eq])) nt p ne f l with h|⟨a,ha,d,k⟩
  · exact .inl h
  have q : DSep G M {a} ((A ∪ E) \ {a}) := by
    apply DSep.symm
    refine restrictSep d.symm (fun i hi =>
      mem_sdiff.mpr ⟨mb hi,fun w => (mem_sdiff.mp (we w)).2 hi⟩)
      (sdiff_subset_sdiff (union_subset_union Subset.rfl we) Subset.rfl) ?_
    intro i hi
    obtain ⟨h,n⟩ := mem_sdiff.mp hi
    by_cases w : i ∈ W
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_union_right _ w,n⟩)
    rcases mem_union.mp h with u|e
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_union_left _ u,n⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨eb e,w⟩)
  rcases mem_union.mp ha with a'|w
  · rw [show (A ∪ E) \ {a} = A \ {a} ∪ E by
      ext j; by_cases ja : j = a <;> simp [ja,disjoint_left.mp (ab.mono_right eb) a']] at q
    exact .inr ⟨a,a',.inr q⟩
  have b := eb (we w)
  exact ((r _ b (k b)).2.2 q).elim

end
end Overlap

namespace Overlap
open Inactive.Tags
section
variable {n : ℕ} {G : Graph (Fin n)} {t y i : Fin n}
    {A V B M E : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

def Locked (G : Graph (Fin n)) (t y : Fin n) (A B M : Finset (Fin n)) :=
  ∀ i ∈ B, DSep G {t} {i} (B \ {i}) →
    i ∈ B \ M ∧ ¬ DSep G {y} {i} ((A ∪ (B \ M)) \ {i}) ∧
      ¬ DSep G M {i} ((A ∪ (B \ M)) \ {i})

theorem firstPath (p : FirstBlock G t B M) (h : t ∈ ancestors G B) :
    t ∈ ancestors (under G M) B := by
  obtain ⟨i,hi,q⟩ := anc_iff_reaches.mp h
  by_contra no
  apply no
  refine anc_iff_reaches.mpr ⟨i,hi,?_⟩
  clear hi
  induction q with
  | refl => exact .refl
  | @tail j k _ e ih =>
    exact ih.tail (mem_sdiff.mpr ⟨e,fun a => no (anc_iff_reaches.mpr ⟨j,p.sub a,ih⟩)⟩)

theorem firstLink (p : FirstBlock G t B M) (tb : t ∉ B) (h : i ∈ M) :
    ¬ DSep (under G M) {t} {i} (B \ {i}) :=
  not_sep_of_common_source _ (under G B) (fun _ => sdiff_subset_sdiff Subset.rfl p.sub) t i _
    (by simp [tb]) (by simp) (fun _ _ e u => (mem_sdiff.mp e).2 (sdiff_subset u))
    t .refl ((p i).mp h).2

theorem locked (r : Remaining G R t y) (hg : Acyclic G) (hr : Binding R t y)
    (p : FirstBlock G t (R 3) M) (na : t ∉ ancestors G (R 2)) :
    Locked (under G M) t y (R 2) (R 3) M := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  let E := R 3 \ M
  have eb : E ⊆ R 3 := sdiff_subset
  let K := under G M
  have ac := acyclic_subgraph hg (Front.underSub G M)
  have h := (r.split.resolve_left (fun a => na a.1)).2.1
  have cut := (p.block hg na tb h).1
  have q := r.firstY hg hr na p
  intro i hi d
  have e : i ∉ M := fun v => firstLink p tb v d
  have he : i ∈ E := mem_sdiff.mpr ⟨hi,e⟩
  have mt : M ⊆ R 3 \ {i} := fun j hj => mem_sdiff.mpr ⟨p.sub hj,
    fun w => e ((mem_singleton.mp w) ▸ hj)⟩
  have keep := Front.restore M mt d
  have it := ne_of_mem_of_not_mem hi tb
  have ia := disjoint_right.mp ab hi
  have eq : (R 2 ∪ E) \ {i} = E.erase i ∪ R 2 := by
    ext j; by_cases u : j = i <;> simp [u,ia,or_comm]
  have full : M ∪ ((R 2 ∪ E) \ {i}) = R 2 ∪ (R 3 \ {i}) := by
    rw [eq,← union_assoc,union_comm _ (R 2)]
    congr 1
    ext j
    by_cases a : j = i
    · simp [a,e]
    by_cases m : j ∈ M
    · simp [a,m,p.sub m]
    simp [a,m,E]
  have l : DSep K {t} {i} ((R 2 ∪ E) \ {i}) := by rw [eq]; exact sepMove cut he
  have sub : M ⊆ R 2 ∪ (R 3 \ {i}) := mt.trans subset_union_right
  refine ⟨he,?_,?_⟩
  · intro v
    have a' := (Front.addCond ac v.symm (.inl l.symm)).symm
    have w := extraCond ac e (by simp [it]) (ne_of_mem_of_not_mem hi yb) (A := M) (by
      rw [insert_comm,← erase_eq,insert_erase (mem_union_right _ he)]
      exact q) a'
    rw [union_insert,full] at w
    have f := Front.restore M (sub.trans (subset_insert _ _)) w
    rw [← singleton_union,← hr.treatment,← hr.outcome] at f
    rw [← hr.treatment] at keep
    apply r.reduced 1 i hi
    simp [D,Crit.HoldsSets,Mut.graphSets,roleUnion]
    exact .inr (.inr (.inl ⟨keep,f⟩))
  intro v
  have f := (expandSep ac l.symm v.symm).symm
  rw [full] at f
  have z := Front.restore M sub f
  rw [← hr.treatment] at z keep
  apply r.reduced 1 i hi
  simp [D,Crit.HoldsSets,Mut.graphSets,roleUnion]
  exact .inr (.inl ⟨z,keep⟩)
end
end Overlap

namespace Overlap
open Inactive.Tags
section
variable {n : ℕ} {G : Graph (Fin n)} {t y i : Fin n}
    {A V B M E : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

theorem advance (hg : Acyclic G) (ty : t ≠ y) (ta : t ∉ A) (ya : y ∉ A)
    (tb : t ∉ B) (yb : y ∉ B) (ab : Disjoint A B) (mb : M ⊆ B)
    (hi : i ∈ A) (v : Valid (under G M) t y (A ∪ (B \ M)) B)
    (d : Delete (under G M) y A M (B \ M) i) :
    Valid (under G M) t y ((A \ {i}) ∪ (B \ M)) B := by
  let E := B \ M
  have ac := acyclic_subgraph hg (Front.underSub G M)
  have eq : (A ∪ E) \ {i} = (A \ {i}) ∪ E := by
    ext j; by_cases ji : j = i <;> simp [ji,E,disjoint_left.mp ab hi]
  rw [← eq]
  apply v.trimRead ac (mem_union_left _ hi) (by simp [ya,yb])
    (ne_of_mem_of_not_mem hi ta) (disjoint_left.mp ab hi)
  rw [eq]
  rcases d with d|d
  · exact .inl d
  right
  apply sepOne ac
  intro j hj k hk
  obtain rfl := mem_singleton.mp hk
  by_cases m : j ∈ M
  · exact (restrictSep d.symm (singleton_subset_iff.mpr m) Subset.rfl subset_union_right).symm
  exact (sepInside _ _ (singleton_subset_iff.mpr (mem_union_right _ (mem_sdiff.mpr ⟨hj,m⟩)))).symm

theorem pruneStep (hg : Acyclic G) (mb : M ⊆ B) (hi : i ∈ A)
    (d : Delete (under G M) y A M (B \ M) i)
    (h : H_2 n G ![{t},{y},A \ {i},M,B \ M,B]) :
    H_2 n G ![{t},{y},A,M,B \ M,B] := by
  let S : Fin 6 → Finset (Fin n) := ![{t},{y},A,M,B \ M,B]
  apply GraphCond.Pruned.step S 0 i hi
  · simp [D_2,Crit.HoldsSets,Mut.graphSets,roleUnion]
    change DSep (bar G M) {y} {i} ((A \ {i}) ∪ (M ∪ (B \ M))) ∨
      (DSep G {i} B ((A \ {i}) ∪ (M ∪ (B \ M))) ∧
       DSep (under G M) {i} M ((A \ {i}) ∪ (B \ M)))
    rcases d with d|d
    · left
      have h := bar_avoid d
      rwa [union_assoc,union_comm (B \ M) M] at h
    right
    refine ⟨sepInside _ _ ?_,d.symm⟩
    rw [union_sdiff_of_subset mb]
    exact subset_union_right
  have eq : remove S 0 i = ![{t},{y},A \ {i},M,B \ M,B] := by
    funext k
    rcases (show ∀ k : Fin 6, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by decide) k with
      rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rwa [eq]

theorem progress (hg : Acyclic G) (ty : t ≠ y) (ta : t ∉ A) (ya : y ∉ A)
    (tb : t ∉ B) (yb : y ∉ B) (ab : Disjoint A B) (p : FirstBlock G t B M)
    (v : Valid (under G M) t y (A ∪ (B \ M)) B) (nt : t ∉ ancestors (under G M) {y})
    (q : t ∈ ancestors G B)
    (finish : H_2 n G ![{t},{y},∅,M,B \ M,B])
    (r : ∀ S ⊆ A, S.Nonempty → Locked (under G M) t y S B M) :
    H_2 n G ![{t},{y},A,M,B \ M,B] := by
  induction A using Finset.strongInduction with
  | H A ih =>
    by_cases ne : A.Nonempty
    · have ac := acyclic_subgraph hg (Front.underSub G M)
      rcases choice ac ty ta ya tb yb ab p.sub v nt (firstPath p q) ne (r A Subset.rfl ne)
        with s|⟨i,hi,d⟩
      · have no : t ∉ ancestors (under G M) (B \ M) := by
          intro z
          obtain ⟨i,h,r⟩ := anc_iff_reaches.mp z
          exact (mem_sdiff.mp h).2 ((p _).mpr ⟨sdiff_subset h,p.lift r⟩)
        have e := p.fed.screenMore (ab.mono_right p.sub) (fun h => tb (p.sub h)) no
          (by rwa [union_sdiff_of_subset p.sub])
        exact sweepA p.sub finish (.inr
          (restrictSep e (subset_insert _ _) Subset.rfl subset_union_right).symm)
      apply pruneStep hg p.sub hi d
      have less : A \ {i} ⊂ A := by rw [← erase_eq]; exact erase_ssubset hi
      exact ih _ less (fun h => ta (sdiff_subset h)) (fun h => ya (sdiff_subset h))
        (ab.mono_left sdiff_subset) (advance hg ty ta ya tb yb ab p.sub hi v d)
        (fun _ h => r _ (h.trans sdiff_subset))
    rwa [not_nonempty_iff_eq_empty.mp ne]
end
end Overlap

section
open Inactive.Tags Overlap
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
    {A B M : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

theorem Remaining.covariance (r : Remaining G R t y) (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (p : FirstBlock G t (R 3) M) :
    Overlap.Valid (under G M) t y (R 2 ∪ (R 3 \ M)) (R 3) := by
  obtain ⟨_,ta,tb,_,_,_⟩ := apart hr
  have na := r.pre hg hr hv
  have h := r.firstY hg hr na p
  have v := (r.split.resolve_left (fun a => na a.1)).2.1
  have d := (p.block hg na tb v).1
  apply (Overlap.score hr (by rw [union_assoc,union_eq_right.mpr sdiff_subset])
    (by simp [ta,tb])).mpr
  apply scoredLess (acyclic_subgraph hg (Front.underSub _ _)) hr (fun c => (hv c).anti (Front.underSub _ _))
    sdiff_subset _ d
  rwa [Finset.sdiff_sdiff_eq_self p.sub]

theorem Remaining.start2 (r : Remaining G R t y) (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (p : FirstBlock G t (R 3) M)
    (h : ∀ A ⊂ R 2, A.Nonempty → Locked (under G M) t y A (R 3) M) : H n G R := by
  have na := r.pre hg hr hv
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have b := (r.split.resolve_left (fun a => na a.1)).2.2.1
  have nt : t ∉ ancestors (under G M) {y} := by
    intro x
    obtain ⟨j,hj,q⟩ := anc_iff_reaches.mp x
    exact r.intercept (anc_iff_reaches.mpr ⟨_,hj,p.lift q⟩)
  have f := r.emptyA hg hr hv p
  apply r.via2 hg hr na p
  rw [hr.treatment,hr.outcome] at f ⊢
  apply Overlap.progress hg ty ta ya tb yb ab p (r.covariance hg hr hv p) nt b f
  intro S s ne
  rcases eq_or_ssubset_of_subset s with e|e
  · rw [e]
    exact locked r hg hr p na
  exact h S e ne

theorem necessary_oneA (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (size : (R 2).card ≤ 1) :
    H n G R := by
  refine final_reduction hg ?_ hr hv (Subset.refl (R 2)) (Subset.refl (R 3))
  intro S hs v r sa _
  obtain ⟨M,p⟩ := first_exists G t (S 3)
  apply r.start2 hg hs v p
  intro A u ne
  exact ((card_lt_card u).not_ge
    (((card_le_card sa).trans size).trans (card_pos.mpr ne))).elim

theorem Remaining.allInputs (r : Remaining G R t y) (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (need : ∀ i ∈ R 3, ¬ DSep G {t} {i} (R 3 \ {i})) : H n G R := by
  obtain ⟨M,p⟩ := first_exists G t (R 3)
  refine r.start2 hg hr hv p ?_
  intro A _ _ i hi d
  by_cases m : i ∈ M
  · exact (firstLink p (apart hr).2.2.1 m d).elim
  apply (need i hi (Front.restore M ?_ d)).elim
  exact fun j hj => mem_sdiff.mpr ⟨p.sub hj,fun w => m ((mem_singleton.mp w) ▸ hj)⟩

end

namespace Peeling
open Inactive.Tags
variable {n : ℕ} {G : Graph (Fin n)} {t y i j : Fin n}
  {X V M B S C L Z : Finset (Fin n)}

inductive Peel (G : Graph (Fin n)) (M : Finset (Fin n)) (y : Fin n)
    (S : Finset (Fin n)) : Finset (Fin n) → Prop
  | done : Peel G M y S ∅
  | drop (V : Finset (Fin n)) (i : Fin n) (hi : i ∈ V)
    (sep : DSep G M {i} (V.erase i ∪ S) ∨ DSep G {y} {i} (V.erase i ∪ S))
    (h : Peel G M y S (V.erase i)) : Peel G M y S V

theorem Peel.first (h : Peel G M y S V) (sub : X ⊆ V) (ne : X.Nonempty) :
    ∃ i ∈ X, ∃ W, X.erase i ⊆ W ∧ W ⊆ V.erase i ∧
    (DSep G M {i} (W ∪ S) ∨ DSep G {y} {i} (W ∪ S)) := by
  induction h with
  | done => exact (not_nonempty_empty (ne.mono sub)).elim
  | drop V i hi d _ ih =>
    by_cases m : i ∈ X
    · exact ⟨i,m,V.erase i,erase_subset_erase _ sub,Subset.rfl,d⟩
    obtain ⟨a,ha,W,p,q,r⟩ := ih (fun j hj => mem_erase.mpr ⟨ne_of_mem_of_not_mem hj m,sub hj⟩)
    exact ⟨a,ha,W,p,q.trans (erase_subset_erase _ (erase_subset _ _)),r⟩

theorem sepTip (ij : i ≠ j) (is' : i ∉ Z) (js : j ∉ Z) (im : i ∉ M)
    (tip : ∀ c ∈ ancestors G (M ∪ {j} ∪ insert i Z), i ∉ G c)
    (d : DSep G M {j} (insert i Z)) (link : ¬ DSep G M {i} (insert j Z)) :
    DSep G {i} {j} Z := by
  obtain ⟨P,pm,pj,pe⟩ := Marginal.colors d
  let L := ancestors G (M ∪ {j} ∪ insert i Z)
  have eq : M ∪ {i} ∪ insert j Z = M ∪ {j} ∪ insert i Z := by
    simp only [union_assoc,singleton_union]; rw [insert_comm]
  have hi : i ∈ L := ancSelf _ _ (mem_union_right _ (mem_insert_self _ _))
  have color (b) (hb : b ∈ G i) : P b ∨ b ∈ insert i Z := by
    by_contra! h
    apply link
    apply Marginal.sepOfPaint
    refine ⟨fun k => P k ∧ k ≠ i,fun k hk n =>
      ⟨pm _ hk (by simp [ne_of_mem_of_not_mem hk im, (not_or.mp (mem_insert.not.mp n)).2]),ne_of_mem_of_not_mem hk im⟩,
      fun k hk _ u => u.2 (mem_singleton.mp hk),?_⟩
    rw [eq]
    intro c hc a ha b' hb' an bn
    have f (k) (hk : k ∈ insert c (G c)) (kn : k ∉ insert j Z) :
        (P k ∧ k ≠ i) ↔ (c ≠ i ∧ P k) := by
      by_cases e : c = i
      · subst c
        simp only [ne_eq,not_true_eq_false,false_and,iff_false]
        rintro ⟨pk,ki⟩
        exact h.1 ((pe _ hi _ hk _ (mem_insert_of_mem hb)
          (fun u => (mem_insert.mp u).elim ki (fun m => kn (mem_insert_of_mem m))) h.2).mp pk)
      have ki : k ≠ i := by
        intro u; subst k; exact tip _ hc ((mem_insert.mp hk).resolve_left (Ne.symm e))
      simp [e,ki]
    dsimp only
    rw [f _ ha an,f _ hb' bn]
    by_cases e : c = i
    · simp [e]
    have nk (k) (hk : k ∈ insert c (G c)) (kn : k ∉ insert j Z) : k ∉ insert i Z := by
      intro m
      rcases mem_insert.mp m with rfl|m
      · exact tip _ hc ((mem_insert.mp hk).resolve_left (Ne.symm e))
      exact kn (mem_insert_of_mem m)
    exact and_congr Iff.rfl (pe _ hc _ ha _ hb' (nk _ ha an) (nk _ hb' bn))
  apply Marginal.sepOfPaint
  refine ⟨fun k => k = i ∨ P k,fun _ hk _ => .inl (mem_singleton.mp hk),?_,?_⟩
  · intro k hk _
    rw [mem_singleton.mp hk]
    exact not_or.mpr ⟨ij.symm,pj _ (mem_singleton_self _) (by simp [ij.symm,js])⟩
  intro c hc a ha b hb an bn
  have u : c ∈ L := Marginal.ancMono (by rw [union_assoc,union_assoc,singleton_union,singleton_union,singleton_union,insert_comm i]; exact subset_union_right) hc
  by_cases e : c = i
  · subst c
    have g (k) (hk : k ∈ insert i (G i)) (kn : k ∉ Z) : k = i ∨ P k := by
      rcases mem_insert.mp hk with rfl|hk
      · exact .inl rfl
      exact (color _ hk).elim Or.inr (fun h => .inl ((mem_insert.mp h).resolve_right kn))
    exact iff_of_true (g _ ha an) (g _ hb bn)
  have g (k) (hk : k ∈ insert c (G c)) : k ≠ i := by
    rintro rfl
    exact tip _ u ((mem_insert.mp hk).resolve_left (Ne.symm e))
  simp only [g _ ha,g _ hb,false_or]
  exact pe _ u _ ha _ hb (by simp [g _ ha,an]) (by simp [g _ hb,bn])

end Peeling

namespace Peeling
open Inactive.Tags
variable {n : ℕ} {G : Graph (Fin n)} {t y i j : Fin n}
  {X V M B S C L Z : Finset (Fin n)}
theorem appendSep (hg : Acyclic G) (a : DSep G {i} {j} Z)
    (b : DSep G M {i} Z) : DSep G M {i} (insert j Z) := by
  apply sepOne hg
  intro k hk l hl
  obtain rfl := mem_singleton.mp hl
  exact (Front.addCond hg (restrictSep b.symm (singleton_subset_iff.mpr hk) Subset.rfl
    subset_union_right) (.inl a)).symm

theorem Peel.tip (hg : Acyclic G) (h : Peel G M y S V) (iv : i ∈ V) (is' : i ∉ S)
    (im : i ∉ M) (iy : i ≠ y)
    (tip : ∀ c ∈ ancestors G (M ∪ {y} ∪ (V ∪ S)), i ∉ G c)
    (lm : ¬ DSep G M {i} (V.erase i ∪ S)) (ly : ¬ DSep G {y} {i} (V.erase i ∪ S))
    (ds : Disjoint V S) : False := by
  induction h with
  | done => exact notMem_empty _ iv
  | drop V j hj d _ ih =>
    by_cases a : i = j
    · subst j; exact d.elim lm ly
    let Z := (V.erase j).erase i ∪ S
    have ij : i ∉ Z := by simp [Z,is']
    have jj : j ∉ Z := by simp [Z,disjoint_left.mp ds hj]
    have ei : insert i Z = V.erase j ∪ S := by
      unfold Z; rw [← insert_union,insert_erase (mem_erase.mpr ⟨a,iv⟩)]
    have ej : insert j Z = V.erase i ∪ S := by
      unfold Z; rw [erase_right_comm,← insert_union,insert_erase (mem_erase.mpr ⟨Ne.symm a,hj⟩)]
    rw [← ei] at d
    rw [← ej] at lm ly
    have f : DSep G {i} {j} Z := by
      have eq : {j} ∪ insert i Z = V ∪ S := by rw [ei,singleton_union,← insert_union,insert_erase hj]
      rcases d with d|d
      · refine sepTip a ij jj im ?_ d lm
        rw [union_assoc,eq]
        exact fun c hc => tip c (Marginal.ancMono (union_subset_union subset_union_left Subset.rfl) hc)
      refine sepTip a ij jj (by simpa using iy) ?_ d ly
      rw [union_assoc,eq]
      exact fun c hc => tip c (Marginal.ancMono (union_subset_union subset_union_right Subset.rfl) hc)
    exact ih (mem_erase.mpr ⟨a,iv⟩)
      (fun c hc => tip c (Marginal.ancMono (union_subset_union Subset.rfl
        (union_subset_union (erase_subset _ _) Subset.rfl)) hc))
      (fun d => lm (appendSep hg f d)) (fun d => ly (appendSep hg f d)) (ds.mono_left (erase_subset _ _))

theorem covered (hg : Acyclic G) (q : Peel G M y S V) (sub : X ⊆ V)
    (dis : Disjoint V S) (vm : Disjoint V M) (yv : y ∉ V)
    (link : ∀ i ∈ X, ¬ DSep G M {i} (V.erase i ∪ S) ∧ ¬ DSep G {y} {i} (V.erase i ∪ S)) :
    X ⊆ ancestors G (M ∪ {y} ∪ ((V \ X) ∪ S)) := by
  classical
  let D := M ∪ {y} ∪ ((V \ X) ∪ S)
  obtain ⟨r,le⟩ := hg
  intro k hk
  by_contra hn
  obtain ⟨i,h,mx⟩ := (X.filter fun a => a ∉ ancestors G D).exists_max_image r
    ⟨k,mem_filter.mpr ⟨hk,hn⟩⟩
  obtain ⟨hi,no⟩ := mem_filter.mp h
  apply q.tip ⟨r,le⟩ (sub hi) (disjoint_left.mp dis (sub hi)) (disjoint_left.mp vm (sub hi))
    (ne_of_mem_of_not_mem (sub hi) yv) _ (link _ hi).1 (link _ hi).2 dis
  intro c hc e
  obtain ⟨a,ha,path⟩ := anc_iff_reaches.mp hc
  have na : a ∉ ancestors G D := fun l => no (Marginal.ancAlong (path.head e) l)
  have u : a ∈ X := by
    by_contra out
    apply na
    apply ancSelf
    rcases mem_union.mp ha with h|h
    · exact mem_union_left _ h
    rcases mem_union.mp h with h|h
    · exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨h,out⟩))
    exact mem_union_right _ (mem_union_right _ h)
  exact (not_lt_of_ge (mx a (mem_filter.mpr ⟨u,na⟩))) ((le c i e).trans_le (rank_le_reaches le path))

end Peeling

namespace Peeling
open Inactive.Tags
variable {n : ℕ} {G : Graph (Fin n)} {t y i j : Fin n}
  {X V M B S C L Z : Finset (Fin n)}

def Fence (G : Graph (Fin n)) (L S : Finset (Fin n)) (P : Fin n → Prop) :=
  ∀ k ∈ L, ∀ i ∈ insert k (G k), ∀ j ∈ insert k (G k), i ∉ S → j ∉ S → (P i ↔ P j)

def Near (G : Graph (Fin n)) (M S V : Finset (Fin n)) (i : Fin n) :=
  ∀ P : Fin n → Prop, (∀ j ∈ M, j ∉ V ∪ S → P j) →
    Fence G (ancestors G (M ∪ S)) (V ∪ S) P → P i

theorem Fence.path {P : Fin n → Prop} (h : Fence G (ancestors G L) Z P)
    (p : Reaches G i j) (hj : j ∈ L) (ni : i ∉ ancestors G Z) :
    P i ↔ P j := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | @head a b e q ih =>
    have bn : b ∉ ancestors G Z := fun z => ni (paClosed _ _ z e)
    exact (h b (anc_iff_reaches.mpr ⟨j,hj,q⟩) a (mem_insert_of_mem e) b (mem_insert_self _ _)
      (fun l => ni (ancSelf _ _ l)) (fun l => bn (ancSelf _ _ l))).trans (ih bn)

theorem Peel.noExit (u : Peel G M y S V)
    (near : Near G M S V i) (free : i ∉ V ∪ S)
    (edge : i ∈ G j) (js : j ∉ ancestors G S)
    (ay : ∀ a ∈ V, Reaches G j a → Reaches G a y)
    (hit : j ∈ ancestors G V) : False := by
  induction u with
  | done =>
    obtain ⟨k,hk,_⟩ := anc_iff_reaches.mp hit
    exact notMem_empty _ hk
  | drop V a ha d _ ih =>
    have sub := union_subset_union (erase_subset a V) (Subset.refl S)
    by_cases h : j ∈ ancestors G (V.erase a)
    · exact ih (fun P t f => near P (fun k hk l => t k hk (fun w => l (sub w)))
        (fun k hk b hb c hc z w => f _ hk _ hb _ hc (fun r => z (sub r)) (fun r => w (sub r))))
        (fun e => free (sub e)) (fun k hk => ay k (mem_of_mem_erase hk)) h
    obtain ⟨b,hb,path⟩ := anc_iff_reaches.mp hit
    have ba : b = a := by_contra fun ne =>
      h (anc_iff_reaches.mpr ⟨_,mem_erase.mpr ⟨ne,hb⟩,path⟩)
    subst b
    have no : j ∉ ancestors G (V.erase a ∪ S) := by
      intro e
      obtain ⟨k,hk,q⟩ := anc_iff_reaches.mp e
      exact (mem_union.mp hk).elim (fun z => h (anc_iff_reaches.mpr ⟨k,z,q⟩))
        (fun z => js (anc_iff_reaches.mpr ⟨k,z,q⟩))
    have an : a ∉ ancestors G (V.erase a ∪ S) := fun z => no (Marginal.ancAlong path z)
    have out (k) (hk : k ∉ ancestors G (V.erase a ∪ S)) :
        k ∉ V.erase a ∪ S := fun z => hk (ancSelf _ _ z)
    rcases d with d|d
    · obtain ⟨P,m,x,f⟩ := Marginal.colors d
      have ip : P i := by
        apply near P (fun k hk l => m k hk (fun w => l (sub w)))
        have ss : M ∪ S ⊆ M ∪ {a} ∪ (V.erase a ∪ S) :=
          union_subset_union subset_union_left subset_union_right
        exact fun k hk b hb c hc z w => f k (Marginal.ancMono ss hk) b hb c hc
          (fun l => z (sub l)) (fun l => w (sub l))
      have ma := mem_union_left (V.erase a ∪ S) (mem_union_right M (mem_singleton_self a))
      have jp := (f j (anc_iff_reaches.mpr ⟨_,ma,path⟩) i (mem_insert_of_mem edge)
        j (mem_insert_self _ _) (fun w => free (sub w)) (out _ no)).mp ip
      exact x a (mem_singleton_self _) (out _ an) ((Fence.path f path ma no).mp jp)
    obtain ⟨P,m,x,f⟩ := Marginal.colors d
    have endy := ay a ha path
    have hy := mem_union_left (V.erase a ∪ S) (mem_union_left ({a} : Finset (Fin n)) (mem_singleton_self y))
    have yn : y ∉ ancestors G (V.erase a ∪ S) := fun z => an (Marginal.ancAlong endy z)
    exact x a (mem_singleton_self _) (out _ an)
      ((Fence.path f endy hy an).mpr (m y (mem_singleton_self _) (out _ yn)))

end Peeling

namespace Peeling
open Inactive.Tags
variable {n : ℕ} {G : Graph (Fin n)} {t y i j : Fin n}
  {X V M B S C L Z : Finset (Fin n)}
structure Wall (G : Graph (Fin n)) (M S C : Finset (Fin n)) (P : Fin n → Prop) : Prop where
  yes : ∀ i ∈ M, i ∉ S → P i
  no : ∀ i ∈ C, i ∉ S → ¬ P i
  edge : Fence G (ancestors G (M ∪ C ∪ S)) S P
  localize : ∀ k ∈ ancestors G (M ∪ C ∪ S), ∀ i ∈ insert k (G k),
    i ∉ S → P i → k ∈ ancestors G (M ∪ S)

theorem wall (h : DSep G M C S) : ∃ P, Wall G M S C P := by
  obtain ⟨P,m,x,f⟩ := Marginal.colors h
  have loc (k) (hk : k ∈ ancestors G (M ∪ C ∪ S)) (i) (hi : i ∈ insert k (G k))
      (is' : i ∉ S) (p : P i) : k ∈ ancestors G (M ∪ S) := by
    by_contra out
    have ns : k ∉ ancestors G S := fun a => out (Marginal.ancMono subset_union_right a)
    have nk : k ∉ S := fun a => ns (ancSelf _ _ a)
    obtain ⟨b,hb,e⟩ := anc_iff_reaches.mp hk
    have l : b ∈ C := by
      rcases mem_union.mp hb with b|b
      · exact (mem_union.mp b).resolve_left (fun u => out (anc_iff_reaches.mpr
          ⟨_,mem_union_left _ u,e⟩))
      exact (ns (anc_iff_reaches.mpr ⟨_,b,e⟩)).elim
    have q := (f k hk i hi k (mem_insert_self _ _) is' nk).mp p
    exact x b l (fun a => ns (anc_iff_reaches.mpr ⟨b,a,e⟩)) ((Fence.path f e hb ns).mp q)
  exact ⟨P,m,x,f,loc⟩

theorem Wall.inner {P : Fin n → Prop} (h : Wall G M S (V \ X) P)
    (hg : Acyclic G) (q : Peel G M y S V) (sub : X ⊆ V)
    (dis : Disjoint V S) (vm : Disjoint V M) (yv : y ∉ V)
    (link : ∀ i ∈ X, ¬ DSep G M {i} (V.erase i ∪ S) ∧ ¬ DSep G {y} {i} (V.erase i ∪ S)) :
    ∀ x ∈ X, P x := by
  have cov := covered hg q sub dis vm yv link
  let L := M ∪ (V \ X) ∪ S
  intro x hx
  by_contra nx
  apply (link x hx).1
  apply Marginal.sepOfPaint
  refine ⟨fun a => P a ∧ Near G M S V a,?_,fun a ha _ z => nx ((mem_singleton.mp ha) ▸ z.1),?_⟩
  · intro a ha e
    exact ⟨h.yes _ ha (fun g => e (mem_union_right _ g)),fun _ g _ => g a ha
      (fun u => (mem_union.mp u).elim (disjoint_right.mp vm ha) (fun r => e (mem_union_right _ r)))⟩
  rw [union_assoc,← union_assoc ({x} : Finset (Fin n)),singleton_union,insert_erase (sub hx)]
  intro k hk i hi j hj iz jz
  have ns (a) (z : a ∉ V.erase x ∪ S) : a ∉ S := fun g => z (mem_union_right _ g)
  have free (a) (z : a ∉ V.erase x ∪ S) (p : P a) : a ∉ V ∪ S := by
    intro u
    have ne : a ≠ x := by rintro rfl; contradiction
    exact z ((mem_union.mp u).elim (fun r => mem_union_left _ (mem_erase.mpr ⟨ne,r⟩))
      (mem_union_right _))
  by_cases u : k ∈ ancestors G L
  · have e := h.edge k u i hi j hj (ns _ iz) (ns _ jz)
    have nextStep (a) (ha : a ∈ insert k (G k)) (z : a ∉ V.erase x ∪ S)
        (b) (hb : b ∈ insert k (G k)) (w : b ∉ V.erase x ∪ S) (pa : P a) (pb : P b)
        (a' : Near G M S V a) : Near G M S V b := fun Q g f =>
      (f _ (h.localize _ u a ha (ns _ z) pa) a ha b hb (free _ z pa) (free _ w pb)).mp (a' _ g f)
    exact ⟨fun a => ⟨e.mp a.1,nextStep i hi iz j hj jz a.1 (e.mp a.1) a.2⟩,
      fun b => ⟨e.mpr b.1,nextStep j hj jz i hi iz b.1 (e.mpr b.1) b.2⟩⟩
  have hit : k ∈ ancestors G V := by
    obtain ⟨a,ha,r⟩ := anc_iff_reaches.mp hk
    rcases mem_union.mp ha with g|g
    · exact (u (anc_iff_reaches.mpr ⟨_,mem_union_left _ (mem_union_left _ g),r⟩)).elim
    rcases mem_union.mp g with g|g
    · exact anc_iff_reaches.mpr ⟨_,g,r⟩
    exact (u (anc_iff_reaches.mpr ⟨_,mem_union_right _ g,r⟩)).elim
  have ay (a) (ha : a ∈ V) (p : Reaches G k a) : Reaches G a y := by
    have na : a ∉ ancestors G L := fun m => u (Marginal.ancAlong p m)
    have ax : a ∈ X := by_contra fun e => na (ancSelf _ _
      (mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨ha,e⟩))))
    obtain ⟨b,hb,r⟩ := anc_iff_reaches.mp (cov ax)
    have nb : b ∉ L := fun m => na (anc_iff_reaches.mpr ⟨b,m,r⟩)
    have by' : b = y := by
      simp only [L,mem_union,mem_singleton] at hb nb
      tauto
    rwa [← by']
  have out (a) (ha : a ∈ insert k (G k)) (z : a ∉ V.erase x ∪ S) :
      ¬ (P a ∧ Near G M S V a) := by
    rintro ⟨pa,n⟩
    rcases mem_insert.mp ha with rfl|e
    · apply u
      have m : a ∈ ancestors G (M ∪ S) := by
        apply n
        · exact fun _ g _ => ancSelf _ _ (mem_union_left _ g)
        intro c hc i hi j hj _ _
        have f (i) (hi : i ∈ insert c (G c)) : i ∈ ancestors G (M ∪ S) :=
          (mem_insert.mp hi).elim (fun e => e.symm ▸ hc) (fun u => paClosed _ _ hc u)
        exact iff_of_true (f _ hi) (f _ hj)
      exact Marginal.ancMono (union_subset_union subset_union_left Subset.rfl) m
    exact q.noExit n (free _ z pa) e (fun g => u (Marginal.ancMono subset_union_right g)) ay hit
  exact iff_of_false (out _ hi iz) (out _ hj jz)
end Peeling

namespace Peeling
open Inactive.Tags
variable {n : ℕ} {G : Graph (Fin n)} {t y i j : Fin n}
  {X V M B S C L Z : Finset (Fin n)}

theorem tight {P : Fin n → Prop} (h : Wall G M S C P) :
    Wall G M S C (fun i => P i ∧ i ∈ ancestors G (M ∪ C ∪ S)) := by
  refine ⟨fun i hi n => ⟨h.yes _ hi n,ancSelf _ _ (mem_union_left _ (mem_union_left _ hi))⟩,
    fun i hi n u => h.no _ hi n u.1,?_,fun k hk i hi e u => h.localize _ hk _ hi e u.1⟩
  intro c hc a ha b hb an bn
  have u (i) (hi : i ∈ insert c (G c)) : i ∈ ancestors G (M ∪ C ∪ S) :=
    (mem_insert.mp hi).elim (fun e => e.symm ▸ hc) (fun m => paClosed _ _ hc m)
  exact and_congr (h.edge _ hc _ ha _ hb an bn) (iff_of_true (u _ ha) (u _ hb))

theorem Wall.lift {P : Fin n → Prop} (h : Wall G M S C P)
    (xs : X ⊆ ancestors G (M ∪ C ∪ S))
    (ix : i ∈ X) (pi : P i) (w : Z ⊆ V) (v : V ⊆ X ∪ C) (zx : X ⊆ insert i Z)
    (d : DSep G {i} B (Z ∪ S)) :
    DSep G {i} B (V ∪ S) := by
  obtain ⟨Q,q,r,f⟩ := Marginal.colors d
  let L := M ∪ C ∪ S
  let U := {i} ∪ B ∪ (Z ∪ S)
  have zz := union_subset_union w (Subset.refl S)
  apply Marginal.sepOfPaint
  refine ⟨fun a => P a ∧ Q a,fun a ha l =>
    ⟨(mem_singleton.mp ha).symm ▸ pi,q _ ha (fun z => l (zz z))⟩,
    fun a ha l u => r _ ha (fun z => l (zz z)) u.2,?_⟩
  intro k hk a ha b hb an bn
  have zu : Z ∪ S ⊆ U := subset_union_right
  have xu : X ⊆ U := zx.trans (insert_subset (mem_union_left _ (mem_union_left _
    (mem_singleton_self _))) (subset_union_left.trans zu))
  have su : S ⊆ U := subset_union_right.trans zu
  obtain ⟨j,hj,path⟩ := anc_iff_reaches.mp hk
  have jp : j ∈ U ∨ j ∈ C := by
    rcases mem_union.mp hj with g|g
    · exact .inl (mem_union_left _ g)
    rcases mem_union.mp g with g|g
    · exact (mem_union.mp (v g)).imp (fun e => xu e) id
    exact .inl (su g)
  by_cases l : k ∈ ancestors G L
  · have p := h.edge k l a ha b hb (fun m => an (mem_union_right _ m)) (fun m => bn (mem_union_right _ m))
    by_cases e : k ∈ ancestors G U
    · exact and_congr p (f _ e _ ha _ hb (fun z => an (zz z)) (fun z => bn (zz z)))
    have ns : k ∉ ancestors G S := fun z => e (Marginal.ancMono su z)
    have g := jp.resolve_left (fun j' => e (anc_iff_reaches.mpr ⟨j,j',path⟩))
    have jn : j ∉ S := fun z => ns (anc_iff_reaches.mpr ⟨j,z,path⟩)
    have pn : ¬ P k := fun a' => h.no _ g jn ((h.edge.path path
      (mem_union_left _ (mem_union_right _ g)) ns).mp a')
    have pa : ¬ P a := fun a' => pn ((h.edge k l _ ha _ (mem_insert_self _ _)
      (fun m => an (mem_union_right _ m)) (fun m => ns (ancSelf _ _ m))).mp a')
    exact iff_of_false (fun g => pa g.1) (fun g => pa (p.mpr g.1))
  have ju : j ∈ U := jp.resolve_right (fun m => l (anc_iff_reaches.mpr
    ⟨j,mem_union_left _ (mem_union_right _ m),path⟩))
  have ns : k ∉ ancestors G (V ∪ S) := by
    intro p
    obtain ⟨c,hc,u⟩ := anc_iff_reaches.mp p
    apply l
    apply Marginal.ancAlong u
    rcases mem_union.mp hc with g|g
    · rcases mem_union.mp (v g) with g|g
      · exact xs g
      exact ancSelf _ _ (mem_union_left _ (mem_union_right _ g))
    exact ancSelf _ _ (mem_union_right _ g)
  have out := fun u => ns (Marginal.ancMono zz u)
  have jb : j ∈ B := by
    rcases mem_union.mp hj with g|g
    · exact (mem_union.mp g).resolve_left fun ji =>
        l (Marginal.ancAlong path (xs ((mem_singleton.mp ji).symm ▸ ix)))
    exact (ns (anc_iff_reaches.mpr ⟨j,g,path⟩)).elim
  have kn : ¬ Q k := fun pk =>
    r _ jb (fun m => out (anc_iff_reaches.mpr ⟨j,m,path⟩)) ((Fence.path f path ju out).mp pk)
  have no (a) (ha : a ∈ insert k (G k)) (n : a ∉ V ∪ S) : ¬ (P a ∧ Q a) := fun h' =>
    kn ((f _ (anc_iff_reaches.mpr ⟨_,ju,path⟩) _ ha _ (mem_insert_self _ _)
      (fun m => n (zz m)) (fun m => out (ancSelf _ _ m))).mp h'.2)
  exact iff_of_false (no _ ha an) (no _ hb bn)

theorem exchange (hg : Acyclic G) (q : Peel G M y S V) (sub : X ⊆ V)
    (dis : Disjoint V S) (vm : Disjoint V M) (yv : y ∉ V)
    (d : DSep G M (V \ X) S) (ne : X.Nonempty) :
    ∃ i ∈ X, DSep G M {i} (V.erase i ∪ S) ∨ DSep G {y} {i} (V.erase i ∪ S) := by
  by_contra! no
  obtain ⟨P,h⟩ := wall d
  have xs := (tight h).inner hg q sub dis vm yv no
  obtain ⟨i,hi,W,z,w,a⟩ := q.first sub ne
  have v : V.erase i ⊆ X ∪ (V \ X) := by
    rw [union_sdiff_of_subset sub]
    exact erase_subset _ _
  have u : X ⊆ insert i W := by
    intro j hj
    by_cases e : j = i
    · simp [e]
    exact mem_insert_of_mem (z (mem_erase.mpr ⟨e,hj⟩))
  rcases a with a|a
  · exact (no i hi).1 (h.lift (fun j hj => (xs _ hj).2) hi (xs _ hi).1 w v u a.symm).symm
  exact (no i hi).2 (h.lift (fun j hj => (xs _ hj).2) hi (xs _ hi).1 w v u a.symm).symm
end Peeling

namespace Peeling
open Inactive.Tags Overlap
section
variable {n : ℕ} {G : Graph (Fin n)} {t y i : Fin n}
    {A V B M E Z : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

theorem allLeft (s : DSep G M A E) : Peel G M y E A := by
  induction A using Finset.strongInduction with
  | H A ih =>
    by_cases a : A.Nonempty
    · obtain ⟨i,hi⟩ := a
      exact .drop A i hi (.inl (sepMove s hi))
        (ih _ (erase_ssubset hi) (restrictSep s (erase_subset _ _) Subset.rfl subset_union_right))
    rw [not_nonempty_iff_eq_empty.mp a]
    exact .done

theorem fullPeel (hg : Acyclic G) (ty : t ≠ y) (ta : t ∉ A) (ya : y ∉ A)
    (tb : t ∉ Z) (yb : y ∉ Z) (ab : Disjoint A Z)
    (mz : M ⊆ Z) (fd : Fed G t M) (p : t ∈ ancestors (under G M) Z)
    (out : t ∉ ancestors (under G M) (Z \ M))
    (v : Overlap.Valid (under G M) t y (A ∪ (Z \ M)) Z)
    (nt : t ∉ ancestors (under G M) {y})
    (all : ∀ i ∈ Z, ¬ DSep (under G M) {t} {i} (Z \ {i})) :
    Peel (under G M) M y (Z \ M) A := by
  induction A using Finset.strongInduction with
  | H A ih =>
    by_cases ne : A.Nonempty
    · have ac := acyclic_subgraph hg (Front.underSub G M)
      rcases choice ac ty ta ya tb yb ab mz v nt p ne (fun i hi d => (all i hi d).elim)
        with s|⟨i,hi,d⟩
      · have e := fd.screenMore (ab.mono_right mz) (fun h => tb (mz h)) out
          (by rwa [union_sdiff_of_subset mz])
        exact allLeft (restrictSep e (subset_insert _ _) Subset.rfl subset_union_right).symm
      apply Peel.drop A i hi
      · rw [erase_eq]; exact Or.symm d
      rw [erase_eq]
      have less : A \ {i} ⊂ A := by rw [← erase_eq]; exact erase_ssubset hi
      exact ih _ less (fun h => ta (sdiff_subset h)) (fun h => ya (sdiff_subset h))
        (ab.mono_left sdiff_subset) (advance hg ty ta ya tb yb ab mz hi v d)
    rw [not_nonempty_iff_eq_empty.mp ne]
    exact .done

theorem movePredictor (hg : Acyclic G) (ty : t ≠ y) (ta : t ∉ A) (ya : y ∉ A)
    (tb : t ∉ B) (yb : y ∉ B) (ab : Disjoint A B) (p : FirstBlock G t B M)
    (v : Overlap.Valid (under G M) t y (A ∪ (B \ M)) B) (nt : t ∉ ancestors (under G M) {y})
    (q : t ∈ ancestors G B) (ne : A.Nonempty) :
    ∃ i ∈ A, Delete (under G M) y A M (B \ M) i := by
  let K := under G M
  have ac := acyclic_subgraph hg (Front.underSub G M)
  obtain ⟨Z,zb,s,red⟩ := minimal ac tb
  have mz : M ⊆ Z := by
    intro i hi
    by_contra no
    exact firstLink p tb hi (missed ac s zb (p.sub hi) no (ne_of_mem_of_not_mem (p.sub hi) tb))
  let C := B \ Z
  let S := Z \ M
  have cb : C ⊆ B := sdiff_subset
  have sb : S ⊆ B := sdiff_subset.trans zb
  have cz : Disjoint C Z := sdiff_disjoint
  have cs : Disjoint C S := cz.mono_right sdiff_subset
  have cm := cz.mono_right mz
  have sz : M ∪ S = Z := union_sdiff_of_subset mz
  have bl : C ∪ S = B \ M := by
    ext i
    by_cases h : i ∈ M
    · simp [C,S,h,mz h]
    by_cases l : i ∈ Z
    · simp [C,S,h,l,zb l]
    simp [C,S,h,l]
  have out : t ∉ ancestors K S := by
    intro z
    obtain ⟨i,h,r⟩ := anc_iff_reaches.mp z
    exact (mem_sdiff.mp h).2 ((p _).mpr ⟨sb h,p.lift r⟩)
  have path : t ∈ ancestors K Z := by
    obtain ⟨i,h,r⟩ := anc_iff_reaches.mp (firstPath p q)
    exact anc_iff_reaches.mpr ⟨i,mz ((p _).mpr ⟨h,p.lift r⟩),r⟩
  have d : DSep K C {t} (M ∪ S) := by
    rw [sz]
    exact (nestedSep ac tb s Subset.rfl zb cb).symm
  have sep := p.fed.screenMore cm (fun h => tb (p.sub h)) out d
  have screen : DSep K M C S := (restrictSep sep (subset_insert _ _) Subset.rfl subset_union_right).symm
  have eq : A ∪ C ∪ S = A ∪ (B \ M) := by rw [union_assoc,bl]
  have v' : Overlap.Valid K t y (A ∪ C ∪ S) Z := by
    intro c N x
    rw [← v c N x,integral,integral,← eq]
    have e : A ∪ C ∪ S ∪ Z = A ∪ C ∪ S ∪ B := by
      rw [union_assoc,union_eq_right.mpr (show S ⊆ Z from sdiff_subset),union_assoc A,
        show C ∪ Z = B from sdiff_union_of_subset zb,union_assoc (A ∪ C) S B,union_eq_right.mpr sb,
        union_assoc,union_eq_right.mpr cb]
    rw [e]
    exact sum_congr rfl fun _ _ => by rw [s c N]
  have h := fullPeel hg ty (by simp [ta,show t ∉ C from fun m => tb (cb m)])
    (by simp [ya,show y ∉ C from fun m => yb (cb m)])
    (fun m => tb (zb m)) (fun m => yb (zb m)) (disjoint_union_left.mpr ⟨ab.mono_right zb,cz⟩)
    mz p.fed path out v' nt red
  have ds : Disjoint (A ∪ C) S := disjoint_union_left.mpr ⟨ab.mono_right sb,cs⟩
  have vm : Disjoint (A ∪ C) M := disjoint_union_left.mpr ⟨ab.mono_right p.sub,cm⟩
  have ys : y ∉ A ∪ C := by simp [ya,show y ∉ C from fun m => yb (cb m)]
  have e : (A ∪ C) \ A = C := by
    ext i
    by_cases a : i ∈ A
    · simp [a,disjoint_left.mp (ab.mono_right cb) a]
    simp [a]
  obtain ⟨i,hi,u⟩ := exchange ac h subset_union_left ds vm ys (by rw [e]; exact screen) ne
  have j : (A ∪ C).erase i ∪ S = (A \ {i}) ∪ (B \ M) := by
    rw [← bl,← union_assoc,erase_eq]
    congr 1
    ext k
    by_cases a : k = i <;> simp [a,disjoint_left.mp (ab.mono_right cb) hi]
  rw [j] at u
  exact ⟨i,hi,u.symm⟩
end
end Peeling

namespace Peeling
open Inactive.Tags Overlap
section
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
    {A B M : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

theorem finish (hg : Acyclic G) (ty : t ≠ y) (ta : t ∉ A) (ya : y ∉ A)
    (tb : t ∉ B) (yb : y ∉ B) (ab : Disjoint A B) (p : FirstBlock G t B M)
    (v : Overlap.Valid (under G M) t y (A ∪ (B \ M)) B) (nt : t ∉ ancestors (under G M) {y})
    (q : t ∈ ancestors G B)
    (last : H_2 n G ![{t},{y},∅,M,B \ M,B]) :
    H_2 n G ![{t},{y},A,M,B \ M,B] := by
  induction A using Finset.strongInduction with
  | H A ih =>
    by_cases ne : A.Nonempty
    · obtain ⟨i,hi,d⟩ := movePredictor hg ty ta ya tb yb ab p v nt q ne
      apply pruneStep hg p.sub hi d
      have less : A \ {i} ⊂ A := by rw [← erase_eq]; exact erase_ssubset hi
      exact ih _ less (fun h => ta (sdiff_subset h)) (fun h => ya (sdiff_subset h))
        (ab.mono_left sdiff_subset) (advance hg ty ta ya tb yb ab p.sub hi v d)
    rwa [not_nonempty_iff_eq_empty.mp ne]

theorem complete (r : Remaining G R t y) (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) : H n G R := by
  obtain ⟨M,p⟩ := first_exists G t (R 3)
  have na := r.pre hg hr hv
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have b := (r.split.resolve_left (fun a => na a.1)).2.2.1
  have nt : t ∉ ancestors (under G M) {y} := by
    intro x
    obtain ⟨j,hj,q⟩ := anc_iff_reaches.mp x
    exact r.intercept (anc_iff_reaches.mpr ⟨_,hj,p.lift q⟩)
  have f := r.emptyA hg hr hv p
  apply r.via2 hg hr na p
  rw [hr.treatment,hr.outcome] at f ⊢
  exact finish hg ty ta ya tb yb ab p (r.covariance hg hr hv p) nt b f
end
end Peeling

theorem necessary : Formula.SetNecessary F H :=
  necessary_of_remaining (fun _ _ hg _ _ _ hr hv r => Peeling.complete r hg hr hv)

end IdTheory.Discovered.Shape44

example : IdTheory.Formula.SetNecessary IdTheory.Discovered.Shape44.F IdTheory.Discovered.Shape44.H :=
  IdTheory.Discovered.Shape44.necessary

example : IdTheory.Formula.SetNecessaryMixed IdTheory.Discovered.Shape44.F IdTheory.Discovered.Shape44.H :=
  IdTheory.Formula.SetNecessary.mixed IdTheory.Discovered.Shape44.necessary

#print axioms IdTheory.Discovered.Shape44.necessary
