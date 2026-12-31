import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetNecessity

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
/-
  Step13 and Step6 contain the two smaller set proofs. The Shape30
  argument starts after "end Step6". The theorem necessary is at the end.

  * removal_preserves handles both kinds of deletion. via1 and via2
    transport validity to the two smaller formulas.
  * Relay.propagate replaces a treatment outside the ancestral margin
    by a vertex with a path to it. Its score must equal P(y).
  * Probe.contact finds an ancestral component meeting Y and avoiding A.
    If the component also met A, a perturbation supported on its families
    would give a strict inequality contradicting validity.
  * Pole varies one conditional table along a line. After clearing
    denominators, identities on positive models hold on the entire line.
    We isolate a zero of one B marginal while keeping the other required
    factors nonzero. Probe.notAbove uses this to exclude Y being an
    ancestor of B, first removing elements of B that separate from Y
    given the rest.
  * If neither reduction applies, Y must then reach A. Signal.transmit
    sends a noisy indicator of Y along such a path. Signal.probe derives
    two possible moment identities. A variance argument, the polynomial
    argument above and path models exclude the remaining possibilities.
    Probe.conclude verifies the required separations and dependencies on
    the subgraph used for this construction.
-/

namespace Step13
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

end Step13
namespace Step6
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

noncomputable def score (P : (∀ i, Fin (card i)) → ℝ) (t y : Fin n)
    (A B : Finset (Fin n)) (x : ∀ i, Fin (card i)) : ℝ :=
  ∑ z ∈ off (A ∪ B) x,
    cond P A (insert t B) z * (cond P B ∅ z * cond P {y} A z)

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

end Step6
open SetTools
set_option maxHeartbeats 1200000
-- Sums over assignments and averages, adapted from SetShape28.
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {A B U X Y Z T S : Finset ι}
variable {f g : (∀ i, V i) → ℝ}

/- Sums and dependence on coordinates. -/
/-- Sum over all values on A, leaving the other coordinates fixed. -/
private def sm (A : Finset ι) (f : (∀ i, V i) → ℝ) (x : ∀ i, V i) :=
  ∑ z ∈ off A x, f z

/-- Changing values within A cannot change the value of f. -/
private def Free (A : Finset ι) (f : (∀ i, V i) → ℝ) : Prop :=
  ∀ x z, (∀ i ∉ A, z i = x i) → f z = f x

private lemma sm_empty (f : (∀ i, V i) → ℝ) : sm ∅ f = f := by
  funext x
  simp [sm, off_empty]

private lemma sm_union (h : Disjoint A B) (f : (∀ i, V i) → ℝ) :
    sm (A ∪ B) f = sm A (sm B f) := by
  induction B using Finset.induction_on generalizing f with
  | empty => rw [union_empty, sm_empty]
  | @insert b B hb ih =>
    obtain ⟨ha, h⟩ := disjoint_insert_right.mp h
    rw [union_insert]
    funext x
    have e := congrFun (ih h (fun z => ∑ u : V b, f (Function.update z b u))) x
    simpa only [sm, sum_off_insert hb, sum_off_insert (show b ∉ A ∪ B by simp [ha, hb])]
      using e

private lemma sm_comm (h : Disjoint A B) (f : (∀ i, V i) → ℝ) :
    sm A (sm B f) = sm B (sm A f) := by
  rw [← sm_union h, union_comm, sm_union h.symm]

private lemma Free.sm {A B : Finset ι} (hf : Free A f) (h : Disjoint A B) :
    Free A (sm B f) := by
  induction B using Finset.induction_on generalizing f with
  | empty => rwa [sm_empty]
  | @insert b B hb ih =>
    obtain ⟨_, h⟩ := disjoint_insert_right.mp h
    have aux : Free A (fun z => ∑ u : V b, f (Function.update z b u)) := by
      intro x z e
      refine sum_congr rfl fun u _ => hf _ _ ?_
      intro i hi
      by_cases he : i = b
      · subst i; simp
      · simp only [Function.update_of_ne he, e i hi]
    intro x z e
    simpa only [sm, sum_off_insert hb] using ih aux h x z e

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
private lemma Free.mul (hf : Free A f) (hg : Free A g) : Free A (f * g) := by
  intro x z e
  simp only [Pi.mul_apply, hf x z e, hg x z e]

private lemma sm_mul (hf : Free A f) (g : (∀ i, V i) → ℝ) :
    sm A (f * g) = f * sm A g := by
  funext x
  simp only [sm, Pi.mul_apply, Finset.mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [hf x z (mem_filter.mp hz).2]

private lemma sm_marg (h : Disjoint A B) (f : (∀ i, V i) → ℝ) :
    sm A (marg f (A ∪ B)) = marg f B := by
  induction A using Finset.induction_on with
  | empty => rw [empty_union, sm_empty]
  | @insert a A ha ih =>
    obtain ⟨hb, h⟩ := disjoint_insert_left.mp h
    funext x
    rw [← ih h]
    simp only [sm, insert_union, sum_off_insert ha,
      sum_marg_insert f (show a ∉ A ∪ B by simp [ha, hb])]


private abbrev pr (A B : Finset ι) := cond M.joint A B
private lemma pf (hy : Disjoint A Y) (hu : Disjoint A U) : Free A (pr M Y U) := by
  intro x z e
  apply cond_congr
  exact fun i hi => e i (disjoint_left.mp (disjoint_union_right.mpr ⟨hy,hu⟩).symm hi)

private lemma chain (T Y U : Finset ι) :
    pr M T U * pr M Y (T ∪ U) = pr M (T ∪ Y) U := by
  funext x
  rw [Pi.mul_apply,pr,pr,pr,← condChain,union_comm Y T]

private lemma sm_p (hy : Disjoint A Y) (hu : Disjoint A U) :
    sm A (pr M (A ∪ Y) U) = pr M Y U := by
  funext x
  have h := congrFun (sm_marg (disjoint_union_right.mpr ⟨hy,hu⟩) M.joint) x
  simp only [pr, cond, union_assoc, sm] at h ⊢
  rw [← h, Finset.sum_div]
  refine sum_congr rfl fun z hz => ?_
  have e := (mem_filter.mp hz).2
  rw [marg_congr _ U (z' := x) fun i hi => e i (disjoint_left.mp hu.symm hi)]

private lemma p_empty (U : Finset ι) : pr M ∅ U = 1 := by
  funext z
  simp only [pr, cond, empty_union, Pi.one_apply, div_self (massPos M _ _)]

private lemma sm_one (hu : Disjoint A U) : sm A (pr M A U) = 1 := by
  simpa only [union_empty, p_empty] using sm_p M (Y := ∅) (A := A) (by simp) hu

private lemma total (hy : Disjoint A Y) (hu : Disjoint A U) :
    sm A (pr M A U * pr M Y (A ∪ U)) = pr M Y U := by
  rw [chain, sm_p M hy hu]

private lemma ci (hg : Acyclic G) (h : DSep G X Z U) :
    pr M X (Z ∪ U) = pr M X U := funext (markov hg M h)

private lemma pn (U W : Finset ι) (x : ∀ i, V i) : pr M U W x ≠ 0 :=
  div_ne_zero (massPos M _ _) (massPos M _ _)

private lemma bayes (X Y U : Finset ι) :
    pr M X U * pr M Y (X ∪ U) = pr M Y U * pr M X (Y ∪ U) := by
  rw [chain,chain,union_comm X]

private lemma reverse (X Y U : Finset ι) :
    pr M Y (X ∪ U) = pr M Y U * pr M X (Y ∪ U) / pr M X U := by
  rw [← bayes]
  funext x
  simp only [Pi.div_apply, Pi.mul_apply,mul_div_cancel_left₀ _ (pn M _ _ _)]

private def term (T Y A B : Finset ι) :=
  pr M B A * (pr M T (Y ∪ (A ∪ B)) * pr M Y B)

private def ratio (Y : Finset ι) (f : (∀ i, V i) → ℝ) :=
  f / sm Y f

private def score (T Y A B : Finset ι) :=
  sm A (pr M A ∅ * ratio Y (sm B (term M T Y A B)))

private lemma ratio_mul (hf : Free Y f) (hn : ∀ x, f x ≠ 0) :
    ratio Y (f * g) = ratio Y g := by
  rw [ratio,ratio,sm_mul hf]
  funext x
  simp only [Pi.div_apply,Pi.mul_apply,mul_div_mul_left _ _ (hn x)]

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
private lemma Free.div (hf : Free A f) (hg : Free A g) : Free A (f / g) := by
  intro x z e
  simp only [Pi.div_apply, hf x z e, hg x z e]

private lemma tform (T Y A B : Finset ι) :
    term M T Y A B = pr M T A * pr M (B ∪ Y) (T ∪ A) *
       (pr M Y B / pr M Y (B ∪ A)) := by
  have h : pr M B A * pr M Y (B ∪ A) * pr M T (Y ∪ (A ∪ B)) =
      pr M T A * pr M (B ∪ Y) (T ∪ A) := by
    rw [chain,show Y ∪ (A ∪ B) = B ∪ Y ∪ A by ac_rfl,chain,chain]
    rw [union_comm _ T]
  rw [← h, term]
  funext x
  simp only [Pi.div_apply,Pi.mul_apply]
  rw [mul_assoc, mul_assoc, mul_left_comm (pr M Y (B ∪ A) x),mul_comm (pr M Y (B ∪ A) x),div_mul_cancel₀ _ (pn M _ _ _)]

private lemma delA (hg : Acyclic G) (bt : Disjoint B T) (ba : Disjoint B A) (yt : Disjoint Y T) (ya : Disjoint Y A)
    (sa : Disjoint S A) (sb : Disjoint S B) (st : Disjoint S T) (sy : Disjoint S Y)
    (hd : (DSep G T S (Y ∪ (A ∪ B)) ∧ DSep G B S A) ∨
      (DSep G Y S (B ∪ A) ∧ DSep G (B ∪ Y) S (T ∪ A))) :
    score M T Y (S ∪ A) B = score M T Y A B := by
  have e : ratio Y (sm B (term M T Y (S ∪ A) B)) = ratio Y (sm B (term M T Y A B)) ∧
      Free S (ratio Y (sm B (term M T Y A B))) := by
    rcases hd with ⟨ht,hb⟩|⟨hy,hh⟩
    · rw [term,show Y ∪ (S ∪ A ∪ B) = S ∪ (Y ∪ (A ∪ B)) by ac_rfl, ci M hg ht, ci M hg hb]
      refine ⟨rfl,?_⟩
      have f : Free S (sm B (term M T Y A B)) :=
        ((pf M sb sa).mul ((pf M st (disjoint_union_right.mpr
          ⟨sy,disjoint_union_right.mpr ⟨sa,sb⟩⟩)).mul (pf M sy sb))).sm sb
      exact f.div (f.sm sy)
    · rw [tform,tform, show B ∪ (S ∪ A) = S ∪ (B ∪ A) by ac_rfl,ci M hg hy,
          show T ∪ (S ∪ A) = S ∪ (T ∪ A) by ac_rfl,ci M hg hh]
      have k := (pf M st sa)
      have e : pr M T (S ∪ A) = pr M T A * (pr M S (T ∪ A) / pr M S A) := by
        rw [reverse, mul_div_assoc]
      rw [e]
      have fr : Free S (pr M (B ∪ Y) (T ∪ A) * (pr M Y B / pr M Y (B ∪ A))) :=
        (pf M (disjoint_union_right.mpr ⟨sb,sy⟩) (disjoint_union_right.mpr ⟨st,sa⟩)).mul
          ((pf M sy sb).div (pf M sy (disjoint_union_right.mpr ⟨sb,sa⟩)))
      let d := pr M S (T ∪ A) / pr M S A
      have fd {U : Finset ι} (hu : Disjoint U S) (ha : Disjoint U A) (ht : Disjoint U T) :
          Free U d :=
        (pf M hu (disjoint_union_right.mpr ⟨ht,ha⟩)).div (pf M hu ha)
      change ratio Y (sm B (pr M T A * d * _ * _)) = _ ∧ _
      rw [mul_comm (pr M T A) d,mul_assoc d,mul_assoc d, sm_mul (fd sb.symm ba bt),
        ratio_mul (fd sy.symm ya yt) (fun _ => div_ne_zero (pn M _ _ _) (pn M _ _ _))]
      refine ⟨rfl,?_⟩
      rw [mul_assoc]
      exact ((k.mul fr).sm sb).div (((k.mul fr).sm sb).sm sy)
  rw [score,score,e.1,sm_union sa,sm_comm sa,mul_comm (pr M (S ∪ A) ∅),sm_mul e.2,
    sm_p M sa (by simp),mul_comm]

private lemma delB (hg : Acyclic G)
    (sa : Disjoint S A) (sb : Disjoint S B) (st : Disjoint S T) (sy : Disjoint S Y)
    (hd : (DSep G Y S B ∧ (DSep G T S (Y ∪ (A ∪ B)) ∨ DSep G Y S (A ∪ B))) ∨
      (DSep G A S B ∧ (DSep G T S (Y ∪ (A ∪ B)) ∨ DSep G A S (Y ∪ B)))) :
    score M T Y A (S ∪ B) = score M T Y A B := by
  have e : sm S (term M T Y A (S ∪ B)) = term M T Y A B := by
    rw [term,term, union_comm S B, ← chain M B S A, union_comm B A,union_comm B S,
      show Y ∪ (A ∪ (S ∪ B)) = S ∪ (Y ∪ (A ∪ B)) by ac_rfl,
      mul_assoc, sm_mul (pf M sb sa)]
    congr 1
    have sab := disjoint_union_right.mpr ⟨sa,sb⟩
    have syb := disjoint_union_right.mpr ⟨sy,sb⟩
    have syab := disjoint_union_right.mpr ⟨sy,sab⟩
    have tt := total M st syab
    have fy := pf M sy sb
    have ft := pf M st syab
    rcases hd with ⟨h,h'|h'⟩|⟨h,h'|h'⟩
    · rw [ci M hg h, ci M hg h',mul_comm (pr M S _),sm_mul (ft.mul fy),sm_one M sab,mul_one]
    · rw [ci M hg h,← ci M hg h'.symm,← mul_assoc,mul_comm _ (pr M Y B),
        sm_mul fy,tt,mul_comm]
    · rw [ci M hg h',ci M hg h.symm,mul_left_comm,sm_mul ft,total M sy sb]
    · rw [ci M hg h.symm,mul_comm (pr M T _),← mul_assoc,bayes M S Y B,
        mul_assoc,sm_mul fy,← ci M hg h'.symm,union_left_comm A Y,tt,mul_comm]
  rw [score,score,sm_union sb,sm_comm sb,e]

private lemma stepOne (hg : Acyclic G) (yb : Disjoint Y B) (ya : Disjoint Y A)
    (yt : Disjoint Y T) (bt : Disjoint B T) (ba : Disjoint B A)
    (h : DSep G Y A B) :
    score M T Y A B = sm A (pr M A ∅ * pr M Y (T ∪ A)) := by
  have e : sm B (term M T Y A B) = pr M T A * pr M Y (T ∪ A) := by
    rw [tform,union_comm B A,ci M hg h]
    have d : pr M Y B / pr M Y B = 1 := by
      funext x
      exact div_self (pn M _ _ _)
    rw [d,mul_one,sm_mul (pf M bt ba),sm_p M yb.symm (disjoint_union_right.mpr ⟨bt,ba⟩)]
  rw [score,e,ratio_mul (pf M yt ya) (pn M _ _),ratio,
    sm_one M (disjoint_union_right.mpr ⟨yt,ya⟩),div_one]

private lemma stepTwo (hg : Acyclic G) (yb : Disjoint Y B) (ya : Disjoint Y A)
    (yt : Disjoint Y T) (bt : Disjoint B T) (ba : Disjoint B A)
    (h : DSep G T Y (A ∪ B)) :
    score M T Y A B = sm (A ∪ B) (pr M B (T ∪ A) * (pr M A ∅ * pr M Y B)) := by
  have e : sm B (term M T Y A B) = pr M T A * sm B (pr M B (T ∪ A) * pr M Y B) := by
    rw [term,ci M hg h,← mul_assoc,union_comm A B,bayes M B T A,mul_assoc,sm_mul (pf M bt ba)]
  have p : sm Y (sm B (pr M B (T ∪ A) * pr M Y B)) = 1 := by
    rw [sm_comm yb,sm_mul (pf M yb (disjoint_union_right.mpr ⟨yt,ya⟩)),
      sm_one M yb,mul_one,sm_one M (disjoint_union_right.mpr ⟨bt,ba⟩)]
  rw [score,e,ratio_mul (pf M yt ya) (pn M _ _),ratio,p,div_one,sm_union ba.symm,
    mul_left_comm (pr M B (T ∪ A)),sm_mul (pf M ba (by simp))]

end

noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
  {t y : Fin n} {R : Fin 4 → Finset (Fin n)}

private theorem eval_score (hr : Binding R t y) (M : Model G (fun i => Fin (card i)))
    (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval M.joint x = score M {t} {y} (R 2) (R 3) x := by
  obtain hy : Disjoint ({y} : Finset _) (R 3) := hr.outcome ▸ hr.disjoint 1 3 (by decide)
  rw [score,ratio,← sm_union hy]
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, SetFormula.eval_div, biUnion_insert, singleton_biUnion,
    hr.treatment, hr.outcome, sm, Pi.mul_apply, Pi.div_apply, term, pr]
  rfl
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


def dropA (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) (v : Fin n) :=
  (DSep G {t} {v} ({y} ∪ (A ∪ B)) ∧ DSep G B {v} A) ∨
  (DSep G {y} {v} (B ∪ A) ∧ DSep G (B ∪ {y}) {v} ({t} ∪ A))

def dropB (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) (v : Fin n) :=
  (DSep G {y} {v} B ∧ (DSep G {t} {v} ({y} ∪ (A ∪ B)) ∨ DSep G {y} {v} (A ∪ B))) ∨
  (DSep G A {v} B ∧ (DSep G {t} {v} ({y} ∪ (A ∪ B)) ∨ DSep G A {v} ({y} ∪ B)))

def Reduced (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) : Prop :=
  (∀ v ∈ A, ¬ dropA G t y (A \ {v}) B v) ∧
  (∀ v ∈ B, ¬ dropB G t y A (B \ {v}) v)

private theorem dropA_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 0).HoldsSets G (isolateRole R 0 v) ↔
    dropA G t y (R 2 \ {v}) (R 3) v := by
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
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4, dropA,union_comm,union_left_comm]

private theorem dropB_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 1).HoldsSets G (isolateRole R 1 v) ↔
    dropB G t y (R 2) (R 3 \ {v}) v := by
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
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4, dropB,union_comm,union_left_comm]

-- Both alternatives for each of the two roles give equality for every
-- model, even when the set left after deleting the variable is empty.
theorem removal_preserves (hG : Acyclic G) (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v))
    (M : Model G (fun i => Fin (card i))) (x : ∀ j, Fin (card j)) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  rw [eval_score hr, eval_score (removed hr i v)]

  obtain ⟨ty,hta,htb,hya,hyb,hab⟩ := apart hr
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change v ∈ R 2 at hv
    change score _ _ _ _ _ _ =
      score _ _ _ (Function.update R 2 (R 2 \ {v}) 2) (Function.update R 2 (R 2 \ {v}) 3) _
    rw [Function.update_self,Function.update_of_ne (by decide)]
    have hh := delA M hG (by simp [htb]) (hab.symm.mono_right sdiff_subset)
      (by simp [Ne.symm ty]) (by simp [hya]) (by simp) (by simp [disjoint_left.mp hab hv])
      (by simp [ne_of_mem_of_not_mem hv hta]) (by simp [ne_of_mem_of_not_mem hv hya])
      ((dropA_iff G hr v).mp hd)
    rw [singleton_union,← erase_eq,insert_erase hv,erase_eq] at hh
    exact congrFun hh x
  · change v ∈ R 3 at hv
    change score _ _ _ _ _ _ =
      score _ _ _ (Function.update R 3 (R 3 \ {v}) 2) (Function.update R 3 (R 3 \ {v}) 3) _
    rw [Function.update_self,Function.update_of_ne (by decide)]
    have hh := delB M hG (by simp [disjoint_left.mp hab.symm hv]) (by simp)
      (by simp [ne_of_mem_of_not_mem hv htb]) (by simp [ne_of_mem_of_not_mem hv hyb])
      ((dropB_iff G hr v).mp hd)
    rw [singleton_union,← erase_eq,insert_erase hv,erase_eq] at hh
    exact congrFun hh x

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

private theorem via1 (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (h : DSep G {y} (R 2) (R 3)) :
    H n G R := by
  obtain ⟨ty,hta,htb,hya,hyb,hab⟩ := apart hr
  let S := regroup ![[0], [1], [2], []] R
  have h0 : S 0 = {t} := by
    change roleUnion R [0] = _
    simp [roleUnion, hr.treatment]
  have h1 : S 1 = {y} := by
    change roleUnion R [1] = _
    simp [roleUnion, hr.outcome]
  have h2 : S 2 = R 2 := by
    change roleUnion R [2] = _
    simp [roleUnion]
  have h3 : S 3 = ∅ := by
    change roleUnion R [] = _
    simp [roleUnion]
  have hs : Binding S t y := by
    refine ⟨h0,h1,?_⟩
    have sub (i : Fin 4) : S i ⊆ R i := by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;>
        simp [h0,h1,h2,h3,hr.treatment,hr.outcome]
    exact fun i j e => (hr.disjoint i j e).mono (sub i) (sub j)
  apply GraphCond.Pruned.base
  refine Or.inr (Or.inl ⟨?_,Step13.necessary n G hg S t y hs ?_⟩)
  · simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.outcome] using h
  intro card M x
  rw [← hv card M x,eval_score hr,Step13.eval_score hs,stepOne M hg (by simp [hyb])
    (by simp [hya]) (by simp [Ne.symm ty]) (by simp [htb]) hab.symm h]
  have ee : ∀ z, cond M.joint ∅ ∅ z = 1 := fun z => congrFun (p_empty M ∅) z
  simp only [Step13.score,h2,h3,union_empty,ee,one_mul,sm,pr,Pi.mul_apply,singleton_union]

private theorem via2 (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (h : DSep G {t} {y} (R 2 ∪ R 3)) :
    H n G R := by
  obtain ⟨ty,hta,htb,hya,hyb,hab⟩ := apart hr
  let S := regroup ![[0], [1], [3], [2]] R
  have h0 : S 0 = {t} := by
    change roleUnion R [0] = _
    simp [roleUnion, hr.treatment]
  have h1 : S 1 = {y} := by
    change roleUnion R [1] = _
    simp [roleUnion, hr.outcome]
  have h2 : S 2 = R 3 := by
    change roleUnion R [3] = _
    simp [roleUnion]
  have h3 : S 3 = R 2 := by
    change roleUnion R [2] = _
    simp [roleUnion]
  have hs : Binding S t y := by
    let f : Fin 4 → Fin 4 := ![0,1,3,2]
    have eq (i : Fin 4) : S i = R (f i) := by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
      · exact h0.trans hr.treatment.symm
      · exact h1.trans hr.outcome.symm
      · exact h2
      · exact h3
    have inj : ∀ i j, i ≠ j → f i ≠ f j := by unfold f; decide
    refine ⟨h0,h1,fun i j e => ?_⟩
    rw [eq,eq]
    exact hr.disjoint _ _ (inj i j e)
  apply GraphCond.Pruned.base
  refine Or.inr (Or.inr ⟨?_,Step6.necessary n G hg S t y hs ?_⟩)
  · simpa [W_2,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.outcome,hr.treatment] using h
  intro card M x
  rw [← hv card M x,eval_score hr,Step6.eval_score hs,stepTwo M hg (by simp [hyb])
    (by simp [hya]) (by simp [Ne.symm ty]) (by simp [htb]) hab.symm h]
  simp only [Step6.score,h2,h3,union_comm (R 3) (R 2),sm,pr,Pi.mul_apply,singleton_union]

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G' : Graph ι} (M : Model G' V)
variable {A B Y T : Finset ι}

private lemma ratio_eq (yb : Disjoint Y B) (ya : Disjoint Y A) (yt : Disjoint Y T)
    (hg : Acyclic G') (h : DSep G' T A (B ∪ Y)) :
    ratio Y (sm B (term M T Y A B)) =
      sm B (pr M B A * (pr M T B * pr M Y (T ∪ B))) /
      sm B (pr M B A * pr M T B) := by
  have e : term M T Y A B = pr M B A * (pr M T B * pr M Y (T ∪ B)) := by
    rw [term,show Y ∪ (A ∪ B) = A ∪ (B ∪ Y) by ac_rfl,ci M hg h,union_comm B Y,
      mul_comm (pr M T _),bayes M Y T B]
  rw [e,ratio,sm_comm yb,sm_mul (pf M yb ya),sm_mul (pf M yt yb),
    sm_one M (disjoint_union_right.mpr ⟨yt,yb⟩),mul_one]

private lemma dpos (T B A : Finset ι) (x : ∀ i, V i) :
    sm B (pr M B A * pr M T B) x ≠ 0 := by
  have p (z : ∀ i, V i) : 0 < M.joint z := prod_pos fun i _ => M.pos i z _
  have e (U W : Finset ι) (z : ∀ i, V i) : 0 < pr M U W z :=
    div_pos (marg_pos (fun z => (p z).le) _ (p z)) (marg_pos (fun z => (p z).le) _ (p z))
  exact (sum_pos (fun z _ => mul_pos (e B A z) (e T B z))
    (show (off B x).Nonempty from ⟨x,by simp [off]⟩)).ne'


/-- Score after dropping A from the treatment kernel. -/
private def projected (T Y A B : Finset ι) :=
  sm A (pr M A ∅ * (sm B (pr M B A * (pr M T B * pr M Y (T ∪ B))) /
      sm B (pr M B A * pr M T B)))

private lemma project_eq (hg : Acyclic G') (yb : Disjoint Y B) (ya : Disjoint Y A)
    (yt : Disjoint Y T) (h : DSep G' T A (B ∪ Y)) :
    score M T Y A B = projected M T Y A B := by
  rw [score,ratio_eq M yb ya yt hg h,projected]

private lemma collapseB {J : Finset ι} (hg : Acyclic G') (jb : Disjoint J B)
    (ja : Disjoint J A) (jt : Disjoint J T) (jy : Disjoint J Y)
    (d : DSep G' A J B) :
    projected M T Y A (J ∪ B) = projected M T Y A B := by
  have k : pr M (J ∪ B) A = pr M B A * pr M J B := by
    rw [union_comm,← chain,union_comm B A,ci M hg d.symm]
  have one : sm J (pr M J B * pr M T (J ∪ B)) = pr M T B := total M jt jb
  have e : sm J (pr M J B * (pr M T (J ∪ B) * pr M Y (T ∪ (J ∪ B)))) =
      pr M T B * pr M Y (T ∪ B) := by
    rw [chain,total M (disjoint_union_right.mpr ⟨jt,jy⟩) jb,chain]
  rw [projected,projected,k,sm_union jb,sm_comm jb,sm_union jb,sm_comm jb,
    mul_assoc,mul_assoc (pr M B A) (pr M J B),sm_mul (pf M jb ja),sm_mul (pf M jb ja),
    e,one]

private lemma projected_obs (hg : Acyclic G') (yb : Disjoint Y B) (ya : Disjoint Y A)
    (_yt : Disjoint Y T) (bt : Disjoint B T) (ba : Disjoint B A) (at' : Disjoint A T)
    (hc : DSep G' T B ∅ ∨ DSep G' A B ∅ ∨ DSep G' Y B T) :
    projected M T Y A B = pr M Y T := by
  have k : sm A (pr M A ∅ * pr M Y T) = pr M Y T := by
    rw [mul_comm,sm_mul (pf M ya.symm at'),sm_one M (by simp),mul_one]
  have u : sm B (pr M B T * pr M Y (T ∪ B)) = pr M Y T := by
    rw [union_comm T B,total M yb.symm bt]
  rw [projected]
  rcases hc with h'|h'|h'
  · have tt : pr M T B = pr M T ∅ := by simpa using ci M hg h'
    have bb : pr M B T = pr M B ∅ := by simpa using ci M hg h'.symm
    have e : sm B (pr M B A * (pr M T B * pr M Y (T ∪ B))) /
          sm B (pr M B A * pr M T B) = sm B (pr M B A * pr M Y (T ∪ B)) := by
      rw [tt,mul_left_comm,mul_comm (pr M B A) (pr M T ∅),
        sm_mul (pf M bt (by simp)),sm_mul (pf M bt (by simp)),sm_one M ba,mul_one]
      funext x
      simp only [Pi.div_apply,Pi.mul_apply,mul_div_cancel_left₀ _ (pn M _ _ _)]
    have j : pr M A ∅ * pr M B A = pr M B ∅ * pr M A B := by simpa using bayes M A B ∅
    rw [e,← sm_mul (pf M ba (by simp)),← sm_union ba.symm,
      ← mul_assoc,j,union_comm A B,sm_union ba,
      mul_assoc,sm_mul (pf M ba.symm (by simp)), mul_comm (pr M A B),
      sm_mul (pf M ya.symm (disjoint_union_right.mpr ⟨at',ba.symm⟩)),sm_one M ba.symm,
      mul_one,← bb]
    exact u
  · have ab : pr M B A = pr M B ∅ := by simpa using ci M hg h'.symm
    have e : pr M B ∅ * pr M T B = pr M T ∅ * pr M B T := by
      simpa using bayes M B T ∅
    rw [ab,← mul_assoc,e,mul_assoc,sm_mul (pf M bt (by simp)),u,
      sm_mul (pf M bt (by simp)),sm_one M bt,mul_one]
    have j : pr M T ∅ * pr M Y T / pr M T ∅ = pr M Y T := by
      funext x
      simp only [Pi.div_apply,Pi.mul_apply,mul_div_cancel_left₀ _ (pn M _ _ _)]
    rw [j,k]
  · have e : pr M Y (T ∪ B) = pr M Y T := by rw [union_comm,ci M hg h']
    rw [e,← mul_assoc,mul_comm _ (pr M Y T),sm_mul (pf M yb.symm bt)]
    have j : pr M Y T * sm B (pr M B A * pr M T B) /
        sm B (pr M B A * pr M T B) = pr M Y T := by
      funext x
      simp only [Pi.div_apply,Pi.mul_apply,mul_div_cancel_right₀ _ (dpos M _ _ _ _)]
    rw [j,k]

private lemma obs (hg : Acyclic G') (yb : Disjoint Y B) (ya : Disjoint Y A)
    (yt : Disjoint Y T) (bt : Disjoint B T) (ba : Disjoint B A) (at' : Disjoint A T)
    (h : DSep G' T A (B ∪ Y))
    (hc : DSep G' T B ∅ ∨ DSep G' A B ∅ ∨ DSep G' Y B T) :
    score M T Y A B = pr M Y T := by
  rw [project_eq M hg yb ya yt h,projected_obs M hg yb ya yt bt ba at' hc]
end

private theorem obsUnder (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (h : DSep G {t} (R 2) (R 3 ∪ {y}))
    (hc : DSep G {t} (R 3) ∅ ∨ DSep G (R 2) (R 3) ∅ ∨ DSep G {y} (R 3) {t}) :
    DSep (under G {t}) {t} {y} ∅ := by
  obtain ⟨ty,hta,htb,hya,hyb,hab⟩ := apart hr
  exact noObsBias hg ty.symm (by
    intro M x
    rw [← hv (fun _ => 2) M x,eval_score hr,obs M hg (by simp [hyb]) (by simp [hya])
      (by simp [Ne.symm ty]) (by simp [htb]) hab.symm (by simp [hta]) h hc])

private theorem third (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (h : DSep G {t} (R 2) (R 3 ∪ {y}))
    (hc : DSep G {t} (R 3) ∅ ∨ DSep G (R 2) (R 3) ∅ ∨ DSep G {y} (R 3) {t}) :
    H n G R := by
  have hu := obsUnder hg hr hv h hc
  apply GraphCond.Pruned.base
  left
  change C.HoldsSets G R
  simp [C,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome]
  exact Or.inr (Or.inr (Or.inl ⟨by simpa using h,hc,hu⟩))

open Lines
namespace Relay
variable {A B S : Finset (Fin n)} {i j : Fin n} {m : ℕ} {a : Fin n}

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

private theorem marg_no_source (hG : Acyclic G) (M : Model G (fun _ => Fin m))
    (h : a ∉ ancestors G A) (x : (Fin n → Fin m)) :
    marg (M.doJoint {a} x) A x = marg M.joint A x := by
  let K (i : Fin n) (z : (Fin n → Fin m)) (v : Fin m) :=
    if i = a then (if v = x a then (1:ℝ) else 0) else M.cpt i z v
  have hK (i : Fin n) (z z' : (Fin n → Fin m)) (h : ∀ j ∈ G i, z j = z' j) :
      K i z = K i z' := by
    funext v
    simp [K, M.local_ i z z' h]
  have hn (i : Fin n) (z : (Fin n → Fin m)) : ∑ v, K i z v = 1 := by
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

private lemma endpoint {ι : Type} [DecidableEq ι] (L : Finset ι) (a b c d : ι → ℝ)
    (k : ℝ) (hb : ∀ i, 0 < b i) (hd : ∀ i, 0 < d i)
    (he : ∀ s, 0 ≤ s → s < 1 → ∑ i ∈ L, blend s (a i) (c i) / blend s (b i) (d i) = k) :
    ∑ i ∈ L, c i / d i = k := by
  let N (i : ι) (s : ℝ) := blend s (a i) (c i)
  let D (i : ι) (s : ℝ) := blend s (b i) (d i)
  let F (s : ℝ) := ∑ i ∈ L, N i s * ∏ j ∈ L.erase i, D j s
  let Q (s : ℝ) := ∏ j ∈ L, D j s
  have p : Poly (fun s => F s - k * Q s) :=
    (sumP L (fun i s => N i s * ∏ j ∈ L.erase i, D j s) (fun i _ =>
      (linear _ _).mul (prodP _ D (fun _ _ => linear _ _)))).sub
        ((const k).mul (prodP L D (fun _ _ => linear _ _)))
  have e (s) (hs : 0 ≤ s) (ls : s ≤ 1) :
      0 < Q s ∧ F s = (∑ i ∈ L, N i s / D i s) * Q s := by
    have dp (i) : 0 < D i s := by
      unfold D blend
      rcases ls.eq_or_lt with rfl|l
      · simpa using hd i
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr l) (hb i)) (mul_nonneg hs (hd i).le)
    refine ⟨prod_pos fun i _ => dp i,?_⟩
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    unfold Q
    rw [← mul_prod_erase L (fun j => D j s) hi,← mul_assoc,div_mul_cancel₀ _ (dp i).ne']
  have u := p.zero (infiniteLine.sdiff (Set.finite_singleton (1:ℝ))) (by
    intro s h
    rw [sub_eq_zero,(e s h.1.1 h.1.2).2,show (∑ i ∈ L, N i s / D i s) = k from
      he _ h.1.1 (lt_of_le_of_ne h.1.2 h.2)]) 1
  rw [sub_eq_zero,(e 1 zero_le_one le_rfl).2] at u
  simpa [N,D,blend] using mul_right_cancel₀ (e 1 zero_le_one le_rfl).1.ne' u

def Null (G : Graph (Fin n)) (A B : Finset (Fin n)) (t y : Fin n) :=
  ∀ (m : ℕ) (M : Model G (fun _ => Fin m)) x, score M {t} {y} A B x = marg M.joint {y} x

private lemma ancsub {U : Finset (Fin n)} (h : U ⊆ S) :
    ancestors G U ⊆ ancestors G S := by
  intro i hi
  obtain ⟨k,hk,r⟩ := anc_iff_reaches.mp hi
  exact anc_iff_reaches.mpr ⟨k,h hk,r⟩

private lemma mpos (M : Model G (fun _ => Fin m)) (U : Finset (Fin n)) (x : Fin n → Fin m) :
    0 < marg M.joint U x :=
  marg_pos (fun z => (prod_pos fun i _ => M.pos i z _).le) _ (prod_pos fun i _ => M.pos i x _)

private lemma send (hg : Acyclic G) (nt : j ∉ ancestors G S) (arrow : i ∈ G j)
    (M : Model G (fun _ => Fin m)) (x : Fin n → Fin m) (s : ℝ) (hs : 0 ≤ s) (he : s < 1) :
    ∃ N : Model G (fun _ => Fin m),
      (∀ U ⊆ S, ∀ z, marg N.joint U z = marg M.joint U z) ∧
      ∀ z, z i = x i → z j = x j →
        pr N {j} S z = blend s (pr M {j} S z) (pr M {i} S z) := by
  let f := Equiv.swap (x i) (x j)
  let N : Model G (fun _ => Fin m) := {
    cpt := fun k z v => if k = j then
        blend s (M.cpt k z v) (if v = f (z i) then 1 else 0) else M.cpt k z v
    local_ := by
      intro k z w h
      by_cases e : k = j
      · subst k
        simp [h i arrow,M.local_ _ _ _ h]
      simp [e,M.local_ _ _ _ h]
    pos := by
      intro k z v
      split
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr he) (M.pos _ _ _))
          (mul_nonneg hs (by split <;> simp))
      exact M.pos _ _ _
    norm := by
      intro k z
      by_cases e : k = j
      · simp [e,blend,sum_add_distrib,← mul_sum,M.norm]
      simp [e,M.norm] }
  have eq (U) (hu : U ⊆ S) (z) : marg N.joint U z = marg M.joint U z := by
    have hc := fun k => paClosed G S (i := k)
    have sub := hu.trans (ancSelf G S)
    rw [marginalAnc hg N hc sub,marginalAnc hg M hc sub]
    exact sum_congr rfl fun w _ => prod_congr rfl fun k hk => by
      simp only [N,ite_eq_right (ne_of_mem_of_not_mem hk nt)]
  refine ⟨N,eq,?_⟩
  intro z zi zj
  have nt' : j ∉ ancestors G (insert i S) := by
    intro h
    obtain ⟨k,hk,r⟩ := anc_iff_reaches.mp h
    rcases mem_insert.mp hk with rfl|h
    · exact mem_parent_no_reverse hg arrow r
    exact nt (anc_iff_reaches.mpr ⟨k,h,r⟩)
  have em : marg N.joint (insert j S) z =
      blend s (marg M.joint (insert j S) z) (marg M.joint (insert i S) z) := by
    rw [← marg_no_source hg M nt' z,blend,marg,marg,marg,sum_filter,sum_filter,sum_filter,
        mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    have c : w j = f (w i) ↔ w j = z j ∧ w i = z i ∨ w j ≠ z j ∧ w j = f (w i) := by
      have ee : f (z i) = z j := by simp [zi,zj,f]
      by_cases h : w j = z j
      · rw [h,← ee]
        simp [eq_comm]
      simp [h]
    simp only [N,Model.joint,Model.doJoint,mem_singleton,forall_eq,forall_mem_insert,← erase_eq]
    rw [← mul_prod_erase univ _ (mem_univ j),← mul_prod_erase univ (fun k => M.cpt k w (w k)) (mem_univ j)]
    have r : (∏ k ∈ univ.erase j, if k = j then
        blend s (M.cpt k w (w k)) (if w k = f (w i) then 1 else 0) else M.cpt k w (w k)) =
        ∏ k ∈ univ.erase j, M.cpt k w (w k) :=
      prod_congr rfl fun k hk => ite_eq_right (ne_of_mem_erase hk)
    rw [r,ite_eq_left rfl]
    by_cases h : w j = z j
    · have e : w j = f (w i) ↔ w i = z i := by simpa [h] using c
      simp only [e]
      simp only [h,blend,ite_true]
      split_ifs <;> first | ring1 | tauto
    simp [h]
  rw [pr,cond,singleton_union,em,eq _ Subset.rfl]
  simp only [pr,cond,singleton_union,blend,add_div,mul_div_assoc]

private lemma memOff {x z : Fin n → Fin m} :
    z ∈ off S x ↔ ∀ k ∉ S, z k = x k := by simp [off]

private lemma termPos (M : Model G (fun _ => Fin m)) (k y : Fin n)
    (A B U : Finset (Fin n)) (x : Fin n → Fin m) :
    0 < sm U (term M {k} {y} A B) x := by
  have p (U W : Finset (Fin n)) (z : Fin n → Fin m) : 0 < pr M U W z :=
    div_pos (mpos _ _ _) (mpos _ _ _)
  exact sum_pos (fun z _ => mul_pos (p _ _ _) (mul_pos (p _ _ _) (p _ _ _)))
    (show (off U x).Nonempty from ⟨x,by simp [off]⟩)

private lemma go (hg : Acyclic G) (hs : S = insert y (A ∪ B))
    (yb : y ∉ B) (nt : j ∉ ancestors G S) (ni : i ∉ S) (arrow : i ∈ G j)
    (hv : Null G A B j y) : Null G A B i y := by
  intro m M x
  have nj : j ∉ S := fun h => nt (ancSelf _ _ h)
  have as' : A ⊆ S := by rw [hs]; exact subset_union_left.trans (subset_insert _ _)
  have bs : B ⊆ S := by rw [hs]; exact subset_union_right.trans (subset_insert _ _)
  have ys : {y} ⊆ S := by simp [hs]
  let W := ({y} : Finset _) ∪ B
  have ws : W ⊆ S := union_subset ys bs
  have db : Disjoint ({y} : Finset _) B := by simp [yb]
  let X := Fin n → Fin m
  let d (k : Fin n) (z : X) := sm W (term M {k} {y} A B) z
  let a (k : Fin n) (z : X) := pr M A ∅ z * sm B (term M {k} {y} A B) z
  have form (L : Model G (fun _ => Fin m)) (k) :
      score L {k} {y} A B x =
      ∑ z ∈ off A x, pr L A ∅ z * sm B (term L {k} {y} A B) z /
        sm W (term L {k} {y} A B) z := by
    rw [score,ratio,← sm_union db]
    exact sum_congr rfl fun _ _ => (mul_div_assoc _ _ _).symm
  rw [form]
  refine endpoint _ (a j) (d j) (a i) (d i) _
    (termPos _ _ _ _ _ _) (termPos _ _ _ _ _ _) ?_
  intro s hs' he
  obtain ⟨N,eq,h⟩ := send hg nt arrow M x s hs' he
  have prEq {C D : Finset (Fin n)} (hc : C ⊆ S) (hd : D ⊆ S) (z) :
      pr N C D z = pr M C D z := by rw [pr,pr,cond,cond,eq _ (union_subset hc hd),eq _ hd]
  rw [← eq _ ys,← hv m N x,form]
  refine sum_congr rfl fun z hz => ?_
  have ev (U) (hu : U ⊆ S) : sm U (term N {j} {y} A B) z =
      blend s (sm U (term M {j} {y} A B) z) (sm U (term M {i} {y} A B) z) := by
    rw [sm,blend,sm,sm,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun w hw => ?_
    have e (k) (nk : k ∉ S) : w k = x k := (memOff.mp hw _ (fun u => nk (hu u))).trans
      (memOff.mp hz _ fun u => nk (as' u))
    simp only [term,Pi.mul_apply,prEq bs as',prEq ys bs,
      show ({y} : Finset _) ∪ (A ∪ B) = S from hs.symm,h w (e i ni) (e j nj),blend]
    ring
  rw [prEq as' (empty_subset _),ev B bs,ev W ws]
  unfold a d blend
  ring

def Last (G : Graph (Fin n)) (S : Finset (Fin n)) (t h : Fin n) :=
  h ∈ ancestors G S ∧ ∃ c, h ∈ G c ∧ Reaches (under G (ancestors G S)) c t

theorem propagate (hg : Acyclic G) (hs : S = insert y (R 2 ∪ R 3))
    (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (nt : t ∉ ancestors G S) {h} (inj : Last G S t h) (nh : h ∉ S) :
    Null G (R 2) (R 3) h y := by
  have yb := (apart hr).2.2.2.2.1
  have start : Null G (R 2) (R 3) t y := by
    intro m M x
    rw [← marg_no_source hg M (a := t) (A := {y})
      (fun u => nt (ancsub (by simp [hs]) u)) x,← Model.effect,← hv (fun _ => m) M x,eval_score hr]
  obtain ⟨_,c,e,p⟩ := inj
  have roll (k) (r : Reaches (under G (ancestors G S)) k t) :
      k ∉ ancestors G S ∧ Null G (R 2) (R 3) k y := by
    induction r using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨nt,start⟩
    | head f _ ih =>
      obtain ⟨f,u⟩ := mem_sdiff.mp f
      exact ⟨u,go hg hs yb ih.1 (fun h => u (ancSelf _ _ h)) f ih.2⟩
  exact go hg hs yb (roll c p).1 nh e (roll c p).2

end Relay

namespace Probe
variable {S A B V : Finset (Fin n)} {i j h a : Fin n}
set_option maxHeartbeats 1600000

structure Net (G : Graph (Fin n)) (S : Finset (Fin n)) (t : Fin n) where
  H : Finset (Fin n)
  E : Finset (Fin n × Fin n)
  start : t ∈ H
  edge : ∀ e ∈ E, e.1 ∈ H ∧ e.2 ∈ H ∧ e.1 ∉ S ∧ e.1 ∈ G e.2
  exit : ∀ i ∈ H, i ∉ S → ∃ j, (i,j) ∈ E
  connected : ∀ P : Fin n → Prop,
    (∀ e ∈ E, P e.1 ↔ P e.2) → ∀ i ∈ H, ∀ j ∈ H, P i ↔ P j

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


private def mark (N : Net G A t)
    (K : Fin n → (Fin n → Fin m) → ℝ) (i : Fin n) (w : Scene n m) : ℝ :=
  if i ∈ N.H then K i (core ∘ w) * signs N.E (tint ∘ w) i else 0

private theorem mark_prod (N : Net G A t)
    (K : Fin n → (Fin n → Fin m) → ℝ) (S : Finset (Fin n)) (hs : S ⊆ N.H)
    (w : Scene n m) :
    (∏ i ∈ S, mark N K i w) = (∏ i ∈ S, K i (core ∘ w)) *
    ∏ i ∈ S, signs N.E (tint ∘ w) i := by
  unfold mark
  rw [prod_congr rfl (fun i hi => ite_eq_left (hs hi)),prod_mul_distrib]

private theorem mark_all (N : Net G A t)
    (K : Fin n → (Fin n → Fin m) → ℝ) (w : Scene n m) :
    (∏ i ∈ N.H, mark N K i w) = ∏ i ∈ N.H, K i (core ∘ w) := by
  have sq (a b : Fin n) : tint (w a) b * tint (w a) b = 1 := by
    unfold tint; split <;> norm_num
  rw [mark_prod N K _ Subset.rfl, signs_prod]
  have eq : (∏ e ∈ N.E,
    ((if e.1 ∈ N.H then tint (w e.1) e.2 else 1) *
    (if e.2 ∈ N.H then tint (w e.1) e.2 else 1))) = 1 := by
    apply prod_eq_one
    intro e he
    rw [ite_eq_left (N.edge e he).1,ite_eq_left (N.edge e he).2.1,sq]
  simp only [Function.comp_apply,eq,mul_one]
private theorem not_loop (hG : Acyclic G) (N : Net G A t) (i : Fin n) :
    (i,i) ∉ N.E := by
  obtain ⟨r,hr⟩ := hG
  exact fun h => lt_irrefl _ (hr i i (N.edge _ h).2.2.2)


private lemma proper (N : Net G A t) (K : Fin n → (Fin n → Fin m) → ℝ)
    {J : Finset (Fin n)} (sub : J ⊆ N.H) (ne : J ≠ N.H) (non : J.Nonempty)
    (L : Finset (Scene n m))
    (hl : ∀ i ∉ A, i ≠ t → ∀ j w, w ∈ L → reverseBit w i j ∈ L)
    (ht : (∀ i j, (i,j) ∈ N.E → i = t → ∀ w, w ∈ L → reverseBit w i j ∈ L) ∨
          (∀ i j, (i,j) ∈ N.E → i = t → (i ∈ J ∨ j ∈ J) →
            ∀ w ∈ L, (∏ k ∈ J, mark N K k w) = 0)) :
    ∑ w ∈ L, ∏ k ∈ J, mark N K k w = 0 := by
  have ex : ∃ e ∈ N.E, ¬ (e.1 ∈ J ↔ e.2 ∈ J) := by
    by_contra! hn
    obtain ⟨i,hi⟩ := non
    exact ne (Subset.antisymm sub fun j hj => (N.connected (· ∈ J) hn i (sub hi) j hj).mp hi)
  obtain ⟨⟨i,j⟩,e,cut⟩ := ex
  have ia := (N.edge _ e).2.2.1
  by_cases h : ∀ w ∈ L, reverseBit w i j ∈ L
  · apply vanish L _ (fun w => reverseBit w i j) (fun w => (reverse_prop w i j).1) h
    intro w
    have r := reverse_prop w i j
    rw [mark_prod _ _ _ sub,mark_prod N K J sub w,r.2.1,
      sign_cut (bit' := tint ∘ reverseBit w i j) (bit := tint ∘ w) J e cut r.2.2.1 r.2.2.2]
    ring
  have it : i = t := by_contra fun no => h (hl i ia no j)
  rcases ht with h'|h'
  · exact (h (h' _ _ e it)).elim
  apply sum_eq_zero
  apply h' i j e it
  simp only at cut
  tauto

private theorem mark_local (N : Net G A t) {K : Fin n → (Fin n → Fin m) → ℝ}
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (i : Fin n) (w w' : Scene n m) (h : ∀ j ∈ insert i (G i), w j = w' j) :
    mark N K i w = mark N K i w' := by
  have s : signs N.E (tint ∘ w) i = signs N.E (tint ∘ w') i := by
    apply prod_congr rfl
    intro e he
    by_cases ei : i = e.1
    · rw [Function.comp_apply,Function.comp_apply,h e.1 (mem_insert.mpr (Or.inl ei.symm))]
    by_cases ej : i = e.2
    · subst i
      rw [Function.comp_apply,Function.comp_apply,h e.1 (mem_insert_of_mem (N.edge _ he).2.2.2)]
    simp [ei,ej]
  unfold mark
  rw [s,loc i (core ∘ w) (core ∘ w') (fun j hj => congrArg core (h j hj))]

private theorem mark_bound (N : Net G A t) {K : Fin n → (Fin n → Fin m) → ℝ}
    (bound : ∀ i w, |K i w| ≤ 1) (i : Fin n) (w : Scene n m) :
    -1 ≤ mark N K i w := by
  have abs (a b : Fin n) : |tint (w a) b| = 1 := by
    unfold tint; split <;> norm_num
  apply (abs_le.mp (show |mark N K i w| ≤ 1 from ?_)).1
  unfold mark
  split
  · rw [abs_mul]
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

private theorem mark_norm (hG : Acyclic G) (N : Net G A t)
    (M : Model G (fun _ => Fin m)) (K : Fin n → (Fin n → Fin m) → ℝ)
    (norm : ∀ i ∈ N.H, i ∈ A → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0)
    (i : Fin n) (w : Scene n m) :
    ∑ v, (wide M).cpt i w v * mark N K i (Function.update w i v) = 0 := by
  classical
  by_cases hi : i ∈ N.H
  case neg => simp [mark,hi]
  by_cases ha : i ∈ A
  · have sig (v) : signs N.E (tint ∘ Function.update w i v) i = signs N.E (tint ∘ w) i := by
      apply prod_congr rfl
      intro e he
      have ni : e.1 ≠ i := ne_of_mem_of_not_mem ha (N.edge e he).2.2.1 |>.symm
      simp only [Function.comp_apply,Function.update_of_ne ni]
    simp only [mark,ite_eq_left hi,sig,wide,core_update]
    rw [← (paint n m).sum_comp,Fintype.sum_prod_type]
    simp only [core,Equiv.symm_apply_apply,sum_const,card_univ,nsmul_eq_mul]
    have nn := norm i hi ha (core ∘ w)
    have hs : (Fintype.card (Shade n) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    rw [← zero_mul (signs N.E (tint ∘ w) i),← nn,sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [← mul_assoc,← mul_assoc,mul_div_cancel₀ _ hs]
  obtain ⟨j,e⟩ := N.exit i hi ha
  apply vanish _ _ (fun v => toggle v j) (fun v => (toggled v j).1) (fun _ _ => mem_univ _)
  intro v
  let z := Function.update w i v
  have eq : Function.update w i (toggle v j) = reverseBit z i j := by simp [reverseBit,z]
  have h := reverse_prop z i j
  have wideeq : (wide M).cpt i w (toggle v j) = (wide M).cpt i w v := by
    simp only [wide,(toggled v j).2.1]
  rw [wideeq,eq]
  change _ = -(_ * mark N K i z)
  simp only [mark,ite_eq_left hi,h.2.1]
  have ji : j ≠ i := fun e' => not_loop hG N i (e' ▸ e)
  have sig := sign_cut (bit' := tint ∘ reverseBit z i j) (bit := tint ∘ z) {i} e
    (by simp [ji]) h.2.2.1 h.2.2.2
  rw [prod_singleton,prod_singleton] at sig
  simp [sig]

private def Clan (G : Graph (Fin n)) (V : Finset (Fin n)) (h i : Fin n) :=
  ∀ P : Fin n → Prop, P h →
    (∀ c ∈ ancestors G V, ∀ p ∈ G c, p ∉ V → (P p ↔ P c)) → P i

private theorem clan_self : Clan G V h h := fun _ h _ => h
private theorem clan_edge (hc : j ∈ ancestors G V) (e : i ∈ G j) (ni : i ∉ V) :
    Clan G V h i ↔ Clan G V h j :=
  ⟨fun l P a b => (b _ hc _ e ni).mp (l P a b),fun l P a b => (b _ hc _ e ni).mpr (l P a b)⟩
private theorem clan_sub (hh : h ∈ ancestors G V) (l : Clan G V h i) :
    i ∈ ancestors G V :=
  l _ hh (fun _ hc _ hp _ => iff_of_true (paClosed _ _ hc hp) hc)

private noncomputable def band (G : Graph (Fin n)) (V : Finset (Fin n)) (h : Fin n) : Finset (Fin n) := by
  classical
  exact (univ : Finset (Fin n)).filter (Clan G V h)

private theorem in_band : i ∈ band G V h ↔ Clan G V h i := by
  classical
  simp [band]

private theorem band_child (hh : h ∈ ancestors G V) (hi : i ∈ band G V h)
    (ni : i ∉ V) : ∃ c ∈ band G V h, i ∈ G c := by
  obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp (clan_sub hh (in_band.mp hi))
  rcases p.cases_head with rfl|⟨c,e,q⟩
  · exact (ni hv).elim
  have hc := anc_iff_reaches.mpr ⟨v,hv,q⟩
  exact ⟨c,in_band.mpr ((clan_edge hc e ni).mp (in_band.mp hi)),e⟩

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


private theorem netExists (hh : t ∈ ancestors G V) :
    ∃ N : Net G V t, N.H = band G V t := by
  let H := band G V t
  let E := (univ : Finset (Fin n × Fin n)).filter fun e =>
    e.1 ∈ H ∧ e.2 ∈ H ∧ e.1 ∉ V ∧ e.1 ∈ G e.2
  refine ⟨⟨H,E,in_band.mpr clan_self,fun e he => (mem_filter.mp he).2,?_,?_⟩,rfl⟩
  · intro i hi ni
    obtain ⟨c,hc,e⟩ := band_child hh hi ni
    exact ⟨c,mem_filter.mpr ⟨mem_univ _,hi,hc,ni,e⟩⟩
  intro P se u hu w hw
  refine clan_ind hh P ?_ hu hw
  intro c hc i e ni
  have hi : i ∈ H := in_band.mpr ((clan_edge (clan_sub hh (in_band.mp hc)) e ni).mpr (in_band.mp hc))
  exact se (i,c) (mem_filter.mpr ⟨mem_univ _,hi,hc,ni,e⟩)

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


private theorem touch {X Z : Finset (Fin n)} (hv : V = X ∪ Z) (nt : t ∉ V)
    (ht : t ∈ ancestors G V) (bad : ¬ DSep G {t} X Z) :
    ∃ a ∈ X, ∃ c ∈ band G V t, a ∈ insert c (G c) := by
  by_contra hn
  apply bad
  apply sep_coloring (fun i => i ∈ band G V t ∧ i ∉ V)
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact ⟨in_band.mpr clan_self,nt⟩
  · intro i hi h
    apply h.2
    rw [hv]
    exact mem_union_left _ hi
  rw [union_assoc,← hv,singleton_union]
  intro c hc i hi ni j hj nj
  have ca : c ∈ ancestors G V := by
    obtain ⟨k,hk,p⟩ := anc_iff_reaches.mp hc
    rcases mem_insert.mp hk with rfl|hk
    · obtain ⟨l,hl,q⟩ := anc_iff_reaches.mp ht
      exact anc_iff_reaches.mpr ⟨l,hl,p.trans q⟩
    exact anc_iff_reaches.mpr ⟨k,hk,p⟩
  have aux (k) (hk : k ∈ insert c (G c)) (nk : k ∉ Z) :
      (k ∈ band G V t ∧ k ∉ V) ↔ c ∈ band G V t := by
    have f (z : c ∈ band G V t) : k ∉ V := by
      rw [hv]
      intro kv
      exact hn ⟨k,(mem_union.mp kv).resolve_right nk,c,z,hk⟩
    rcases mem_insert.mp hk with rfl|e
    · exact ⟨And.left,fun z => ⟨z,f z⟩⟩
    exact ⟨fun z => in_band.mpr ((clan_edge ca e z.2).mp (in_band.mp z.1)),
      fun z => ⟨in_band.mpr ((clan_edge ca e (f z)).mpr (in_band.mp z)),f z⟩⟩
  exact (aux _ hi ni).trans (aux _ hj nj).symm

private def pulse (u : Fin 3) : ℝ := if u = 0 then 0 else if u = 1 then 1 else -1

private def blank (G : Graph (Fin n)) : Model G (fun _ => Fin 3) where
  cpt _ _ _ := 1/3
  local_ _ _ _ _ := rfl
  pos _ _ _ := by norm_num
  norm _ _ := by simp

private def gate (G : Graph (Fin n)) (t i : Fin n) (z : Fin n → Fin 3) : ℝ :=
  if t ∈ insert i (G i) ∧ z t = 0 then 0 else 1

private def coeff (G : Graph (Fin n)) (t : Fin n) (L : Finset (Fin n))
    (f : Fin n → Fin n) (i : Fin n) (z : Fin n → Fin 3) : ℝ :=
  gate G t i z * ∏ v ∈ L, if f v = i then pulse (z v) else 1

private theorem coeff_local (L : Finset (Fin n)) (f : Fin n → Fin n)
    (hf : ∀ v ∈ L, v ∈ insert (f v) (G (f v))) :
    ∀ i z w, (∀ j ∈ insert i (G i), z j = w j) →
      coeff G t L f i z = coeff G t L f i w := by
  intro i z w e
  unfold coeff gate
  congr 1
  · by_cases h : t ∈ insert i (G i)
    · rw [e t h]
    · simp [h]
  apply prod_congr rfl
  intro v hv
  by_cases h : f v = i
  · subst i
    rw [e v (hf v hv)]
  simp [h]

private theorem coeff_bound (L : Finset (Fin n)) (f : Fin n → Fin n)
    (i : Fin n) (z : Fin n → Fin 3) :
    |coeff G t L f i z| ≤ 1 := by
  have aux (R : Finset (Fin n)) : |∏ v ∈ R, if f v = i then pulse (z v) else 1| ≤ 1 := by
    induction R using Finset.induction_on with
    | empty => simp
    | insert v R hv ih =>
      rw [prod_insert hv,abs_mul]
      unfold pulse
      split_ifs <;> first | simp; done | simpa using (show |∏ a ∈ R, if f a = i then
        (if z a = 0 then (0:ℝ) else if z a = 1 then 1 else -1) else 1| ≤ 1 from ih)
  unfold coeff gate
  split
  · simp
  · simpa using aux L

private theorem coeff_norm (N : Net G S t) (nt : t ∉ S)
    (L : Finset (Fin n)) (f : Fin n → Fin n)
    (hl : ∀ i ∈ N.H, i ∈ S → i ∈ L ∧ f i = i) :
    ∀ i ∈ N.H, i ∈ S → ∀ z, ∑ v, (blank G).cpt i z v * coeff G t L f i
      (Function.update z i v) = 0 := by
  intro i hi iv z
  obtain ⟨il,fi⟩ := hl i hi iv
  have e (v) : coeff G t L f i (Function.update z i v) =
      gate G t i z * (pulse v * ∏ j ∈ L.erase i, if f j = i then pulse (z j) else 1) := by
    unfold coeff gate
    rw [← mul_prod_erase _ _ il,fi, ite_eq_left rfl,Function.update_self,
      Function.update_of_ne (ne_of_mem_of_not_mem iv nt).symm]
    congr 2
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [Fin.sum_univ_succ,Fin.sum_univ_two]
  simp only [e,blank]
  norm_num [pulse]

private theorem coeff_prod (N : Net G S t) (L : Finset (Fin n)) (f : Fin n → Fin n)
    (hf : ∀ v ∈ L, f v ∈ N.H) (z : Fin n → Fin 3) :
    (∏ i ∈ N.H, coeff G t L f i z) =
      (if z t = 0 then 0 else 1) * ∏ v ∈ L, pulse (z v) := by
  unfold coeff
  rw [prod_mul_distrib, prod_comm (s := N.H) (t := L)]
  congr 1
  · split
    · next h => exact prod_eq_zero N.start (by simp [gate,h])
    · next h => exact prod_eq_one fun i _ => by simp [gate,h]
  refine prod_congr rfl fun v hv => ?_
  rw [prod_ite_eq,ite_eq_left (hf v hv)]

private abbrev State (n : ℕ) := Scene n 3
private abbrev flat (G : Graph (Fin n)) := wide (blank G)
private def unitW (n : ℕ) : ℝ := (1/3) / Fintype.card (Shade n)
private lemma unitW_pos (n : ℕ) : 0 < unitW n :=
  div_pos (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)
private lemma flat_joint (z : State n) : (flat G).joint z = (unitW n)^n := by
  simp [Model.joint,flat,wide,blank,unitW,div_pow]

private def fiber (S : Finset (Fin n)) (x : State n) :=
  univ.filter fun w : State n => ∀ i ∈ S, w i = x i

private lemma fiber_eq (P : State n → ℝ) (S : Finset (Fin n)) (x : State n) :
    marg P S x = ∑ z ∈ fiber S x, P z := by
  unfold marg
  refine sum_congr ?_ (fun _ _ => rfl)
  ext
  simp [fiber]

private def alt (G : Graph (Fin n)) (N : Net G S t)
    (K : Fin n → (Fin n → Fin 3) → ℝ) (z : State n) :=
  (flat G).joint z * ∏ i ∈ N.H, ((1/2) * mark N K i z + 1)

private lemma make_model (hg : Acyclic G) (N : Net G S t)
    (K : Fin n → (Fin n → Fin 3) → ℝ)
    (loc : ∀ i z w, (∀ j ∈ insert i (G i), z j = w j) → K i z = K i w)
    (bd : ∀ i z, |K i z| ≤ 1)
    (norm : ∀ i ∈ N.H, i ∈ S → ∀ z,
      ∑ v, (blank G).cpt i z v * K i (Function.update z i v) = 0)
    (zero : ∀ i z, z t = 0 → t ∈ insert i (G i) → K i z = 0) :
    ∃ M : Model G (fun _ => Colors n 3), M.joint = alt G N K ∧
      ∀ z v, core v = 0 → M.cpt t z v = unitW n := by
  let M : Model G (fun _ => Colors n 3) := {
    cpt := fun i w v => (flat G).cpt i w v * (1/2 * mark N K i (Function.update w i v) + 1)
    local_ := by
      intro i w w' h
      funext v
      rw [(flat G).local_ _ _ _ h]
      have e := mark_local N loc i (Function.update w i v) (Function.update w' i v)
        (by intro j hj; by_cases he : j = i
            · subst j; simp
            · rw [Function.update_of_ne he,Function.update_of_ne he,h j
                ((mem_insert.mp hj).resolve_left he)])
      rw [e]
    pos := fun i w v => mul_pos ((flat G).pos i w v) (by
      linarith [mark_bound N bd i (Function.update w i v)])
    norm := by
      intro i w
      simp only [mul_add,mul_one,mul_left_comm ((flat G).cpt i w _) (1/2),sum_add_distrib,
        ← mul_sum,flat,mark_norm hg N (blank G) K norm,mul_zero,zero_add]
      exact (flat G).norm i w
  }
  refine ⟨M,?_,?_⟩
  · funext z
    simp only [M,Model.joint,Function.update_eq_self,prod_mul_distrib,alt]
    congr 1
    exact (prod_subset (subset_univ _) fun i _ hi => by simp [mark,hi]).symm
  intro z v hv
  have he := zero t (core ∘ Function.update z t v) (by simp [hv]) (mem_insert_self _ _)
  simp [M,mark,he]
  rfl

private lemma margins (N : Net G S t)
    (L : Finset (Fin n)) (f : Fin n → Fin n) (hf : ∀ v ∈ L, f v ∈ N.H)
    (U : Finset (Fin n)) (us : U ⊆ insert t S) (x : State n)
    (ht : t ∈ U → core (x t) = 0) :
    marg (alt G N (coeff G t L f)) U x = marg (flat G).joint U x +
    (unitW n)^n * (1/2)^N.H.card * ∑ z ∈ fiber U x,
      ((if core (z t) = 0 then 0 else 1) * ∏ v ∈ L, pulse (core (z v))) := by
  let K := coeff G t L f
  let F (J : Finset (Fin n)) := ∑ z ∈ fiber U x, ∏ i ∈ J, mark N K i z
  have e : marg (alt G N K) U x =
      ∑ J ∈ N.H.powerset, (unitW n)^n * (1/2)^J.card * F J := by
    rw [fiber_eq]
    simp only [alt,flat_joint,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const,mul_sum]
    rw [sum_comm]
    simp only [F,mul_sum,mul_assoc]
  have mem (i j : Fin n) (hi : i ∉ U) (w) (hw : w ∈ fiber U x) :
      reverseBit w i j ∈ fiber U x := by
    refine mem_filter.mpr ⟨mem_univ _, fun k hk => ?_⟩
    rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),(mem_filter.mp hw).2 k hk]
  have zro (J : Finset (Fin n)) (hj : J ∈ N.H.powerset) (ne : J ≠ N.H)
      (h : J.Nonempty) : F J = 0 := by
    apply proper N K (mem_powerset.mp hj) ne h
    · intro i hi ne j
      exact mem i j fun u => hi ((mem_insert.mp (us u)).resolve_left ne)
    by_cases tu : t ∈ U
    · right
      intro i j e it h w hw
      have wi : core (w t) = 0 := by rw [(mem_filter.mp hw).2 _ tu,ht tu]
      have zero (k) (hk : t ∈ insert k (G k)) : mark N K k w = 0 := by
        simp [mark,K,coeff,gate,wi,hk]
      subst i
      rcases h with h|h
      · exact prod_eq_zero h (zero _ (mem_insert_self _ _))
      · exact prod_eq_zero h (zero _ (mem_insert_of_mem (N.edge _ e).2.2.2))
    left
    intro i j _ it
    exact mem i j (it.symm ▸ tu)
  have h0 : ∅ ∈ N.H.powerset := mem_powerset.mpr (empty_subset _)
  have hh : N.H ∈ N.H.powerset.erase ∅ :=
    mem_erase.mpr ⟨ne_empty_iff_nonempty.mpr ⟨_,N.start⟩,mem_powerset.mpr Subset.rfl⟩
  rw [e,← add_sum_erase _ _ h0,sum_eq_single_of_mem N.H hh]
  · congr 1
    · rw [fiber_eq]
      simp only [F,prod_empty,card_empty,pow_zero,mul_one,flat_joint,mul_sum]
    congr 1
    exact sum_congr rfl fun z _ => (mark_all N K z).trans (coeff_prod N L f hf _)
  · intro J h ne
    rw [zro J (mem_of_mem_erase h) ne (ne_empty_iff_nonempty.mp (ne_of_mem_erase h)),mul_zero]
private def turn (v : Fin 3) : Fin 3 := if v = 0 then 0 else if v = 1 then 2 else 1
private def sw (v : Colors n 3) :=
  let p := (paint n 3).symm v
  paint n 3 (turn p.1,p.2)
private lemma sw_prop (v : Colors n 3) :
    sw (sw v) = v ∧ pulse (core (sw v)) = - pulse (core v) := by
  have e : ∀ z, turn (turn z) = z := by decide
  have p (z : Fin 3) : pulse (turn z) = -pulse z := by
    rcases (show z = 0 ∨ z = 1 ∨ z = 2 by omega) with rfl|rfl|rfl <;> norm_num [turn,pulse]
  simp [sw,core,e,p]

private lemma centered (U L : Finset (Fin n)) (x : State n)
    (hi : i ∈ L) (nt : t ≠ i) (ni : i ∉ U) :
    (∑ z ∈ fiber U x, ((if core (z t) = 0 then 0 else 1) *
          ∏ v ∈ L, pulse (core (z v)))) = 0 := by
  apply vanish _ _ (fun w => Function.update w i (sw (w i)))
  · intro w
    simp only [Function.update_self, Function.update_idem,(sw_prop _).1, Function.update_eq_self]
  · intro w hw
    exact mem_filter.mpr ⟨mem_univ _, fun j hj =>
      (Function.update_of_ne (ne_of_mem_of_not_mem hj ni) _ _).trans ((mem_filter.mp hw).2 j hj)⟩
  intro w
  rw [Function.update_of_ne nt,← mul_prod_erase _ _ hi,← mul_prod_erase L
    (fun v => pulse (core (w v))) hi,Function.update_self,(sw_prop _).2,neg_mul,mul_neg]
  congr 3
  apply prod_congr rfl
  intro v hv
  rw [Function.update_of_ne (ne_of_mem_erase hv)]

private def val (n : ℕ) (v : Fin 3) : Colors n 3 := paint n 3 (v,fun _ => false)
private lemma core_val (n : ℕ) (v : Fin 3) : core (val n v) = v := by simp [core,val]

private lemma construct (hg : Acyclic G) (N : Net G S t) (nt : t ∉ S)
    (ys : y ∈ S) (as' : a ∈ S)
    (cy : ∃ i ∈ N.H, y ∈ insert i (G i))
    (ca : ∃ i ∈ N.H, a ∈ insert i (G i)) :
    ∃ M : Model G (fun _ => Colors n 3),
      (∀ z v, core v = 0 → M.cpt t z v = unitW n) ∧
      (∀ U ⊆ S, ∀ x : State n,
        (y ∉ U ∨ a ∉ U ∨ core (x y) = 0) → marg M.joint U x = marg (flat G).joint U x) ∧
      (∀ U ⊆ insert t S, t ∈ U → ∀ x : State n, core (x t) = 0 →
         marg M.joint U x = marg (flat G).joint U x) ∧
      marg (flat G).joint S (fun _ => val n 1) < marg M.joint S (fun _ => val n 1) := by
  classical
  let L := insert y (insert a (N.H ∩ S))
  have ls : L ⊆ S := insert_subset ys (insert_subset as' inter_subset_right)
  have get (v : Fin n) : ∃ i, v ∈ L → i ∈ N.H ∧ v ∈ insert i (G i) ∧ (v ∈ N.H → i = v) := by
    by_cases hv : v ∈ N.H
    · exact ⟨v,fun _ => ⟨hv,mem_insert_self _ _,fun _ => rfl⟩⟩
    by_cases vl : v ∈ L
    · have p : ∃ i ∈ N.H, v ∈ insert i (G i) := by
        simp only [L,mem_insert,mem_inter,hv,false_and,or_false] at vl
        rcases vl with rfl | rfl
        · exact cy
        exact ca
      obtain ⟨i,h,e⟩ := p
      exact ⟨i,fun _ => ⟨h,e,fun u => (hv u).elim⟩⟩
    exact ⟨v,fun h => (vl h).elim⟩
  choose f hf using get
  have hl (i) (hi : i ∈ N.H) (is : i ∈ S) : i ∈ L ∧ f i = i := by
    have l : i ∈ L := by simp [L,hi,is]
    exact ⟨l,(hf _ l).2.2 hi⟩
  obtain ⟨M,hM,mt⟩ := make_model hg N (coeff G t L f)
    (coeff_local _ _ (fun v hv => (hf _ hv).2.1)) (coeff_bound _ _)
    (coeff_norm N nt L f hl) (by intro i z h e; simp [coeff,gate,h,e])
  have eq := margins N L f (fun v hv => (hf _ hv).1)
  refine ⟨M,mt,?_,?_,?_⟩
  · intro U us x h
    rw [hM,eq U (us.trans (subset_insert _ _)) x (fun u => (nt (us u)).elim)]
    suffices (∑ z ∈ fiber U x, ((if core (z t) = 0 then 0 else 1) *
        ∏ v ∈ L, pulse (core (z v)))) = 0 by rw [this,mul_zero,add_zero]
    have yl : y ∈ L := mem_insert_self _ _
    by_cases yu : y ∈ U
    · rcases h with h|h|h
      · contradiction
      · exact centered U L x (i := a) (by simp [L]) (ne_of_mem_of_not_mem as' nt).symm h
      exact sum_eq_zero fun w hw => by
        rw [prod_eq_zero yl (by rw [(mem_filter.mp hw).2 _ yu,h]; simp [pulse]),mul_zero]
    exact centered U L x yl (ne_of_mem_of_not_mem ys nt).symm yu
  · intro U hu tu x hx
    rw [hM,eq U hu x (fun _ => hx)]
    have p (z) (hz : z ∈ fiber U x) : core (z t) = 0 := by rw [(mem_filter.mp hz).2 _ tu,hx]
    rw [sum_eq_zero (fun w hw => by rw [ite_eq_left (p w hw),zero_mul]),mul_zero,add_zero]
  · let x : State n := fun _ => val n 1
    rw [hM,eq S (subset_insert _ _) x (fun u => (nt u).elim)]
    apply lt_add_of_pos_right
    apply mul_pos (mul_pos (pow_pos (unitW_pos n) _) (pow_pos (by norm_num) _))
    have e (w) (hw : w ∈ fiber S x) :
        (∏ v ∈ L, pulse (core (w v))) = 1 :=
      prod_eq_one fun v hv => by rw [(mem_filter.mp hw).2 _ (ls hv)]; simp [x,core_val,pulse]
    apply sum_pos'
    · intro w hw; rw [e _ hw]; split <;> norm_num
    have hx : x ∈ fiber S x := by simp [fiber]
    exact ⟨x,hx,by rw [e x hx]; simp [x,core_val]⟩
private lemma offMem {S : Finset (Fin n)} {w x : State n} : w ∈ off S x ↔ ∀ i ∉ S, w i = x i := by simp [off]

private lemma positive {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (M : Model G V) (U : Finset (Fin n)) (x : ∀ i, V i) :
    0 < marg M.joint U x :=
  marg_pos (fun w => (prod_pos fun i _ => M.pos i w _).le) _ (prod_pos fun i _ => M.pos i x _)

private lemma flatProb (G : Graph (Fin n)) (U : Finset (Fin n)) (x : State n) :
    marg (flat G).joint U x = ∏ _i ∈ U, unitW n := by
  let J : Graph (Fin n) := fun _ => ∅
  have ac : Acyclic J := ⟨fun _ => 0,by simp [J]⟩
  change marg (flat J).joint U x = _
  rw [marginalAnc ac (flat J) (A := U) (by simp [J]) Subset.rfl,show U \ U = ∅ by simp,off_empty,sum_singleton]
  rfl

private lemma flatCond (G : Graph (Fin n)) {U : Finset (Fin n)} (hi : i ∉ U)
    (x : State n) :
    pr (flat G) {i} U x = unitW n := by
  rw [pr,cond,singleton_union,div_eq_iff (massPos _ _ _),flatProb,flatProb,prod_insert hi]

private lemma readEffect (M : Model G (fun _ => Colors n 3)) (x : State n)
    (mt : ∀ z, M.cpt t z (x t) = unitW n)
    (me : marg M.joint (insert t {y}) x = marg (flat G).joint (insert t {y}) x)
    (ty : t ≠ y) : M.effect t y x = unitW n := by
  have e : marg M.joint (insert t {y}) x = unitW n * M.effect t y x := by
    rw [Model.effect,marg,marg,mul_sum,sum_filter,sum_filter]
    refine sum_congr rfl fun w _ => ?_
    simp only [Model.doJoint,mem_singleton,forall_eq,forall_mem_insert]
    by_cases ht : w t = x t
    · rw [ite_eq_left ht,← erase_eq]
      have a : M.joint w = unitW n * ∏ i ∈ univ.erase t, M.cpt i w (w i) := by
        unfold Model.joint
        rw [← mul_prod_erase _ _ (mem_univ t),ht,mt]
      simp [ht,a]
    simp [ht]
  rw [me,flatProb,prod_insert (by simp [ty]),prod_singleton] at e
  exact mul_left_cancel₀ (unitW_pos n).ne' e.symm

private lemma squareMean {ι : Type} (D : Finset ι) (f g : ι → ℝ) (h : ∀ i, 0 < g i)
    (a : ∑ i ∈ D, f i = 1) (b : ∑ i ∈ D, g i = 1) :
    1 ≤ ∑ i ∈ D, f i * f i / g i ∧
    (∀ i ∈ D, f i ≠ g i → 1 < ∑ i ∈ D, f i * f i / g i) := by
  have e : ∑ i ∈ D, (f i - g i)^2 / g i = (∑ i ∈ D, f i * f i / g i) - 1 := by
    have q (i) : (f i - g i)^2 / g i = f i * f i / g i - 2 * f i + g i := by
      rw [div_eq_iff (h i).ne',add_mul,sub_mul,div_mul_cancel₀ _ (h i).ne']
      ring
    simp only [q,sum_add_distrib,sum_sub_distrib,← mul_sum,a,b]
    ring
  have le (i) (_ : i ∈ D) : 0 ≤ (f i - g i)^2 / g i := div_nonneg (sq_nonneg _) (h i).le
  refine ⟨sub_nonneg.mp (e ▸ sum_nonneg le),?_⟩
  intro i hi ne
  apply sub_pos.mp
  rw [← e]
  exact sum_pos' le ⟨i,hi,div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) (h i)⟩

private lemma bias (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y ∨ Relay.Null G (R 2) (R 3) t y)
    (ha : a ∈ R 2) (hs : S = insert y (R 2 ∪ R 3)) (N : Net G S t)
    (cy : ∃ i ∈ N.H, y ∈ insert i (G i))
    (ca : ∃ i ∈ N.H, a ∈ insert i (G i)) : False := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  let A := R 2
  let B := R 3
  let W := insert y B
  let U := flat G
  have nt : t ∉ S := by simp [hs,ty,ta,tb]
  have ys : y ∈ S := by simp [hs]
  have as' : a ∈ S := by simp [hs,ha]
  obtain ⟨M,mt,m0,m1,md⟩ := construct hg N nt ys as' cy ca
  let x : State n := fun i => if i = y ∨ i = t then val n 0 else val n 1
  have xt : core (x t) = 0 := by simp [x,core_val]
  have xy : core (x y) = 0 := by simp [x,core_val]
  have sw : W ∪ A = S := by rw [hs,union_comm (R 2) (R 3)]; exact insert_union _ _ _
  have sw' : {y} ∪ (A ∪ B) = S := hs.symm
  have wa : Disjoint W A := disjoint_insert_left.mpr ⟨ya,ab.symm⟩
  have de : Disjoint B A := ab.symm
  have mAB (z) : marg M.joint (A ∪ B) z = marg U.joint (A ∪ B) z :=
    m0 _ (by rw [hs]; exact subset_insert _ _) _ (.inl (by simp [A,B,ya,yb]))
  have mA (z) : marg M.joint A z = marg U.joint A z :=
    m0 _ (by rw [hs]; exact subset_union_left.trans (subset_insert _ _)) _ (.inl ya)
  have mb (z) : pr M B A z = pr U B A z := by
    rw [pr,pr,cond,cond,union_comm B A,mAB,mA]
  have my (z) : pr M {y} B z = unitW n := by
    have nb : a ∉ B := disjoint_left.mp ab ha
    have ay : a ≠ y := ne_of_mem_of_not_mem ha ya
    have p : W ⊆ S := by rw [← sw]; exact subset_union_left
    rw [← flatCond G yb z,pr,pr,cond,cond,singleton_union,
      m0 _ p _ (.inr (.inl (by simp [W,ay,nb]))),
      m0 B ((subset_insert _ _).trans p) _ (.inr (.inl nb))]
  have base (z) : pr M B A z * pr M {y} B z = pr U W A z := by
    rw [my,mb,← flatCond G (show y ∉ B ∪ A by simp [A,B,ya,yb]) z]
    have p := congrFun (chain U B {y} A) z
    rw [Pi.mul_apply,union_comm B {y},singleton_union] at p
    exact p
  let f := pr U W A
  let g := pr M W A
  let u := unitW n
  let q := term M {t} {y} A B
  have up : 0 < u := unitW_pos _
  have e (z : State n) (ht : core (z t) = 0) :
      q z = u * (f z * f z / g z) := by
    have eq : pr M {t} S z * g z = u * f z := by
      unfold g f u U pr
      rw [cond,cond,cond,sw,singleton_union,
        m1 _ Subset.rfl (mem_insert_self _ _) z ht,mA,div_mul_div_cancel₀ (massPos M _ _)]
      rw [← flatCond G nt z]
      unfold pr cond
      rw [singleton_union,div_mul_div_cancel₀ (massPos (flat G) _ _)]
    change pr M B A z * (pr M {t} ({y} ∪ (A ∪ B)) z * pr M {y} B z) = _
    rw [sw',mul_left_comm,base,(eq_div_iff (pn M W A z)).mpr eq]
    unfold g f; ring
  have simple (z : State n) (ht : core (z t) = 0) (hy : core (z y) = 0) :
      q z = u * (pr M B A z * u) := by
    have gp : g z = f z := by
      unfold g f pr
      rw [cond,cond,sw,m0 _ Subset.rfl _ (.inr (.inr hy)),mA]
    rw [e z ht,gp,mul_div_cancel_right₀ _ (pn U _ _ _)]
    unfold u f; rw [← my z,base]
  have wt : t ∉ W := by simp [W,B,ty,tb]
  have den (z : State n) (hz : z ∈ off A x) :
      u ≤ sm W q z ∧ (z = x → u < sm W q z) := by
    have eq : sm W q z = u * ∑ w ∈ off W z, f w * f w / g w := by
      rw [sm,mul_sum]
      exact sum_congr rfl fun w hw => e _ (by rw [(offMem.mp hw) _ wt,
        (offMem.mp hz) _ ta,xt])
    have pp (i) : 0 < g i := div_pos (positive M _ _) (positive M _ _)
    obtain ⟨h,l⟩ := squareMean (off W z) f g pp
      (congrFun (sm_one U wa) z) (congrFun (sm_one M wa) z)
    rw [eq]
    refine ⟨le_mul_of_one_le_right up.le h,?_⟩
    intro he
    subst z
    apply lt_mul_of_one_lt_right up
    let w : State n := fun i => if i = t then val n 0 else val n 1
    refine l w (offMem.mpr ?_) ?_
    · intro i hi
      have iy : i ≠ y := fun he => hi (he ▸ mem_insert_self y B)
      simp [w,x,iy]
    have m (P : State n → ℝ) : marg P S w = marg P S (fun _ => val n 1) :=
      marg_congr _ _ fun i hi => by simp [w,ne_of_mem_of_not_mem hi nt]
    unfold g f pr
    rw [cond,cond,sw,mA,m,m]
    exact ne_of_lt (div_lt_div_of_pos_right md (positive U _ _))
  have num (z : State n) (hz : z ∈ off A x) : sm B q z = u * u := by
    have a : sm B q z = u * (sm B (pr M B A) z * u) := by
      simp only [sm,sum_mul,mul_sum]
      refine sum_congr rfl fun w hw => simple w ?_ ?_
      · rw [(offMem.mp hw) _ tb,(offMem.mp hz) _ ta,xt]
      · rw [(offMem.mp hw) _ yb,(offMem.mp hz) _ ya,xy]
    rw [a,sm_one M de,Pi.one_apply,one_mul]
  have ef : M.effect t y x = u :=
    readEffect M x (fun z => mt z _ xt)
      (m1 _ (insert_subset_insert t (singleton_subset_iff.mpr ys)) (mem_insert_self _ _) x xt) ty
  have g0 : score M {t} {y} A B x = u := by
    rcases hv with hv | hv
    · rw [← eval_score hr M, hv _ M x,ef]
    rw [hv _ M x,m0 {y} (singleton_subset_iff.mpr ys) x (Or.inr (Or.inr xy)),flatProb,prod_singleton]
  rw [score,ratio,← sm_union (show Disjoint ({y} : Finset _) (R 3) by simp [yb]),
    singleton_union] at g0
  have cmp : (∑ z ∈ off A x, pr M A ∅ z * (sm B q z / sm W q z)) <
      ∑ z ∈ off A x, pr M A ∅ z * u := by
    have pos (z) : 0 < pr M A ∅ z := div_pos (positive _ _ _) (positive _ _ _)
    apply sum_lt_sum
    · intro z hz
      rw [num z hz]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (up.trans_le (den z hz).1)).mpr
        (mul_le_mul_of_nonneg_left (den z hz).1 up.le)) (pos z).le
    have hx : x ∈ off A x := by simp [off]
    exact ⟨x,hx,mul_lt_mul_of_pos_left (by rw [num x hx]; exact
      (div_lt_iff₀ (up.trans_le (den x hx).1)).mpr (mul_lt_mul_of_pos_left ((den x hx).2 rfl) up))
      (pos x)⟩
  rw [← sum_mul,show (∑ z ∈ off A x, pr M A ∅ z) = 1 from
    congrFun (sm_one M (disjoint_empty_right A)) x,one_mul] at cmp
  exact cmp.ne g0

/-- If t is ancestral, a single connected component of the families
above the observed margin cannot meet both the outcome and A. -/
theorem ancestor (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ht : t ∈ ancestors G (insert y (R 2 ∪ R 3)))
    (hy : ¬ DSep G {t} {y} (R 2 ∪ R 3)) :
    DSep G {t} (R 2) (R 3 ∪ {y}) := by
  by_contra ha
  obtain ⟨ty,ta,tb,_⟩ := apart hr
  let S := insert y (R 2 ∪ R 3)
  have nt : t ∉ S := by simp [S,ty,ta,tb]
  obtain ⟨v,hv',cy⟩ := touch (by rw [singleton_union]) nt ht hy
  obtain rfl := mem_singleton.mp hv'
  obtain ⟨a,ha',ca⟩ := touch (by rw [← union_assoc,union_comm _ {v},singleton_union]) nt ht ha
  obtain ⟨N,he⟩ := netExists ht
  rw [← he] at cy ca
  exact bias hg hr (.inl hv) ha' rfl N cy ca

end Probe

namespace Probe
variable {S Z A B : Finset (Fin n)} {h : Fin n}

private theorem freeSource (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (nt : t ∉ ancestors G (insert y (R 2 ∪ R 3))) (hz : Z = R 2 ∪ R 3)
    (pt : Reaches (under G Z) h t) (py : Reaches (under G Z) h y) : False := by
  obtain ⟨ty,ta,tb,ya,yb,_⟩ := apart hr
  let J := under (bar G Z) Z
  have nz : t ∉ Z := by simp [hz,ta,tb]
  have yz : y ∉ Z := by simp [hz,ya,yb]
  have sub : J.Sub G := by
    intro i j hj
    have e : j ∈ bar G Z i := (mem_sdiff.mp hj).1
    by_cases u : i ∈ Z
    · simp [bar,u] at e
    simpa [bar,u] using e
  have sep (W D : Finset (Fin n)) (hw : W ⊆ Z) : DSep J {t} W D := by
    apply sep_coloring (· ∉ Z)
    · intro i hi; rwa [mem_singleton.mp hi]
    · exact fun _ hi he => he (hw hi)
    intro c _ i hi _ j hj _
    by_cases hc : c ∈ Z
    · simp [J,under,bar,hc] at hi hj
      rw [hi,hj]
    have a (k) (hk : k ∈ insert c (J c)) : k ∉ Z :=
      (mem_insert.mp hk).elim (fun e => e.symm ▸ hc) (fun e => (mem_sdiff.mp e).2)
    exact iff_of_true (a _ hi) (a _ hj)
  have hb := obsUnder (acyclic_subgraph hg sub) hr (fun m => (hv m).anti sub)
    (sep _ _ (by rw [hz]; exact subset_union_left))
    (Or.inl (sep _ _ (by rw [hz]; exact subset_union_right)))
  have lift {v} (p : Reaches (under G Z) h v) (nv : v ∉ Z) : Reaches J h v := by
    induction p with
    | refl => exact .refl
    | tail _ e ih =>
      exact (ih (mem_sdiff.mp e).2).tail (by simpa [J,under,bar,nv] using e)
  have pt' := lift pt nz
  have py' := lift py yz
  apply not_sep_of_common_source _ _ (fun _ => Subset.rfl) t y ∅ (notMem_empty _) (notMem_empty _)
    (fun _ _ _ => notMem_empty _) h (reach_cut_out pt' ?_) (reach_cut_out py' ?_) hb
  · exact fun _ e q => mem_parent_no_reverse (acyclic_subgraph hg sub) e q
  intro i e p
  exact nt (anc_iff_reaches.mpr ⟨y,mem_insert_self _ _,reaches_sub sub (p.head e)⟩)

private lemma down {i j : Fin n} (p : Reaches G i j) (h : j ∈ ancestors G S) :
    i ∈ ancestors G S := by
  obtain ⟨k,hk,q⟩ := anc_iff_reaches.mp h
  exact anc_iff_reaches.mpr ⟨k,hk,p.trans q⟩

private lemma avoidAnc {i j : Fin n} (p : Reaches G i j) (h : i ∉ ancestors G S) :
    Reaches (under G (ancestors G S)) i j := by
  induction p with
  | refl => exact .refl
  | tail p e ih => exact ih.tail (mem_sdiff.mpr ⟨e,fun a => h (down p a)⟩)

private lemma side {i c : Fin n} (s : S = insert y Z)
    (hi : i ∉ Z) (e : i ∈ G c) (p : Reaches (under G (ancestors G S)) c t) :
    Reaches (under G Z) i t := by
  have sub : (under G (ancestors G S)).Sub (under G Z) := by
    intro j k hk
    obtain ⟨h,u⟩ := mem_sdiff.mp hk
    exact mem_sdiff.mpr ⟨h,fun h => u (ancSelf _ _ (by rw [s]; exact mem_insert_of_mem h))⟩
  exact (reaches_sub sub p).head (mem_sdiff.mpr ⟨e,hi⟩)

private theorem lastTouch (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (s : S = insert y (R 2 ∪ R 3)) (nt : t ∉ ancestors G S)
    (bad : ¬ DSep G {t} {y} (R 2 ∪ R 3)) :
    ∃ h, Relay.Last G S t h ∧ h ∉ S ∧ ∃ c ∈ band G S h, y ∈ insert c (G c) := by
  classical
  by_contra hn
  let Z := R 2 ∪ R 3
  have yz : y ∉ Z := by
    obtain ⟨_,_,_,p,q,_⟩ := apart hr
    simp [Z,p,q]
  let P (i : Fin n) := i ∉ ancestors G S ∨
    ∃ h, Relay.Last G S t h ∧ h ∉ S ∧ i ∈ band G S h
  apply bad
  apply sep_coloring (fun i => P i ∧ i ∉ S)
  · intro i hi
    rw [mem_singleton.mp hi]
    exact ⟨Or.inl nt,fun h => nt (ancSelf _ _ h)⟩
  · intro i hi h
    apply h.2
    rw [s,mem_singleton.mp hi]
    exact mem_insert_self _ _
  rw [union_assoc,singleton_union y,← s,singleton_union]
  intro c hc i hi ni j hj nj
  by_cases ca : c ∈ ancestors G S
  · have aux (k) (hk : k ∈ insert c (G c)) (nk : k ∉ Z) :
        (P k ∧ k ∉ S) ↔ P c := by
      have f (p : P c) : k ∉ S := by
        intro u
        rw [s] at u
        have e := (mem_insert.mp u).resolve_right nk
        obtain ⟨h,hh,ns,ch⟩ := p.resolve_left (not_not.mpr ca)
        exact hn ⟨h,hh,ns,c,ch,e ▸ hk⟩
      rcases mem_insert.mp hk with rfl|e
      · exact ⟨And.left,fun u => ⟨u,f u⟩⟩
      constructor
      · rintro ⟨p,n⟩
        obtain ⟨h,hh,ns,b⟩ := p.resolve_left (not_not.mpr (paClosed _ _ ca e))
        exact Or.inr ⟨h,hh,ns,in_band.mpr ((clan_edge ca e n).mp (in_band.mp b))⟩
      intro p
      obtain ⟨h,hh,ns,b⟩ := p.resolve_left (not_not.mpr ca)
      exact ⟨Or.inr ⟨h,hh,ns,in_band.mpr ((clan_edge ca e (f p)).mpr (in_band.mp b))⟩,f p⟩
    exact (aux _ hi ni).trans (aux _ hj nj).symm
  have cp : Reaches (under G (ancestors G S)) c t := by
    obtain ⟨k,hk,q⟩ := anc_iff_reaches.mp hc
    rcases mem_insert.mp hk with rfl|hk
    · exact avoidAnc q ca
    exact (ca (anc_iff_reaches.mpr ⟨k,hk,q⟩)).elim
  have yes (k) (hk : k ∈ insert c (G c)) (nk : k ∉ Z) : P k ∧ k ∉ S := by
    rcases mem_insert.mp hk with rfl|e
    · exact ⟨Or.inl ca,fun h => ca (ancSelf _ _ h)⟩
    have no : k ∉ S := by
      rw [s]
      intro h
      obtain rfl := (mem_insert.mp h).resolve_right nk
      exact freeSource hg hr hv (s ▸ nt) rfl (side s nk e cp) .refl
    by_cases ka : k ∈ ancestors G S
    · exact ⟨Or.inr ⟨k,⟨ka,c,e,cp⟩,no,in_band.mpr clan_self⟩,no⟩
    exact ⟨Or.inl ka,no⟩
  exact iff_of_true (yes _ hi ni) (yes _ hj nj)

private lemma descend (hs : h ∈ ancestors G S) :
    ∃ b ∈ S, Reaches (under G S) h b ∧ b ∈ band G S h := by
  obtain ⟨u,hu,p⟩ := anc_iff_reaches.mp hs
  suffices ∀ i, Reaches G i u → i ∈ band G S h →
      ∃ b ∈ S, Reaches (under G S) i b ∧ b ∈ band G S h from
    this _ p (in_band.mpr clan_self)
  intro i r
  induction r using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun hb => ⟨_,hu,.refl,hb⟩
  | @head i j e q ih =>
    intro b
    by_cases hi : i ∈ S
    · exact ⟨_,hi,.refl,b⟩
    have aj := anc_iff_reaches.mpr ⟨u,hu,q⟩
    have bj : j ∈ band G S h := in_band.mpr ((clan_edge aj e hi).mp (in_band.mp b))
    obtain ⟨l,hl,pl,bl⟩ := ih bj
    exact ⟨_,hl,pl.head (mem_sdiff.mpr ⟨e,hi⟩),bl⟩

private lemma coloring {X Y Z : Finset (Fin n)} (d : DSep G X Y Z) :
    ∃ P : Fin n → Prop, (∀ i ∈ X, i ∉ Z → P i) ∧ (∀ j ∈ Y, j ∉ Z → ¬ P j) ∧
      ∀ c ∈ ancestors G (X ∪ Y ∪ Z),
      ∀ i ∈ insert c (G c), i ∉ Z → ∀ j ∈ insert c (G c), j ∉ Z → (P i ↔ P j) := by
  let L := ancestors G (X ∪ Y ∪ Z)
  let U := (addNeighbours G L Z)^[Fintype.card (Fin n)] (X \ Z)
  have eq : addNeighbours G L Z U = U := iterate_finset_fixed _ (fun _ => subset_union_left) _
  have sub : X \ Z ⊆ U := subset_iterate_finset _ (fun _ => subset_union_left) _ _
  refine ⟨(· ∈ U),fun _ h hz => sub (mem_sdiff.mpr ⟨h,hz⟩),
    fun _ h hz => disjoint_right.mp d.1 (mem_sdiff.mpr ⟨h,hz⟩),?_⟩
  intro c hc
  have le (i) (hi : i ∈ insert c (G c)) (_ni : i ∉ Z)
      (j) (hj : j ∈ insert c (G c)) (nj : j ∉ Z) (h : i ∈ U) : j ∈ U := by
    by_cases e : i = j
    · exact e ▸ h
    rw [← eq]
    simp only [addNeighbours,mem_union,mem_filter,mem_univ,true_and]
    refine Or.inr ⟨nj,i,h,?_⟩
    rcases mem_insert.mp hi with rfl|hi <;> rcases mem_insert.mp hj with rfl|hj
    · exact (e rfl).elim
    · exact ⟨hc,paClosed _ _ hc hj,Or.inl hj⟩
    · exact ⟨paClosed _ _ hc hi,hc,Or.inr (Or.inl hi)⟩
    exact ⟨paClosed _ _ hc hi,paClosed _ _ hc hj,Or.inr (Or.inr ⟨c,hc,hi,hj⟩)⟩
  exact fun i hi ni j hj nj => ⟨le i hi ni j hj nj,le j hj nj i hi ni⟩

private lemma no_contact (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hs : S = insert y (R 2 ∪ R 3)) (nt : t ∉ ancestors G S)
    (inj : Relay.Last G S t h) (ns : h ∉ S)
    (cy : ∃ i ∈ band G S h, y ∈ insert i (G i)) :
    ∀ c ∈ band G S h, ∀ a ∈ R 2, a ∉ insert c (G c) := by
  intro c cb b e be
  subst S
  let R' : Fin 4 → Finset (Fin n) := Function.update R 0 {h}
  have r2 : R' 2 = R 2 := Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0) _ _
  have r3 : R' 3 = R 3 := Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0) _ _
  have hbnd : Binding R' h y := by
    have r0 : R' 0 = {h} := Function.update_self _ _ _
    have r1 : R' 1 = {y} := by simp [R',hr.outcome]
    have one (k : Fin 4) (hk : k ≠ 0) : Disjoint (R' 0) (R' k) := by
      rw [r0]
      simp only [mem_insert,mem_union,not_or] at ns
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl|rfl|rfl <;>
        simp [r1,r2,r3,ns.1,ns.2.1,ns.2.2]
    refine ⟨r0,r1,?_⟩
    intro i j ij
    by_cases hi : i = 0
    · subst i; exact one j ij.symm
    by_cases hj : j = 0
    · subst j; exact (one i ij).symm
    simpa [R',hi,hj] using hr.disjoint _ _ ij
  obtain ⟨N,hn⟩ := netExists inj.1
  have hv' := Relay.propagate hg rfl hr hv nt inj ns
  rw [← r2,← r3] at hv'
  refine bias hg hbnd (Or.inr hv') (r2.symm ▸ e : b ∈ R' 2) (by rw [r2,r3]) N ?_ ?_
  · rwa [hn]
  · rw [hn]
    exact ⟨_,cb,be⟩

private theorem outside (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hs : S = insert y (R 2 ∪ R 3)) (nt : t ∉ ancestors G S)
    (bad : ¬ DSep G {t} {y} (R 2 ∪ R 3)) :
    ∃ h, Relay.Last G S t h ∧ h ∉ S ∧
      (∃ c ∈ band G S h, y ∈ insert c (G c)) ∧
      (∀ c ∈ band G S h, ∀ a ∈ R 2, a ∉ insert c (G c)) ∧
      (∃ b ∈ R 3, b ∈ band G S h ∧ Reaches (under G S) h b) := by
  obtain ⟨h,inj,ns,cy⟩ := lastTouch hg hr hv hs nt bad
  have no := no_contact hg hr hv hs nt inj ns cy
  refine ⟨_,inj,ns,cy,no,?_⟩
  obtain ⟨b,hb,rb,cb⟩ := descend inj.1
  have pt := side hs (fun e => ns (hs.symm ▸ mem_insert_of_mem e)) inj.2.choose_spec.1 inj.2.choose_spec.2
  rw [hs] at hb
  rcases mem_insert.mp hb with rfl|e
  · subst S
    exact (freeSource hg hr hv nt rfl pt (reaches_sub (fun _ _ f => mem_sdiff.mpr
      ⟨(mem_sdiff.mp f).1,fun u => (mem_sdiff.mp f).2 (mem_insert_of_mem u)⟩) rb)).elim
  exact ⟨_,(mem_union.mp e).resolve_left (fun a => no _ cb _ a (mem_insert_self _ _)),cb,rb⟩

private theorem below_band {i : Fin n} (hh : h ∈ ancestors G S)
    (hs : S = insert y (A ∪ B))
    (no : ∀ c ∈ band G S h, ∀ a ∈ A, a ∉ insert c (G c))
    (hi : i ∈ band G S h) : i ∈ ancestors G (insert y B) := by
  obtain ⟨v,hv,p,b⟩ := descend (clan_sub hh (in_band.mp hi))
  have bh : v ∈ band G S h := in_band.mpr fun P ph e =>
    in_band.mp b P (in_band.mp hi P ph e) e
  refine anc_iff_reaches.mpr ⟨v,?_,reaches_sub (fun _ _ e => (mem_sdiff.mp e).1) p⟩
  rw [hs] at hv
  rcases mem_insert.mp hv with rfl|e
  · exact mem_insert_self _ _
  exact mem_insert_of_mem ((mem_union.mp e).resolve_left (fun a => no _ bh _ a (mem_insert_self _ _)))

private theorem sinkYB (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (nt : t ∉ ancestors G (insert y (R 2 ∪ R 3)))
    (bad : ¬ DSep G {t} {y} (R 2 ∪ R 3)) {L : Finset (Fin n)} (sub : L ⊆ {t}) :
    ¬ DSep G {y} (R 3) L := by
  obtain ⟨h,inj,ns,⟨c,hc,cy⟩,no,b,hb,bb,_⟩ := outside hg hr hv rfl nt bad
  intro sep
  obtain ⟨P,yes,nay,step⟩ := coloring sep
  obtain ⟨ty,_,tb,_⟩ := apart hr
  let S := insert y (R 2 ∪ R 3)
  have ok (k) (hk : k ∈ band G S h) : k ∈ ancestors G ({y} ∪ R 3 ∪ L) := by
    rw [singleton_union]
    exact Relay.ancsub subset_union_left (below_band inj.1 rfl no hk)
  have ne (k) (hk : k ∈ band G S h) : k ∉ L :=
    fun e => nt ((mem_singleton.mp (sub e)) ▸ clan_sub inj.1 (in_band.mp hk))
  have cl (k) (hk : k ∈ band G S h) (i) (e : i ∈ G k) (ni : i ∉ S) : P i ↔ P k := by
    have bi := in_band.mpr ((clan_edge (clan_sub inj.1 (in_band.mp hk)) e ni).mpr (in_band.mp hk))
    exact step k (ok _ hk) i (mem_insert_of_mem e) (ne _ bi) k (mem_insert_self _ _) (ne _ hk)
  have ny : y ∉ L := fun h => ty (mem_singleton.mp (sub h)).symm
  have pc := (step c (ok _ hc) y cy ny c (mem_insert_self _ _) (ne _ hc)).mp
    (yes _ (mem_singleton_self _) ny)
  exact nay _ hb (fun e => tb ((mem_singleton.mp (sub e)) ▸ hb)) ((clan_ind inj.1 P cl hc bb).mp pc)

private lemma leafY (hg : Acyclic G) (hr : Binding R t y)
    (hh : h ∈ ancestors G (insert y (R 2 ∪ R 3)))
    (cy' : ∃ c ∈ band G (insert y (R 2 ∪ R 3)) h, y ∈ insert c (G c))
    (no : ∀ c ∈ band G (insert y (R 2 ∪ R 3)) h, ∀ a ∈ R 2, a ∉ insert c (G c))
    (ya : y ∉ ancestors G (R 2 ∪ R 3)) :
    DSep G {y} (R 2) (R 3) := by
  obtain ⟨c,hc,cy⟩ := cy'
  let S := insert y (R 2 ∪ R 3)
  have leaf (k) (hk : k ∈ ancestors G S) (e : y ∈ G k) : False := by
    obtain ⟨u,hu,p⟩ := anc_iff_reaches.mp hk
    rcases mem_insert.mp hu with rfl|hu
    · exact mem_parent_no_reverse hg e p
    exact ya (anc_iff_reaches.mpr ⟨u,hu,p.head e⟩)
  have yc : y = c := (mem_insert.mp cy).resolve_right
    (leaf c (clan_sub hh (in_band.mp hc)))
  apply sep_coloring (fun i => i ∈ band G S h ∧ i ∉ R 2)
  · intro i hi
    rw [mem_singleton.mp hi]
    exact ⟨yc.symm ▸ hc,(apart hr).2.2.2.1⟩
  · exact fun _ hi p => p.2 hi
  rw [union_assoc,singleton_union]
  intro k hk i hi ni j hj nj
  have aux (u) (hu : u ∈ insert k (G k)) (nu : u ∉ R 3) :
      (u ∈ band G S h ∧ u ∉ R 2) ↔ k ∈ band G S h := by
    have na (e : k ∈ band G S h) : u ∉ R 2 := fun a => no _ e _ a hu
    rcases mem_insert.mp hu with rfl|e
    · exact ⟨And.left,fun f => ⟨f,na f⟩⟩
    have nn (a : u ∉ R 2) : u ∉ S := by
      have ne : u ≠ y := fun f => leaf _ hk (f ▸ e)
      simp [S,ne,a,nu]
    exact ⟨fun b => in_band.mpr ((clan_edge hk e (nn b.2)).mp (in_band.mp b.1)),
      fun b => ⟨in_band.mpr ((clan_edge hk e (nn (na b))).mpr (in_band.mp b)),na b⟩⟩
  exact (aux _ hi ni).trans (aux _ hj nj).symm

private theorem sinkAB (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (nt : t ∉ ancestors G (insert y (R 2 ∪ R 3)))
    (bad : ¬ DSep G {t} {y} (R 2 ∪ R 3)) (sep : DSep G (R 2) (R 3) ∅) :
    DSep G {y} (R 2) (R 3) := by
  obtain ⟨h,inj,ns,⟨c,hc,cy⟩,no,b,hb,bb,_⟩ := outside hg hr hv rfl nt bad
  let S := insert y (R 2 ∪ R 3)
  change DSep G {y} (R 2) (R 3)
  by_cases ya : y ∈ ancestors G (R 2 ∪ R 3)
  · obtain ⟨P,yes,nay,step⟩ := coloring sep
    rw [union_empty] at step
    have sub : ancestors G S ⊆ ancestors G (R 2 ∪ R 3) := by
      intro i hi
      obtain ⟨k,hk,p⟩ := anc_iff_reaches.mp hi
      rcases mem_insert.mp hk with rfl|hk
      · exact down p ya
      exact anc_iff_reaches.mpr ⟨_,hk,p⟩
    have cl (k) (hk : k ∈ band G S h) (i) (e : i ∈ G k) (_ : i ∉ S) : P i ↔ P k :=
      step k (sub (clan_sub inj.1 (in_band.mp hk))) _ (mem_insert_of_mem e) (notMem_empty _)
        k (mem_insert_self _ _) (notMem_empty _)
    have py : ¬ P y := by
      intro yy
      have pc := (step c (sub (clan_sub inj.1 (in_band.mp hc))) y cy (notMem_empty _) c
        (mem_insert_self _ _) (notMem_empty _)).mp yy
      exact nay _ hb (notMem_empty _) ((clan_ind inj.1 P cl hc bb).mp pc)
    apply sep_coloring (fun i => ¬ P i)
    · simpa
    · exact fun i hi => not_not.mpr (yes _ hi (notMem_empty _))
    rw [union_assoc,singleton_union]
    exact fun k hk i hi _ j hj _ =>
      not_congr (step k (sub hk) i hi (notMem_empty _) j hj (notMem_empty _))
  exact leafY hg hr inj.1 ⟨_,hc,cy⟩ no ya

theorem sink (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (nt : t ∉ ancestors G (insert y (R 2 ∪ R 3)))
    (bad : ¬ DSep G {t} {y} (R 2 ∪ R 3)) : ¬ DSep G {t} (R 3) ∅ := by
  obtain ⟨h,inj,ns,cy,no,b,hb,bb,rb⟩ := outside hg hr hv rfl nt bad
  intro sep
  obtain ⟨P,yes,nay,step⟩ := coloring sep
  have move (u) (hu : u ∈ ({t} : Finset _) ∪ R 3) (p : Reaches G h u) : P h ↔ P u := by
    suffices ∀ i, Reaches G i u → (P i ↔ P u) from this _ p
    intro i q
    induction q using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | @head i j e q ih =>
      have aj := anc_iff_reaches.mpr ⟨u,mem_union_left ∅ hu,q⟩
      exact (step j aj i (mem_insert_of_mem e) (notMem_empty _) j (mem_insert_self _ _)
        (notMem_empty _)).trans ih
  obtain ⟨c,e,p⟩ := inj.2
  have sub (U : Finset (Fin n)) : (under G U).Sub G := fun _ _ he => (mem_sdiff.mp he).1
  have ph := (move t (by simp) ((reaches_sub (sub _) p).head e)).mpr
    (yes _ (mem_singleton_self _) (notMem_empty _))
  exact nay _ hb (notMem_empty _) ((move b (mem_union_right _ hb) (reaches_sub (sub _) rb)).mp ph)
end Probe

namespace Probe
variable {b h : Fin n} {S A B : Finset (Fin n)}

/-- The relevant ancestral component, starting at the treatment or
at a vertex which can relay a signal to it. -/
structure Contact (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) (h : Fin n) : Prop where
  src : h = t ∨ (Relay.Last G (insert y (A ∪ B)) t h ∧ Relay.Null G A B h y)
  anc : h ∈ ancestors G (insert y (A ∪ B))
  ext : h ∉ insert y (A ∪ B)
  cy : ∃ i ∈ band G (insert y (A ∪ B)) h, y ∈ insert i (G i)
  no : ∀ i ∈ band G (insert y (A ∪ B)) h, ∀ a ∈ A, a ∉ insert i (G i)
  sep : DSep G {h} A (B ∪ {y})

theorem contact (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (bad : ¬ DSep G {t} {y} (R 2 ∪ R 3)) : ∃ h, Contact G t y (R 2) (R 3) h ∧ (h = t ∨ t ∉ ancestors G (insert y (R 2 ∪ R 3))) := by
  by_cases ht : t ∈ ancestors G (insert y (R 2 ∪ R 3))
  · obtain ⟨ty,ta,tb,_⟩ := apart hr
    have ns : t ∉ insert y (R 2 ∪ R 3) := by simp [ty,ta,tb]
    obtain ⟨v,hv',cy⟩ := touch (by rw [singleton_union]) ns ht bad
    obtain rfl := mem_singleton.mp hv'
    refine ⟨t,⟨Or.inl rfl,ht,ns,cy,?_,ancestor hg hr hv ht bad⟩,Or.inl rfl⟩
    intro c hc a ha e
    obtain ⟨N,eq⟩ := netExists ht
    apply bias hg hr (Or.inl hv) ha rfl N
    · rwa [eq]
    · rw [eq]; exact ⟨_,hc,e⟩
  obtain ⟨h,inj,ns,cy,no,_⟩ := outside hg hr hv rfl ht bad
  refine ⟨h,⟨Or.inr ⟨inj,Relay.propagate hg rfl hr hv ht inj ns⟩,inj.1,ns,cy,no,?_⟩,Or.inr ht⟩
  by_contra ha
  obtain ⟨a,ha,c,hc,ac⟩ := touch
    (by rw [← union_assoc,union_comm _ {y},singleton_union]) ns inj.1 ha
  exact no c hc a ha ac

theorem outcome_ancestor (hg : Acyclic G) (hr : Binding R t y)
    (p : Contact G t y (R 2) (R 3) h) (w : ¬ DSep G {y} (R 2) (R 3)) :
    y ∈ ancestors G (R 2 ∪ R 3) := by
  by_contra ya
  exact w (leafY hg hr p.anc p.cy p.no ya)

end Probe
set_option maxHeartbeats 2000000
namespace One
open Binary
private abbrev X (n : ℕ) := Fin n → Fin 2
private def z (n : ℕ) : X n := fun _ => 0
private lemma pr_marg (hg : Acyclic G) (M : Net G) (x : X n) :
    pr M {y} ∅ x = marg M.joint {y} x := by
  have h : marg M.joint ∅ x = 1 := by
    rw [marg_empty,← M.doJoint_empty x,M.sum_doJoint hg]
  rw [pr,cond,union_empty,h,div_one]

end One
namespace Probe
variable {b h : Fin n} {A B C L Z : Finset (Fin n)}

private theorem smaller (d : DSep G {y} B Z) (ny : y ∉ Z) (db : Disjoint B Z)
    (sub : A ⊆ B) : DSep G {y} A Z := by
  obtain ⟨P,hx,hy,s⟩ := coloring d
  apply sep_coloring P (by simpa using hx y (mem_singleton_self _) ny)
    (fun i hi => hy i (sub hi) (disjoint_left.mp db (sub hi)))
  exact fun c hc => s c (Relay.ancsub (union_subset_union (union_subset_union Subset.rfl sub)
    Subset.rfl) hc)

private theorem compose (hg : Acyclic G) (ny : y ∉ Z) (db : Disjoint B Z)
    (dc : Disjoint C Z) (d : DSep G {y} B Z) (e : DSep G {y} C Z) :
    DSep G {y} (B ∪ C) Z := by
  apply Binary.complete hg
  intro i hi j hj M
  rw [mem_singleton.mp hi]
  have se : DSep G {y} {j} Z := by
    rcases mem_union.mp hj with hj|hj
    · exact smaller d ny db (singleton_subset_iff.mpr hj)
    exact smaller e ny dc (singleton_subset_iff.mpr hj)
  have f := markov hg M se (fun _ => 0)
  rw [cond,cond,singleton_union,singleton_union,singleton_union] at f
  exact sub_eq_zero.mpr ((div_eq_div_iff (massPos M _ _) (massPos M _ _)).mp f)

end Probe
/-- Any one of the three separations in the third alternative suffices
to prove necessity, without a restriction on the descendants of t. -/
theorem necessary_of_separation (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (sep : DSep G {t} (R 3) ∅ ∨ DSep G (R 2) (R 3) ∅ ∨ DSep G {y} (R 3) {t}) :
    H n G R := by
  by_cases h : DSep G {t} {y} (R 2 ∪ R 3)
  · exact via2 hg hr hv h
  by_cases ht : t ∈ ancestors G (insert y (R 2 ∪ R 3))
  · exact third hg hr hv (Probe.ancestor hg hr hv ht h) sep
  rcases sep with s|s|s
  · exact (Probe.sink hg hr hv ht h s).elim
  · exact via1 hg hr hv (Probe.sinkAB hg hr hv ht h s)
  exact (Probe.sinkYB hg hr hv ht h Subset.rfl s).elim


namespace Pole
open Step6
variable {r : Fin n} {A B S : Finset (Fin n)}
private abbrev X (n : ℕ) := Fin n → Fin 3
private abbrev T (n : ℕ) := Tables n 3
private abbrev ModG (G : Graph (Fin n)) := Model G (fun _ => Fin 3)
private def pin (r : Fin n) (P : T n) : T n :=
  fun i w v => if i = r then (if v = 1 then 1 else 0) else P i w v
private def mass (P : T n) := marg (law P)
private def diff (r : Fin n) (B : Finset (Fin n)) (x : X n)
    (S : Finset (Fin n)) (z : X n) (P : T n) :=
  mass P S z * mass (pin r P) B x - mass (pin r P) S z * mass P B x

private lemma pinAlg (r : Fin n) (S : Finset (Fin n)) (x : X n) :
    Algebraic (fun P => mass (pin r P) S x) := by
  intro P Q
  have eq (s) : pin r (segment P Q s) = segment (pin r P) (pin r Q) s := by
    funext i w v
    simp only [pin,segment]
    split_ifs <;> ring
  simp only [eq]
  exact alg_margin S x _ _

private lemma diffAlg (r : Fin n) (B : Finset (Fin n)) (x : X n)
    (S : Finset (Fin n)) (z : X n) : Algebraic (diff r B x S z) :=
  alg_sub (alg_mul (alg_margin S z) (pinAlg r B x)) (alg_mul (pinAlg r S z) (alg_margin B x))

private theorem paired {Y Z : Finset (Fin n)} (yz : Disjoint Y Z) (h : ¬ DSep G {r} Y Z)
    (hr : r ∈ ancestors G (Y ∪ Z)) (_nr : r ∉ Z)
    (x u d : X n) (dv : ∀ i, d i ≠ x i ∧ d i ≠ u i)
    (ur : u r = 1) (dif : ∀ i ∉ Z, x i ≠ u i) :
    ∃ P : T n, Normal G P ∧
      0 < law P x ∧ 0 < law (pin r P) u ∧
      ∀ w, (∀ i ∈ Y, w i = u i) →
        (∀ i ∈ Z, w i = x i ∨ w i = u i) →
        marg (law P) (Y ∪ Z) w = 0 := by
  classical
  let ok (i : Fin n) (w : X n) (v : Fin 3) :=
    v = d i ∨ (v = x i ∧ ∀ j ∈ G i, w j = x j) ∨
      (i ≠ r ∧ v = u i ∧ ∀ j ∈ G i, w j = u j)
  let f (i w v) : ℝ := if ok i w v then 1 else 0
  let c (i w) := ∑ v, f i w v
  let P : T n := fun i w v => f i w v / c i w
  have nn (i w v) : 0 ≤ f i w v := by unfold f; split <;> simp
  have cp (i w) : 0 < c i w := by
    apply lt_of_lt_of_le _ (single_le_sum (f := f i w) (fun _ _ => nn _ _ _) (mem_univ (d i)))
    simp [f,ok]
  have norm : Normal G P := by
    refine ⟨?_,fun i w v => div_nonneg (nn _ _ _) (cp _ _).le,?_⟩
    · intro i w z he
      have e : f i w = f i z := by
        funext v
        have eq (s : X n) : (∀ j ∈ G i, w j = s j) ↔ (∀ j ∈ G i, z j = s j) :=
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
    ?_,?_⟩
  · apply prod_pos
    intro i _
    by_cases e : i = r
    · simp [pin,e,ur]
    have h : ok i u (u i) := Or.inr (Or.inr ⟨e,rfl,fun _ _ => rfl⟩)
    simp only [pin,ite_eq_right e,P]
    exact div_pos (by simp [f,h]) (cp _ _)
  intro w hy hz
  rw [marg_eq_agree]
  refine sum_eq_zero fun v hv => ?_
  have vw := mem_agree.mp hv
  have yy (i) (hi : i ∈ Y) := (vw i (mem_union_left _ hi)).trans (hy i hi)
  by_contra hn
  have fits (i) : ok i v (v i) := by
    by_contra he
    exact hn (prod_eq_zero (mem_univ i) (by simp [P,f,he]))
  have nd : ∀ i ∈ ancestors G (Y ∪ Z), v i ≠ d i := by
    apply Step6.back_prop
    · intro i hi
      rcases mem_union.mp hi with h|h
      · rw [yy i h]; exact (dv i).2.symm
      rw [vw i (mem_union_right _ h)]
      exact (hz i h).elim (fun e => e.symm ▸ (dv i).1.symm) (fun e => e.symm ▸ (dv i).2.symm)
    intro i hi j hj
    rcases (fits i).resolve_left hi with h|h
    · rw [h.2 _ hj]; exact (dv j).1.symm
    rw [h.2.2 _ hj]; exact (dv j).2.symm
  have rr := ((fits r).resolve_left (nd r hr)).resolve_right (fun e => e.1 rfl)
  apply h
  apply Probe.sep_coloring (fun i => v i = x i)
  · intro i hi; rw [mem_singleton.mp hi,rr.1]
  · intro i hi e
    exact dif i (disjoint_left.mp yz hi) (e.symm.trans (yy i hi))
  intro c hc i hi ni j hj nj
  have cv : c ∈ ancestors G (Y ∪ Z) := by
    rw [union_assoc,singleton_union] at hc
    obtain ⟨k,hk,hp⟩ := anc_iff_reaches.mp hc
    rcases mem_insert.mp hk with rfl|hk
    · exact Probe.down hp hr
    exact anc_iff_reaches.mpr ⟨_,hk,hp⟩
  have all (s : X n) (h : v c = s c ∧ ∀ j ∈ G c, v j = s j) :
      ∀ k ∈ insert c (G c), v k = s k := by
    intro k hk
    rcases mem_insert.mp hk with rfl|e
    · exact h.1
    exact h.2 k e
  rcases (fits c).resolve_left (nd _ cv) with h|h
  · exact iff_of_true (all _ h _ hi) (all _ h _ hj)
  rw [all _ h.2 _ hi,all _ h.2 _ hj]
  exact iff_of_false (dif i ni).symm (dif j nj).symm

private def zero (n : ℕ) : X n := fun _ => 0
private def ValidTest (G : Graph (Fin n)) (f : T n → ℝ) :=
  Algebraic f ∧ ∃ P, Normal G P ∧ f P ≠ 0
private lemma positivePin {P : T n} (pn : Normal G P) {u : X n} (pu : 0 < law (pin r P) u)
    (B : Finset (Fin n)) : 0 < mass (pin r P) B u := by
  apply marg_pos _ B pu
  intro w
  apply prod_nonneg
  intro i _
  unfold pin
  split_ifs <;> first | exact pn.2.1 _ _ _ | norm_num

private lemma diff_test {Y Z : Finset (Fin n)} (yz : Disjoint Y Z) (h : ¬ DSep G {r} Y Z)
    (hr : r ∈ ancestors G (Y ∪ Z)) (nr : r ∉ Z)
    (x u : X n) (ur : u r = 1) (dif : ∀ i ∉ Z, x i ≠ u i)
    (xb : ∀ i ∈ B, x i = 0) :
    ValidTest G (diff r B (zero n) (Y ∪ Z) u) := by
  refine ⟨diffAlg _ _ _ _ _,?_⟩
  obtain ⟨P,pn,px,pu,hz⟩ := paired yz h hr nr x u
    (fun i => (distinct_color (le_refl 3) (x i) (u i)).choose)
    (fun i => (distinct_color (le_refl 3) _ _).choose_spec) ur dif
  have pb : 0 < mass P B (zero n) := by
    unfold mass
    rw [← marg_congr _ B (z := x) (z' := zero n) xb]
    exact normal_law pn px _
  refine ⟨P,pn,?_⟩
  have e : mass P (Y ∪ Z) u = 0 := hz u (fun _ _ => rfl) (fun _ _ => .inr rfl)
  rw [diff,e,zero_mul,zero_sub]
  exact neg_ne_zero.mpr (mul_pos (positivePin pn pu _) pb).ne'

private lemma diff_agree (r : Fin n) (B S : Finset (Fin n)) {w v : X n}
    (e : ∀ i ∈ S, w i = v i) : diff r B (zero n) S w = diff r B (zero n) S v := by
  funext P
  unfold diff mass
  rw [marg_congr _ _ e,marg_congr (law (pin r P)) S e]

private lemma varyB (hr : r ∈ ancestors G B) (nr : r ∉ B)
    (red : ∀ i ∈ B, ¬ DSep G {r} {i} (B \ {i}))
    (w : X n) (hw : ¬ ∀ i ∈ B, w i = 0) :
    ValidTest G (diff r B (zero n) B w) := by
  push Not at hw
  obtain ⟨i,hi,ne⟩ := hw
  let u : X n := fun j => if j ∈ B then w j else 1
  have e : ({i} : Finset _) ∪ (B \ {i}) = B := by rw [singleton_union,← erase_eq,insert_erase hi]
  rw [diff_agree r B B (v := u) (fun j hj => (ite_eq_left hj).symm)]
  have f := diff_test (B := B) (by simp) (red i hi) (by rwa [e])
    (fun h => nr (mem_sdiff.mp h).1) (zero n) u (ite_eq_right nr) (by
      intro j hj
      by_cases he : j ∈ B
      · obtain rfl : j = i := by_contra fun h => hj (mem_sdiff.mpr ⟨he,by simp [h]⟩)
        simpa [zero,u,he] using ne.symm
      simp [zero,u,he]) (fun _ _ => rfl)
  rwa [e] at f

private lemma varyA (hr : r ∈ ancestors G B) (nr : r ∉ B)
    (na : r ∉ A) (ab : Disjoint A B) (dep : ¬ DSep G {r} A B)
    (w : X n) (_hw : ∀ i ∈ B, w i = 0) :
    ValidTest G (diff r B (zero n) (A ∪ B) w) := by
  let u : X n := fun i => if i ∈ A ∪ B then w i else 1
  let x : X n := fun i => if i ∈ B then 0 else (distinct_color (le_refl 3) (u i) (u i)).choose
  rw [diff_agree r B _ (v := u) (fun i hi => (ite_eq_left hi).symm)]
  exact diff_test ab dep (Relay.ancsub subset_union_right hr) nr x u
    (by simp [u,na,nr]) (fun i hi => by
      rw [show x i = _ from ite_eq_right hi]
      exact (distinct_color (le_refl 3) _ _).choose_spec.1) (fun i hi => ite_eq_left hi)

private lemma slope (hr : r ∈ ancestors G B) (nr : r ∉ B) :
    ValidTest G (fun P => mass P B (zero n) - mass (pin r P) B (zero n)) := by
  have h : ¬ DSep G {r} B ∅ := by
    obtain ⟨b,hb,p⟩ := anc_iff_reaches.mp hr
    intro d
    exact not_sep_of_common_source G G (fun _ => Subset.rfl) r b ∅ (notMem_empty _)
      (notMem_empty _) (fun _ _ _ => notMem_empty _) r .refl p
      (Probe.smaller d (by simp) (by simp) (singleton_subset_iff.mpr hb))
  let u : X n := fun i => if i ∈ B then 0 else 1
  let x : X n := fun i => if i ∈ B then 1 else 0
  obtain ⟨P,pn,_,pu,hz⟩ := paired (by simp) h (by rwa [union_empty]) (notMem_empty _) x u
    (fun _ => 2) (by intro i; simp only [x,u]; split_ifs <;> decide) (ite_eq_right nr)
    (by intro i _; simp only [x,u]; split_ifs <;> decide)
  refine ⟨alg_sub (alg_margin _ _) (pinAlg _ _ _),P,pn,?_⟩
  have z := hz (zero n) (fun i hi => (ite_eq_left hi).symm) (by simp)
  rw [union_empty] at z
  change mass P B (zero n) = 0 at z
  have ue : ∀ i ∈ B, zero n i = u i := fun i hi => (ite_eq_left hi).symm
  dsimp only
  rw [z,zero_sub]
  apply neg_ne_zero.mpr
  unfold mass
  rw [marg_congr _ _ ue]
  exact (positivePin pn pu _).ne'

private def mixM (M : ModG G) (r : Fin n) (s : ℝ) (hs : 0 < s) (h : s < 1) : ModG G where
  cpt := segment M.cpt (pin r M.cpt) s
  local_ i w z e := by funext v; simp only [segment,pin,M.local_ _ _ _ e]
  pos i w v := by
    apply add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) (M.pos _ _ _))
    apply mul_nonneg hs.le
    unfold pin
    split_ifs <;> first | exact (M.pos _ _ _).le | norm_num
  norm i w := by
    have e : ∑ v, pin r M.cpt i w v = 1 := by
      by_cases p : i = r <;> simp [pin,p,M.norm]
    simp only [segment,sum_add_distrib,← mul_sum,M.norm,e]
    ring

private def row (P : T n) (r : Fin n) (S : Finset (Fin n)) (z : X n) (s : ℝ) :=
  blend s (mass P S z) (mass (pin r P) S z)

private lemma row_mix (M : ModG G) (r : Fin n) (S : Finset (Fin n)) (z : X n)
    {s : ℝ} (hs : 0 < s) (h : s < 1) :
    marg (mixM M r s hs h).joint S z = row M.cpt r S z s := by
  unfold row blend mass marg
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  simp only [Model.joint,law,← mul_prod_erase _ _ (mem_univ r)]
  have e : (∏ i ∈ univ.erase r, (mixM M r s hs h).cpt i w (w i)) =
      ∏ i ∈ univ.erase r, M.cpt i w (w i) := by
    apply prod_congr rfl
    intro i hi
    simp only [mixM,segment,pin,ite_eq_right (ne_of_mem_erase hi)]
    ring
  have f : (∏ i ∈ univ.erase r, pin r M.cpt i w (w i)) =
      ∏ i ∈ univ.erase r, M.cpt i w (w i) := by
    apply prod_congr rfl
    exact fun i hi => ite_eq_right (ne_of_mem_erase hi)
  rw [e,f]
  simp only [mixM,segment]
  ring

private def point (P : T n) (r : Fin n) (B : Finset (Fin n)) :=
  mass P B (zero n) / (mass P B (zero n) - mass (pin r P) B (zero n))

private lemma row_point {P : T n} (r : Fin n) (B S : Finset (Fin n)) (z : X n)
    (ne : mass P B (zero n) - mass (pin r P) B (zero n) ≠ 0) :
    row P r S z (point P r B) =
      -diff r B (zero n) S z P / (mass P B (zero n) - mass (pin r P) B (zero n)) := by
  unfold row point blend diff
  rw [eq_div_iff ne,add_mul,mul_right_comm _ (mass P S z),sub_mul,one_mul,div_mul_cancel₀ _ ne,
    mul_right_comm _ (mass (pin r P) S z),div_mul_cancel₀ _ ne]
  ring

private def Test (_G : Graph (Fin n)) (r : Fin n) (B : Finset (Fin n)) (P : T n) :=
  mass P B (zero n) - mass (pin r P) B (zero n) ≠ 0 ∧
  ∀ w : X n, (¬ ∀ i ∈ B, w i = 0) → diff r B (zero n) B w P ≠ 0

private lemma simultaneous {ι : Type} (L : Finset ι) (f : ι → T n → ℝ)
    (hf : ∀ i ∈ L, ValidTest G (f i)) : ∃ M : ModG G, ∀ i ∈ L, f i M.cpt ≠ 0 := by
  classical
  let g (i) := if i ∈ L then f i else fun _ => 0
  obtain ⟨M,hM⟩ := algebraic_exists (G := G) (m := 3) (by decide) L g (by
    intro i
    by_cases hi : i ∈ L
    · rw [show g i = _ from ite_eq_left hi]
      exact (hf i hi).1
    rw [show g i = _ from ite_eq_right hi]
    exact fun _ _ => ⟨_,deg_const 0 _⟩)
    (by intro i hi; rw [show g i = _ from ite_eq_left hi]; exact (hf i hi).2)
  exact ⟨M,fun i hi => by simpa only [g,ite_eq_left hi] using hM i hi⟩

private lemma lineTest (hr : r ∈ ancestors G B) (nr : r ∉ B)
    (red : ∀ i ∈ B, ¬ DSep G {r} {i} (B \ {i}))
    {ι : Type} (L : Finset ι) (f : ι → T n → ℝ) (hf : ∀ i ∈ L, ValidTest G (f i)) :
    ∃ M : ModG G, Test G r B M.cpt ∧ ∀ i ∈ L, f i M.cpt ≠ 0 := by
  classical
  let K := (univ : Finset (X n)).filter fun w => ¬ ∀ i ∈ B, w i = 0
  let W := insert none ((K.disjSum L).image some)
  let g : Option (X n ⊕ ι) → T n → ℝ := fun i =>
    i.elim (fun P => mass P B (zero n) - mass (pin r P) B (zero n))
      (Sum.elim (diff r B (zero n) B) f)
  obtain ⟨M,e⟩ := simultaneous (G := G) W g (by
    intro i hi
    rcases mem_insert.mp hi with rfl|h
    · exact slope hr nr
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    cases w with
    | inl w => exact varyB hr nr red w (mem_filter.mp (inl_mem_disjSum.mp hw)).2
    | inr w => exact hf w (inr_mem_disjSum.mp hw))
  refine ⟨M,⟨e none (mem_insert_self _ _),fun w hw => ?_⟩,fun i hi => ?_⟩
  · exact e (some (.inl w)) (mem_insert_of_mem (mem_image_of_mem _
      (inl_mem_disjSum.mpr (show w ∈ K from mem_filter.mpr ⟨mem_univ _,hw⟩))))
  exact e (some (.inr i)) (mem_insert_of_mem (mem_image_of_mem _ (inr_mem_disjSum.mpr hi)))

private def goalMass (D : Finset (Fin n)) (y : Fin n) (P : T n) :=
  marg (fun z => if ∀ i ∈ D, z i = (0 : Fin 3) then
    ∏ i ∈ univ \ D, P i z (z i) else 0) {y} (zero n)

private lemma goalAlg (D : Finset (Fin n)) (y : Fin n) : Algebraic (goalMass D y) := by
  intro P Q
  unfold goalMass marg
  apply pol_sum _ (fun z s => if ∀ i ∈ D, z i = 0 then
      ∏ i ∈ univ \ D, segment P Q s i z (z i) else 0)
  intro w
  split_ifs
  · apply pol_prod _ (fun i s => segment P Q s i w (w i))
    intro i
    refine ⟨1,fun _ => ⟨_,deg_const 0 (Q i w (w i) - P i w (w i)),?_⟩⟩
    intro s; unfold segment; ring
  exact ⟨_,deg_const 0 _⟩

private lemma scale (D : Finset (Fin n)) (ny : y ∉ D)
    (M : ModG G) {s : ℝ} (hs : 0 < s) (h : s < 1) :
    goalMass D y (mixM M y s hs h).cpt = (1-s) * goalMass D y M.cpt := by
  unfold goalMass marg
  rw [mul_sum]
  refine sum_congr rfl fun w hw => ?_
  dsimp only
  split
  · have e : w y = 0 := (by simpa only [mem_filter,mem_univ,true_and] using hw : ∀ i ∈ ({y} : Finset _), w i = zero n i) y (mem_singleton_self _)
    have m : y ∈ univ \ D := mem_sdiff.mpr ⟨mem_univ _,ny⟩
    rw [← mul_prod_erase _ _ m,← mul_prod_erase (univ \ D) (fun i => M.cpt i w (w i)) m,← mul_assoc]
    congr 1
    · simp [mixM,segment,pin,e]
    apply prod_congr rfl
    intro i hi
    simp only [mixM,segment,pin,ite_eq_right (ne_of_mem_erase hi)]
    ring
  rw [mul_zero]

private lemma pinZero (P : T n) (y : Fin n) {S : Finset (Fin n)} (hy : y ∈ S) :
    mass (pin y P) S (zero n) = 0 := by
  rw [mass,marg_eq_agree]
  apply sum_eq_zero
  intro w hw
  exact prod_eq_zero (mem_univ y)  (by simp [pin,mem_agree.mp hw _ hy,zero])

private def wrong (D B : Finset (Fin n)) (t y : Fin n) (P : T n) :=
  (mass (pin y P) B (zero n) - mass P B (zero n)) * mass P ({t} ∪ {y} ∪ B) (zero n) -
    goalMass D y P * diff y B (zero n) ({t} ∪ B) (zero n) P

private lemma failTest (D : Finset (Fin n)) (t : Fin n) (hy : y ∈ ancestors G B) :
    ValidTest G (wrong D B t y) := by
  refine ⟨alg_sub (alg_mul (alg_sub (pinAlg _ _ _) (alg_margin _ _)) (alg_margin _ _))
    (alg_mul (goalAlg _ _) (diffAlg _ _ _ _ _)),?_⟩
  let a (i : Fin n) (w : X n) : Fin 3 := if ∀ j ∈ G i, w j = 0 then 0 else 1
  let P : T n := fun i w v => if v = a i w then 1 else 0
  have pn : Normal G P := by
    refine ⟨?_,fun i w v => by unfold P; split <;> norm_num,by simp [P]⟩
    intro i w z e
    have h : a i w = a i z := by
      unfold a
      simp only [forall₂_congr (fun j hj => show w j = 0 ↔ z j = 0 by rw [e _ hj])]
    unfold P; rw [h]
  have px : 0 < law P (zero n) := prod_pos (fun i _ => by simp [P,a,zero])
  have vanish (U : Finset (Fin n)) (hb : B ⊆ U) : mass (pin y P) U (zero n) = 0 := by
    rw [mass,marg_eq_agree]
    apply sum_eq_zero
    intro w hw
    by_contra hn
    have nz (i) : pin y P i w (w i) ≠ 0 := fun h => hn (prod_eq_zero (mem_univ _) h)
    have zy := Step6.back_prop G B (fun i => w i = 0) (fun i hi => mem_agree.mp hw i (hb hi))
      (by
        intro i zi j e
        by_contra h
        have c : ¬ ∀ j ∈ G i, w j = 0 := fun p => h (p j e)
        exact nz i (by simp [pin,zi,P,a,c])) _ hy
    exact nz y (by simp [pin,zy])
  refine ⟨P,pn,?_⟩
  rw [wrong,diff,vanish B Subset.rfl,vanish _ subset_union_right,mul_zero,zero_mul,
    sub_self,mul_zero,sub_zero,zero_sub]
  exact mul_ne_zero (neg_ne_zero.mpr (normal_law pn px _).ne') (normal_law pn px _).ne'
private def inner (P : T n) (r : Fin n) (A B S : Finset (Fin n)) (z : X n) (s : ℝ) :=
  ∑ w ∈ off B z, row P r (B ∪ A) w s * row P r S w s *
    ∏ v ∈ (off B z).erase w, row P r B v s

private lemma innerP (P : T n) (r : Fin n) (A B S : Finset (Fin n)) (z : X n) :
    Poly (inner P r A B S z) :=
  sumP _ _ fun _ _ => ((linear _ _).mul (linear _ _)).mul (prodP _ _ fun _ _ => linear _ _)

private lemma inner_eq (M : ModG G) (r : Fin n) (A B S : Finset (Fin n)) (z : X n) (ba : Disjoint B A)
    {s : ℝ} (hs : 0 < s) (h : s < 1) :
    let W := mixM M r s hs h
    inner M.cpt r A B (S ∪ B) z s =
      sm B (pr W B A * pr W S B) z *
      (marg W.joint A z * ∏ v ∈ off B z, marg W.joint B v) := by
  intro W
  simp only [inner,← row_mix M r _ _ hs h,sm,Pi.mul_apply,pr,cond,sum_mul]
  refine sum_congr rfl fun w hw => ?_
  change marg W.joint _ _ * marg W.joint _ _ * _ = _ * _
  have az : marg W.joint A w = marg W.joint A z := by
    apply marg_congr
    intro i hi
    exact Relay.memOff.mp hw i (disjoint_right.mp ba hi)
  rw [az,← mul_prod_erase (off B z) (marg W.joint B) hw,← mul_assoc (marg W.joint A z),
    ← mul_assoc,mul_mul_mul_comm (_ / _) (_ / _),div_mul_cancel₀ _ (positive_margin W A z).ne',
    div_mul_cancel₀ _ (positive_margin W B w).ne']

private lemma extend {ι : Type} (L : Finset ι) (f g : ι → ℝ → ℝ) (k : ℝ → ℝ)
    (pf : ∀ i, Poly (f i)) (pg : ∀ i, Poly (g i)) (pk : Poly k)
    (hp : ∀ s : ℝ, 0 < s → s < 1 → ∀ i ∈ L, g i s ≠ 0)
    (e : ∀ s : ℝ, 0 < s → s < 1 → ∑ i ∈ L, f i s / g i s = k s)
    (u : ℝ) (ne : ∀ i ∈ L, g i u ≠ 0) : ∑ i ∈ L, f i u / g i u = k u := by
  classical
  let F (s : ℝ) := ∑ i ∈ L, f i s * ∏ j ∈ L.erase i, g j s
  let Q (s : ℝ) := ∏ i ∈ L, g i s
  have p : Poly (fun s => F s - k s * Q s) :=
    (sumP _ _ (fun i _ => (pf i).mul (prodP _ _ (fun j _ => pg j)))).sub
      (pk.mul (prodP _ _ (fun j _ => pg j)))
  have eq (s) (nz : ∀ i ∈ L, g i s ≠ 0) : F s = (∑ i ∈ L, f i s / g i s) * Q s := by
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    unfold Q
    rw [← mul_prod_erase _ _ hi,← mul_assoc,div_mul_cancel₀ _ (nz i hi)]
  have z := p.zero (infiniteLine.sdiff (Set.finite_singleton 0 |>.insert 1)) (by
    intro s hs
    have h : s ≠ 1 ∧ s ≠ 0 := by simpa using hs.2
    have a := lt_of_le_of_ne hs.1.1 h.2.symm
    have b := lt_of_le_of_ne hs.1.2 h.1
    rw [eq s (hp _ a b), e _ a b,sub_self]) u
  rw [eq u ne,sub_eq_zero] at z
  exact mul_right_cancel₀ (prod_ne_zero_iff.mpr ne) z

private lemma poleModel (D : Finset (Fin n)) (ty : t ≠ y)
    (ya : y ∉ A) (yb : y ∉ B) (ab : Disjoint A B)
    (hy : y ∈ ancestors G B) (red : ∀ i ∈ B, ¬ DSep G {y} {i} (B \ {i}))
    (dep : ¬ DSep G {y} A B) (dt : ¬ DSep G {y} {t} B) (tb : t ∉ B) :
    ∃ M : ModG G, Test G y B M.cpt ∧ wrong D B t y M.cpt ≠ 0 ∧
      diff y B (zero n) ({t} ∪ B) (zero n) M.cpt ≠ 0 ∧
      ∀ z ∈ off A (zero n), diff y B (zero n) (B ∪ A) z M.cpt ≠ 0 := by
  classical
  let a := diff y B (zero n) (B ∪ A)
  let d := diff y B (zero n) ({t} ∪ B) (zero n)
  let L := insert (wrong D B t y) (insert d ((off A (zero n)).image a))
  obtain ⟨M,u,h⟩ := lineTest hy yb red L id (by
    intro f hf
    rcases mem_insert.mp hf with rfl|hf
    · exact failTest D t hy
    rcases mem_insert.mp hf with rfl|hf
    · exact varyA hy yb (by simp [Ne.symm ty]) (by simp [tb]) dt _ (fun _ _ => rfl)
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hf
    unfold a
    rw [union_comm B A]
    exact varyA hy yb ya ab dep _ (fun i hi => Relay.memOff.mp hz i (disjoint_right.mp ab hi)))
  exact ⟨M,u,h _ (mem_insert_self _ _),h _ (mem_insert_of_mem (mem_insert_self _ _)),
    fun z hz => h _ (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hz)))⟩

private lemma atRoot {P : T n} (e : Test G r B P) {z : X n} (hz : ∀ i ∈ B, z i = 0) :
    row P r B z (point P r B) = 0 ∧
      ∀ w ∈ (off B z).erase z, row P r B w (point P r B) ≠ 0 := by
  constructor
  · have ee : ∀ i ∈ B, z i = zero n i := hz
    rw [row_point _ _ _ _ e.1,diff_agree _ _ _ ee]
    simp [diff,mul_comm]
  intro w hw
  rw [row_point _ _ _ _ e.1]
  apply div_ne_zero (neg_ne_zero.mpr (e.2 _ ?_)) e.1
  intro h
  apply ne_of_mem_erase hw
  funext i
  by_cases hi : i ∈ B
  · rw [h i hi,hz i hi]
  exact Relay.memOff.mp (mem_of_mem_erase hw) i hi

private lemma innerAt {P : T n} (e : Test G y B P) (z : X n) (hz : ∀ i ∈ B, z i = 0)
    (S : Finset (Fin n)) (hs : ∀ i ∈ S, z i = 0) :
    let u := point P y B
    inner P y A B S z u = row P y S (zero n) u *
      (row P y (B ∪ A) z u * ∏ v ∈ (off B z).erase z, row P y B v u) := by
  intro u
  have he : z ∈ off B z := by simp [off]
  have sz : ∀ i ∈ S, z i = zero n i := hs
  have ee : row P y S z u = row P y S (zero n) u := by
    unfold row mass
    rw [marg_congr _ _ sz,marg_congr (law (pin y P)) S sz]
  rw [inner,sum_eq_single_of_mem z he]
  · rw [ee,mul_comm _ (row P y S _ _),mul_assoc]
  intro w _ ne
  rw [prod_eq_zero (mem_erase.mpr ⟨ne.symm,he⟩) (atRoot e hz).1,mul_zero]
private lemma totalMarg (hg : Acyclic G) (M : ModG G) (A : Finset (Fin n)) (x : X n) :
    ∑ z ∈ off A x, marg M.joint A z = 1 := by
  have h := congrFun (sm_marg (A := A) (B := ∅) (by simp) M.joint) x
  rw [union_empty,marg_empty,← M.doJoint_empty x,M.sum_doJoint hg,M.doJoint_empty] at h
  exact h

private lemma impossible (hg : Acyclic G) (D : Finset (Fin n)) (ny : y ∉ D)
    (ty : t ≠ y) (ta : t ∉ A) (tb : t ∉ B) (ya : y ∉ A) (yb : y ∉ B) (ab : Disjoint A B)
    (hy : y ∈ ancestors G B) (red : ∀ i ∈ B, ¬ DSep G {y} {i} (B \ {i}))
    (dep : ¬ DSep G {y} A B) (dt : ¬ DSep G {y} {t} B)
    (hv : ∀ M : ModG G, projected M {t} {y} A B (zero n) = goalMass D y M.cpt) : False := by
  obtain ⟨M,test,fail,dt',da⟩ := poleModel D ty ya yb ab hy red dep dt tb
  let x := zero n
  let u := point M.cpt y B
  let S := ({t} : Finset _) ∪ {y} ∪ B
  let U := ({t} : Finset _) ∪ B
  let f (z : X n) (s : ℝ) := row M.cpt y A z s * inner M.cpt y A B S z s
  let g := inner M.cpt y A B U
  let k (s : ℝ) := (1-s) * goalMass D y M.cpt
  have hp (s) (hs : 0 < s) (h : s < 1) (z : X n) :
      g z s ≠ 0 := by
    unfold g U
    rw [inner_eq M y A B _ _ ab.symm hs h]
    exact mul_ne_zero (dpos _ _ _ _ _) (mul_ne_zero (positive_margin _ _ _).ne'
      (prod_ne_zero_iff.mpr (fun _ _ => (positive_margin _ _ _).ne')))
  have e (s) (hs : 0 < s) (h : s < 1) :
      ∑ z ∈ off A x, f z s / g z s = k s := by
    let W := mixM M y s hs h
    change _ = (1-s) * goalMass D y M.cpt
    rw [← scale D ny M hs h,← hv, projected,chain]
    refine sum_congr rfl fun z _ => ?_
    have po : marg W.joint A z * (∏ v ∈ off B z, marg W.joint B v) ≠ 0 :=
      mul_ne_zero (positive_margin _ _ _).ne' (prod_ne_zero_iff.mpr fun _ _ =>
        (positive_margin _ _ _).ne')
    have em : pr W A ∅ z = marg W.joint A z := by
      rw [pr,cond,union_empty,marg_empty,← W.doJoint_empty z,W.sum_doJoint hg,W.doJoint_empty,div_one]
    simp only [f,g,S,U,Pi.mul_apply,Pi.div_apply,inner_eq M y A B _ z ab.symm hs h,
      ← row_mix M y A z hs h]
    rw [← mul_assoc,mul_div_mul_right _ _ po,mul_div_assoc,em]
  have nz : row M.cpt y U x u ≠ 0 := by
    unfold u
    rw [row_point _ _ _ _ test.1]
    exact div_ne_zero (neg_ne_zero.mpr dt') test.1
  let L (z) := row M.cpt y (B ∪ A) z u *
    ∏ v ∈ (off B z).erase z, row M.cpt y B v u
  have facts (z) (hz : z ∈ off A x) :
      g z u = row M.cpt y U x u * L z ∧
      f z u = row M.cpt y A z u * (row M.cpt y S x u * L z) ∧ L z ≠ 0 := by
    have ez (i) (hi : i ∉ A) : z i = 0 := Relay.memOff.mp hz i hi
    have eb (i) (hi : i ∈ B) := ez i (disjoint_right.mp ab hi)
    have su : Disjoint S A := by simp [S,ta,ya,ab.symm]
    have uu : Disjoint U A := by simp [U,ta,ab.symm]
    refine ⟨innerAt test z eb U (fun i hi => ez _ (disjoint_left.mp uu hi)),
      congrArg (_ * ·) (innerAt test (A := A) z eb S (fun i hi => ez _ (disjoint_left.mp su hi))),?_⟩
    apply mul_ne_zero _ (prod_ne_zero_iff.mpr (atRoot test eb).2)
    unfold u
    rw [row_point _ _ _ _ test.1]
    exact div_ne_zero (neg_ne_zero.mpr (da _ hz)) test.1
  have sum := extend (off A x) f g k
    (fun i => (linear _ _).mul (innerP _ _ _ _ _ _)) (fun i => innerP _ _ _ _ _ _)
    (by simpa [blend] using (linear (goalMass D y M.cpt) 0)) (fun s a b i _ => hp s a b i)
    e u (by intro i hi; rw [(facts i hi).1]; exact mul_ne_zero nz (facts i hi).2.2)
  have wt : ∑ z ∈ off A x, row M.cpt y A z u = 1 := by
    have p : Poly (fun s => (∑ z ∈ off A x, row M.cpt y A z s) - 1) :=
      (sumP _ _ (fun _ _ => linear _ _)).sub (const 1)
    apply sub_eq_zero.mp
    apply p.zero (infiniteLine.sdiff (Set.finite_singleton 0 |>.insert 1))
    intro s hs
    have h : s ≠ 1 ∧ s ≠ 0 := by simpa using hs.2
    have a := lt_of_le_of_ne hs.1.1 h.2.symm
    have b := lt_of_le_of_ne hs.1.2 h.1
    simp only [← row_mix M y _ _ a b,totalMarg hg,sub_self]
  have eq : row M.cpt y S x u / row M.cpt y U x u = k u := by
    rw [← sum,← one_mul (_ / _),← wt,sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [(facts i hi).1,(facts i hi).2.1,← mul_div_assoc,← mul_assoc,
      mul_div_mul_right _ _ (facts i hi).2.2]
  have ee := (div_eq_iff nz).mp eq
  have q : 1-u ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have pos : 0 < mass (pin y M.cpt) B x := by
      let w : X n := Function.update x y 1
      have e' : ∀ i ∈ B, x i = w i :=
        fun i hi => (Function.update_of_ne (ne_of_mem_of_not_mem hi yb) _ _).symm
      unfold mass
      rw [marg_congr _ _ e']
      apply positivePin (G := G) ⟨M.local_,fun i w v => (M.pos i w v).le,M.norm⟩
      apply prod_pos
      intro i _
      by_cases hy : i = y
      · simp [pin,w,hy]
      simpa [pin,hy] using M.pos i w (w i)
    have ht := (eq_div_iff test.1).mp he
    rw [one_mul] at ht
    exact pos.ne' (by change mass _ B (zero n) = _; linarith)
  have ev : mass M.cpt S x = goalMass D y M.cpt * row M.cpt y U x u := by
    apply mul_left_cancel₀ q
    rw [← mul_assoc,← show k u = (1-u) * goalMass D y M.cpt from rfl,← ee,row,blend,pinZero _ _ (by simp [S]),mul_zero,add_zero]
  unfold u at ev
  rw [row_point _ _ _ _ test.1] at ev
  have e' := (eq_div_iff test.1).mp (ev.trans (mul_div_assoc _ _ _).symm)
  apply fail
  rw [wrong,sub_eq_zero]
  change (mass (pin y M.cpt) B x - mass M.cpt B x) * mass M.cpt S x = goalMass D y M.cpt * diff y B x U x M.cpt
  change mass M.cpt S x * (mass M.cpt B x - mass (pin y M.cpt) B x) =
    goalMass D y M.cpt * -diff y B x U x M.cpt at e'
  linarith only [e']
end Pole
namespace Probe
variable {h b : Fin n} {A B Z : Finset (Fin n)}

private lemma contact_dep (p : Contact G t y A B h) (yb : y ∉ B) :
    ¬ DSep G {y} {h} B := by
  intro d
  obtain ⟨P,yes,nay,step⟩ := coloring d
  rw [union_assoc,singleton_union,singleton_union] at step
  let S := insert y (A ∪ B)
  let Q (i : Fin n) := ∃ v ∈ insert i (G i), v ∉ B ∧ P v
  have ok (i) (hi : i ∈ band G S h) : i ∈ ancestors G (insert y (insert h B)) :=
    Relay.ancsub (insert_subset_insert y (subset_insert _ _)) (below_band p.anc rfl p.no hi)
  have link (i) (hi : i ∈ band G S h) (v) (e : v ∈ insert i (G i)) (nv : v ∉ B) :
      Q i ↔ P v := by
    refine ⟨?_,fun f => ⟨_,e,nv,f⟩⟩
    rintro ⟨a,aa,an,ap⟩
    exact (step i (ok _ hi) _ aa an _ e nv).mp ap
  have nb (v) (hv : v ∉ S) : v ∉ B := fun f => hv (mem_insert_of_mem (mem_union_right _ f))
  have cl (i) (hi : i ∈ band G S h) (v) (e : v ∈ G i) (nv : v ∉ S) : Q v ↔ Q i := by
    have bv := in_band.mpr ((clan_edge (clan_sub p.anc (in_band.mp hi)) e nv).mpr (in_band.mp hi))
    exact (link _ bv _ (mem_insert_self _ _) (nb v nv)).trans
      (link _ hi _ (mem_insert_of_mem e) (nb v nv)).symm
  obtain ⟨j,hj,ye⟩ := p.cy
  have py := (link _ hj _ ye yb).mpr (yes _ (mem_singleton_self _) yb)
  obtain ⟨v,ve,nv,pv⟩ := (clan_ind p.anc Q cl hj (in_band.mpr clan_self)).mp py
  exact nay _ (mem_singleton_self _) (nb h p.ext) ((step h
    (ok _ (in_band.mpr clan_self)) _ ve nv _ (mem_insert_self _ _) (nb h p.ext)).mp pv)

private lemma removeWeak (_ty : t ≠ y) (_tb : t ∉ B) (yb : y ∉ B) (hb : b ∈ B)
    (ht : t ∈ ancestors G (insert y B)) (dt : ¬ DSep G {y} {t} B)
    (d : DSep G {y} {b} (B \ {b})) : DSep G {t} {b} ((B \ {b}) ∪ {y}) := by
  obtain ⟨P,py,pb,step⟩ := coloring d
  rw [union_assoc,singleton_union b,← erase_eq,insert_erase hb,singleton_union,erase_eq] at step
  have ok (c) (hc : c ∈ ancestors G (insert t (insert y B))) : c ∈ ancestors G (insert y B) := by
    obtain ⟨k,hk,p⟩ := anc_iff_reaches.mp hc
    rcases mem_insert.mp hk with rfl|hk
    · exact down p ht
    exact anc_iff_reaches.mpr ⟨_,hk,p⟩
  have pt : P t := by
    by_contra nt
    apply dt
    apply sep_coloring P (by simpa using py _ (mem_singleton_self y) (fun h => yb (mem_sdiff.mp h).1))
      (by simpa using nt)
    rw [union_comm {y},union_assoc,singleton_union,singleton_union]
    exact fun c hc i hi ni j hj nj => step _ (ok _ hc) _ hi (fun f => ni (mem_sdiff.mp f).1)
      _ hj (fun f => nj (mem_sdiff.mp f).1)
  apply sep_coloring P (by simpa using pt) (by simpa using pb _ (mem_singleton_self b) (by simp))
  rw [union_assoc,← union_assoc {b},singleton_union b,← erase_eq,insert_erase hb,
    union_comm B,singleton_union,singleton_union,erase_eq]
  exact fun c hc i hi ni j hj nj => step _ (ok _ hc) _ hi (fun f => ni (mem_union_left _ f))
    _ hj (fun f => nj (mem_union_left _ f))
end Probe
namespace Probe
variable {h b : Fin n} {A B Z : Finset (Fin n)}

private lemma contract (hg : Acyclic G) (d : DSep G {t} B Z)
    (e : DSep G {t} A (B ∪ Z)) (ta : t ∉ A) (ab : Disjoint A B) (az : Disjoint A Z) (tb : t ∉ B) (nt : t ∉ Z) (dz : Disjoint B Z) :
    DSep G {t} (B ∪ A) Z := by
  apply Binary.complete hg
  intro i hi j hj M
  rw [mem_singleton.mp hi]
  let x : Fin n → Fin 2 := fun _ => 0
  have eq : pr M {t} ({j} ∪ Z) x = pr M {t} Z x := by
    rcases mem_union.mp hj with jb|ja
    · exact markov hg M (smaller d nt dz (singleton_subset_iff.mpr jb)) x
    by_cases jz : j ∈ B ∪ Z
    · exact (disjoint_left.mp (disjoint_union_right.mpr ⟨ab,az⟩) ja jz).elim
    have ee : pr M {t} (A ∪ (B ∪ Z)) = pr M {t} Z := (ci M hg e).trans (ci M hg d)
    let W := (A ∪ B) \ {j}
    have wt : Disjoint W ({t} : Finset _) := by simp [W,ta,tb]
    have wz : Disjoint W ({j} ∪ Z) := disjoint_union_right.mpr
      ⟨by simp [W],(disjoint_union_left.mpr ⟨az,dz⟩).mono_left sdiff_subset⟩
    have q := total M wt wz
    have u : W ∪ ({j} ∪ Z) = A ∪ (B ∪ Z) := by
      unfold W
      rw [← union_assoc,union_comm _ {j},singleton_union,← erase_eq,insert_erase
        (mem_union_left B ja),union_assoc]
    rw [u,ee,mul_comm,sm_mul (pf _ wt (wz.mono_right subset_union_right)),sm_one M wz,mul_one] at q
    exact congrFun q.symm x
  rw [pr,pr,cond,cond,singleton_union,singleton_union,singleton_union] at eq
  exact sub_eq_zero.mpr ((div_eq_div_iff (massPos M _ _) (massPos M _ _)).mp eq)

private lemma stillT (ht : t ∈ ancestors G (insert y B)) (_hb : b ∈ B)
    (q : DSep G {t} {b} ((B \ {b}) ∪ {y})) (by' : b ≠ y) :
    t ∈ ancestors G (insert y (B \ {b})) := by
  let Z := (B \ {b}) ∪ {y}
  rw [← singleton_union,union_comm]
  change t ∈ ancestors G Z
  by_contra hn
  obtain ⟨i,hi,p⟩ := anc_iff_reaches.mp ht
  have ib : i = b := by
    by_contra u
    apply hn
    refine anc_iff_reaches.mpr ⟨i,?_,p⟩
    rcases mem_insert.mp hi with rfl|hi
    · exact mem_union_right _ (mem_singleton_self _)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hi,by simp [u]⟩)
  subst i
  have h (k) (pk : Reaches G t k) : Reaches (under G Z) t k := by
    induction pk with
    | refl => exact .refl
    | tail pj e ih =>
      exact ih.tail (mem_sdiff.mpr ⟨e,fun f => hn (anc_iff_reaches.mpr ⟨_,f,pj⟩)⟩)
  exact not_sep_of_common_source G (under G Z) (fun _ _ e => (mem_sdiff.mp e).1)
    t b Z (fun f => hn (ancSelf _ _ f)) (by simp [Z,by']) (fun _ _ e => (mem_sdiff.mp e).2)
    t .refl (h b p) q

private lemma still (hg : Acyclic G) (yb : y ∉ B) (hb : b ∈ B) (ab : Disjoint A B)
    (d : DSep G {y} {b} (B \ {b})) (dep : ¬ DSep G {y} A B) :
    ¬ DSep G {y} A (B \ {b}) := by
  intro f
  have e := compose hg (fun h => yb (mem_sdiff.mp h).1) (ab.mono_right sdiff_subset)
    (by simp) f d
  have re : ({b} : Finset _) ∪ (B \ {b}) = B := by rw [singleton_union,← erase_eq,insert_erase hb]
  apply dep
  exact ⟨sepMoveDir e.1 (by rw [union_assoc,union_assoc,union_assoc,re]) Subset.rfl subset_union_left
    sdiff_subset,sepMoveDir e.2 (by rw [union_comm A {y},union_comm _ {y},union_assoc,union_assoc,
      union_assoc,re]) subset_union_left Subset.rfl sdiff_subset⟩

private lemma stillAnc (hy : y ∈ ancestors G B) (yb : y ∉ B) (hb : b ∈ B)
    (d : DSep G {y} {b} (B \ {b})) : y ∈ ancestors G (B \ {b}) := by
  by_contra hn
  obtain ⟨i,hi,p⟩ := anc_iff_reaches.mp hy
  have ib : i = b := by_contra fun e => hn
    (anc_iff_reaches.mpr ⟨i,mem_sdiff.mpr ⟨hi,by simp [e]⟩,p⟩)
  subst i
  obtain ⟨P,u,v,s⟩ := coloring d
  rw [union_assoc,singleton_union b,← erase_eq,insert_erase hb,singleton_union,erase_eq] at s
  have move (k) (pk : Reaches G y k) (kb : Reaches G k b) : P k := by
    induction pk with
    | refl => exact u _ (mem_singleton_self _) fun f => yb (mem_sdiff.mp f).1
    | tail pj e ih =>
      exact (s _ (anc_iff_reaches.mpr ⟨b,mem_insert_of_mem hb,kb⟩) _ (mem_insert_of_mem e)
        (fun f => hn (anc_iff_reaches.mpr ⟨_,f,pj⟩)) _ (mem_insert_self _ _)
        (fun f => hn (anc_iff_reaches.mpr ⟨_,f,pj.tail e⟩))).mp (ih (kb.head e))
  exact v _ (mem_singleton_self _) (by simp) (move b p .refl)

private theorem ancestralBad (hg : Acyclic G) (D : Finset (Fin n)) (ny : y ∉ D)
    (ty : t ≠ y) (ta : t ∉ A) (tb : t ∉ B) (ya : y ∉ A) (yb : y ∉ B) (ab : Disjoint A B)
    (hy : y ∈ ancestors G B) (ht : t ∈ ancestors G (insert y B))
    (dep : ¬ DSep G {y} A B) (dt : ¬ DSep G {y} {t} B) (sep : DSep G {t} A (B ∪ {y}))
    (hv : ∀ M : Pole.ModG G, score M {t} {y} A B (Pole.zero n) = Pole.goalMass D y M.cpt) :
    False := by
  classical
  induction hm : B.card using Nat.strong_induction_on generalizing B with
  | ind m ih =>
    by_cases red : ∀ i ∈ B, ¬ DSep G {y} {i} (B \ {i})
    · apply Pole.impossible hg D ny ty ta tb ya yb ab hy red dep dt
      intro M
      rw [← project_eq _ hg (by simp [yb]) (by simp [ya]) (by simp [Ne.symm ty]) sep,hv]
    push Not at red
    obtain ⟨b,hb,d⟩ := red
    let Z := B \ {b}
    have z : Z ∪ {b} = B := by unfold Z; rw [union_comm,singleton_union,← erase_eq,insert_erase hb]
    have sub : Z ⊆ B := sdiff_subset
    have db : Disjoint ({b} : Finset _) A := by simp [disjoint_right.mp ab hb]
    have nb := (ne_of_mem_of_not_mem hb tb).symm
    have by' := ne_of_mem_of_not_mem hb yb
    have q := removeWeak ty tb yb hb ht dt d
    have hta : DSep G {t} ({b} ∪ A) (Z ∪ {y}) := by
      have e : DSep G {t} A ({b} ∪ (Z ∪ {y})) := by
        rwa [← union_assoc,union_comm {b},z]
      exact contract hg q e ta db.symm (by simp [ab.mono_right sub,ya])
        (by simp [nb]) (by simp [ty,show t ∉ Z from fun f => tb (sub f)]) (by simp [Z,by'])
    have st : DSep G {t} A (Z ∪ {y}) := smaller hta
      (by simp [ty,show t ∉ Z from fun f => tb (sub f)])
      (by simp [Z,Ne.symm by',ya,ab.mono_right sdiff_subset]) subset_union_right
    have ht' := stillT ht hb q by'
    refine ih _ ((show Z.card < B.card by unfold Z; rw [← erase_eq]; exact card_erase_lt_of_mem hb).trans_eq hm)
      (B := Z) (fun f => tb (sub f)) (fun f => yb (sub f)) (ab.mono_right sub) (stillAnc hy yb hb d) ht'
      (still hg yb hb ab d dep) (still hg yb hb (by simp [tb]) d dt) st ?_ rfl
    intro M
    have zz := sepMove hta (mem_union_left _ (mem_singleton_self b))
    have s : DSep G {t} {b} ({y} ∪ (A ∪ Z)) := by
      rwa [erase_union_distrib,erase_singleton,empty_union,erase_eq_of_notMem (disjoint_right.mp ab hb),
        show A ∪ (Z ∪ {y}) = {y} ∪ (A ∪ Z) by ac_rfl] at zz
    have r := delB M hg db (show Disjoint ({b} : Finset _) Z by simp [Z])
      (by simp [Ne.symm nb]) (by simp [by']) (.inl ⟨d,.inl s⟩)
    rw [union_comm {b},z] at r
    rw [← r,hv]

theorem notAbove (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (w : ¬ DSep G {y} (R 2) (R 3)) (p : Contact G t y (R 2) (R 3) h) :
    y ∉ ancestors G (R 3) := by
  intro hy
  obtain ⟨_,_,_,ya,yb,ab⟩ := apart hr
  have nb := p.ext
  simp only [mem_insert,mem_union,not_or] at nb
  have arg := ancestralBad hg (t := h) (A := R 2) (y := y) (B := R 3)
  have u := below_band p.anc rfl p.no (in_band.mpr clan_self)
  have d := contact_dep p yb
  rcases p.src with rfl|⟨_,v⟩
  · refine arg {h} (by simp [Ne.symm nb.1]) nb.1 nb.2.1 nb.2.2 ya yb ab hy u w d p.sep ?_
    intro M
    rw [← eval_score hr,hv (fun _ => 3)]
    unfold Model.effect Pole.goalMass
    congr 1
    funext w
    simp [Model.doJoint,Pole.zero]
  refine arg ∅ (by simp) nb.1 nb.2.1 nb.2.2 ya yb ab hy u w d p.sep ?_
  intro M
  rw [v]
  unfold Pole.goalMass
  congr 1
  funext w
  simp [Model.joint]
end Probe
namespace Signal
open Pole
variable {i j a : Fin n} {A B S : Finset (Fin n)}

private def sign (v : Fin 3) : ℝ := if v = 0 then 1 else if v = 1 then -1 else 0
private def kernel (v u : Fin 3) : ℝ :=
  1/3 + sign v * (1/4) * ((if u = 0 then 1 else 0) - 1/3)

private lemma signal (hg : Acyclic G) (nt : j ∉ ancestors G S) (arrow : i ∈ G j)
    (M : ModG G) :
    ∃ N : ModG G,
      (∀ U ⊆ S, ∀ z, marg N.joint U z = marg M.joint U z) ∧
      ∀ U ⊆ S, ∀ z, z i = 0 →
        pr N {j} U z = 1/3 + sign (z j) * (1/4) * (pr M {i} U z - 1/3) := by
  let N : ModG G := {
    cpt := fun k z v => if k = j then kernel v (z i) else M.cpt k z v
    local_ := by
      intro k z w h
      by_cases e : k = j
      · subst k
        simp [h i arrow]
      simp [e,M.local_ _ _ _ h]
    pos := by
      intro k z v
      split
      · unfold kernel sign
        split_ifs <;> norm_num
      exact M.pos _ _ _
    norm := by
      intro k z
      by_cases e : k = j
      · simp [e,Fin.sum_univ_three,kernel,sign]; ring
      simp [e,M.norm] }
  have eq (U) (hu : U ⊆ S) (z) : marg N.joint U z = marg M.joint U z := by
    have hc := fun k => paClosed G S (i := k)
    have sub := hu.trans (ancSelf G S)
    rw [marginalAnc hg N hc sub,marginalAnc hg M hc sub]
    exact sum_congr rfl fun w _ => prod_congr rfl fun k hk => by
      simp only [N,ite_eq_right (ne_of_mem_of_not_mem hk nt)]
  refine ⟨N,eq,?_⟩
  intro U hu z zi
  have nt' : j ∉ ancestors G (insert i U) := by
    intro h
    obtain ⟨k,hk,r⟩ := anc_iff_reaches.mp h
    rcases mem_insert.mp hk with rfl|h
    · exact mem_parent_no_reverse hg arrow r
    exact nt (anc_iff_reaches.mpr ⟨k,hu h,r⟩)
  have ju : j ∉ ancestors G U := fun p => nt (Relay.ancsub hu p)
  have em : marg N.joint (insert j U) z =
      1/3 * marg M.joint U z + sign (z j) * (1/4) *
      (marg M.joint (insert i U) z - 1/3 * marg M.joint U z) := by
    rw [← Relay.marg_no_source hg M nt' z,← Relay.marg_no_source hg M ju z]
    simp only [marg,sum_filter,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    simp only [N,Model.joint,Model.doJoint,mem_singleton,forall_eq,forall_mem_insert,← erase_eq]
    rw [← mul_prod_erase univ _ (mem_univ j)]
    have r : (∏ k ∈ univ.erase j, if k = j then kernel (w k) (w i) else M.cpt k w (w k)) =
        ∏ k ∈ univ.erase j, M.cpt k w (w k) :=
      prod_congr rfl fun k hk => ite_eq_right (ne_of_mem_erase hk)
    rw [r,ite_eq_left rfl,zi,kernel]
    by_cases e : w j = z j
    · simp only [e]
      split_ifs <;> first | ring1 | tauto
    simp [e]
  rw [pr,cond,singleton_union,em,eq U hu,pr,cond,singleton_union,add_div,
    mul_div_assoc,mul_div_assoc,sub_div,mul_div_assoc,div_self (Relay.mpos _ _ _).ne',mul_one]

private lemma transmit (hg : Acyclic G) (p : Reaches G y a) (ne : y ≠ a)
    (clear : ∀ k, Reaches G y k → k ≠ y → k ∉ ancestors G S)
    (M : ModG G) :
    ∃ (N : ModG G) (c : ℝ), 0 < c ∧
      (∀ U ⊆ S, ∀ z, marg N.joint U z = marg M.joint U z) ∧
      ∀ U ⊆ S, ∀ z, z y = 0 →
        pr N {a} U z = 1/3 + sign (z a) * c * (pr M {y} U z - 1/3) := by
  induction p with
  | refl => exact (ne rfl).elim
  | @tail i j p e ih =>
    have nj := clear j (p.tail e) ne.symm
    by_cases yi : y = i
    · subst i
      obtain ⟨N,eq,h⟩ := signal hg nj e M
      exact ⟨N,1/4,by norm_num,eq,h⟩
    obtain ⟨L,c,hc,u,v⟩ := ih yi
    obtain ⟨N,eq,h⟩ := signal hg nj e L
    refine ⟨N,1/4*c,mul_pos (by norm_num) hc,
      fun U hu z => (eq U hu z).trans (u U hu z),?_⟩
    intro U hu z zy
    let w := Function.update z i (0 : Fin 3)
    have ji := (show i ≠ j from fun f => mem_parent_no_reverse hg e (by rw [f])).symm
    have ni : i ∉ U := fun f => clear i p (Ne.symm yi) (ancSelf _ _ (hu f))
    have p1 : pr N {j} U z = pr N {j} U w :=
      cond_congr _ _ _ (fun k hk => (Function.update_of_ne (ne_of_mem_of_not_mem hk
        (by simp [ji.symm,ni] : i ∉ ({j} : Finset _) ∪ U)) _ _).symm)
    have p2 : pr M {y} U z = pr M {y} U w :=
      cond_congr _ _ _ (fun k hk => (Function.update_of_ne (ne_of_mem_of_not_mem hk
        (by simp [(Ne.symm yi),ni] : i ∉ ({y} : Finset _) ∪ U)) _ _).symm)
    rw [p1,p2,h U hu w (by simp [w]),v U hu w (by simp [w,yi,zy]),
      show w j = z j from Function.update_of_ne ji _ _,show sign (w i) = 1 by simp [w,sign]]
    ring
end Signal
namespace Signal
open Pole
variable {i j a : Fin n} {A B S : Finset (Fin n)}

private def moment (M : ModG G) (B U : Finset (Fin n)) (y : Fin n) :=
  ∑ w ∈ off B (zero n), marg M.joint (U ∪ B) w * pr M {y} B w

private def mean (M : ModG G) (U : Finset (Fin n)) := marg M.joint U (zero n)

private lemma mix_id {u v w d e c : ℝ} (hc : c ≠ 0) (hd : 0 < d)
    (hp : d/3+c*(w-d/3) ≠ 0) (hn : d/3-c*(w-d/3) ≠ 0)
    (h : (1/3+c*(u-1/3)) * ((e/3+c*(v-e/3))/(d/3+c*(w-d/3))) +
         (1/3-c*(u-1/3)) * ((e/3-c*(v-e/3))/(d/3-c*(w-d/3))) +
         (1/3) * ((e/3)/(d/3)) = e/d) :
    w = d*u ∨ v*d = w*e := by
  let p := d/3+c*(w-d/3)
  let q := d/3-c*(w-d/3)
  have h' := congrArg (fun z => z * (p*q*d)) h
  rw [add_mul,add_mul,mul_assoc (1/3+_),mul_assoc p q d,
    ← mul_assoc (_ / p),div_mul_cancel₀ _ hp,
    show p*(q*d) = q*(p*d) by ring, mul_assoc (1/3-_),
    ← mul_assoc (_ / q),div_mul_cancel₀ _ hn,
    div_div_div_cancel_right₀ (by norm_num : (3:ℝ) ≠ 0),
    show q*(p*d) = d*(p*q) by ring,mul_assoc (1/3:ℝ),← mul_assoc (e/d),
    div_mul_cancel₀ _ hd.ne'] at h'
  have h0 : 2*c^2*((w-d*u)*(v*d-w*e)) = 0 := by
    unfold p q at h'
    linarith only [h']
  have f := mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hc)))
  exact f.imp sub_eq_zero.mp sub_eq_zero.mp

private def sums (M : ModG G) (B U : Finset (Fin n)) (a : Fin n) (x : X n) :=
  ∑ w ∈ off B x, marg M.joint (U ∪ B) w * pr M {a} B w

private lemma sums_eq (M : ModG G) (B U : Finset (Fin n)) (a : Fin n) (x : X n) (ba : a ∉ B) :
    sums M B U a x = sm B (pr M B {a} * pr M U B) x * marg M.joint {a} x := by
  rw [sums,sm,sum_mul]
  refine sum_congr rfl fun w hw => ?_
  have e : marg M.joint {a} x = marg M.joint {a} w :=
    marg_congr _ _ fun i hi => (Relay.memOff.mp hw i (by rwa [mem_singleton.mp hi])).symm
  rw [Pi.mul_apply,e,pr,pr,pr,cond,cond,cond,union_comm B {a},mul_right_comm,
    div_mul_cancel₀ _ (Relay.mpos _ _ _).ne',mul_comm,div_mul_eq_mul_div,mul_div_assoc']

private lemma pMarg (hg : Acyclic G) (M : ModG G) (S : Finset (Fin n)) (x : X n) :
    pr M S ∅ x = marg M.joint S x := by
  rw [pr,cond,union_empty,marg_empty,← M.doJoint_empty x,M.sum_doJoint hg,M.doJoint_empty,div_one]

private lemma sum3 (M : ModG G) (B : Finset (Fin n)) (a t y : Fin n)
    (ba : a ∉ B) (hg : Acyclic G) :
    projected M {t} {y} {a} B (zero n) =
    ∑ v : Fin 3, let z := Function.update (zero n) a v
                 marg M.joint {a} z * (sums M B ({t} ∪ {y}) a z / sums M B {t} a z) := by
  rw [projected,chain,sm,show ({a} : Finset _) = insert a ∅ from rfl,
    sum_off_insert (notMem_empty _),off_empty,sum_singleton]
  refine sum_congr rfl fun v _ => ?_
  simp only [sums_eq M _ _ _ _ ba,mul_div_mul_right _ _ (Relay.mpos M _ _).ne',
    Pi.mul_apply,Pi.div_apply,pMarg hg]
  rfl

private lemma tr (ba : a ∉ B) (v : Fin 3) (f : X n → ℝ) :
    ∑ z ∈ off B (Function.update (zero n) a v), f z =
      ∑ z ∈ off B (zero n), f (Function.update z a v) := by
  symm
  apply sum_nbij' (fun z => Function.update z a v) (fun z => Function.update z a 0)
  · intro z hz
    rw [Relay.memOff] at *
    intro i hi
    by_cases e : i = a
    · simp [e]
    simp [e,hz i hi]
  · intro z hz
    rw [Relay.memOff] at *
    intro i hi
    by_cases e : i = a
    · simp [e,zero]
    simp [e,hz i hi]
  · intro z hz
    rw [Function.update_idem,← show z a = 0 from Relay.memOff.mp hz a ba,Function.update_eq_self]
  · intro z hz
    have h := Relay.memOff.mp hz a ba
    rw [Function.update_self] at h
    rw [Function.update_idem,← h,Function.update_eq_self]
  exact fun _ _ => rfl

private lemma probe (hg : Acyclic G) (p : Reaches G y a) (ne : y ≠ a) (at' : a ≠ t)
    (tb : t ∉ B) (yb : y ∉ B) (ab : a ∉ B)
    (clear : ∀ k, Reaches G y k → k ≠ y → k ∉ ancestors G ({t} ∪ {y} ∪ B))
    (obs : ∀ M : ModG G, projected M {t} {y} {a} B (zero n) = pr M {y} {t} (zero n))
    (M : ModG G) :
    moment M B {t} y = mean M {t} * mean M {y} ∨
    moment M B ({t} ∪ {y}) y * mean M {t} = moment M B {t} y * mean M ({t} ∪ {y}) := by
  let S := ({t} : Finset _) ∪ {y}
  let x := zero n
  obtain ⟨N,c,hc,agree,h⟩ := transmit hg p ne clear M
  let z (v) := Function.update x a v
  have ay := Ne.symm ne
  have val (v) : marg N.joint {a} (z v) = 1/3 + sign v * c * (mean M {y} - 1/3) := by
    have e := h ∅ (empty_subset _) (z v) (by simp [z,x,ne,zero])
    rw [pMarg hg,pMarg hg,show z v a = v from Function.update_self _ _ _,
      marg_congr M.joint {y} (z := z v) (z' := x)
        (fun i hi => Function.update_of_ne (mem_singleton.mp hi ▸ ne : i ≠ a) _ _)] at e
    exact e
  have calcS (U : Finset (Fin n)) (sub : U ⊆ S) (v) :
      sums N B U a (z v) = mean M U / 3 + sign v * c * (moment M B U y - mean M U/3) := by
    have bu : Disjoint B U := (show Disjoint B S by simp [S,tb,yb]).mono_right sub
    have sum : mean M U = ∑ w ∈ off B x, marg M.joint (U ∪ B) w := by
      rw [union_comm U B]
      exact (congrFun (sm_marg bu M.joint) x).symm
    rw [sums,tr ab,sum,moment,sum_div,← sum_sub_distrib,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun w hw => ?_
    have na : a ∉ U ∪ B := fun e => (show a ∉ S ∪ B by simp [S,ay,at',ab])
      (union_subset_union sub Subset.rfl e)
    have q := h B subset_union_right (Function.update w a v) (by
      rw [Function.update_of_ne ne]; exact Relay.memOff.mp hw y yb)
    have e : pr M {y} B (Function.update w a v) = pr M {y} B w :=
      cond_congr _ _ _ fun i hi => Function.update_of_ne
        (ne_of_mem_of_not_mem hi (by simp [ay,ab] : a ∉ ({y} : Finset _) ∪ B)) _ _
    rw [q,e,Function.update_self,agree _ (union_subset_union sub Subset.rfl),
      marg_congr M.joint (U ∪ B) (z' := w) (fun i hi =>
        Function.update_of_ne (ne_of_mem_of_not_mem hi na) _ _)]
    ring
  have dn (v) : mean M {t}/3 + sign v * c * (moment M B {t} y - mean M {t}/3) ≠ 0 := by
    rw [← calcS _ subset_union_left,sums_eq _ _ _ _ _ ab]
    exact mul_ne_zero (dpos _ _ _ _ _) (Relay.mpos _ _ _).ne'
  have e := obs N
  have rt : pr N {y} {t} x = mean M S / mean M {t} := by
    rw [pr,cond,union_comm {y},agree _ subset_union_left,agree _ (subset_union_left.trans subset_union_left)]
    rfl
  rw [sum3 N B _ _ _ ab hg,rt,Fin.sum_univ_three] at e
  change _ ∨ moment M B S y * _ = _ * mean M S
  apply mix_id hc.ne' (show 0 < mean M {t} from Relay.mpos _ _ _)
  · simpa [sign] using dn 0
  · simpa [sign,sub_eq_add_neg] using dn 1
  dsimp only [z,x,S] at val calcS
  simp only [val,calcS _ Subset.rfl,calcS _ subset_union_left] at e
  simpa [sign,sub_eq_add_neg,S,z,x] using e
end Signal
namespace Signal
open Pole
variable {i j a : Fin n} {A B S : Finset (Fin n)}

private lemma exists_diff (h : ¬ DSep G {i} B ∅) (hi : i ∉ B) :
    ∃ M : ModG G, pr M {i} B (zero n) ≠ mean M {i} := by
  let x : X n := fun j => if j ∈ B then 1 else 0
  let u : X n := fun j => if j ∈ B then 0 else 1
  let f (P : Pole.T n) := Pole.mass P ({i} ∪ B) (zero n) -
    Pole.mass P {i} (zero n) * Pole.mass P B (zero n)
  have v : ValidTest G f := by
    refine ⟨Step6.alg_sub (Step6.alg_margin _ _)
      (Step6.alg_mul (Step6.alg_margin _ _) (Step6.alg_margin _ _)),?_⟩
    obtain ⟨P,pn,px,pu,hz⟩ := Step6.colored_support (by simp) h x u (fun _ => 2)
      (by intro k; simp only [x,u]; split_ifs <;> decide)
      (by intro k _; simp only [x,u]; split_ifs <;> decide)
    have z := hz (zero n) (by simp [x,hi,zero]) (by intro k hk; simp [u,hk,zero]) (by simp)
    rw [union_empty] at z
    refine ⟨P,pn,?_⟩
    unfold f Pole.mass
    rw [z,zero_sub,marg_congr (Step6.law P) {i} (z' := x) (by simp [x,hi,zero]),
        marg_congr (Step6.law P) B (z' := u) (by intro k hk; simp [u,hk,zero])]
    exact neg_ne_zero.mpr (mul_pos (Step6.normal_law pn px _) (Step6.normal_law pn pu _)).ne'
  obtain ⟨M,e⟩ := simultaneous (G := G) ({()} : Finset Unit) (fun _ => f) (fun _ _ => v)
  refine ⟨M,fun q => e () (by simp) ?_⟩
  exact sub_eq_zero.mpr ((div_eq_iff (Relay.mpos _ _ _).ne').mp q)

private def bot (P : Pole.T n) (B : Finset (Fin n)) :=
  ∏ v ∈ off B (zero n), Pole.mass P B v

private def num (P : Pole.T n) (B U : Finset (Fin n)) (i : Fin n) :=
  ∑ z ∈ off B (zero n), Pole.mass P (U ∪ B) z * Pole.mass P ({i} ∪ B) z *
    ∏ v ∈ (off B (zero n)).erase z, Pole.mass P B v

private lemma alg_bot (B : Finset (Fin n)) :
    Step6.Algebraic (fun P => bot P B) :=
  fun _ _ => Step6.pol_prod _ _ fun _ => Step6.alg_margin _ _ _ _

private lemma alg_num (B U : Finset (Fin n)) (i : Fin n) :
    Step6.Algebraic (fun P => num P B U i) :=
  fun _ _ => Step6.pol_sum _ _ fun _ => Step6.pol_mul
    (Step6.pol_mul (Step6.alg_margin _ _ _ _) (Step6.alg_margin _ _ _ _))
    (Step6.pol_prod _ _ fun _ => Step6.alg_margin _ _ _ _)

private lemma bot_ne (M : ModG G) (B : Finset (Fin n)) : bot M.cpt B ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => (Relay.mpos M _ _).ne'

private lemma num_eq (M : ModG G) (B U : Finset (Fin n)) (i : Fin n) :
    num M.cpt B U i = moment M B U i * bot M.cpt B := by
  rw [num,moment,sum_mul]
  refine sum_congr rfl fun z hz => ?_
  unfold bot
  rw [← mul_prod_erase _ _ hz,← mul_assoc, mul_assoc (marg _ _ _) (pr _ _ _ _)]
  have p : pr M {i} B z * Pole.mass M.cpt B z = Pole.mass M.cpt ({i} ∪ B) z :=
    div_mul_cancel₀ _ (Relay.mpos M B z).ne'
  rw [p]; rfl

private lemma force (B : Finset (Fin n)) (t y : Fin n)
    (eq : ∀ M : ModG G, moment M B {t} y = mean M {t} * mean M {y} ∨
      moment M B ({t} ∪ {y}) y * mean M {t} = moment M B {t} y * mean M ({t} ∪ {y}))
    (wit : ∃ M : ModG G, moment M B ({t} ∪ {y}) y * mean M {t} ≠
      moment M B {t} y * mean M ({t} ∪ {y})) :
    ∀ M : ModG G, moment M B {t} y = mean M {t} * mean M {y} := by
  let f (P : Pole.T n) := num P B ({t} ∪ {y}) y * Pole.mass P {t} (zero n) -
    num P B {t} y * Pole.mass P ({t} ∪ {y}) (zero n)
  let g (P : Pole.T n) := num P B {t} y -
    Pole.mass P {t} (zero n) * Pole.mass P {y} (zero n) * bot P B
  have normal (M : ModG G) : Step6.Normal G M.cpt :=
    ⟨M.local_,fun i w v => (M.pos i w v).le,M.norm⟩
  have ff (M : ModG G) : f M.cpt = (moment M B ({t} ∪ {y}) y * mean M {t} -
      moment M B {t} y * mean M ({t} ∪ {y})) * bot M.cpt B := by
    unfold f
    rw [num_eq,num_eq,sub_mul,mul_right_comm _ (bot _ _),mul_right_comm (moment _ _ {t} _) (bot _ _)]
    rfl
  have gg (M : ModG G) : g M.cpt =
      (moment M B {t} y - mean M {t} * mean M {y}) * bot M.cpt B := by
    unfold g
    rw [num_eq,sub_mul]
    rfl
  obtain ⟨N,hn⟩ := wit
  have fn : f N.cpt ≠ 0 := by rw [ff]; exact mul_ne_zero (sub_ne_zero.mpr hn) (bot_ne _ _)
  intro M
  have hh : g M.cpt = 0 := by
    refine Step6.alg_force (G := G) (by decide : 0 < 3) ({()} : Finset Unit) (fun _ => f)
      (fun _ => Step6.alg_sub (Step6.alg_mul (alg_num _ _ _) (Step6.alg_margin _ _))
        (Step6.alg_mul (alg_num _ _ _) (Step6.alg_margin _ _)))
      (fun _ _ => ⟨N.cpt,normal N,fn⟩) g (Step6.alg_sub (alg_num _ _ _) (Step6.alg_mul
        (Step6.alg_mul (Step6.alg_margin _ _) (Step6.alg_margin _ _)) (alg_bot _))) ?_ _ (normal M)
    intro L h
    rcases eq L with e|e
    · rw [gg,e,sub_self,zero_mul]
    exact (h () (by simp) (by rw [ff,e,sub_self,zero_mul])).elim
  rw [gg] at hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (bot_ne _ _))
end Signal
namespace Signal
open Pole
variable {i j a : Fin n} {A B S : Finset (Fin n)}

private lemma pinB (M : ModG G) (tb : t ∉ B) : 0 < Pole.mass (pin t M.cpt) B (zero n) := by
  let x := zero n
  let w : X n := Function.update x t 1
  have e' : ∀ i ∈ B, x i = w i :=
    fun i hi => (Function.update_of_ne (ne_of_mem_of_not_mem hi tb) _ _).symm
  unfold Pole.mass
  rw [marg_congr _ _ e']
  apply positivePin (G := G) ⟨M.local_,fun i w v => (M.pos i w v).le,M.norm⟩
  apply prod_pos
  intro i _
  by_cases hy : i = t
  · simp [pin,w,hy]
  simpa [pin,hy] using M.pos i w (w i)

private lemma variance (hg : Acyclic G) (i : Fin n) (M : ModG G) (ib : i ∉ B)
    (ne : pr M {i} B (zero n) ≠ mean M {i}) :
    moment M B {i} i ≠ mean M {i} * mean M {i} := by
  intro e
  let x := zero n
  let u := mean M {i}
  let v := pr M {i} B
  let w := marg M.joint B
  let p := marg M.joint ({i} ∪ B)
  have pw (z) : w z * v z = p z := mul_div_cancel₀ _ (Relay.mpos M B z).ne'
  have ps : ∑ z ∈ off B x, p z = u := by
    unfold p
    rw [union_comm]
    exact congrFun (sm_marg (by simp [ib] : Disjoint B {i}) M.joint) _
  have pos : 0 < ∑ z ∈ off B x, w z * (v z - u)^2 :=
    sum_pos' (fun z _ => mul_nonneg (Relay.mpos M B z).le (sq_nonneg _))
      ⟨x,by simp [off],mul_pos (Relay.mpos M B x) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))⟩
  have eq (z) : w z * (v z - u)^2 = p z * v z - p z * (2*u) + w z * u^2 := by
    rw [← pw]; ring
  simp only [eq,sum_add_distrib,sum_sub_distrib,← sum_mul,ps] at pos
  change 0 < moment M B {i} i - u * (2*u) + (∑ z ∈ off B x, w z) * u^2 at pos
  rw [e,show ∑ z ∈ off B x, w z = 1 from totalMarg hg M _ _] at pos
  unfold u at pos
  linarith only [pos]

private lemma jointW (hg : Acyclic G) (M : ModG G) (d : DSep G {t} S ∅)
    (w : X n) (hw : w t = 0) :
    marg M.joint ({t} ∪ S) w = mean M {t} * marg M.joint S w := by
  have q := markov hg M d w
  rw [union_empty] at q
  change _ = pr M {t} ∅ w at q
  rw [pMarg hg,marg_congr M.joint {t} (z := w) (z' := zero n)
    (by simp [hw,zero])] at q
  exact (div_eq_iff (Relay.mpos M _ _).ne').mp q

private lemma covWitness (hg : Acyclic G) (ty : t ≠ y)
    (tb : t ∉ B) (yb : y ∉ B) (dep : ¬ DSep (isolate G t) {y} B ∅) :
    ∃ M : ModG G, moment M B ({t} ∪ {y}) y * mean M {t} ≠
      moment M B {t} y * mean M ({t} ∪ {y}) := by
  let J := isolate G t
  have sub := isolate_sub G t
  have k := acyclic_subgraph hg sub
  obtain ⟨M,ne⟩ := exists_diff dep yb
  have sep (U) (h : t ∉ U) : DSep J {t} U ∅ := by
    apply DSep.symm
    exact sepIsolated (G := J) (t := t) (fun i => by by_cases f : i = t <;> simp [J,isolate,f])
      (by simp [J,isolate]) h
  refine ⟨M.lift sub,?_⟩
  change moment M B ({t} ∪ {y}) y * mean M {t} ≠ moment M B {t} y * mean M ({t} ∪ {y})
  have e : moment M B ({t} ∪ {y}) y = mean M {t} * moment M B {y} y := by
    rw [moment,moment,mul_sum,union_assoc]
    exact sum_congr rfl fun z hz => by
      rw [jointW k M (sep _ (by simp [ty,tb])) _ (Relay.memOff.mp hz t tb),mul_assoc]
  have f : moment M B {t} y = mean M {t} * mean M {y} := by
    have u := congrFun (sm_marg (by simp [yb] : Disjoint B {y}) M.joint) (zero n)
    rw [union_comm B] at u
    rw [moment,show mean M {y} = _ from u.symm,sm,mul_sum]
    refine sum_congr rfl fun z hz => ?_
    rw [jointW k M (sep _ tb) z (Relay.memOff.mp hz t tb),mul_assoc,pr,cond,
      mul_div_cancel₀ _ (Relay.mpos M B z).ne']
  have q : mean M ({t} ∪ {y}) = mean M {t} * mean M {y} :=
    jointW k M (sep _ (by simp [ty])) _ rfl
  rw [e,f,q,mul_right_comm (mean M {t}) (moment _ _ _ _),mul_mul_mul_comm (mean M {t}) (mean M {y})]
  exact fun h => variance k y M yb ne (mul_left_cancel₀ (mul_ne_zero (Relay.mpos M {t} (zero n)).ne'
    (Relay.mpos M {t} (zero n)).ne') h)
private lemma forcePole (ht : t ∈ ancestors G B) (tb : t ∉ B) (yb : y ∉ B) (ty : t ≠ y)
    (red : ∀ i ∈ B, ¬ DSep G {t} {i} (B \ {i}))
    (bad : ¬ DSep G {t} {y} B)
    (eq : ∀ M : ModG G, moment M B {t} y = mean M {t} * mean M {y}) : False := by
  let x := zero n
  let Y := ({y} : Finset (Fin n))
  let T := ({t} : Finset (Fin n))
  obtain ⟨M,q,w⟩ := lineTest ht tb red ({()} : Finset Unit)
    (fun _ => diff t B x (Y ∪ B) x)
    (fun _ _ => varyA ht tb (by simp [ty]) (by simp [yb]) bad x (fun _ _ => rfl))
  let u := point M.cpt t B
  let P := M.cpt
  have poly : Poly (fun s => inner P t Y B (T ∪ B) x s -
      row P t T x s * row P t Y x s * ∏ z ∈ off B x, row P t B z s) :=
    (innerP _ _ _ _ _ _).sub (((linear _ _).mul (linear _ _)).mul (prodP _ _ (fun _ _ => linear _ _)))
  have h0 := poly.zero (infiniteLine.sdiff (Set.finite_singleton 0 |>.insert 1)) (by
    intro s hs
    have h : s ≠ 1 ∧ s ≠ 0 := by simpa using hs.2
    have a := lt_of_le_of_ne hs.1.1 h.2.symm
    have b := lt_of_le_of_ne hs.1.2 h.1
    let N := mixM M t s a b
    have hz := num_eq N B T y
    rw [eq N] at hz
    unfold inner P
    simp only [← row_mix M t _ _ a b]
    apply sub_eq_zero.mpr
    refine Eq.trans ?_ hz
    rw [union_comm B Y]
    exact sum_congr rfl fun _ _ => by rw [mul_comm (marg _ (Y ∪ B) _)]; rfl) u
  have hx : x ∈ off B x := by simp [off]
  have hu := atRoot q (z := x) (fun _ _ => rfl)
  rw [prod_eq_zero hx hu.1,mul_zero,sub_zero] at h0
  unfold inner at h0
  rw [sum_eq_single_of_mem x hx] at h0
  · have ny : row P t (B ∪ Y) x u ≠ 0 := by
      unfold u
      rw [union_comm,row_point _ _ _ _ q.1]
      exact div_ne_zero (neg_ne_zero.mpr (w () (by simp))) q.1
    have nt : row P t (T ∪ B) x u ≠ 0 := by
      unfold u
      rw [row_point _ _ _ _ q.1]
      apply div_ne_zero _ q.1
      rw [diff,pinZero (S := T ∪ B) _ _ (by simp [T]),zero_mul,sub_zero]
      apply neg_ne_zero.mpr
      apply mul_ne_zero (Relay.mpos M _ _).ne'
      exact (pinB M tb).ne'
    exact mul_ne_zero (mul_ne_zero ny nt) (prod_ne_zero_iff.mpr hu.2) h0
  intro z _ ne
  rw [prod_eq_zero (mem_erase.mpr ⟨ne.symm,hx⟩) hu.1,mul_zero]

private lemma mSymm (M : ModG G) (B : Finset (Fin n)) (t y : Fin n) :
    moment M B {t} y = moment M B {y} t := by
  apply sum_congr rfl
  intro z _
  simp only [pr,cond,← mul_div_assoc]; rw [mul_comm (marg _ ({t} ∪ _) _)]

private lemma trim (hg : Acyclic G) (M : ModG G) (b : Fin n) (yb : y ≠ b) (nt : t ≠ b) (bz : b ∉ B)
    (d : DSep G {t} {b} B) : moment M (insert b B) {y} t = moment M B {y} t := by
  let f := marg M.joint ({y} ∪ insert b B)
  have eq : sm {b} f = marg M.joint ({y} ∪ B) := by
    unfold f
    rw [← singleton_union,union_left_comm {y}]
    apply sm_marg
    simp [Ne.symm yb,bz]
  change sm (insert b B) (f * pr M {t} (insert b B)) _ = _
  rw [← singleton_union,ci M hg d,sm_union (by simp [bz] : Disjoint {b} B),
    sm_comm (by simp [bz] : Disjoint {b} B),mul_comm f,
    sm_mul (pf M (by simp [Ne.symm nt]) (by simp [bz])),eq,mul_comm]
  rfl

private lemma unbalanced (hg : Acyclic G) (ht : t ∈ ancestors G (insert y B))
    (ty : t ≠ y) (tb : t ∉ B) (yb : y ∉ B) (dep : ¬ DSep G {t} B ∅)
    (bad : ¬ DSep G {t} {y} B)
    (eq : ∀ M : ModG G, moment M B {t} y = mean M {t} * mean M {y}) : False := by
  by_cases h : t ∈ ancestors G B
  · clear ht dep
    induction hm : B.card using Nat.strong_induction_on generalizing B with
    | ind m ih =>
      by_cases red : ∀ i ∈ B, ¬ DSep G {t} {i} (B \ {i})
      · exact forcePole h tb yb ty red bad eq
      push Not at red
      obtain ⟨b,hb,d⟩ := red
      have z : (B \ {b}).card < m := by rw [← hm,← erase_eq]; exact card_erase_lt_of_mem hb
      refine ih _ z (B := B \ {b}) (fun f => tb (mem_sdiff.mp f).1)
        (fun f => yb (mem_sdiff.mp f).1) (Probe.still hg tb hb (by simp [yb]) d bad) ?_
        (Probe.stillAnc h tb hb d) rfl
      intro M
      have p := trim hg M b (ne_of_mem_of_not_mem hb yb).symm
        (ne_of_mem_of_not_mem hb tb).symm (by simp) d
      rw [← erase_eq,insert_erase hb,erase_eq] at p
      rw [mSymm,← p,← mSymm,eq]
  obtain ⟨k,hk,p⟩ := anc_iff_reaches.mp ht
  obtain rfl := (mem_insert.mp hk).resolve_right (fun f => h (anc_iff_reaches.mpr ⟨k,f,p⟩))
  obtain ⟨M,ne⟩ := exists_diff dep tb
  have clear (k) (r : Reaches G t k) (e : k ≠ t) : k ∉ ancestors G ({t} ∪ B) := by
    intro f
    obtain ⟨l,hl,q⟩ := anc_iff_reaches.mp f
    rcases mem_union.mp hl with v|v
    · rw [mem_singleton.mp v] at q
      exact reaches_asymm_of_ne hg r e q
    exact h (anc_iff_reaches.mpr ⟨_,v,r.trans q⟩)
  obtain ⟨N,c,hc,u,v⟩ := transmit hg p ty clear M
  let x := zero n
  have z := v ∅ (empty_subset _) x rfl
  rw [pMarg hg,pMarg hg,show sign (x k) = 1 from rfl,one_mul] at z
  have sz : ∑ w ∈ off B x, marg M.joint ({t} ∪ B) w = mean M {t} := by
    rw [union_comm]; exact congrFun (sm_marg (by simp [tb] : Disjoint B {t}) M.joint) x
  have ee : moment N B {t} k = mean M {t} * (1/3) +
      c * (moment M B {t} t - mean M {t} * (1/3)) := by
    rw [moment,moment,← sz,sum_mul,← sum_sub_distrib,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun w hw => ?_
    rw [u _ Subset.rfl,v _ subset_union_right w (Relay.memOff.mp hw t tb),
      show sign (w k) = 1 by rw [show w k = 0 from Relay.memOff.mp hw _ yb]; rfl]
    ring
  rw [eq,mean,mean,u _ subset_union_left,z] at ee
  apply variance hg t M tb ne
  apply mul_left_cancel₀ hc.ne'
  unfold mean at *
  unfold x at *
  linarith only [ee]
end Signal

namespace Probe
variable {h a x b : Fin n} {A B Z V : Finset (Fin n)} {J : Graph (Fin n)}

private lemma transfer (hg : Acyclic G)
    (p : Contact G t y A B h) (hy : y ∉ ancestors G B)
    (keep : ∀ i ∈ band G (insert y (A ∪ B)) h, G i ⊆ J i)
    (hx : x ∈ band G (insert y (A ∪ B)) h) (xz : x ∉ Z) (vz : Disjoint V Z)
    (incl : B ⊆ V ∪ Z) (sub : {x} ∪ V ∪ Z ⊆ insert h (insert y B))
    (d : DSep J {x} V Z) : DSep G {x} V Z := by
  let S := insert y (A ∪ B)
  let H := band G S h
  let W := ({x} : Finset _) ∪ V ∪ Z
  have bw : B ⊆ W := by unfold W; rw [union_assoc]; exact incl.trans subset_union_right
  have hh : h ∈ ancestors G (insert y B) := below_band p.anc rfl p.no (in_band.mpr clan_self)
  have ok (c) (hc : c ∈ ancestors G W) : c ∈ ancestors G (insert y B) := by
    obtain ⟨k,hk,r⟩ := anc_iff_reaches.mp hc
    rcases mem_insert.mp (sub hk) with rfl|hk
    · exact down r hh
    exact anc_iff_reaches.mpr ⟨_,hk,r⟩
  have step (c) (hc : c ∈ ancestors G W) (i) (e : i ∈ G c) (ib : i ∉ B)
      (na : i ∉ A) : i ∈ H ↔ c ∈ H := by
    have co := ok _ hc
    have iy : i ≠ y := by
      rintro rfl
      obtain ⟨k,hk,r⟩ := anc_iff_reaches.mp co
      rcases mem_insert.mp hk with rfl|hk
      · exact mem_parent_no_reverse hg e r
      exact hy (anc_iff_reaches.mpr ⟨_,hk,r.head e⟩)
    exact in_band.trans ((clan_edge (Relay.ancsub (insert_subset_insert _ subset_union_right) co)
      e (by simp [iy,na,ib])).trans in_band.symm)
  have stay (c) (hc : c ∈ ancestors G W) (ch : c ∈ H) : c ∈ ancestors J W := by
    obtain ⟨k,hk,r⟩ := anc_iff_reaches.mp hc
    induction r using Relation.ReflTransGen.head_induction_on with
    | refl => exact ancSelf J W hk
    | @head i j e pj ih =>
      by_cases bi : i ∈ B
      · exact ancSelf J W (bw bi)
      have na : i ∉ A := fun ai => p.no i ch i ai (mem_insert_self _ _)
      have jh := (step j (anc_iff_reaches.mpr ⟨k,hk,pj⟩) _ e bi na).mp ch
      exact paClosed J W (ih (anc_iff_reaches.mpr ⟨k,hk,pj⟩) jh) (keep j jh e)
  obtain ⟨P,yes,no,eq⟩ := coloring d
  have nb (i) (ni : i ∉ Z) (pi : P i) : i ∉ B :=
    fun bi => no _ ((mem_union.mp (incl bi)).resolve_right ni) ni pi
  apply sep_coloring (fun i => P i ∧ i ∈ H)
  · intro i hi; rw [mem_singleton.mp hi]; exact ⟨yes _ (mem_singleton_self _) xz,hx⟩
  · exact fun _ hi f => no _ hi (disjoint_left.mp vz hi) f.1
  intro c hc
  have one (i) (hi : i ∈ insert c (G c)) (ni : i ∉ Z)
      (j) (hj : j ∈ insert c (G c)) (nj : j ∉ Z) (v : P i ∧ i ∈ H) : P j ∧ j ∈ H := by
    have ch : c ∈ H := by
      rcases mem_insert.mp hi with rfl|e
      · exact v.2
      exact (step _ hc _ e (nb i ni v.1)
        (fun f => p.no _ v.2 i f (mem_insert_self _ _))).mp v.2
    have k := insert_subset_insert c (keep c ch)
    have pj := (eq c (stay _ hc ch) i (k hi) ni j (k hj) nj).mp v.1
    refine ⟨pj,?_⟩
    rcases mem_insert.mp hj with rfl|e
    · exact ch
    exact (step _ hc _ e (nb j nj pj) (fun f => p.no _ ch j f hj)).mpr ch
  exact fun i hi ni j hj nj => ⟨one i hi ni j hj nj,one j hj nj i hi ni⟩

private lemma retained (hg : Acyclic G)
    (p : Contact G t y A B h) (hy : y ∉ ancestors G B)
    (keep : ∀ i ∈ band G (insert y (A ∪ B)) h, G i ⊆ J i) :
    h ∈ ancestors J (insert y B) ∧ y ∈ band G (insert y (A ∪ B)) h := by
  let S := insert y (A ∪ B)
  obtain ⟨i,hi,ye⟩ := p.cy
  have yi : y = i := by
    apply (mem_insert.mp ye).resolve_right
    intro e
    obtain ⟨k,hk,r⟩ := anc_iff_reaches.mp (below_band p.anc rfl p.no hi)
    rcases mem_insert.mp hk with rfl|hk
    · exact mem_parent_no_reverse hg e r
    exact hy (anc_iff_reaches.mpr ⟨_,hk,r.head e⟩)
  refine ⟨?_,yi.symm ▸ hi⟩
  obtain ⟨k,hk,r,kh⟩ := descend p.anc
  have aux {i} (a : Reaches (under G S) i k) : i ∈ band G S h ∧ Reaches J i k := by
    induction a using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨kh,.refl⟩
    | head e _ ih =>
      obtain ⟨e,ni⟩ := mem_sdiff.mp e
      exact ⟨in_band.mpr ((clan_edge (clan_sub p.anc (in_band.mp ih.1)) e ni).mpr
        (in_band.mp ih.1)),ih.2.head (keep _ ih.1 e)⟩
  refine anc_iff_reaches.mpr ⟨k,?_,(aux r).2⟩
  rcases mem_insert.mp hk with rfl|hk
  · exact mem_insert_self _ _
  exact mem_insert_of_mem ((mem_union.mp hk).resolve_left
    (fun f => p.no k kh k f (mem_insert_self _ _)))

private lemma shrinkGraph (sub : J.Sub G) (d : DSep G A B Z)
    (az : Disjoint A Z) (bz : Disjoint B Z) : DSep J A B Z := by
  obtain ⟨P,l,r,s⟩ := coloring d
  refine sep_coloring P (fun i hi => l _ hi (disjoint_left.mp az hi))
    (fun i hi => r _ hi (disjoint_left.mp bz hi)) ?_
  intro c hc i hi ni j hj nj
  obtain ⟨k,hk,p⟩ := anc_iff_reaches.mp hc
  exact s c (anc_iff_reaches.mpr ⟨k,hk,reaches_sub sub p⟩)
    _ (insert_subset_insert _ (sub c) hi) ni _ (insert_subset_insert _ (sub c) hj) nj

private lemma failCov (hg : Acyclic J) (_ty : h ≠ y) (_tb : h ∉ B)
    (d : DSep (under J {h}) {h} {y} ∅) (s : DSep (isolate J h) {y} B ∅) :
    DSep J {y} B {h} := by
  let K := under J {h}
  have ku : K.Sub J := fun _ _ e => (mem_sdiff.mp e).1
  have ss : DSep K {y} B ∅ := by
    apply Binary.complete (acyclic_subgraph hg ku)
    intro i hi j hj M
    rw [mem_singleton.mp hi]
    have sep : DSep K {y} {j} ∅ := by
      by_contra hn
      obtain ⟨q,py,pj⟩ := common_source_of_not_sep_empty _ _ _ hn
      have nq : ¬ Reaches K q h := fun f => not_sep_of_common_source K K (fun _ => Subset.rfl)
        h y ∅ (notMem_empty _) (notMem_empty _) (fun _ _ _ => notMem_empty _) _ f py d
      have go {i} (p : Reaches K q i) : Reaches (isolate J h) q i := by
        induction p with
        | refl => exact .refl
        | tail r e ih =>
          have ne : _ ≠ h := fun f => nq (f ▸ r.tail e)
          exact ih.tail (by rw [isolate,ite_eq_right ne]; exact e)
      exact not_sep_of_common_source _ _ (fun _ => Subset.rfl) _ _ ∅ (notMem_empty _) (notMem_empty _)
        (fun _ _ _ => notMem_empty _) _ (go py) (go pj)
          (smaller s (by simp) (by simp) (singleton_subset_iff.mpr hj))
    have f := markov (acyclic_subgraph hg ku) M sep (fun _ => 0)
    rw [cond,cond,singleton_union,singleton_union,singleton_union] at f
    exact sub_eq_zero.mpr ((div_eq_div_iff (massPos M _ _) (massPos M _ _)).mp f)
  have u := compose (acyclic_subgraph hg ku) (by simp) (by simp) (by simp) ss d.symm
  obtain ⟨P,l,r,step⟩ := coloring u
  rw [union_empty,← union_assoc] at step
  refine sep_coloring P (fun i hi => l _ hi (notMem_empty _))
    (fun i hi => r _ (mem_union_left _ hi) (notMem_empty _)) ?_
  intro c hc i hi ni j hj nj
  let L := ({y} : Finset _) ∪ B ∪ {h}
  have anc : c ∈ ancestors K L := by
    obtain ⟨v,hv,f⟩ := anc_iff_reaches.mp hc
    clear hi hj hc
    induction f using Relation.ReflTransGen.head_induction_on with
    | refl => exact ancSelf K L hv
    | @head i j e _ ih =>
      by_cases f : i = h
      · exact ancSelf K L (mem_union_right _ (mem_singleton.mpr f))
      exact paClosed K L ih (mem_sdiff.mpr ⟨e,by simp [f]⟩)
  have conv (a) (e : a ∈ insert c (J c)) (na : a ∉ ({h} : Finset _)) :
      a ∈ insert c (K c) := (mem_insert.mp e).elim (fun f => mem_insert.mpr (.inl f))
        (fun f => mem_insert_of_mem (mem_sdiff.mpr ⟨f,na⟩))
  exact step c anc _ (conv _ hi ni) (notMem_empty _) _ (conv _ hj nj) (notMem_empty _)

private lemma activeDeps (hg : Acyclic G) (ac : Acyclic J)
    (p : Contact G t y A B h) (hy : y ∉ ancestors G B)
    (keep : ∀ i ∈ band G (insert y (A ∪ B)) h, G i ⊆ J i)
    (no : DSep (under J {h}) {h} {y} ∅)
    (ass : (¬ DSep G {h} B ∅ ∧ ¬ DSep G {y} B {h}) ∨ DSep J {h} {y} ∅) :
    h ∈ ancestors J (insert y B) ∧ ¬ DSep J {h} {y} B ∧
      ¬ DSep J {h} B ∅ ∧ ¬ DSep (isolate J h) {y} B ∅ := by
  have e := p.ext
  simp only [mem_insert,mem_union,not_or] at e
  have hb := e.2.2
  have yb : y ∉ B := fun f => hy (ancSelf _ _ f)
  obtain ⟨ht,yh⟩ := retained hg p hy keep
  have bad : ¬ DSep J {h} {y} B := by
    intro f
    apply contact_dep p yb
    exact transfer hg p hy keep yh yb (by simp [hb]) subset_union_right
      (by rw [union_comm {y},union_assoc,singleton_union,singleton_union]) f.symm
  refine ⟨ht,bad,?_,?_⟩
  · intro d
    rcases ass with s|s
    · apply s.1
      exact transfer hg p hy keep (in_band.mpr clan_self) (notMem_empty _) (by simp)
        (by simp) (by rw [union_empty,singleton_union]; exact insert_subset_insert _ (subset_insert _ _)) d
    obtain ⟨v,hv,r⟩ := anc_iff_reaches.mp ht
    have noPath : ¬ DSep J {h} {v} ∅ := not_sep_of_common_source J J
      (fun _ => Subset.rfl) h v ∅ (notMem_empty _) (notMem_empty _) (fun _ _ _ => notMem_empty _) h .refl r
    rcases mem_insert.mp hv with rfl|hv
    · exact noPath s
    exact noPath (smaller d (by simp) (by simp) (singleton_subset_iff.mpr hv))
  intro d
  have ds := failCov ac e.1 hb no d
  rcases ass with s|s
  · apply s.2
    exact transfer hg p hy keep yh (by simp [Ne.symm e.1]) (by simp [hb]) subset_union_left
      (by rw [union_comm _ {h},singleton_union,singleton_union]) ds
  have z : DSep J {y} B ({h} ∪ ∅) := by simpa using ds
  have u := contract ac s.symm z yb (by simp [hb]) (by simp)
    (by simp [Ne.symm e.1]) (by simp) (by simp)
  have v := sepMove u (mem_union_left _ (mem_singleton_self h))
  apply bad
  apply DSep.symm
  simpa [erase_union_distrib,erase_eq_of_notMem hb] using v
private theorem effect3 (hg : Acyclic G) (ty : t ≠ y) (M : Pole.ModG G) (x : Pole.X n)
    (sep : DSep (under G {t}) {t} {y} ∅) : M.effect t y x = pr M {y} {t} x := by
  let K := under G {t}
  let u (w : Pole.X n) := Function.update w t (x t)
  let N : Pole.ModG K := {
    cpt := fun i w v => M.cpt i (u w) v
    local_ := by
      intro i w w' eq
      apply M.local_
      intro j hj
      by_cases e : j = t
      · simp [u,e]
      simp only [u,Function.update_of_ne e,eq j (mem_sdiff.mpr ⟨hj,by simp [e]⟩)]
    pos := fun i w v => M.pos _ _ _
    norm := fun i w => M.norm _ _ }
  have k : Acyclic K := acyclic_subgraph hg (fun _ _ e => (mem_sdiff.mp e).1)
  have same (w : Pole.X n) (e : w t = x t) : u w = w := by
    rw [show u w = Function.update w t (x t) from rfl,← e,Function.update_eq_self]
  have d : N.doJoint {t} x = M.doJoint {t} x := by
    funext w
    unfold Model.doJoint
    split
    · rename_i hw
      exact prod_congr rfl fun i _ => by change M.cpt i (u w) _ = _; rw [same w (hw t (by simp))]
    · rfl
  have s (U : Finset (Fin n)) (ht : t ∈ U) : marg N.joint U x = marg M.joint U x := by
    unfold marg
    refine sum_congr rfl fun w hw => ?_
    have h : w t = x t := by simp only [mem_filter] at hw; exact hw.2 _ ht
    exact prod_congr rfl fun i _ => by change M.cpt i (u w) _ = _; rw [same w h]
  have nt : t ∉ ancestors K {y} := by
    intro ht
    obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp ht
    rcases p.cases_head with rfl|⟨v,e,_⟩
    · exact ty (mem_singleton.mp hj)
    exact (mem_sdiff.mp e).2 (mem_singleton_self _)
  have e : pr N {y} {t} x = pr N {y} ∅ x := by simpa using markov k N sep.symm x
  rw [Model.effect,← d,Relay.marg_no_source k N nt,← Signal.pMarg k N,← e,pr,pr,cond,cond,
    s _ (mem_union_right _ (mem_singleton_self _)),s _ (mem_singleton_self _)]


private lemma detachedSep {U : Finset (Fin n)}
    (d : ∀ i, i ∈ A → J i = ∅)
    (o : ∀ c, ∀ i ∈ J c, i ∉ A) (u : Disjoint U A) :
    DSep J U A Z := by
  apply sep_coloring (· ∉ A) (fun _ hi => disjoint_left.mp u hi) (fun _ hi f => f hi)
  intro c _ i hi _ j hj _
  by_cases h : c ∈ A
  · rw [d c h] at hi hj
    rw [mem_singleton.mp hi,mem_singleton.mp hj]
  exact iff_of_true ((mem_insert.mp hi).elim (fun e => e.symm ▸ h) (o c _))
    ((mem_insert.mp hj).elim (fun e => e.symm ▸ h) (o c _))

private lemma restore (ta : h ∉ A) (ya : y ∉ A)
    (out : ∀ i, ∀ j ∈ J i, j ∉ A) (b : ∀ i ∉ A, J i ⊆ G i)
    (d : DSep G {h} {y} ∅) : DSep J {h} {y} ∅ := by
  by_contra hn
  obtain ⟨u,p,q⟩ := common_source_of_not_sep_empty _ _ _ hn
  have lift {i} (r : Reaches J u i) (ni : i ∉ A) : Reaches G u i := by
    induction r with
    | refl => exact .refl
    | tail _ e ih => exact (ih (out _ _ e)).tail (b _ ni e)
  exact not_sep_of_common_source _ _ (fun _ => Subset.rfl) _ _ ∅
    (notMem_empty _) (notMem_empty _) (fun _ _ _ => notMem_empty _) u (lift p ta) (lift q ya) d

private lemma projectObs (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (p : Contact G t y (R 2) (R 3) h) (sub : J.Sub G)
    (out : ∀ i, ∀ j ∈ J i, j ∉ R 2) :
    DSep (under J {h}) {h} {y} ∅ ∧ (h = t ∨ DSep J {h} {y} ∅) ∧
    ∀ (M : Pole.ModG J) x, score M {h} {y} (R 2) (R 3) x = pr M {y} {h} x := by
  have e := p.ext
  simp only [mem_insert,mem_union,not_or] at e
  obtain ⟨hy,ha,hb⟩ := e
  obtain ⟨_,_,_,ya,yb,ab⟩ := apart hr
  have ac := acyclic_subgraph hg sub
  let K := bar J (R 2)
  have sj : K.Sub J := by
    intro i
    by_cases h : i ∈ R 2 <;> simp [K,bar,h]
  have sk : K.Sub G := fun i => (sj i).trans (sub i)
  have ak := acyclic_subgraph hg sk
  have sep : DSep K (R 2) (R 3) ∅ := by
    apply DSep.symm
    exact detachedSep (fun i hi => by simp [K,bar,hi]) (fun i j e => out _ _ (sj i e)) ab.symm
  have obsK (M : Binary.Net K) :
      score M {h} {y} (R 2) (R 3) = pr M {y} {h} :=
    obs M ak (by simp [yb]) (by simp [ya]) (by simp [Ne.symm hy]) (by simp [hb])
      ab.symm (by simp [ha]) (shrinkGraph sk p.sep (by simp [hb,hy]) (by simp [ab,ya]))
      (.inr (.inl sep))
  have restoreU (d : DSep (under K {h}) {h} {y} ∅) : DSep (under J {h}) {h} {y} ∅ := by
    refine restore ha ya (fun _ _ e => out _ _ (mem_sdiff.mp e).1) ?_ d
    intro i hi
    simp [under,K,bar,hi]
  rcases p.src with ht|⟨_,v⟩
  · have eq {L : Graph (Fin n)} (s : L.Sub G) (m : ℕ) (M : Model L (fun _ => Fin m)) (x) :
        score M {h} {y} (R 2) (R 3) x = M.effect h y x := by
      rw [ht]
      have f := hv (fun _ => m) (M.lift s) x
      rw [eval_score hr] at f
      exact f
    have d := restoreU (noObsBias ak (Ne.symm hy) (fun M x => (congrFun (obsK M).symm x).trans
      (eq sk _ M x)))
    exact ⟨d,.inl ht,fun M x => (eq sub _ M x).trans (effect3 ac hy M x d)⟩
  have dk : DSep K {h} {y} ∅ := by
    apply DSep.symm
    apply Binary.complete ak
    intro i hi j hj M
    rw [mem_singleton.mp hi,mem_singleton.mp hj]
    have f : pr M {y} {h} (One.z n) = pr M {y} ∅ (One.z n) :=
      ((congrFun (obsK M).symm _).trans (v 2 (M.lift sk) _)).trans (One.pr_marg ak M _).symm
    rw [pr,pr,cond,cond,union_empty] at f
    exact sub_eq_zero.mpr ((div_eq_div_iff (massPos M _ _) (massPos M _ _)).mp f)
  have dj : DSep J {h} {y} ∅ := restore ha ya out
    (fun i hi => by simp [K,bar,hi]) dk
  refine ⟨shrinkGraph (fun _ _ e => (mem_sdiff.mp e).1) dj (by simp) (by simp),.inr dj,?_⟩
  intro M x
  have eq := markov ac M dj.symm x
  rw [union_empty] at eq
  exact (v 3 (M.lift sub) x).trans ((Signal.pMarg ac M _ _).symm.trans eq.symm)

private lemma proxy (hg : Acyclic G) (hr : Binding R t y)
    (p : Contact G t y (R 2) (R 3) h) (sub : J.Sub G)
    (out : ∀ i, ∀ j ∈ J i, j ∉ R 2) (offA : ∀ i ∈ R 2 \ {a}, J i = ∅) (ha : a ∈ R 2)
    (eq : ∀ (M : Pole.ModG J) x, score M {h} {y} (R 2) (R 3) x = pr M {y} {h} x)
    (M : Pole.ModG J) :
    projected M {h} {y} {a} (R 3) (Pole.zero n) = pr M {y} {h} (Pole.zero n) := by
  have e := p.ext
  simp only [mem_insert,mem_union,not_or] at e
  obtain ⟨hy,nh,hb⟩ := e
  obtain ⟨_,_,_,ya,yb,ab⟩ := apart hr
  have ac := acyclic_subgraph hg sub
  have ba := disjoint_left.mp ab ha
  have na := ne_of_mem_of_not_mem ha nh
  have ay := ne_of_mem_of_not_mem ha ya
  have d := shrinkGraph sub p.sep (by simp [hb,hy]) (by simp [ab,ya])
  have dd := smaller d (by simp [hb,hy]) (by simp [ab,ya]) (singleton_subset_iff.mpr ha)
  have iso {Z U} (u : Disjoint U (R 2)) : DSep J U (R 2 \ {a}) Z :=
    detachedSep offA (fun i j hj m => out i j hj (mem_sdiff.mp m).1) (u.mono_right sdiff_subset)
  have f := delA M (S := R 2 \ {a}) (T := {h}) (Y := {y}) (A := {a}) (B := R 3)
    ac (by simp [hb]) (by simp [ba]) (by simp [Ne.symm hy]) (by simp [Ne.symm ay])
    (by simp) (ab.mono_left sdiff_subset) (by simp [nh]) (by simp [ya])
    (.inl ⟨iso (by simp [nh]),iso ab.symm⟩)
  rw [union_comm _ {a},singleton_union,← erase_eq,insert_erase ha] at f
  rw [← project_eq _ ac (by simp [yb]) (by simp [Ne.symm ay]) (by simp [Ne.symm hy]) dd,
    ← f,eq]
private lemma first (hg : Acyclic G) (ya : y ∈ ancestors G A) :
    ∃ a ∈ A, Reaches (bar (under G A) (A \ {a})) y a := by
  classical
  obtain ⟨r,lt⟩ := hg
  let L := A.filter (Reaches G y)
  obtain ⟨z,hz,p⟩ := anc_iff_reaches.mp ya
  obtain ⟨a,ha,small⟩ := L.exists_min_image r ⟨z,mem_filter.mpr ⟨hz,p⟩⟩
  obtain ⟨ha,pa⟩ := mem_filter.mp ha
  refine ⟨a,ha,?_⟩
  have go (k) (pk : Reaches G y k) (ka : Reaches G k a) :
      Reaches (bar (under G A) (A \ {a})) y k := by
    induction pk with
    | refl => exact .refl
    | @tail i j pi e ih =>
      have hj := rank_le_reaches lt ka
      have ni : i ∉ A := fun hi =>
        (lt_irrefl _) ((lt_of_lt_of_le (lt j i e) hj).trans_le
          (small i (mem_filter.mpr ⟨hi,pi⟩)))
      have nj : j ∉ A \ {a} := by
        intro q
        obtain ⟨v,pv,ve⟩ := parent_on_path ka
          (fun f => (mem_sdiff.mp q).2 (mem_singleton.mpr f.symm))
        have h : r a ≤ r j := small j (mem_filter.mpr ⟨(mem_sdiff.mp q).1,pi.tail e⟩)
        exact (not_lt_of_ge h) ((rank_le_reaches lt pv).trans_lt (lt _ _ ve))
      exact (ih (ka.head e)).tail (by rw [bar,ite_eq_right nj]; exact mem_sdiff.mpr ⟨e,ni⟩)
  exact go a pa .refl

theorem conclude (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (w : ¬ DSep G {y} (R 2) (R 3)) (p : Contact G t y (R 2) (R 3) h)
    (dt : ¬ DSep G {t} (R 3) ∅) (dy : ¬ DSep G {y} (R 3) {t}) : False := by
  have hy := notAbove hg hr hv w p
  have ya : y ∈ ancestors G (R 2) := by
    obtain ⟨k,hk,r⟩ := anc_iff_reaches.mp (outcome_ancestor hg hr p w)
    exact anc_iff_reaches.mpr ⟨_,(mem_union.mp hk).resolve_right
      (fun f => hy (anc_iff_reaches.mpr ⟨_,f,r⟩)),r⟩
  obtain ⟨a,ha,path⟩ := first hg ya
  let J := bar (under G (R 2)) (R 2 \ {a})
  have cut (i) : J i ⊆ under G (R 2) i := by
    by_cases hi : i ∈ R 2 \ {a} <;> simp [J,bar,hi]
  have sub : J.Sub G := fun i _ e => (mem_sdiff.mp (cut i e)).1
  have ac := acyclic_subgraph hg sub
  have out (i) (j) (e : j ∈ J i) : j ∉ R 2 := (mem_sdiff.mp (cut i e)).2
  have offA (i) (hi : i ∈ R 2 \ {a}) : J i = ∅ := by simp [J,bar,hi]
  have keep (i) (hi : i ∈ band G (insert y (R 2 ∪ R 3)) h) : G i ⊆ J i := by
    have ni : i ∉ R 2 \ {a} := fun q => p.no i hi i (mem_sdiff.mp q).1 (mem_insert_self _ _)
    intro j e
    rw [show J i = under G (R 2) i from ite_eq_right ni]
    exact mem_sdiff.mpr ⟨e,fun f => p.no i hi j f (mem_insert_of_mem e)⟩
  obtain ⟨no,choice,eq⟩ := projectObs hg hr hv p sub out
  have ass : (¬ DSep G {h} (R 3) ∅ ∧ ¬ DSep G {y} (R 3) {h}) ∨ DSep J {h} {y} ∅ :=
    by
      rcases choice with e|f
      · exact .inl (by rw [e]; exact ⟨dt,dy⟩)
      exact .inr f
  obtain ⟨ht,bad,dep,cov⟩ := activeDeps hg ac p hy keep no ass
  have he := p.ext
  simp only [mem_insert,mem_union,not_or] at he
  obtain ⟨ty,ta,tb⟩ := he
  obtain ⟨_,_,_,ny,yb,ab⟩ := apart hr
  have clear (k) (pk : Reaches J y k) (ne : k ≠ y) :
      k ∉ ancestors J ({h} ∪ {y} ∪ R 3) := by
    intro e
    have nb (v) (hv : v ∈ insert y (R 3)) (q : Reaches J k v) : False := by
      rcases mem_insert.mp hv with rfl|hv
      · exact reaches_asymm_of_ne ac pk ne q
      exact hy (anc_iff_reaches.mpr ⟨_,hv,reaches_sub sub (pk.trans q)⟩)
    rw [union_assoc,singleton_union,singleton_union] at e
    obtain ⟨i,hi,r⟩ := anc_iff_reaches.mp e
    rcases mem_insert.mp hi with rfl|hi
    · obtain ⟨j,hj,q⟩ := anc_iff_reaches.mp ht
      exact nb _ hj (r.trans q)
    exact nb _ hi r
  exact Signal.unbalanced ac ht ty tb yb dep bad
    (Signal.force _ _ _ (Signal.probe ac path (ne_of_mem_of_not_mem ha ny).symm
      (ne_of_mem_of_not_mem ha ta) tb yb (disjoint_left.mp ab ha) clear
        (proxy hg hr p sub out offA ha eq)) (Signal.covWitness ac ty tb yb cov))
end Probe

theorem necessary : Formula.SetNecessary F H := by
  intro n G hg R t y hr hv
  by_cases w : DSep G {y} (R 2) (R 3)
  · exact via1 hg hr hv w
  by_cases g : DSep G {t} {y} (R 2 ∪ R 3)
  · exact via2 hg hr hv g
  by_cases dt : DSep G {t} (R 3) ∅
  · exact necessary_of_separation hg hr hv (.inl dt)
  by_cases dy : DSep G {y} (R 3) {t}
  · exact necessary_of_separation hg hr hv (.inr (.inr dy))
  obtain ⟨h,p,_⟩ := Probe.contact hg hr hv g
  exact (Probe.conclude hg hr hv w p dt dy).elim
end

end IdTheory.Discovered.Shape30

example : IdTheory.Formula.SetNecessary IdTheory.Discovered.Shape30.F IdTheory.Discovered.Shape30.H :=
  IdTheory.Discovered.Shape30.necessary

example : IdTheory.Formula.SetNecessaryMixed IdTheory.Discovered.Shape30.F IdTheory.Discovered.Shape30.H :=
  IdTheory.Formula.SetNecessary.mixed IdTheory.Discovered.Shape30.necessary

#print axioms IdTheory.Discovered.Shape30.necessary
