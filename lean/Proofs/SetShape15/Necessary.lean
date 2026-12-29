import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetNecessity

namespace IdTheory.Discovered.Shape15

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b | t) (sum_{t} P(t | a) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 {2}) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((({T} ⊥ {Y} | {A, B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ ((({T} ⊥ {B} | {A} in G) ∨ ({B} ⊥ {Y} | {A, T} in G)) ∧ (({T} ⊥ {A} | {} in G) ∨ ({A} ⊥ {Y} | {} in G)) ∧ ¬(T ∈ An(Y) in G)) ∨ (¬(T ∈ An(A) in G) ∧ (T ∈ An(B) in G) ∧ ({T} ⊥ {B} | {A} in G[under T]) ∧ ({B} ⊥ {Y} | {A, T} in G[under B]) ∧ ({T} ⊥ {Y} | {A} in G[bar B,T]) ∧ (({T} ⊥ {A} | {} in G) ∨ ({A} ⊥ {Y} | {T} in G[bar T])))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.or (.and (.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [3] [1] [2, 0])) (.and (.or (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.not (.anc ⟨[], []⟩ 0 1)))) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], [0]⟩ [0] [3] [2]) (.and (.dsep ⟨[], [3]⟩ [3] [1] [2, 0]) (.and (.dsep ⟨[3, 0], []⟩ [0] [1] [2]) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[0], []⟩ [2] [1] [0])))))))))

/-- When a variable `C` may be removed, from A: ((({B} ⊥ {C} | {T, A} in G) ∧ ({T, B} ⊥ {C} | {A} in G)) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T, Y, B} ⊥ {C} | {A} in G)) ∨ (({T, B} ⊥ {C} | {A} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))); from B: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G) ∨ (({A} ⊥ {C} | {T, B} in G) ∧ ({T} ⊥ {C} | {B} in G) ∧ ({T, A} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({T, A} ⊥ {C} | {B} in G) ∧ ({T, Y, A} ⊥ {C} | {B} in G))). -/
def D : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.dsep ⟨[], []⟩ [0, 3] [4] [2])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0, 1, 3] [4] [2])) (.and (.dsep ⟨[], []⟩ [0, 3] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])))))), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.or (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [0, 2] [4] [3]))) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.and (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [0, 1, 2] [4] [3]))))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b | t) P(y | a, b): (({Y} ⊥ {T} | {A, B} in G) ∨ ({T} ⊥ {B} | {A} in G)). -/
def W_1 : Crit 4 := (.or (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.dsep ⟨[], []⟩ [0] [3] [2]))

/-- Its criterion: (((T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A, B} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A, B} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {B} | {} in G) ∧ ({T} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({Y} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {} in G) ∧ ({T} ⊥ {B} | {A} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A} | {} in G) ∧ ({Y} ⊥ {B} | {A} in G))). -/
def C_1 : Crit 4 := (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2, 3]))) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [2, 3] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [1] [2, 3] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [1] [3] []) (.dsep ⟨[], []⟩ [0] [2] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [1] [2] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [1] [2] []) (.dsep ⟨[], []⟩ [0] [3] [2]))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [1] [3] [2])))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {A, B} in G)); (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {A, B} in G)). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3]))]

/-- A step to Σ_{a, b} P(a | b, t) P(b | t) [Σ_{t'} P(t') P(y | a, b, t')]: ({T} ⊥ {A} | {} in G). -/
def W_2 : Crit 4 := (.dsep ⟨[], []⟩ [0] [2] [])

/-- Its criterion: ((({T} ⊥ {Y} | {A, B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({T} ⊥ {A, B} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T]))). -/
def C_2 : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [2, 3] []) (.dsep ⟨[0], []⟩ [0] [1] [2, 3])))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_2 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to Σ_{a} P(a | t) P(y | a): ({Y} ⊥ {B} | {A, T} in G). -/
def W_3 : Crit 4 := (.dsep ⟨[], []⟩ [1] [3] [2, 0])

/-- Its criterion: ((({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {A} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G))). -/
def C_3 : Crit 3 := (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [2] [])) (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))))

/-- Its removals: (({T} ⊥ {B} | {A} in G) ∨ ({Y} ⊥ {B} | {A} in G)). -/
def D_3 : Fin 1 → Crit 4 := ![(.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [3] [2]))]

/-- A step to P(y | a, d, do(b)) averaged with the weights of the formula: (({Y} ⊥ {C} | {A, B, D, T} in G) ∧ ({Y} ⊥ {B} | {A, D, T} in G[under B]) ∧ ({B} ⊥ {A, T} | {} in G[bar B]) ∧ ({T} ⊥ {B, D} | {A} in G[bar B])). -/
def W_4 : Crit 6 := (.and (.dsep ⟨[], []⟩ [1] [4] [2, 3, 5, 0]) (.and (.dsep ⟨[], [3]⟩ [1] [3] [2, 5, 0]) (.and (.dsep ⟨[3], []⟩ [3] [2, 0] []) (.dsep ⟨[3], []⟩ [0] [3, 5] [2]))))

/-- Its criterion: false. -/
def C_4 : Crit 6 := .ff

/-- Its removals: (({Y} ⊥ {E} | {A, B, C} in G[bar B]) ∨ (({E} ⊥ {D, T} | {A, B, C} in G) ∧ ({E} ⊥ {B} | {A, C} in G[under B]))); (({Y} ⊥ {E} | {A, B, C} in G[bar B]) ∨ ((¬(E ∈ An(A) in G) ∧ ¬(E ∈ An(C) in G)) ∧ ({Y} ⊥ {E} | {A, B, C} in G[bar B,E]))); (({Y} ⊥ {E} | {A, B, C} in G[bar B]) ∨ (¬(A ∈ An(A) in G) ∧ ({E} ⊥ {T} | {B, C} in G) ∧ ({E} ⊥ {B} | {C} in G[under B]))); false. -/
def D_4 : Fin 4 → Crit 7 := ![(.or (.dsep ⟨[3], []⟩ [1] [6] [2, 3, 4]) (.and (.dsep ⟨[], []⟩ [6] [5, 0] [2, 3, 4]) (.dsep ⟨[], [3]⟩ [6] [3] [2, 4]))), (.or (.dsep ⟨[3], []⟩ [1] [6] [2, 3, 4]) (.and (.and (.not (.anc ⟨[], []⟩ 6 2)) (.not (.anc ⟨[], []⟩ 6 4))) (.dsep ⟨[3, 6], []⟩ [1] [6] [2, 3, 4]))), (.or (.dsep ⟨[3], []⟩ [1] [6] [2, 3, 4]) (.and (.not (.anc ⟨[], []⟩ 2 2)) (.and (.dsep ⟨[], []⟩ [6] [0] [3, 4]) (.dsep ⟨[], [3]⟩ [6] [3] [4])))), .ff]

/-- A step to the effect: P(y | a, b, do(t)) averaged: ((((¬(T ∈ An(A) in G[bar B]) ∧ ¬(T ∈ An(C) in G[bar B])) ∧ ({Y} ⊥ {T} | {A, C, B} in G[bar B,T])) ∨ ({Y} ⊥ {T} | {A, C, B} in G[bar B])) ∧ ({Y} ⊥ {B} | {A, C, T} in G[bar T; under B])). -/
def W_4_1 : Crit 6 := (.and (.or (.and (.and (.not (.anc ⟨[3], []⟩ 0 2)) (.not (.anc ⟨[3], []⟩ 0 4))) (.dsep ⟨[3, 0], []⟩ [1] [0] [2, 4, 3])) (.dsep ⟨[3], []⟩ [1] [0] [2, 4, 3])) (.dsep ⟨[0], [3]⟩ [1] [3] [2, 4, 0]))

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_4_1 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3)))

/-- Its removals: (({Y} ⊥ {C} | {A, B, T} in G[bar T]) ∨ ({C} ⊥ {T} | {A, B} in G[under T])); (({Y} ⊥ {C} | {A, B, T} in G[bar T]) ∨ ({C} ⊥ {T} | {A, B} in G[under T])). -/
def D_4_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[0], []⟩ [1] [4] [2, 3, 0]) (.dsep ⟨[], [0]⟩ [4] [0] [2, 3])), (.or (.dsep ⟨[0], []⟩ [1] [4] [2, 3, 0]) (.dsep ⟨[], [0]⟩ [4] [0] [2, 3]))]

/-- After removals, the criterion or one of the steps holds. -/
def H_4 : GraphCond 6 := GraphCond.Pruned
  (GraphCond.or C_4.sets
    (GraphCond.viaWhole W_4_1 ![[0], [1], [3], [2, 4]] (C_4_1.pruned D_4_1))) D_4

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1))
    (GraphCond.or (GraphCond.viaWhole W_2 ![[0], [1], [2], [3]] (C_2.pruned D_2))
    (GraphCond.or (GraphCond.viaWhole W_3 ![[0], [1], [2]] (C_3.pruned D_3))
    (GraphCond.viaTwo 1 1 W_4 ![[0], [1], [2], [3], [5], [3, 4, 5]] H_4))))) D
/- Proof outline

Step 1 follows from SetShape05, copied below as Aux05. In the other
case we obtain step 4 directly. Two rare-event constructions control
the components of the ancestral moral graph that meet both a treatment
family and the outcome side. This determines a split of B according to
the first vertex hit on a directed path from t. In the graph with t a
sink, step 1 holds again. Its removals supply all the removals needed
in the final criterion, even for empty sets.
-/


namespace Aux05

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b | t) P(y | a, b)). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 {0}) (.prob 1 {2, 3}))))

/-- The criterion: (((T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A, B} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A, B} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {B} | {} in G) ∧ ({T} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({Y} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {} in G) ∧ ({T} ⊥ {B} | {A} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A} | {} in G) ∧ ({Y} ⊥ {B} | {A} in G))). -/
def C : Crit 4 := (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2, 3]))) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [2, 3] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [1] [2, 3] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [1] [3] []) (.dsep ⟨[], []⟩ [0] [2] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [1] [2] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [1] [2] []) (.dsep ⟨[], []⟩ [0] [3] [2]))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [1] [3] [2])))))))))

/-- When a variable `C` may be removed, from A: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {A, B} in G)); from B: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {A, B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3]))]
-- By the chain rule the two treatment conditionals form the joint
-- conditional of the union. We adapt the set witnesses of SetShape14 to
-- this union, and use the two-role binding facts of SetShape06.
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

variable {R : Fin 4 → Finset (Fin n)}

private theorem apart_roles (hr : Binding R t y) :
    t ≠ y ∧ t ∉ R 2 ∧ t ∉ R 3 ∧ y ∉ R 2 ∧ y ∉ R 3 ∧ Disjoint (R 2) (R 3) := by
  have hh (i j : Fin 4) (h : i ≠ j) := hr.disjoint i j h
  refine ⟨?_,?_,?_,?_,?_,hh 2 3 (by decide)⟩
  · simpa [hr.treatment,hr.outcome] using hh 0 1 (by decide)
  · simpa [hr.treatment] using hh 0 2 (by decide)
  · simpa [hr.treatment] using hh 0 3 (by decide)
  · simpa [hr.outcome] using hh 1 2 (by decide)
  · simpa [hr.outcome] using hh 1 3 (by decide)

private def summed (R : Fin 4 → Finset (Fin n)) := R 2 ∪ R 3

private theorem apart (hr : Binding R t y) :
    t ≠ y ∧ t ∉ summed R ∧ y ∉ summed R := by
  obtain ⟨hty,hta,htb,hya,hyb,_⟩ := apart_roles hr
  simp [summed,hty,hta,htb,hya,hyb]

private theorem eval_score (hr : Binding R t y)
    (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval M.joint x = score M.joint t y (summed R) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion,
    hr.treatment, hr.outcome, score, summed]
  unfold off
  refine sum_congr ?_ fun z _ => ?_
  · ext
    simp only [mem_filter]
  · rw [← mul_assoc, union_comm {t} (R 3)]
    congr 1
    unfold cond
    rw [union_assoc, div_mul_div_cancel₀ (positive_margin M _ _).ne']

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

-- Disjointness ensures that the variable leaves the entire union.
private theorem summed_remove (hr : Binding R t y) (i : Fin 2) (v : Fin n)
    (hv : v ∈ R i.succ.succ) :
    summed (remove R i v) = summed R \ {v} := by
  obtain ⟨_,_,_,_,_,hab⟩ := apart_roles hr
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change v ∈ R 2 at hv
    have hb := disjoint_left.mp hab hv
    change Function.update R 2 (R 2 \ {v}) 2 ∪ Function.update R 2 (R 2 \ {v}) 3 = _
    rw [Function.update_self, Function.update_of_ne (by decide)]
    ext j
    by_cases h : j = v <;> simp [summed,h,hb]
  · change v ∈ R 3 at hv
    have ha := disjoint_left.mp hab.symm hv
    change Function.update R 3 (R 3 \ {v}) 2 ∪ Function.update R 3 (R 3 \ {v}) 3 = _
    rw [Function.update_self, Function.update_of_ne (by decide)]
    ext j
    by_cases h : j = v <;> simp [summed,h,ha]

private theorem drop_iff (G : Graph (Fin n)) (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ) :
    (D i).HoldsSets G (isolateRole R i v) ↔
    DSep G {t} {v} (summed R \ {v}) ∨ DSep G {y} {v} (summed R \ {v}) := by
  have h0 : isolateRole R i v 0 = {t} := (removed hr i v).treatment
  have h1 : isolateRole R i v 1 = {y} := (removed hr i v).outcome
  have h2 : isolateRole R i v 2 = remove R i v 2 := by rfl
  have h3 : isolateRole R i v 3 = remove R i v 3 := by rfl
  have h4 : isolateRole R i v 4 = {v} := Fin.snoc_last _ _
  have hd : D i = D 0 := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
  rw [hd, ← summed_remove hr i v hv]
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4,summed]

private theorem removal_preserves (hG : Acyclic G) (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ) (hin : v ∈ summed R)
    (hd : (D i).HoldsSets G (isolateRole R i v))
    (M : Model G (fun i => Fin (card i))) (x : ∀ j, Fin (card j)) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  rw [eval_score hr, eval_score (removed hr i v), summed_remove hr i v hv]
  obtain ⟨_,hta,hya⟩ := apart hr
  have hh := delA hG M (by simp : v ∉ summed R \ {v})
    (ne_of_mem_of_not_mem hin hta) (ne_of_mem_of_not_mem hin hya) ((drop_iff G hr i v hv).mp hd) x
  rwa [← erase_eq, insert_erase hin, erase_eq] at hh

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
    {t y : Fin n} {A : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

private theorem score_trivial_A (hG : Acyclic G) (hr : Binding R t y)
    (hA : ∀ i ∈ summed R, card i = 1)
    (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval M.joint x = marg M.joint {y} x := by
  have same (i : Fin n) (hi : i ∈ summed R) (u v : Fin (card i)) : u = v :=
    (show Subsingleton (Fin (card i)) by rw [hA i hi]; infer_instance).elim _ _
  have he (S : Finset (Fin n)) (w : ∀ i, Fin (card i)) :
      marg M.joint (S ∪ summed R) w = marg M.joint S w := by
    unfold marg
    apply sum_congr _ (fun _ _ => rfl)
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_union, or_imp, forall_and]
    exact and_iff_left fun i hi => same i hi _ _
  have hz (w : ∀ i, Fin (card i)) : marg M.joint (summed R) w = 1 := by
    simpa [marg_empty, ← M.doJoint_empty w, M.sum_doJoint hG] using he ∅ w
  have off_eq : off (summed R) x = {x} := by
    ext z
    simp only [off,mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · intro h
      funext i
      by_cases hi : i ∈ summed R
      · exact same i hi _ _
      exact h i hi
    · rintro rfl i _
      rfl
  rw [eval_score hr, score, off_eq, sum_singleton, cond, union_comm, he,
    div_self (positive_margin M _ _).ne', one_mul, cond, he, hz, div_one]

private theorem no_directed_path_avoiding_A (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    t ∉ ancestors (under G (summed R)) {y} := by
  classical
  intro hpath
  obtain ⟨hty,hta,hya⟩ := apart hr
  let A := summed R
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
    ¬ (s ∈ ancestors H {t} ∧ s ∈ ancestors H (summed R) ∧ s ∈ ancestors H {y}) := by
  classical
  dsimp only
  rintro ⟨ht, ha, hy⟩
  obtain ⟨hty,_,_⟩ := apart hr
  let A := summed R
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
    (hA : ∀ i ∈ summed R, w₂ i = w₁ i)
    (p q : Fin n)
    (h₁ : ∀ i, i ≠ p → good i w₁ (w₁ i))
    (h₂ : ∀ i, i ≠ q → good i w₂ (w₂ i))
    (c₁ : ∀ x, (∀ i ∈ ({t} : Finset (Fin n)), x i = w₁ i) → (∀ i, good i x (x i)) → False)
    (c₂ : ∀ x, (∀ i ∈ summed R, x i = w₁ i) → (∀ i, good i x (x i)) → False)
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
  have zA (i) (h : i ∈ summed R) := hz i (ne_of_mem_of_not_mem h hya)
  have zT (i) (h : i ∈ ({t} : Finset (Fin n))) : z i = w₁ i := by
    obtain rfl := mem_singleton.mp h
    exact ht
  have u₁ : marg M.joint {t} z ≤ N * e :=
    up _ _ _ fun w hw => upper w univ fun h => c₁ w
      (fun i hi => (hw i hi).trans (zT _ hi)) (fun i => h i (mem_univ _))
  have u₂ : marg M.joint (summed R) z ≤ N * e :=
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
  have l₁ : e * L ≤ marg M.joint (summed R ∪ {t}) z := by
    apply (lower w₁ p h₁).trans
    apply lm
    intro i hi
    exact (mem_union.mp hi).elim (fun h => (zA i h).symm) (fun h => (zT i h).symm)
  have l₂ : e * L ≤ marg M.joint ({y} ∪ summed R) z := by
    apply (lower w₂ q h₂).trans
    apply lm
    intro i hi
    rcases mem_union.mp hi with h | h
    · obtain rfl := mem_singleton.mp h
      exact hy.symm
    · exact (hA i h).trans (zA i h).symm
  have hval := hv (fun _ => 3) M z
  rw [eval_score hr,score] at hval
  have one : cond M.joint (summed R) {t} z * cond M.joint {y} (summed R) z ≤ N * e := by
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

private theorem out_bridge (hr : Binding R t y) (ht : t ∈ ancestors G (summed R))
    (hf : ¬ DSep G {y} {t} (summed R)) :
    ∃ u, u ∉ summed R ∧ Reach (under G (summed R)) u y ∧
      ∀ P, P t → ClosedOn G (summed R) P → P u := by
  classical
  let A := summed R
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
    {p u : Fin n} (hp : p ∈ ancestors (under G (summed R)) {t})
    (hs : p ∈ ancestors G (summed R))
    (huy : Reach (under G (summed R)) u y)
    (hu : ∀ P, P p → ClosedOn G (summed R) P → P u) : False := by
  classical
  obtain ⟨_,htA,hyA⟩ := apart hr
  let A := summed R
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
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G t y (summed R)) :
    ∀ i ∈ summed R, Reach G i t ∨ Reach G i y := by
  classical
  obtain ⟨r,le⟩ := hG
  obtain ⟨_,hta,hya⟩ := apart hr
  let K := (summed R).filter fun i => ¬ (Reach G i t ∨ Reach G i y)
  intro i hi
  by_contra hn
  obtain ⟨a,hk,hm⟩ := K.exists_max_image r ⟨i,mem_filter.mpr ⟨hi,hn⟩⟩
  obtain ⟨ha,ha'⟩ := mem_filter.mp hk
  have sink (v) (he : v = t ∨ v = y) : ∀ c ∈ ancestors G (insert v (summed R)), a ∉ G c := by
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
    {R : Fin 4 → Finset (Fin n)} {A Z : Finset (Fin n)}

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

private theorem sub_under (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ hi => (mem_sdiff.mp hi).1

-- When t reaches A, any common source of t and y in G[under t]
-- either also reaches A there, or reaches both endpoints avoiding A.
-- In the latter case the source itself joins the two paths inside An(A).
private theorem under_sep (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ht : t ∈ ancestors G (summed R)) : DSep (under G {t}) {t} {y} ∅ := by
  apply marginal_sep
  intro i it' iy
  have no : i ∉ ancestors (under G {t}) (summed R) :=
    fun ia => no_common_source hG hr hv i
      ⟨(mem_ancestors_singleton_iff _ _ _).mpr it',ia,iy⟩
  have ia : i ∈ ancestors G (summed R) := by
    obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp ht
    exact (mem_ancestors_iff_reaches _ _ _).mpr
      ⟨a,ha,(reach_mono (sub_under _ _) it').trans p⟩
  have avoid {v : Fin n} (p : Reach (under G {t}) i v) :
      Reach (under G (summed R)) i v := by
    have path := (reach_cut_last (Z := summed R) p).resolve_right no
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
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G t y (summed R))
    (ht : t ∉ ancestors G (summed R)) :
    t ∉ ancestors G {y} ∧ DSep G {t} (summed R) ∅ := by
  have ty : ¬ Reach G t y := by
    intro p
    exact no_directed_path_avoiding_A hG hr hv
      ((mem_ancestors_singleton_iff _ _ _).mpr ((reach_cut_last p).resolve_right ht))
  have no (i) (it' : Reach G i t) (ia : i ∈ ancestors G (summed R)) (iy : Reach G i y) :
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
  have toY (a) (ha : a ∈ summed R) : Reach G a y := by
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
  refine ⟨fun h => ty ((mem_ancestors_singleton_iff _ _ _).mp h), marginal_sep ?_⟩
  intro i it' ia
  obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp ia
  exact no i it' ia (p.trans (toY a ha))

private theorem criterion_reduced (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G t y (summed R)) :
    C.HoldsSets G R := by
  simp [C, Crit.HoldsSets, Mut.graphSets, roleUnion, hr.treatment, hr.outcome]
  by_cases ht : t ∈ ancestors G (summed R)
  · -- Every remaining variable reaches t or y. A descendant of t in
    -- the union must therefore reach y by acyclicity.
    have ty : t ∈ ancestors G {y} := by
      obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp ht
      rcases reduced_ancestry hG hr hv red a ha with q | q
      · obtain ⟨r,le⟩ := hG
        have ne := ne_of_mem_of_not_mem ha (apart hr).2.1
        rcases p.cases_tail with e | ⟨j,hj,e⟩
        · exact (ne e).elim
        · exact (not_lt_of_ge (reach_rank le (q.trans hj)) (le a j e)).elim
      · exact (mem_ancestors_singleton_iff _ _ _).mpr (p.trans q)
    refine Or.inl ⟨ty,under_sep hG hr hv ht, DSep.symm ?_⟩
    by_contra hf
    obtain ⟨u,_,huy,hu⟩ := out_bridge hr ht hf
    exact no_color_bridge hr hv (seed_mem_ancestors _ _ (mem_singleton_self t)) ht huy hu
  · exact Or.inr (Or.inl (upstream_sep hG hr hv red ht))

end GraphConclusion

theorem necessary : Formula.SetNecessary F (C.pruned D) := by
  intro n G hG R t y hr hv
  change Crit.Pruned C D G R
  classical
  induction hm : (summed R).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases red : Reduced G t y (summed R)
    · exact Crit.Pruned.base R (criterion_reduced hG hr hv red)
    · unfold Reduced at red
      push Not at red
      obtain ⟨v,hin,h⟩ := red
      have pick : ∃ i : Fin 2, v ∈ R i.succ.succ := by
        rcases mem_union.mp hin with h | h
        · exact ⟨0,h⟩
        · exact ⟨1,h⟩
      obtain ⟨i,hi⟩ := pick
      have hd := (drop_iff G hr i v hi).mpr (by tauto)
      apply Crit.Pruned.step R i v hi hd
      have lt : (summed (remove R i v)).card < m := by
        rw [summed_remove hr i v hi, ← erase_eq]
        exact (card_erase_lt_of_mem hin).trans_eq hm
      refine ih _ lt (remove R i v) (removed hr i v) ?_ rfl
      intro card M x
      rw [← removal_preserves hG hr i v hi hin hd, hv card M x]

end Aux05


open IdTheory.SetTools
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

section OffMembership
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
private theorem mem_off_iff {Z : Finset ι} {w x : ∀ i, V i} :
    w ∈ off Z x ↔ ∀ i ∉ Z, w i = x i := by
  classical
  simp only [off,mem_filter,mem_univ,true_and]
end OffMembership

section Score
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {t y c : ι} {A Z : Finset ι}

/-- The outer two factors combined by the chain rule. -/
def score (P : (∀ i, V i) → ℝ) (t y : ι) (A Z : Finset ι)
    (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off Z x, cond P Z {t} z *
    ∑ u : V t, cond P {t} A (Function.update z t u) *
      cond P {y} (insert t Z) (Function.update z t u)

private theorem margin_pos (M : Model G V) (S : Finset ι) (x : ∀ i, V i) :
    0 < marg M.joint S x :=
  marg_pos (fun z => (prod_pos (fun i _ => M.pos i z (z i))).le) S
    (prod_pos (fun i _ => M.pos i x (x i)))

/-- If treatment is separated from outcome given the full outer set,
the inner averaging has no effect. -/
theorem score_observed (hg : Acyclic G) (M : Model G V) (ta : t ∉ A)
    (ty : t ≠ y) (tz : t ∉ Z) (hd : DSep G {y} {t} Z)
    (x : ∀ i, V i) :
    score M.joint t y A Z x =
      ∑ z ∈ off Z x, cond M.joint Z {t} z * cond M.joint {y} Z z := by
  classical
  have eq (w : ∀ i, V i) : cond M.joint {y} (insert t Z) w = cond M.joint {y} Z w :=
    markov hg M hd w
  simp only [score,eq,condEq _ (by simp [ty,tz] : t ∉ ({y} : Finset _) ∪ Z),
    ← sum_mul,sum_cond_one M.joint ta _ (margin_pos M _ _),one_mul]

/-- The other clause of W_1: its posterior is the full conditional of T. -/
theorem score_full_posterior (M : Model G V) (tz : t ∉ Z) (yt : y ≠ t)
    (hd : ∀ w, cond M.joint {t} A w = cond M.joint {t} Z w)
    (x : ∀ i, V i) :
    score M.joint t y A Z x =
      ∑ z ∈ off Z x, cond M.joint Z {t} z * cond M.joint {y} Z z := by
  classical
  simp only [score,hd,← cond_total M.joint tz yt _ (fun _ => margin_pos M _ _)]

end Score

section SumInterface
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
private theorem eval_sum_off (P : (∀ i, V i) → ℝ) (S : Finset ι)
    (K : SetFormula ι) (x : ∀ i, V i) :
    (SetFormula.sum S K).eval P x = ∑ z ∈ off S x, K.eval P z := by
  classical
  rw [SetFormula.eval_sum]
  apply sum_congr
  · ext z; simp [off]
  · intro z hz; rfl
end SumInterface

section BoundScore
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
variable {card : Fin n → ℕ}

theorem eval_score (hr : Binding R t y) (M : Model G (fun i => Fin (card i)))
    (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval M.joint x = score M.joint t y (R 2) (R 2 ∪ R 3) x := by
  classical
  simp only [F,Formula.bindSets,biUnion_insert,singleton_biUnion,
    hr.treatment,hr.outcome,singleton_union,eval_sum_off,
    SetFormula.eval_mul,SetFormula.eval_prob]
  unfold score
  refine sum_congr rfl fun z _ => ?_
  rw [condChain M (R 3) (R 2),union_comm (R 3) {t},singleton_union]
  have eq (f : (∀ i, Fin (card i)) → ℝ) :
      ∑ w ∈ off {t} z, f w = ∑ u, f (Function.update z t u) := by
    rw [← insert_empty_eq,sum_off_insert (notMem_empty t),off_empty,sum_singleton]
  rw [mul_comm (cond _ (R 3) _ _),mul_assoc]
  rw [← eq (fun w => cond M.joint {t} (R 2) w *
    cond M.joint {y} (insert t (R 2 ∪ R 3)) w)]
  ring

end BoundScore
section Steps
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
variable {card : Fin n → ℕ}

private theorem apart (hr : Binding R t y) :
    t ≠ y ∧ t ∉ R 2 ∧ t ∉ R 3 ∧ y ∉ R 2 ∧ y ∉ R 3 ∧ Disjoint (R 2) (R 3) := by
  classical
  refine ⟨?_,?_,?_,?_,?_,hr.disjoint 2 3 (by decide)⟩
  · simpa [hr.treatment,hr.outcome] using hr.disjoint 0 1 (by decide)
  · simpa [hr.treatment] using hr.disjoint 0 2 (by decide)
  · simpa [hr.treatment] using hr.disjoint 0 3 (by decide)
  · simpa [hr.outcome] using hr.disjoint 1 2 (by decide)
  · simpa [hr.outcome] using hr.disjoint 1 3 (by decide)

theorem regroup_identity (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0],[1],[2],[3]] R = R := by
  classical
  funext i
  rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with rfl|rfl|rfl|rfl <;> simp [regroup,roleUnion]

theorem step1_eval (hg : Acyclic G) (hr : Binding R t y)
    (hw : W_1.HoldsSets G R) (M : Model G (fun i => Fin (card i)))
    (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval M.joint x = (Aux05.F.bindSets R).eval M.joint x := by
  classical
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ht : t ∉ R 2 ∪ R 3 := by simp [ta,tb]
  have h : DSep G {y} {t} (R 2 ∪ R 3) ∨ DSep G {t} (R 3) (R 2) := by
    simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome] using hw
  rw [eval_score hr]
  have eq : (Aux05.F.bindSets R).eval M.joint x =
      ∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2 ∪ R 3) {t} z *
        cond M.joint {y} (R 2 ∪ R 3) z := by
    simp only [Aux05.F,Formula.bindSets,biUnion_insert,singleton_biUnion,
      hr.treatment,hr.outcome,singleton_union,SetFormula.eval_sum,
      SetFormula.eval_mul,SetFormula.eval_prob]
    refine sum_congr rfl fun z _ => ?_
    rw [condChain M (R 3) (R 2),union_comm (R 3) {t},singleton_union]
    ring
  rw [eq]
  rcases h with h|h
  · exact score_observed hg M ta ty ht h x
  · apply score_full_posterior M ht ty.symm _ x
    intro w
    simpa [union_comm] using (markov hg M h w).symm

/-- Under W_1, necessity is exactly that of the first simpler formula. -/
theorem necessary_when_W1 (hg : Acyclic G) (hr : Binding R t y)
    (hw : W_1.HoldsSets G R) (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    H n G R := by
  classical
  have v : SetFormula.ValidAll G (Aux05.F.bindSets R) t y := by
    intro card M x
    rw [← step1_eval hg hr hw M x]
    exact hv card M x
  have h := Aux05.necessary n G hg R t y hr v
  apply GraphCond.Pruned.base
  exact Or.inr (Or.inl ⟨hw,by
    change C_1.pruned D_1 n G (regroup ![[0],[1],[2],[3]] R)
    rw [regroup_identity]
    exact h⟩)


end Steps
end

noncomputable section
set_option maxHeartbeats 1600000
section NewObstacles
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y : Fin n} {card : Fin n → ℕ}

/-- With one-point value spaces on both summed sets, the formula is the
observational outcome marginal. -/
theorem eval_trivial_sets (hg : Acyclic G) (hr : Binding R t y)
    (hZ : ∀ i ∈ R 2 ∪ R 3, card i = 1)
    (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval M.joint x = marg M.joint {y} x := by
  classical
  let Z := R 2 ∪ R 3
  have same (i : Fin n) (hi : i ∈ Z) (u v : Fin (card i)) : u = v :=
    (show Subsingleton (Fin (card i)) by rw [hZ i hi]; infer_instance).elim _ _
  have he (S : Finset (Fin n)) (w : ∀ i, Fin (card i)) :
      marg M.joint (S ∪ Z) w = marg M.joint S w := by
    unfold marg
    apply sum_congr _ (fun _ _ => rfl)
    ext z
    simp only [mem_filter,mem_univ,true_and,mem_union,or_imp,forall_and]
    exact and_iff_left fun i hi => same i hi _ _
  have heA (S : Finset (Fin n)) (w : ∀ i, Fin (card i)) :
      marg M.joint (S ∪ R 2) w = marg M.joint S w := by
    unfold marg
    apply sum_congr _ (fun _ _ => rfl)
    ext z
    simp only [mem_filter,mem_univ,true_and,mem_union,or_imp,forall_and]
    exact and_iff_left fun i hi => same i (mem_union_left _ hi) _ _
  have off_eq : off Z x = {x} := by
    ext z
    simp only [mem_off_iff,mem_singleton]
    constructor
    · intro h
      funext i
      by_cases hi : i ∈ Z
      · exact same i hi _ _
      exact h i hi
    · rintro rfl i _; rfl
  have posterior (w : ∀ i, Fin (card i)) :
      cond M.joint {t} (R 2) w = cond M.joint {t} ∅ w := by
    unfold cond
    rw [heA,show marg M.joint (R 2) w = marg M.joint ∅ w by
      simpa only [empty_union] using heA ∅ w,union_empty]
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ht : t ∉ Z := by simp [Z,ta,tb]
  rw [eval_score hr]
  change score M.joint t y (R 2) Z x = _
  simp only [score,posterior]
  rw [off_eq,sum_singleton]
  have outer : cond M.joint Z {t} x = 1 := by
    unfold cond
    rw [union_comm,he,div_self (margin_pos M _ _).ne']
  have outcome (w : ∀ i, Fin (card i)) :
      cond M.joint {y} (insert t Z) w = cond M.joint {y} {t} w := by
    unfold cond
    rw [← singleton_union t Z,← union_assoc,he,he]
  rw [outer,one_mul]
  simp only [outcome]
  have total := cond_total M.joint (notMem_empty t) ty.symm x
    (fun u => margin_pos M _ (Function.update x t u))
  simp only [insert_empty_eq] at total
  rw [← total,cond,union_empty,marg_empty,← M.doJoint_empty x,
    M.sum_doJoint hg,div_one]

/-- Every directed treatment-to-outcome path meets a summed role.
The proof uses one-point spaces on the union of both roles. -/
theorem no_directed_path_avoiding_sets (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    t ∉ ancestors (under G (R 2 ∪ R 3)) {y} := by
  classical
  intro hpath
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  let Z := R 2 ∪ R 3
  let K := under G Z
  have ht : t ∉ Z := by simp [Z,ta,tb]
  have hy : y ∉ Z := by simp [Z,ya,yb]
  have sub : K.Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hk : Acyclic K := acyclic_subgraph hg sub
  obtain ⟨W⟩ := Aux05.copyWitness K t Z ht
    (fun i j hi hj => (mem_sdiff.mp hj).2 hi)
  let M := W.model
  let x := W.x
  have hm (b : Fin 2) : (1 / 2 : ℝ) < M.doJoint {t} (x b) (x b) :=
    (by norm_num : (1 / 2 : ℝ) < 15 / 16).trans (W.rootMass b)
  let z := Function.update (x 0) y (x 1 y)
  have hzy : z y = x 1 y := Function.update_self _ _ _
  have hzt : z t = x 0 t := Function.update_of_ne ty _ _
  have hd : x 0 y ≠ x 1 y :=
    W.different y hy ((Aux05.mem_ancestors_singleton_iff _ _ _).mp hpath)
  have left : (1 / 2 : ℝ) < M.effect t y (x 1) := by
    apply (hm 1).trans_le
    exact single_le_sum (fun w _ => M.doJoint_nonneg _ _ w) (by simp)
  have right : M.effect t y z < (1 / 2 : ℝ) := by
    unfold Model.effect
    rw [M.doJoint_congr {t} (x0' := x 0) (by simpa using hzt)]
    convert Aux05.marginal_lt_of_outside (M.doJoint {t} (x 0))
      (M.doJoint_nonneg _ _) (M.sum_doJoint hk _ _) {y} z (x 0)
      (by simpa [hzy] using hd) (hm 0) using 1; norm_num
  have v0 := ((hv W.card).anti sub) M z
  have v1 := ((hv W.card).anti sub) M (x 1)
  rw [eval_trivial_sets hk hr W.oneCard] at v0 v1
  have e : marg M.joint {y} z = marg M.joint {y} (x 1) :=
    marg_congr _ _ (by simpa using hzy)
  change _ = M.effect t y z at v0
  change _ = M.effect t y (x 1) at v1
  linarith

end NewObstacles
end

section ScoreBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    {G : Graph ι}

/-- The full score dominates the term corresponding to the selected
witness assignment and treatment value. -/
private theorem term_le_score (M : Model G V) (t y : ι) (A Z : Finset ι)
    (z : ∀ i, V i) (u : V t) :
    cond M.joint Z {t} z *
      (cond M.joint {t} A (Function.update z t u) *
       cond M.joint {y} (insert t Z) (Function.update z t u)) ≤ score M.joint t y A Z z := by
  let f (w : ∀ i, V i) (a : V t) := cond M.joint {t} A (Function.update w t a) *
    cond M.joint {y} (insert t Z) (Function.update w t a)
  have nn (S H : Finset ι) (w : ∀ i, V i) : 0 ≤ cond M.joint S H w :=
    (div_pos (margin_pos M _ _) (margin_pos M _ _)).le
  have nf (w : ∀ i, V i) (a : V t) (_ : a ∈ univ) : 0 ≤ f w a :=
    mul_nonneg (nn _ _ _) (nn _ _ _)
  have le := single_le_sum (f := f z) (nf z) (mem_univ u)
  exact (mul_le_mul_of_nonneg_left le (nn Z {t} z)).trans
    (single_le_sum (f := fun w => cond M.joint Z {t} w * ∑ a, f w a)
      (fun w _ => mul_nonneg (nn Z {t} w) (sum_nonneg (nf w))) (show z ∈ off Z z by simp [off]))

end ScoreBound
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
section RarePosterior
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
abbrev RareState (n : ℕ) := Fin n → Fin 3

/-- Rare-event witness for the posterior formula. The assignments agree
on both summed roles; the small conditioning event is only on A. -/
theorem rare_posterior_obstruction (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (good : Fin n → RareState n → Fin 3 → Prop)
    (hlocal : ∀ i x x', (∀ j ∈ G i, x j = x' j) → good i x = good i x')
    (hd : ∀ i x, good i x 0)
    (w₁ w₂ : RareState n)
    (hZ : ∀ i ∈ R 2 ∪ R 3, w₂ i = w₁ i)
    (p q : Fin n)
    (h₁ : ∀ i, i ≠ p → good i w₁ (w₁ i))
    (h₂ : ∀ i, i ≠ q → good i w₂ (w₂ i))
    (c₁ : ∀ x, (∀ i ∈ ({t} : Finset (Fin n)), x i = w₁ i) → (∀ i, good i x (x i)) → False)
    (c₂ : ∀ x, (∀ i ∈ R 2, x i = w₁ i) → (∀ i, good i x (x i)) → False)
    (c₃ : ∀ x, x t = w₁ t → x y = w₂ y → (∀ i, i ≠ t → good i x (x i)) → False) :
    False := by
  classical
  let N : ℝ := Fintype.card (RareState n)
  let L : ℝ := (1/3 : ℝ)^n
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
  let f (i : Fin n) (x : RareState n) (v : Fin 3) : ℝ := if good i x v then 1 else e
  have fp (i x v) : 0 < f i x v := by unfold f; split <;> first | exact zero_lt_one | exact ep
  have fle (i x v) : f i x v ≤ 1 := by unfold f; split <;> first | exact le_rfl | exact es
  let d (i : Fin n) (x : RareState n) := ∑ v, f i x v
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
  have upper (x : RareState n) (S : Finset (Fin n)) (h : ¬ ∀ i ∈ S, good i x (x i)) :
      ∏ i ∈ S, M.cpt i x (x i) ≤ e := by
    obtain ⟨i, hin⟩ := not_forall.mp h
    obtain ⟨hiS,hbad⟩ := not_imp.mp hin
    rw [← mul_prod_erase _ _ hiS]
    apply le_trans (mul_le_of_le_one_right (M.pos i x _).le
      (prod_le_one₀ (fun j _ => (M.pos j x _).le) (fun j _ => hi j x)))
    change f i x _ / d i x ≤ e
    rw [show f i x (x i) = e from ite_eq_right hbad]
    exact div_le_self ep.le (dlo i x)
  have lower (x : RareState n) (k : Fin n) (h : ∀ i, i ≠ k → good i x (x i)) :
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
  have up (P : RareState n → ℝ) (S : Finset (Fin n)) (z : RareState n)
      (h : ∀ w, (∀ i ∈ S, w i = z i) → P w ≤ e) : marg P S z ≤ N * e := by
    rw [Aux05.marg_eq_agree]
    calc
      _ ≤ ∑ _w ∈ Aux05.agree S z, e := sum_le_sum fun w hw => h w (Aux05.mem_agree.mp hw)
      _ ≤ ∑ _w : RareState n, e := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ep.le)
      _ = _ := by simp [N]
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  let Z := R 2 ∪ R 3
  have tz : t ∉ Z := by simp [Z,ta,tb]
  have yz : y ∉ Z := by simp [Z,ya,yb]
  let z := Function.update w₁ y (w₂ y)
  let v := Function.update z t (w₂ t)
  have zt : z t = w₁ t := Function.update_of_ne ty _ _
  have zy : z y = w₂ y := Function.update_self _ _ _
  have vz (i) (hi : i ∈ Z) : v i = z i :=
    Function.update_of_ne (ne_of_mem_of_not_mem hi tz) _ _
  have zz (i) (hi : i ∈ Z) : z i = w₁ i :=
    Function.update_of_ne (ne_of_mem_of_not_mem hi yz) _ _
  have vt : v t = w₂ t := Function.update_self _ _ _
  have vy : v y = w₂ y := (Function.update_of_ne ty.symm _ _).trans zy
  have vZ (i) (hi : i ∈ Z) : v i = w₂ i :=
    ((vz i hi).trans (zz i hi)).trans (hZ i hi).symm
  have u₁ : marg M.joint {t} z ≤ N * e :=
    up _ _ _ fun w hw => upper w univ fun h => c₁ w
      (fun i hi => (hw i hi).trans (by rw [mem_singleton.mp hi]; exact zt))
      (fun i => h i (mem_univ _))
  have u₂ : marg M.joint (R 2) v ≤ N * e :=
    up _ _ _ fun w hw => upper w univ fun h => c₂ w
      (fun i hi => (hw i hi).trans ((vz i (mem_union_left _ hi)).trans (zz i (mem_union_left _ hi))))
      (fun i => h i (mem_univ _))
  have u₃ : M.effect t y z ≤ N * e := by
    apply up
    intro w hw
    unfold Model.doJoint
    split
    next hh =>
      exact upper w _ fun h => c₃ w ((hh t (by simp)).trans zt)
        ((hw y (by simp)).trans zy) (fun i hi => h i (by simp [hi]))
    next => exact ep.le
  have u₄ : marg M.joint (insert t Z) v ≤ N * e := by
    apply le_trans _ u₂
    apply sum_le_sum_of_subset_of_nonneg
    · intro w hw
      simp only [mem_filter,mem_univ,true_and] at hw ⊢
      exact fun i hi => hw i (mem_insert_of_mem (mem_union_left _ hi))
    · intro w _ _
      exact (prod_pos (fun i _ => M.pos i w _)).le
  have lm (S : Finset (Fin n)) (x w : RareState n) (h : ∀ i ∈ S, w i = x i) :
      M.joint w ≤ marg M.joint S x :=
    single_le_sum (fun w _ => (prod_pos (fun i _ => M.pos i w _)).le)
      (by simp only [mem_filter,mem_univ,true_and]; exact h)
  have l₁ : e * L ≤ marg M.joint (Z ∪ {t}) z := by
    apply (lower w₁ p h₁).trans
    apply lm
    intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact (zz i hi).symm
    · obtain rfl := mem_singleton.mp hi; exact zt.symm
  have l₂ : e * L ≤ marg M.joint ({t} ∪ R 2) v := by
    apply (lower w₂ q h₂).trans
    apply lm
    intro i hi
    rcases mem_union.mp hi with hi|hi
    · obtain rfl := mem_singleton.mp hi; exact vt.symm
    · exact (vZ i (mem_union_left _ hi)).symm
  have l₃ : e * L ≤ marg M.joint ({y} ∪ insert t Z) v := by
    apply (lower w₂ q h₂).trans
    apply lm
    intro i hi
    rcases mem_union.mp hi with hi|hi
    · obtain rfl := mem_singleton.mp hi; exact vy.symm
    rcases mem_insert.mp hi with rfl|hi
    · exact vt.symm
    · exact (vZ i hi).symm
  have one : cond M.joint Z {t} z *
      (cond M.joint {t} (R 2) v * cond M.joint {y} (insert t Z) v) ≤ N * e := by
    apply le_trans _ u₃
    rw [← hv (fun _ => 3) M z,eval_score hr]
    exact term_le_score M t y (R 2) Z z (w₂ t)
  rw [cond,cond,cond,div_mul_div_comm,div_mul_div_comm,
    div_le_iff₀ (mul_pos (margin_pos M _ _)
      (mul_pos (margin_pos M _ _) (margin_pos M _ _)))] at one
  have lo := mul_le_mul l₁ (mul_le_mul l₂ l₃ (mul_pos ep hl).le (margin_pos M _ _).le)
    (mul_nonneg (mul_pos ep hl).le (mul_pos ep hl).le) (margin_pos M _ _).le
  have up' := mul_le_mul_of_nonneg_left
    (mul_le_mul u₁ (mul_le_mul u₂ u₄ (margin_pos M _ _).le (mul_pos hn ep).le)
      (mul_nonneg (margin_pos M _ _).le (margin_pos M _ _).le) (mul_pos hn ep).le)
    (mul_pos hn ep).le
  have bad := lo.trans (one.trans up')
  have hh := mul_lt_mul_of_pos_right small (mul_pos (mul_pos ep ep) ep)
  nlinarith only [hh,bad]

end RarePosterior
end

noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
section PosteriorMoralBridge
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/-- Moral-family propagation inside the ancestors of the posterior's
conditioning set, avoiding the entire outer summed set. -/
def PosteriorClosed (G : Graph (Fin n)) (A Z : Finset (Fin n)) (P : Fin n → Prop) :=
  ∀ c ∈ ancestors G A, ∀ i ∈ insert c (G c), i ∉ Z →
    ∀ j ∈ insert c (G c), j ∉ Z → (P i ↔ P j)

/-- A treatment-side ancestor and an outcome-side ancestor cannot be
joined by such moral families. Several conditioning variables may be
needed to open the connection. -/
theorem no_posterior_color_bridge (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    {p u : Fin n} (hp : p ∈ ancestors (under G (R 2 ∪ R 3)) {t})
    (hs : p ∈ ancestors G (R 2))
    (huy : Reaches (under G (R 2 ∪ R 3)) u y)
    (hu : ∀ P, P p → PosteriorClosed G (R 2) (R 2 ∪ R 3) P → P u) : False := by
  classical
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have htZ : t ∉ R 2 ∪ R 3 := by simp [ta,tb]
  have hyZ : y ∉ R 2 ∪ R 3 := by simp [ya,yb]
  let A := R 2
  let Z := R 2 ∪ R 3
  let w₁ : RareState n := fun _ => 1
  let w₂ : RareState n := fun i => if i ∈ Z then 1 else 2
  let fits (i : Fin n) (x w : RareState n) (v : Fin 3) :=
    v = w i ∧ ∀ j ∈ G i, x j = w j
  let good (i : Fin n) (x : RareState n) (v : Fin 3) :=
    v = 0 ∨ (i ≠ p ∧ fits i x w₁ v) ∨ (i ≠ u ∧ fits i x w₂ v)
  have h₂ (i) : w₂ i = (if i ∈ Z then 1 else 2) := rfl
  have aux : ∀ i ∈ ancestors (under G Z) {t}, i ∉ Z := by
    apply Aux05.back_prop
    · simpa [Z] using htZ
    exact fun _ _ _ hj => (mem_sdiff.mp hj).2
  have pa : p ∉ Z := aux p hp
  have noT (x : RareState n) (h : good p x (x p)) : x p ≠ 1 := by
    rcases h with h | h | h
    · rw [h]
      decide
    · exact (h.1 rfl).elim
    · rw [h.2.1,h₂,ite_eq_right pa]
      decide
  have noU (x : RareState n) (i : Fin n) (h : good i x (x i)) (hh : x i = 2) :
      i ≠ u ∧ fits i x w₂ (x i) := by
    rcases h with h | h | h
    · exact (by rw [hh] at h; contradiction)
    · have e : (2 : Fin 3) = 1 := hh.symm.trans h.2.1
      contradiction
    · exact h
  apply rare_posterior_obstruction hr hv good _ (fun _ _ => Or.inl rfl) w₁ w₂
    (fun _ h => ite_eq_left h) p u
    (fun _ h => Or.inr (Or.inl ⟨h,rfl,fun _ _ => rfl⟩))
    (fun _ h => Or.inr (Or.inr ⟨h,rfl,fun _ _ => rfl⟩))
  · intro x h hx
    apply noT x (hx p)
    have hs' : ∀ i ∈ ancestors (under G Z) {t}, i ∉ Z ∧ x i = 1 := by
      apply Aux05.back_prop
      · intro i hi
        obtain rfl := mem_singleton.mp hi
        exact ⟨htZ,h _ (mem_singleton_self _)⟩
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
      refine Aux05.back_prop _ _ _ (fun i hi => Or.inl (h i hi)) ?_
      intro i hi j hj
      rcases hx i with hd | h1 | h2
      · rcases hi with hi|hi <;> rw [hd] at hi <;> contradiction
      · exact Or.inl (h1.2.2 j hj)
      · rw [h2.2.2 j hj,h₂]
        split <;> simp
    have xt : x p = 2 := (nonzero p hs).resolve_left (noT _ (hx p))
    have xp : PosteriorClosed G A Z (fun i => x i = 2) := by
      intro c hc i hi ia j hj ja
      change x i = 2 ↔ x j = 2
      have all (w : RareState n) (hw : fits c x w (x c)) :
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
    have step : ∀ i ∈ ancestors (under G Z) {y}, i ∉ Z ∧ x i = 2 := by
      apply Aux05.back_prop
      · intro i hi
        obtain rfl := mem_singleton.mp hi
        exact ⟨hyZ,hxy.trans (ite_eq_right hyZ)⟩
      intro i hi j hj
      have hit : i ≠ t := by
        rintro rfl
        have e := ht'.symm.trans hi.2
        contradiction
      have hp := (noU x i (hx i hit) hi.2).2.2 j (mem_sdiff.mp hj).1
      exact ⟨(mem_sdiff.mp hj).2,hp.trans (ite_eq_right (mem_sdiff.mp hj).2)⟩
    have xu := (step u ((Aux05.mem_ancestors_singleton_iff _ _ _).mpr huy)).2
    have hut : u ≠ t := by
      rintro rfl
      rw [ht'] at xu
      contradiction
    exact (noU x u (hx u hut) xu).1 rfl
  · intro i x x' h
    funext v
    have e (w : RareState n) : fits i x w v = fits i x' w v := by
      unfold fits
      congr 1
      exact propext (forall₂_congr fun j hj => by rw [h j hj])
    simp only [good,e]

end PosteriorMoralBridge
end

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
section Colour
variable {n : ℕ} {G H : Graph (Fin n)}

/-- A two-colouring that is constant on the families of `c ∈ L`, outside `Z`. -/
def Flat (G : Graph (Fin n)) (L Z : Finset (Fin n)) (P : Fin n → Prop) : Prop :=
  ∀ c ∈ L, ∀ i ∈ insert c (G c), i ∉ Z → ∀ j ∈ insert c (G c), j ∉ Z → (P i → P j)

theorem Flat.neg {L Z : Finset (Fin n)} {P : Fin n → Prop} (h : Flat G L Z P) :
    Flat G L Z (fun i => ¬ P i) :=
  fun c hc i hi iz j hj jz hn hp => hn (h c hc j hj jz i hi iz hp)

theorem sep_of_flat {X Y Z : Finset (Fin n)} (P : Fin n → Prop)
    (hx : ∀ i ∈ X, i ∉ Z → P i) (hy : ∀ i ∈ Y, i ∉ Z → ¬ P i)
    (he : Flat G (ancestors G (X ∪ Y ∪ Z)) Z P) : DSep G X Y Z := by
  classical
  have step (A : Finset (Fin n)) (h : A = ancestors G (X ∪ Y ∪ Z))
      (i j : Fin n) (hi : i ∉ Z) (hj : j ∉ Z) (e : moralAdj G A i j) : P i ↔ P j := by
    subst A
    rcases e with ⟨iA,jA,hji|hij|⟨c,hc,hic,hjc⟩⟩
    · exact ⟨he i iA i (mem_insert_self _ _) hi j (mem_insert_of_mem hji) hj,
        he i iA j (mem_insert_of_mem hji) hj i (mem_insert_self _ _) hi⟩
    · exact ⟨he j jA i (mem_insert_of_mem hij) hi j (mem_insert_self _ _) hj,
        he j jA j (mem_insert_self _ _) hj i (mem_insert_of_mem hij) hi⟩
    · exact ⟨he c hc i (mem_insert_of_mem hic) hi j (mem_insert_of_mem hjc) hj,
        he c hc j (mem_insert_of_mem hjc) hj i (mem_insert_of_mem hic) hi⟩
  have inv (U V : Finset (Fin n)) (h : U ∪ V = X ∪ Y)
      (k : ℕ) (i : Fin n)
      (hi : i ∈ (addNeighbours G (ancestors G (U ∪ V ∪ Z)) Z)^[k] (U \ Z)) :
      i ∉ Z ∧ ∃ u ∈ U, u ∉ Z ∧ (P u ↔ P i) := by
    induction k generalizing i with
    | zero =>
      obtain ⟨hu,hz⟩ := mem_sdiff.mp hi
      exact ⟨hz, i, hu, hz, Iff.rfl⟩
    | succ k ih =>
      simp only [Function.iterate_succ_apply', addNeighbours,mem_union,mem_filter,mem_univ,
        true_and] at hi
      rcases hi with hi | ⟨hz,j,hj,he⟩
      · exact ih i hi
      obtain ⟨hjz,u,hu,huz,hp⟩ := ih j hj
      exact ⟨hz,u,hu,huz,hp.trans (step _ (by rw [h]) j i hjz hz he)⟩
  constructor
  · apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨iz,u,hu,huz,hp⟩ := inv X Y rfl _ i hi
    exact hy i (mem_sdiff.mp hj).1 iz (hp.mp (hx u hu huz))
  · apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨iz,u,hu,huz,hp⟩ := inv Y X (union_comm _ _) _ i hi
    exact hy u hu huz (hp.mpr (hx i (mem_sdiff.mp hj).1 iz))

theorem flat_of_sep {X Y Z : Finset (Fin n)} (h : DSep G X Y Z) :
    ∃ P : Fin n → Prop, (∀ i ∈ X, i ∉ Z → P i) ∧ (∀ i ∈ Y, i ∉ Z → ¬ P i) ∧
      Flat G (ancestors G (X ∪ Y ∪ Z)) Z P := by
  classical
  let A := ancestors G (X ∪ Y ∪ Z)
  let L := (addNeighbours G A Z)^[Fintype.card (Fin n)] (X \ Z)
  have hL : addNeighbours G A Z L = L :=
    iterate_finset_fixed _ (fun _ => subset_union_left) _
  have hb : X \ Z ⊆ L := subset_iterate_finset _ (fun _ => subset_union_left) _ _
  have hd : Disjoint L (Y \ Z) := h.1
  have move (i j : Fin n) (hi : i ∈ L) (hj : j ∉ Z) (e : moralAdj G A i j) : j ∈ L := by
    rw [← hL]
    simp only [addNeighbours,mem_union,mem_filter,mem_univ,true_and]
    exact Or.inr ⟨hj,i,hi,e⟩
  have up (c : Fin n) (hc : c ∈ A) (i : Fin n) (hi : i ∈ G c) : i ∈ A := by
    obtain ⟨w,hw,p⟩ := anc_iff_reaches.mp hc
    exact anc_iff_reaches.mpr ⟨w,hw,p.head hi⟩
  refine ⟨fun i => i ∈ L,fun i hi iz => hb (mem_sdiff.mpr ⟨hi,iz⟩),
    fun i hi iz hl => disjoint_left.mp hd hl (mem_sdiff.mpr ⟨hi,iz⟩),?_⟩
  intro c hc i hi iz j hj jz hl
  by_cases e : i = j
  · exact e ▸ hl
  apply move i j hl jz
  rcases mem_insert.mp hi with rfl|hi
  · rcases mem_insert.mp hj with rfl|hj
    · exact (e rfl).elim
    · exact ⟨hc,up _ hc _ hj,Or.inl hj⟩
  · rcases mem_insert.mp hj with rfl|hj
    · exact ⟨up _ hc _ hi,hc,Or.inr (Or.inl hi)⟩
    · exact ⟨up _ hc _ hi,up _ hc _ hj,Or.inr (Or.inr ⟨c,hc,hi,hj⟩)⟩

theorem sep_sub {X Y Z : Finset (Fin n)} (hs : H.Sub G) (h : DSep G X Y Z) :
    DSep H X Y Z := by
  obtain ⟨P,h1,h2,h3⟩ := flat_of_sep h
  refine sep_of_flat P h1 h2 ?_
  intro c hc i hi iz j hj jz
  obtain ⟨w,hw,p⟩ := anc_iff_reaches.mp hc
  exact h3 c (anc_iff_reaches.mpr ⟨w,hw,reaches_sub hs p⟩) i
    (insert_subset_insert _ (hs c) hi) iz j (insert_subset_insert _ (hs c) hj) jz

/-- Connected with `i` by the families of `L`, outside `Z`. -/
def Link (G : Graph (Fin n)) (L Z : Finset (Fin n)) (i u : Fin n) : Prop :=
  ∀ P : Fin n → Prop, Flat G L Z P → P i → P u

variable {L Z : Finset (Fin n)}

theorem Link.rfl' {i : Fin n} : Link G L Z i i := fun _ _ h => h
theorem Link.trans {i j k : Fin n} (h : Link G L Z i j) (h' : Link G L Z j k) :
    Link G L Z i k := fun P hP hi => h' P hP (h P hP hi)
theorem Link.symm {i j : Fin n} (h : Link G L Z i j) : Link G L Z j i := by
  intro P hP hj
  by_contra hi
  exact h _ hP.neg hi hj
theorem link_step {c i j : Fin n} (hc : c ∈ L) (hi : i ∈ insert c (G c)) (iz : i ∉ Z)
    (hj : j ∈ insert c (G c)) (jz : j ∉ Z) : Link G L Z i j :=
  fun _ hP h => hP c hc i hi iz j hj jz h
theorem Link.off {i u : Fin n} (h : Link G L Z i u) (hi : i ∉ Z) : u ∉ Z :=
  h (fun i => i ∉ Z) (fun _ _ _ _ _ _ _ jz _ => jz) hi

theorem anc_up {S : Finset (Fin n)} {i j : Fin n} (h : j ∈ ancestors G S) (p : Reaches G i j) :
    i ∈ ancestors G S := by
  obtain ⟨w,hw,q⟩ := anc_iff_reaches.mp h
  exact anc_iff_reaches.mpr ⟨w,hw,p.trans q⟩

theorem anc_mono {S T : Finset (Fin n)} (h : S ⊆ T) : ancestors G S ⊆ ancestors G T := by
  intro i hi
  obtain ⟨w,hw,q⟩ := anc_iff_reaches.mp hi
  exact anc_iff_reaches.mpr ⟨w,h hw,q⟩

theorem fam_anc {S : Finset (Fin n)} {c i : Fin n} (h : c ∈ ancestors G S)
    (hi : i ∈ insert c (G c)) : i ∈ ancestors G S := by
  rcases mem_insert.mp hi with rfl|hi
  · exact h
  · exact anc_up h (.single hi)

theorem under_sub' (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ h => (mem_sdiff.mp h).1

theorem bar_sub' (G : Graph (Fin n)) (S : Finset (Fin n)) : (bar G S).Sub G := by
  intro i j h
  unfold bar at h
  split at h
  · simp at h
  · exact h

theorem under_mono {S T : Finset (Fin n)} (h : S ⊆ T) : (under G T).Sub (under G S) :=
  fun _ _ hi => mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,fun hs => (mem_sdiff.mp hi).2 (h hs)⟩

/-- The first member of `S` on a path. -/
theorem first_hit (S : Finset (Fin n)) {u v : Fin n} (p : Reaches G u v) :
    Reaches (under G S) u v ∨ ∃ e ∈ S, Reaches (under G S) u e ∧ Reaches G e v := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl .refl
  | @head a b hab hbv ih =>
    by_cases ha : a ∈ S
    · exact Or.inr ⟨a,ha,.refl,hbv.head hab⟩
    have e : a ∈ under G S b := mem_sdiff.mpr ⟨hab,ha⟩
    rcases ih with h|⟨e',he,h,h'⟩
    · exact Or.inl (h.head e)
    · exact Or.inr ⟨e',he,h.head e,h'⟩

/-- Every ancestor of `S` reaches `S` by a path with no earlier member of `S`. -/
theorem anc_first {S : Finset (Fin n)} {u : Fin n} (h : u ∈ ancestors G S) :
    ∃ e ∈ S, Reaches (under G S) u e := by
  obtain ⟨w,hw,p⟩ := anc_iff_reaches.mp h
  rcases first_hit S p with h|⟨e,he,h,_⟩
  · exact ⟨w,hw,h⟩
  · exact ⟨e,he,h⟩

/-- A linked set moves down a path that avoids `Z` up to a parent of its end. -/
theorem link_down {x e : Fin n} (hZ : ∀ v, Reaches G v e → v ∈ L)
    (p : Reaches (under G Z) x e) (xz : x ∉ Z) (ne : x ≠ e) :
    ∃ x', Link G L Z x x' ∧ x' ∈ G e ∧ x' ∉ Z := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact (ne rfl).elim
  | @head a b hab hbe ih =>
    obtain ⟨ab,az⟩ := mem_sdiff.mp hab
    by_cases hb : b = e
    · subst b
      exact ⟨a,.rfl',ab,az⟩
    have hbZ : b ∉ Z := by
      rcases hbe.cases_head with h|⟨c,hc,_⟩
      · exact (hb h).elim
      · exact (mem_sdiff.mp hc).2
    obtain ⟨x',l,h1,h2⟩ := ih hbZ hb
    refine ⟨x',.trans (link_step (c := b) (hZ b (reaches_sub (under_sub' _ _) hbe))
      (mem_insert_of_mem ab) az (mem_insert_self _ _) hbZ) l,h1,h2⟩

/-- What validity has to give about the graph, for the sets `A` and `B`. -/
structure Ctx (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) : Prop where
  acyc : Acyclic G
  ty : t ≠ y
  ta : t ∉ A
  tb : t ∉ B
  ya : y ∉ A
  yb : y ∉ B
  ab : Disjoint A B
  direct : ¬ Reaches (under G (A ∪ B)) t y
  boundary : ∀ c ∈ ancestors G (insert t (A ∪ B)), t ∈ insert c (G c) →
    ∀ k ∈ insert c (G c), k ∉ insert t (A ∪ B) →
    (∃ u, Link G (ancestors G (insert t (A ∪ B))) (insert t (A ∪ B)) k u ∧
      Reaches (under G (insert t (A ∪ B))) u y) →
    ∀ d ∈ ancestors G (insert t (A ∪ B)), ∀ i ∈ insert d (G d),
      i ∉ insert t (A ∪ B) →
      Link G (ancestors G (insert t (A ∪ B))) (insert t (A ∪ B)) k i →
        ∀ b ∈ insert d (G d), b ∉ B
  bridge : ∀ p u, p ∈ ancestors (under G (A ∪ B)) {t} → p ∈ ancestors G A →
    Reaches (under G (A ∪ B)) u y → ¬ Link G (ancestors G A) (A ∪ B) p u
  open_ : ¬ DSep G {t} {y} (A ∪ B)

namespace Ctx
variable {t y : Fin n} {A B : Finset (Fin n)}

/-- Linked by the families of the ancestors of the treatment and `A ∪ B`. -/
abbrev LK (G : Graph (Fin n)) (t : Fin n) (A B : Finset (Fin n)) (i u : Fin n) : Prop :=
  Link G (ancestors G (insert t (A ∪ B))) (insert t (A ∪ B)) i u

/-- Linked with an ancestor of the outcome. -/
def Tch (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) (x : Fin n) : Prop :=
  ∃ u, LK G t A B x u ∧ Reaches (under G (insert t (A ∪ B))) u y

theorem tz (h : Ctx G t y A B) : t ∉ A ∪ B := by simp [h.ta,h.tb]
theorem yz (h : Ctx G t y A B) : y ∉ A ∪ B := by simp [h.ya,h.yb]
theorem yw (h : Ctx G t y A B) : y ∉ insert t (A ∪ B) := by simp [h.ya,h.yb,h.ty.symm]

theorem Tch.move {x x' : Fin n} (h : Tch G t y A B x') (l : LK G t A B x x') :
    Tch G t y A B x := by
  obtain ⟨u,h1,h2⟩ := h
  exact ⟨u,l.trans h1,h2⟩


/-- Every family containing t and incident to an outcome component
has a parent of t in that component. Otherwise the component would
use only ancestors of A, contradicting the posterior obstruction. -/
theorem incident (h : Ctx G t y A B) {v k : Fin n}
    (hv : v ∈ ancestors G (insert t (A ∪ B))) (tv : t ∈ insert v (G v))
    (kv : k ∈ insert v (G v)) (kw : k ∉ insert t (A ∪ B)) (tk : Tch G t y A B k) :
    t ∉ ancestors G A ∧ ∃ x ∈ G t, x ∉ insert t (A ∪ B) ∧ LK G t A B k x := by
  classical
  by_contra bad
  have n2 := h.boundary v hv tv k kv kw tk
  obtain ⟨u,hu,huy⟩ := tk
  have inA (c i : Fin n) (hc : c ∈ ancestors G (insert t (A ∪ B))) (hi : i ∈ insert c (G c))
      (iw : i ∉ insert t (A ∪ B)) (l : LK G t A B k i) : c ∈ ancestors G A := by
    have fin (e x : Fin n) (he : e ∈ insert t (A ∪ B)) (hx : x ∈ insert e (G e))
        (xw : x ∉ insert t (A ∪ B)) (l : LK G t A B k x) : e ∈ ancestors G A := by
      have nb := n2 e (ancSelf _ _ he) x hx xw l e (mem_insert_self _ _)
      simp only [mem_insert,mem_union] at he
      rcases he with rfl|he|he
      · by_contra na
        exact bad ⟨na,x,(mem_insert.mp hx).resolve_left
          (fun e => xw (mem_insert.mpr (Or.inl e))),xw,l⟩
      · exact ancSelf _ _ he
      · exact (nb he).elim
    by_cases cw : c ∈ insert t (A ∪ B)
    · exact fin c i cw hi iw l
    obtain ⟨e,he,p⟩ := anc_first hc
    have ce : c ≠ e := fun e' => cw (e' ▸ he)
    obtain ⟨x,lx,hx,xw⟩ := link_down (L := ancestors G (insert t (A ∪ B)))
      (fun v hv => anc_iff_reaches.mpr ⟨e,he,hv⟩) p cw ce
    exact anc_up (fin e x he (mem_insert_of_mem hx) xw
      ((l.trans (link_step hc hi iw (mem_insert_self _ _) cw)).trans lx))
      (reaches_sub (under_sub' _ _) p)
  have va := inA v k hv kv kw .rfl'
  refine h.bridge t u (ancSelf _ _ (mem_singleton_self _)) (fam_anc va tv)
    (reaches_sub (under_mono (subset_insert _ _)) huy) ?_
  refine (link_step va tv h.tz kv (fun e => kw (mem_insert_of_mem e))).trans ?_
  intro P hP pk
  have q := hu (fun i => P i ∨ ¬ LK G t A B k i) (by
    intro c hc i hi iw j hj jw hp
    by_cases l : LK G t A B k j
    · left
      have l' := l.trans (link_step hc hj jw hi iw)
      exact hP c (inA c i hc hi iw l') i hi (fun e => iw (mem_insert_of_mem e)) j hj
        (fun e => jw (mem_insert_of_mem e)) (hp.resolve_right (not_not.mpr l'))
    · exact Or.inr l) (Or.inl pk)
  exact q.resolve_right (not_not.mpr hu)

/-- A child side of the treatment that touches the outcome is linked with a parent. -/
theorem child_link (h : Ctx G t y A B) {c x : Fin n}
    (hc : c ∈ ancestors G (insert t (A ∪ B))) (tc : t ∈ G c)
    (hx : x ∈ insert c (G c)) (xw : x ∉ insert t (A ∪ B)) (tx : Tch G t y A B x) :
    ∃ k ∈ G t, k ∉ insert t (A ∪ B) ∧ LK G t A B x k := by
  exact (h.incident hc (mem_insert_of_mem tc) hx xw tx).2

/-- Members of `B` are not next to the parents of the treatment. -/
theorem noB (h : Ctx G t y A B) {k : Fin n} (hk : k ∈ G t) (kw : k ∉ insert t (A ∪ B))
    (tk : Tch G t y A B k) :
    (∀ b ∈ G t, b ∉ B) ∧ ∀ c ∈ ancestors G (insert t (A ∪ B)), ∀ i ∈ insert c (G c),
      i ∉ insert t (A ∪ B) → LK G t A B k i → ∀ b ∈ insert c (G c), b ∉ B := by
  have a := h.boundary t (ancSelf _ _ (mem_insert_self _ _)) (mem_insert_self _ _)
    k (mem_insert_of_mem hk) kw tk
  exact ⟨fun b hb => a t (ancSelf _ _ (mem_insert_self _ _)) k (mem_insert_of_mem hk)
    kw .rfl' b (mem_insert_of_mem hb),a⟩

/-- Touching the outcome is constant on every family. -/
theorem touch_flat (_h : Ctx G t y A B) :
    Flat G (ancestors G (insert t (insert y (A ∪ B)))) (insert t (A ∪ B)) (Tch G t y A B) := by
  intro c hc i hi iw j hj jw hp
  by_cases hl : c ∈ ancestors G (insert t (A ∪ B))
  · exact hp.move (link_step hl hj jw hi iw)
  · obtain ⟨w,hw,p⟩ := anc_iff_reaches.mp hc
    have ew : w = y := by
      by_contra ne
      apply hl
      refine anc_iff_reaches.mpr ⟨w,?_,p⟩
      simp only [mem_insert] at hw ⊢
      tauto
    subst w
    have q : Reaches (under G (insert t (A ∪ B))) c y := by
      rcases first_hit (insert t (A ∪ B)) p with q|⟨e,he,q,_⟩
      · exact q
      · exact (hl (anc_iff_reaches.mpr ⟨e,he,reaches_sub (under_sub' _ _) q⟩)).elim
    refine ⟨j,.rfl',?_⟩
    rcases mem_insert.mp hj with rfl|hj
    · exact q
    · exact q.head (mem_sdiff.mpr ⟨hj,jw⟩)

/-- A parent of the treatment touches the outcome. -/
theorem parent (h : Ctx G t y A B) :
    ∃ k ∈ G t, k ∉ insert t (A ∪ B) ∧ Tch G t y A B k := by
  by_contra! hn
  apply h.open_
  refine sep_of_flat (fun i => ¬ Tch G t y A B i ∨ i = t) (by simp) ?_ ?_
  · intro i hi _ hp
    obtain rfl := mem_singleton.mp hi
    rcases hp with hp|hp
    · exact hp ⟨i,.rfl',.refl⟩
    · exact h.ty hp.symm
  · have se : ({t} ∪ {y} ∪ (A ∪ B) : Finset (Fin n)) = insert t (insert y (A ∪ B)) := by
      ext i; simp only [mem_union,mem_singleton,mem_insert]; tauto
    rw [se]
    have side (c j : Fin n) (hc : c ∈ ancestors G (insert t (insert y (A ∪ B))))
        (ht : t ∈ insert c (G c)) (hj : j ∈ insert c (G c)) (jw : j ∉ insert t (A ∪ B)) :
        ¬ Tch G t y A B j := by
      intro tj
      rcases mem_insert.mp ht with e|ht
      · subst c
        rcases mem_insert.mp hj with e|hj
        · exact jw (e ▸ mem_insert_self _ _)
        · exact hn j hj jw tj
      by_cases hl : c ∈ ancestors G (insert t (A ∪ B))
      · obtain ⟨k,hk,kw,l⟩ := h.child_link hl ht hj jw tj
        exact hn k hk kw (tj.move l.symm)
      · obtain ⟨w,hw,p⟩ := anc_iff_reaches.mp hc
        have ew : w = y := by
          by_contra ne
          apply hl
          refine anc_iff_reaches.mpr ⟨w,?_,p⟩
          simp only [mem_insert] at hw ⊢
          tauto
        subst w
        rcases first_hit (A ∪ B) p with q|⟨e,he,q,_⟩
        · exact h.direct (q.head (mem_sdiff.mpr ⟨ht,h.tz⟩))
        · exact hl (anc_iff_reaches.mpr ⟨e,mem_insert_of_mem he,
            reaches_sub (under_sub' _ _) q⟩)
    intro c hc i hi iz j hj jz hp
    by_cases jt : j = t
    · exact Or.inr jt
    have jw : j ∉ insert t (A ∪ B) := by simp only [mem_insert,not_or]; exact ⟨jt,jz⟩
    left
    by_cases it : i = t
    · subst i
      exact side c j hc hi hj jw
    have iw : i ∉ insert t (A ∪ B) := by simp only [mem_insert,not_or]; exact ⟨it,iz⟩
    exact fun tj => (hp.resolve_right it) (h.touch_flat c hc j hj jw i hi iw tj)

/-- The treatment is no ancestor of `A`. -/
theorem alpha (h : Ctx G t y A B) : t ∉ ancestors G A := by
  obtain ⟨k,hk,kw,tk⟩ := h.parent
  exact (h.incident (ancSelf _ _ (mem_insert_self _ _)) (mem_insert_self _ _)
    (mem_insert_of_mem hk) kw tk).1

/-- The part of `B` that the treatment reaches without passing the summed sets. -/
def B1 (G : Graph (Fin n)) (t : Fin n) (A B : Finset (Fin n)) : Finset (Fin n) :=
  B.filter fun b => t ∈ ancestors (under G (A ∪ B)) {b}

theorem B1_sub : B1 G t A B ⊆ B := filter_subset _ _

theorem hit_B1 {b : Fin n} (hb : b ∈ B) (p : Reaches (under G (A ∪ B)) t b) :
    b ∈ B1 G t A B :=
  mem_filter.mpr ⟨hb,anc_iff_reaches.mpr ⟨b,by simp,p⟩⟩

theorem B1_path {b : Fin n} (hb : b ∈ B1 G t A B) : Reaches (under G (A ∪ B)) t b := by
  obtain ⟨w,hw,p⟩ := anc_iff_reaches.mp (mem_filter.mp hb).2
  exact mem_singleton.mp hw ▸ p

theorem not_bar (h : Ctx G t y A B) : t ∉ ancestors (bar G (B1 G t A B)) (A ∪ B) := by
  intro ht
  obtain ⟨e,he,p⟩ := anc_first ht
  have p' : Reaches (under G (A ∪ B)) t e := reaches_sub (fun i j hj =>
    mem_sdiff.mpr ⟨bar_sub' _ _ _ (mem_sdiff.mp hj).1,(mem_sdiff.mp hj).2⟩) p
  rcases mem_union.mp he with ha|hb
  · exact h.alpha (anc_iff_reaches.mpr ⟨e,ha,reaches_sub (under_sub' _ _) p'⟩)
  · have e1 := hit_B1 hb p'
    obtain ⟨x,_,hx⟩ := parent_on_path p (ne_of_mem_of_not_mem hb h.tb)
    have := (mem_sdiff.mp hx).1
    simp [bar,e1] at this

/-- The set reached by the treatment is no ancestor of `A` or the treatment. -/
theorem sep_ii (h : Ctx G t y A B) : DSep (bar G (B1 G t A B)) (B1 G t A B) (A ∪ {t}) ∅ := by
  have no (b : Fin n) (hb : b ∈ B1 G t A B) (p : b ∈ ancestors G (A ∪ {t})) : False := by
    have tb := reaches_sub (under_sub' _ _) (B1_path hb)
    obtain ⟨w,hw,q⟩ := anc_iff_reaches.mp p
    rcases mem_union.mp hw with ha|ht
    · exact h.alpha (anc_iff_reaches.mpr ⟨w,ha,tb.trans q⟩)
    · obtain rfl := mem_singleton.mp ht
      exact reaches_asymm_of_ne h.acyc tb (ne_of_mem_of_not_mem (B1_sub hb) h.tb) q
  refine sep_of_flat (· ∈ B1 G t A B) (fun i hi _ => hi) ?_ ?_
  · exact fun i hi _ hb => no i hb (ancSelf _ _ hi)
  intro c hc i hi _ j hj _ hp
  by_cases cb : c ∈ B1 G t A B
  · have e : bar G (B1 G t A B) c = ∅ := by simp [bar,cb]
    rw [e] at hj
    have : j = c := by simpa using hj
    exact this ▸ cb
  exfalso
  obtain ⟨w,hw,p⟩ := anc_iff_reaches.mp hc
  have p' := reaches_sub (bar_sub' _ _) p
  have ip : Reaches G i c := by
    rcases mem_insert.mp hi with rfl|hi
    · exact .refl
    · exact .single (bar_sub' _ _ _ hi)
  simp only [union_empty,mem_union] at hw
  rcases hw with hw|hw
  · by_cases e : w = c
    · exact cb (e ▸ hw)
    obtain ⟨x,_,hx⟩ := parent_on_path p e
    simp [bar,hw] at hx
  · exact no i hp (anc_iff_reaches.mpr ⟨w,mem_union.mpr hw,ip.trans p'⟩)

/-- When no member of the union is reachable from t in a subgraph,
there is a common separation by A. We apply this both after cutting
arrows into B1 and after cutting arrows out of t. -/
theorem sep_subgraph (h : Ctx G t y A B) (hs : H.Sub G)
    (hn : t ∉ ancestors H (A ∪ B)) : DSep H {t} B A := by
  obtain ⟨k,hk,kw,tk⟩ := h.parent
  obtain ⟨n1,n2⟩ := h.noB hk kw tk
  have lt {i : Fin n} (l : LK G t A B k i) : i ∉ insert t (A ∪ B) := l.off kw
  refine sep_of_flat (fun i => i = t ∨ LK G t A B k i) (by simp) ?_ ?_
  · rintro i hi _ (rfl|l)
    · exact h.tb hi
    · exact lt l (mem_insert_of_mem (mem_union_right _ hi))
  have se : ({t} ∪ B ∪ A : Finset (Fin n)) = insert t (A ∪ B) := by
    ext i; simp only [mem_union,mem_singleton,mem_insert]; tauto
  rw [se]
  intro c hc i hi ia j hj ja hp
  have hc' : c ∈ ancestors G (insert t (A ∪ B)) := by
    obtain ⟨w,hw,p⟩ := anc_iff_reaches.mp hc
    exact anc_iff_reaches.mpr ⟨w,hw,reaches_sub hs p⟩
  have hj' := insert_subset_insert c (hs c) hj
  have hi' := insert_subset_insert c (hs c) hi
  by_cases jt : j = t
  · exact Or.inl jt
  right
  rcases hp with rfl|l
  · rcases mem_insert.mp hi with e|hi
    · subst c
      have hj2 := (mem_insert.mp hj').resolve_left jt
      have jw : j ∉ insert i (A ∪ B) := by
        simp only [mem_insert,mem_union,not_or]
        exact ⟨jt,ja,n1 j hj2⟩
      exact link_step hc' (mem_insert_of_mem hk) kw hj' jw
    · exfalso
      obtain ⟨w,hw,p⟩ := anc_iff_reaches.mp hc
      rcases mem_insert.mp hw with rfl|hw
      · exact mem_parent_no_reverse h.acyc (hs _ hi) (reaches_sub hs p)
      · exact hn (anc_iff_reaches.mpr ⟨w,hw,p.head hi⟩)
  · have jw : j ∉ insert t (A ∪ B) := by
      simp only [mem_insert,mem_union,not_or]
      exact ⟨jt,ja,n2 c hc' i hi' (lt l) l j hj'⟩
    exact l.trans (link_step hc' hi' (lt l) hj' jw)

theorem sep_iii (h : Ctx G t y A B) : DSep (bar G (B1 G t A B)) {t} B A := by
  exact h.sep_subgraph (bar_sub' _ _) h.not_bar

theorem sep_sink (h : Ctx G t y A B) : DSep (under G {t}) {t} B A := by
  apply h.sep_subgraph (under_sub' _ _)
  intro ha
  obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp ha
  rcases p.cases_head with e|⟨c,hc,_⟩
  · exact h.tz (e ▸ hv)
  · exact (mem_sdiff.mp hc).2 (mem_singleton_self _)

/-- A cause of the reached set that is not summed does not touch the outcome. -/
theorem no_touch (h : Ctx G t y A B) {b x : Fin n} (hb : b ∈ B1 G t A B) (hx : x ∈ G b)
    (xw : x ∉ insert t (A ∪ B)) : ¬ Tch G t y A B x := by
  intro tx
  obtain ⟨k,hk,kw,tk⟩ := h.parent
  have bB := B1_sub hb
  have bw : b ∈ insert t (A ∪ B) := mem_insert_of_mem (mem_union_right _ bB)
  have bl : b ∈ ancestors G (insert t (A ∪ B)) := ancSelf _ _ bw
  have fin (k' : Fin n) (hk' : k' ∈ G t) (kw' : k' ∉ insert t (A ∪ B))
      (l : LK G t A B x k') : False :=
    (h.noB hk' kw' (tx.move l.symm)).2 b bl x (mem_insert_of_mem hx) xw l.symm b
      (mem_insert_self _ _) bB
  rcases (B1_path hb).cases_head with e|⟨c,hc,p⟩
  · exact h.tb (e ▸ bB)
  obtain ⟨tc,_⟩ := mem_sdiff.mp hc
  by_cases cb : c = b
  · subst c
    obtain ⟨k',h1,h2,l⟩ := h.child_link bl tc (mem_insert_of_mem hx) xw tx
    exact fin k' h1 h2 l
  have cz : c ∉ A ∪ B := by
    rcases p.cases_head with e|⟨d,hd,_⟩
    · exact (cb e).elim
    · exact (mem_sdiff.mp hd).2
  have ct : c ≠ t := by
    rintro rfl
    exact mem_parent_no_reverse h.acyc tc .refl
  have cw : c ∉ insert t (A ∪ B) := by simp only [mem_insert,not_or]; exact ⟨ct,cz⟩
  have pw : Reaches (under G (insert t (A ∪ B))) c b := by
    rcases first_hit {t} p with q|⟨e,he,q,_⟩
    · refine reaches_sub (fun i j hj => ?_) q
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hj
      obtain ⟨h1,h3⟩ := mem_sdiff.mp h1
      refine mem_sdiff.mpr ⟨h1,?_⟩
      simp only [mem_insert,not_or]
      exact ⟨by simpa using h2,h3⟩
    · obtain rfl := mem_singleton.mp he
      exact (mem_parent_no_reverse h.acyc tc (reaches_sub (under_sub' _ _)
        (reaches_sub (under_sub' _ _) q))).elim
  obtain ⟨x',l,hx',xw'⟩ := link_down (L := ancestors G (insert t (A ∪ B)))
    (fun v hv => anc_iff_reaches.mpr ⟨b,bw,hv⟩) pw cw cb
  have l' : LK G t A B c x := l.trans
    (link_step bl (mem_insert_of_mem hx') xw' (mem_insert_of_mem hx) xw)
  obtain ⟨k',h1,h2,l2⟩ := h.child_link
    (anc_iff_reaches.mpr ⟨b,bw,reaches_sub (under_sub' _ _) pw⟩) tc (mem_insert_self _ _) cw
    (tx.move l')
  exact fin k' h1 h2 (l'.symm.trans l2)

/-- The second independence of step four. -/
theorem sep_i (h : Ctx G t y A B) :
    DSep (under G (B1 G t A B)) {y} (B1 G t A B)
      (insert t (A ∪ (B \ B1 G t A B))) := by
  have split (i : Fin n) (h1 : i ∉ insert t (A ∪ (B \ B1 G t A B))) (h2 : i ∉ B1 G t A B) :
      i ∉ insert t (A ∪ B) := by
    simp only [mem_insert,mem_union,mem_sdiff] at h1 ⊢
    tauto
  have offT (i : Fin n) (hT : Tch G t y A B i) (hi : i ∈ B1 G t A B) : False := by
    obtain ⟨u,l,hu⟩ := hT
    have uw := l.symm.off (i := u) (u := i)
    have hyu : u ∉ insert t (A ∪ B) := by
      rcases hu.cases_head with e|⟨d,hd,_⟩
      · exact e ▸ h.yw
      · exact (mem_sdiff.mp hd).2
    exact uw hyu (mem_insert_of_mem (mem_union_right _ (B1_sub hi)))
  refine sep_of_flat (Tch G t y A B) ?_ (fun i hi _ hT => offT i hT hi) ?_
  · intro i hi _
    obtain rfl := mem_singleton.mp hi
    exact ⟨i,.rfl',.refl⟩
  intro c hc i hi iz j hj jz hT
  have hc' : c ∈ ancestors G (insert t (insert y (A ∪ B))) := by
    obtain ⟨w,hw,p⟩ := anc_iff_reaches.mp hc
    refine anc_iff_reaches.mpr ⟨w,?_,reaches_sub (under_sub' _ _) p⟩
    have := B1_sub (G := G) (t := t) (A := A) (B := B)
    simp only [mem_insert,mem_union,mem_sdiff,mem_singleton] at hw ⊢
    rcases hw with (hw|hw)|hw|hw|hw
    · exact Or.inr (Or.inl hw)
    · exact Or.inr (Or.inr (Or.inr (this hw)))
    · exact Or.inl hw
    · exact Or.inr (Or.inr (Or.inl hw))
    · exact Or.inr (Or.inr (Or.inr hw.1))
  have fam (i : Fin n) (hi : i ∈ insert c (under G (B1 G t A B) c)) :
      i ∈ insert c (G c) := insert_subset_insert c (under_sub' _ _ c) hi
  have pa (i : Fin n) (hi : i ∈ insert c (under G (B1 G t A B) c)) (hb : i ∈ B1 G t A B) :
      i = c := by
    rcases mem_insert.mp hi with e|hi
    · exact e
    · exact ((mem_sdiff.mp hi).2 hb).elim
  have iB : i ∉ B1 G t A B := offT i hT
  have iw := split i iz iB
  by_cases jB : j ∈ B1 G t A B
  · exfalso
    obtain rfl := pa j hj jB
    have ij : i ≠ j := fun e => iB (e ▸ jB)
    exact h.no_touch jB ((mem_insert.mp (fam i hi)).resolve_left ij) iw hT
  · exact h.touch_flat c hc' i (fam i hi) iw j (fam j hj) (split j jz jB) hT

/-- With the edges into the reached set and the treatment cut, the treatment is isolated
from the outcome. -/
theorem sep_iv (h : Ctx G t y A B) :
    DSep (bar G (B1 G t A B ∪ {t})) {y} {t} (A ∪ B) := by
  refine sep_of_flat (· ≠ t) ?_ (by simp) ?_
  · intro i hi _
    exact mem_singleton.mp hi ▸ h.ty.symm
  intro c hc i hi _ j hj _ hp
  rintro rfl
  have sub : (bar G (B1 G j A B ∪ {j})).Sub (bar G (B1 G j A B)) := by
    intro a b hb
    unfold bar at hb ⊢
    split at hb
    · simp at hb
    · rename_i hn
      rw [ite_eq_right (fun e => hn (mem_union_left _ e))]
      exact hb
  by_cases cj : c = j
  · subst c
    have e : bar G (B1 G j A B ∪ {j}) j = ∅ := by simp [bar]
    rw [e] at hi
    exact hp (by simpa using hi)
  have hj := (mem_insert.mp hj).resolve_left (fun e => cj e.symm)
  obtain ⟨w,hw,p⟩ := anc_iff_reaches.mp hc
  have q := p.head hj
  simp only [mem_union,mem_singleton] at hw
  rcases hw with (rfl|rfl)|hw
  · rcases first_hit (A ∪ B) q with r|⟨e,he,r,_⟩
    · exact h.direct (reaches_sub (fun a b hb => mem_sdiff.mpr
        ⟨bar_sub' _ _ _ (mem_sdiff.mp hb).1,(mem_sdiff.mp hb).2⟩) r)
    · exact h.not_bar (anc_iff_reaches.mpr ⟨e,he,
        reaches_sub sub (reaches_sub (under_sub' _ _) r)⟩)
  · exact mem_parent_no_reverse h.acyc (bar_sub' _ _ _ hj) (reaches_sub (bar_sub' _ _) p)
  · exact h.not_bar (anc_iff_reaches.mpr ⟨w,mem_union.mpr hw,reaches_sub sub q⟩)

end Ctx
end Colour


noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Witness
-- Adapted from the three-assignment witness of SetShape18.
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

private abbrev State (n : ℕ) := Fin n → Fin 4

-- Use three assignments, one for each numerator. If a numerator
-- requires one unlikely table entry, so must its denominator.
private theorem rare_obstruction (_hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (good : Fin n → State n → Fin 4 → Prop)
    (hlocal : ∀ i x x', (∀ j ∈ G i, x j = x' j) → good i x = good i x')
    (hd : ∀ i x, good i x 3)
    (w₀ w₁ w₂ : State n)
    (hcopy : w₀ t = w₂ t)
    (hB : ∀ i ∈ R 2, w₀ i = w₁ i)
    (hA : ∀ i ∈ R 2 ∪ R 3, w₂ i = w₁ i)
    (h₀ : ∀ i, good i w₀ (w₀ i))
    (p q : Fin n)
    (h₁ : ∀ i, i ≠ p → good i w₁ (w₁ i))
    (h₂ : ∀ i, i ≠ q → good i w₂ (w₂ i))
    (c₁ : good p w₁ (w₁ p) ∨ ∀ x, (∀ i ∈ ({t} : Finset _), x i = w₁ i) → (∀ i, good i x (x i)) → False)
    (c₂ : good q w₂ (w₂ q) ∨ ∀ x, (∀ i ∈ insert t (R 2 ∪ R 3), x i = w₂ i) → (∀ i, good i x (x i)) → False)
    (c₃ : ∀ x, x t = w₁ t → x y = w₂ y → (∀ i, i ≠ t → good i x (x i)) → False) :
    False := by
  classical
  let N : ℝ := Fintype.card (State n)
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
    rw [Aux05.marg_eq_agree]
    calc
      _ ≤ ∑ _w ∈ Aux05.agree S z, e := sum_le_sum fun w hw => h w (Aux05.mem_agree.mp hw)
      _ ≤ ∑ _w : State n, e := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ep.le)
      _ = _ := by simp [N]
  obtain ⟨hty,_,_,hya,hyb,_⟩ := apart hr
  let z := Function.update w₁ y (w₂ y)
  have hz (i : Fin n) (h : i ≠ y) : z i = w₁ i := Function.update_of_ne h _ _
  have ht : z t = w₁ t := hz t hty
  have hy : z y = w₂ y := Function.update_self _ _ _
  have zA (i) (h : i ∈ R 2) := hz i (ne_of_mem_of_not_mem h hya)
  have zB (i) (h : i ∈ R 3) := hz i (ne_of_mem_of_not_mem h hyb)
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
    rw [Aux05.marg_eq_agree]
    exact single_le_sum (fun w _ => (prod_pos (fun i _ => M.pos i w _)).le) (Aux05.mem_agree.mpr h)

  have bound (z : State n) (U W : Finset (Fin n)) (w : State n) (k : Fin n)
      (hw : ∀ i ∈ U ∪ W, w i = z i) (hk : ∀ i, i ≠ k → good i w (w i))
      (hc : good k w (w k) ∨ ∀ x, (∀ i ∈ W, x i = z i) → (∀ i, good i x (x i)) → False) :
      L / N ≤ cond M.joint U W z := by
    rw [cond,div_le_div_iff₀ hn (margin_pos M _ _)]
    rcases hc with h|h
    · have low' : L ≤ M.joint w := by
        rw [show L = ∏ _i : Fin n, (1/4 : ℝ) by simp [L]]
        refine prod_le_prod₀ (by intros; norm_num) fun i _ => low i w ?_
        by_cases e : i = k
        · exact e.symm ▸ h
        exact hk i e
      have hu : marg M.joint W z ≤ N := by
        rw [Aux05.marg_eq_agree]
        calc
          _ ≤ ∑ _w ∈ Aux05.agree W z, (1:ℝ) := sum_le_sum fun x _ =>
            prod_le_one₀ (fun i _ => (M.pos _ _ _).le) (fun i _ => hi i x)
          _ ≤ ∑ _w : State n, (1:ℝ) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; norm_num)
          _ = _ := by simp [N]
      exact mul_le_mul (low'.trans (lm z _ _ hw)) hu (margin_pos _ _ _).le (margin_pos _ _ _).le
    have hu := up M.joint W z fun x hx => upper x univ fun g => h x hx (fun i => g i (mem_univ _))
    calc
      _ ≤ L * (N * e) := mul_le_mul_of_nonneg_left hu hl.le
      _ = (e * L) * N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((lower w k hk).trans (lm z _ _ hw)) hn.le
  have l₁ : L / N ≤ cond M.joint (R 2 ∪ R 3) {t} z := by
    refine bound z _ _ w₁ p ?_ h₁ (c₁.imp_right ?_)
    · intro i hi
      rcases mem_union.mp hi with h|h
      · exact (zS i h).symm
      · rw [mem_singleton.mp h]; exact ht.symm
    · intro h w hw
      exact h w fun i hi => (hw i hi).trans (by rw [mem_singleton.mp hi]; exact ht)
  let z' := Function.update z t (w₂ t)
  have ez (i) (hi : i ∈ insert t (R 2 ∪ R 3)) : z' i = w₂ i := by
    by_cases e : i = t
    · simp [z',e]
    have his := (mem_insert.mp hi).resolve_left e
    rw [show z' i = z i from Function.update_of_ne e _ _,zS i his,hA i his]
  have l₂ : L / N ≤ cond M.joint {y} (insert t (R 2 ∪ R 3)) z' := by
    refine bound z' _ _ w₂ q ?_ h₂ (c₂.imp_right ?_)
    · intro i hi
      rcases mem_union.mp hi with h|h
      · obtain rfl := mem_singleton.mp h
        exact (Eq.trans (Function.update_of_ne hty.symm _ _) hy).symm
      exact (ez i h).symm
    · exact fun h w hw => h w fun i hi => (hw i hi).trans (ez _ hi)
  have l₀ : L / N ≤ cond M.joint {t} (R 2) z' := by
    refine bound z' _ _ w₀ t ?_ (fun i _ => h₀ i) (Or.inl (h₀ t))
    intro i hi
    rw [singleton_union] at hi
    rw [ez i (insert_subset_insert t (show R 2 ⊆ R 2 ∪ R 3 from subset_union_left) hi)]
    rcases mem_insert.mp hi with rfl|h
    · exact hcopy
    exact (hB i h).trans (hA i (mem_union_left _ h)).symm
  have nn (S H : Finset (Fin n)) (w : State n) : 0 ≤ cond M.joint S H w :=
    (div_pos (margin_pos M _ _) (margin_pos M _ _)).le
  have one : cond M.joint (R 2 ∪ R 3) {t} z *
      (cond M.joint {t} (R 2) z' * cond M.joint {y} (insert t (R 2 ∪ R 3)) z') ≤ N * e := by
    apply le_trans _ u₃
    rw [← hv (fun _ => 4) M z,eval_score hr]
    exact term_le_score M t y (R 2) (R 2 ∪ R 3) z (w₂ t)
  have lowp := (div_pos hl hn).le
  have lower' := mul_le_mul l₁ (mul_le_mul l₀ l₂ lowp (nn _ _ _))
    (mul_nonneg lowp lowp) (nn _ _ _)
  have bad := lower'.trans one
  rw [div_mul_div_comm,div_mul_div_comm,div_le_iff₀ (mul_pos hn (mul_pos hn hn))] at bad
  nlinarith only [bad,small]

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


/-- In the ancestors of t and both summed sets, consider any component
off those variables. If incident to t, and linked to an ancestor of y
outside those variables, it cannot also be incident to B. -/
theorem exclude (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    {c p u d i b : Fin n}
    (hc : c ∈ ancestors G (insert t (R 2 ∪ R 3))) (tc : t ∈ insert c (G c))
    (pc : p ∈ insert c (G c)) (np : p ∉ insert t (R 2 ∪ R 3))
    (link : Ctx.LK G t (R 2) (R 3) p u)
    (hy : Reaches (under G (insert t (R 2 ∪ R 3))) u y)
    (hd : d ∈ ancestors G (insert t (R 2 ∪ R 3))) (hi : i ∈ insert d (G d))
    (ni : i ∉ insert t (R 2 ∪ R 3)) (li : Ctx.LK G t (R 2) (R 3) p i)
    (bd : b ∈ insert d (G d)) (hb : b ∈ R 3) : False := by
  classical
  obtain ⟨hty,htA,htB,hyA,hyB,hab⟩ := apart hr
  let A := R 2
  let B := R 3
  let X := insert t A
  let Z := insert t (A ∪ B)
  let w₀ : State n := fun i => if i ∈ A then 1 else 0
  let w₁ : State n := fun _ => 1
  let w₂ : State n := fun i => if i = t then 0 else if i ∈ A ∪ B then 1 else 2
  let good (i : Fin n) (x : State n) (v : Fin 4) :=
    v = 3 ∨ Fits G w₀ i x v ∨ Fits G w₁ i x v ∨
      (i ≠ u ∧ Fits G w₂ i x v)
  have z0 (i) (hi : i ∉ Z) : w₀ i = 0 :=
    ite_eq_right (fun h => hi (mem_insert_of_mem (mem_union_left _ h)))
  have z2 (i) (hi : i ∉ Z) : w₂ i = 2 := by
    simp [Z,not_or] at hi
    simp [w₂,hi]
  have only2 (x : State n) (i : Fin n) (hg : good i x (x i)) (e : x i = 2) :
      i ≠ u ∧ Fits G w₂ i x (x i) := by
    rcases hg with h|h|h|h
    · rw [e] at h; contradiction
    · have he := e.symm.trans h.1
      unfold w₀ at he; split at he <;> contradiction
    · have he : (2 : Fin 4) = 1 := e.symm.trans h.1
      contradiction
    · exact h
  refine rare_obstruction hG hr hv good ?_ (fun _ _ => Or.inl rfl) w₀ w₁ w₂
    (by simp [w₀,w₂,A,htA]) (fun _ h => ite_eq_left h)
    (fun i hi => by
      have ne := ne_of_mem_of_not_mem hi (by simp [htA,htB] : t ∉ R 2 ∪ R 3)
      simp only [w₂,w₁,ite_eq_right ne,ite_eq_left (show i ∈ A ∪ B from hi)])
    (fun _ => Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)) p u
    (fun _ e => Or.inr (Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)))
    (fun _ e => Or.inr (Or.inr (Or.inr ⟨e,rfl,fun _ _ => rfl⟩))) ?_ ?_ ?_
  · intro i x x' h
    funext v
    simp only [good,fits_local h]
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)))
  · right; intro x h hx
    have xt : x t = 0 := (h t (mem_insert_self _ _)).trans (by simp [w₂])
    have nd : ∀ i ∈ ancestors G Z, x i ≠ 3 := by
      apply Aux05.back_prop
      · intro i hi; rw [h i hi]; unfold w₂; split_ifs <;> decide
      intro i hi j hj
      rcases hx i with hd|h0|h1|h2
      · exact (hi hd).elim
      · rw [h0.2 _ hj]; unfold w₀; split <;> decide
      · rw [h1.2 _ hj]; decide
      · rw [h2.2.2 _ hj]; unfold w₂; split_ifs <;> decide
    have nz : x p ≠ 0 := by
      have data : Flat G (ancestors G Z) X (fun j => x j ≠ 0) := by
        intro d hd i hi ni j hj nj
        change x i ≠ 0 → x j ≠ 0
        simp only [X,mem_insert,not_or] at ni nj
        rcases hx d with hd'|h0|h1|h2
        · exact (nd d hd hd').elim
        · rw [family h0 _ hi,family h0 _ hj]; simp [w₀,ni,nj]
        · rw [family h1 _ hi,family h1 _ hj]; exact id
        · rw [family h2.2 _ hi,family h2.2 _ hj]
          simp only [w₂,ite_eq_right ni.1,ite_eq_right nj.1]; split_ifs <;> decide
      have sub : X ⊆ Z := insert_subset_insert _ subset_union_left
      have bx : b ∉ X := by
        simp [X,A,ne_of_mem_of_not_mem hb htB,disjoint_left.mp hab.symm hb]
      have xb : x b ≠ 0 := by
        rw [h b (mem_insert_of_mem (mem_union_right _ hb))]
        simp [w₂,ne_of_mem_of_not_mem hb htB,A,B,hb]
      exact li.symm _ (fun e he j hj nj k hk nk =>
        data e he j hj (fun h => nj (sub h)) k hk (fun h => nk (sub h)))
        (data d hd b bd bx i hi (fun h => ni (sub h)) xb)
    have xp : x p = 2 := by
      rcases hx c with hd|h0|h1|h2
      · exact (nd c hc hd).elim
      · exact (nz ((family h0 _ pc).trans (z0 p np))).elim
      · have e : (0 : Fin 4) = 1 := xt.symm.trans (family h1 _ tc)
        contradiction
      · exact (family h2.2 _ pc).trans (z2 p np)
    have cl : Flat G (ancestors G Z) Z (fun i => x i = 2) := by
      intro d hd i hi ni j hj nj
      change x i = 2 → x j = 2
      rcases hx d with hd'|h0|h1|h2
      · exact (nd d hd hd').elim
      · rw [family h0 _ hi,family h0 _ hj,z0 i ni,z0 j nj]; exact id
      · rw [family h1 _ hi,family h1 _ hj]; exact id
      · rw [family h2.2 _ hi,family h2.2 _ hj,z2 i ni,z2 j nj]; exact id
    exact (only2 x u (hx u) (link _ cl xp)).1 rfl
  · intro x hxt hxy hx
    have step : ∀ i ∈ ancestors (under G Z) {y}, i ∉ Z ∧ x i = 2 := by
      apply Aux05.back_prop
      · intro i hi
        have e : i = y := mem_singleton.mp hi
        subst i
        have n : y ∉ Z := by simp [Z,A,B,hty.symm,hyA,hyB]
        exact ⟨n,hxy.trans (z2 _ n)⟩
      intro i hi j hj
      have it : i ≠ t := fun h => hi.1 (mem_insert.mpr (Or.inl h))
      obtain ⟨e,nj⟩ := mem_sdiff.mp hj
      exact ⟨nj,((only2 x i (hx i it) hi.2).2.2 j e).trans (z2 j nj)⟩
    obtain ⟨nu,xu⟩ := step u ((Aux05.mem_ancestors_singleton_iff _ _ _).mpr hy)
    exact (only2 x u (hx u (fun h => nu (mem_insert.mpr (Or.inl h)))) xu).1 rfl

end Witness
end

section SinkTransfer
variable {n : ℕ} {G : Graph (Fin n)} {t y v : Fin n} {Z : Finset (Fin n)}
    {R : Fin 4 → Finset (Fin n)}

/-- When the arrows into t have been deleted, conditioning on t has the
same effect on separation away from t as deleting its outgoing arrows.
We only need the implication from separation with the latter deletion. -/
theorem outcome_transfer (h : DSep (under G {t}) {y} {v} Z) :
    DSep (bar G {t}) {y} {v} (insert t Z) := by
  obtain ⟨P,hp,hq,hf⟩ := flat_of_sep h
  apply sep_of_flat P
  · exact fun i hi hz => hp i hi (fun e => hz (mem_insert_of_mem e))
  · exact fun i hi hz => hq i hi (fun e => hz (mem_insert_of_mem e))
  intro c hc i hi iz j hj jz
  have ct : c ≠ t := by
    rintro rfl
    simp [bar] at hi
    subst i
    exact iz (mem_insert_self _ _)
  have ha : c ∈ ancestors (under G {t}) ({y} ∪ {v} ∪ Z) := by
    have hs := ancCut (G := bar G {t}) (t := t)
      (S := {y} ∪ {v} ∪ insert t Z) (Or.inl (by simp)) hc
    obtain ⟨w,hw,p⟩ := anc_iff_reaches.mp hs
    have wt : w ≠ t := by
      rintro rfl
      exact ct (root_source (by simp [under,bar]) p)
    refine anc_iff_reaches.mpr ⟨w,?_,reaches_sub ?_ p⟩
    · simpa [wt] using hw
    · intro a b hb
      exact mem_sdiff.mpr ⟨bar_sub' _ _ _ (mem_sdiff.mp hb).1,(mem_sdiff.mp hb).2⟩
  have family (k) (hk : k ∈ insert c (bar G {t} c)) (kz : k ∉ insert t Z) :
      k ∈ insert c (under G {t} c) := by
    rcases mem_insert.mp hk with rfl|hk
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_sdiff.mpr ⟨bar_sub' _ _ _ hk,
        fun e => kz (mem_insert.mpr (Or.inl (mem_singleton.mp e)))⟩)
  exact hf c ha i (family i hi iz) (fun e => iz (mem_insert_of_mem e))
    j (family j hj jz) (fun e => jz (mem_insert_of_mem e))

theorem transfer_drop (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (Aux05.D i).HoldsSets (under G {t}) (isolateRole R i v)) :
    (D_4_1 i).HoldsSets G (isolateRole R i v) := by
  have h0 : isolateRole R i v 0 = {t} := (Aux05.removed hr i v).treatment
  have h1 : isolateRole R i v 1 = {y} := (Aux05.removed hr i v).outcome
  have h2 : isolateRole R i v 2 = remove R i v 2 := by rfl
  have h3 : isolateRole R i v 3 = remove R i v 3 := by rfl
  have h4 : isolateRole R i v 4 = {v} := Fin.snoc_last _ _
  have hi : D_4_1 i = D_4_1 0 := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl
  have h := (Aux05.drop_iff _ hr i v hv).mp hd
  rw [← Aux05.summed_remove hr i v hv] at h
  have e : DSep (bar G {t}) {y} {v} (insert t (Aux05.summed (remove R i v))) ∨
      DSep (under G {t}) {v} {t} (Aux05.summed (remove R i v)) :=
    h.elim (fun d => Or.inr d.symm) (fun d => Or.inl (outcome_transfer d))
  rw [hi]
  simpa [D_4_1,Crit.HoldsSets,Mut.graphSets,roleUnion,h0,h1,h2,h3,h4,
    Aux05.summed,← union_assoc,union_comm _ ({t} : Finset (Fin n)),singleton_union] using e

/-- With t a sink, the proof for Shape 5 can always prune all the way
to the empty set. Transfer each of these removals to the last step. -/
theorem prune_to_empty (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll (under G {t}) (Aux05.F.bindSets R) t y) :
    C_4_1.pruned D_4_1 n G R := by
  classical
  change Crit.Pruned C_4_1 D_4_1 G R
  have hG := acyclic_subgraph hg (under_sub' G {t})
  induction hm : (Aux05.summed R).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases red : Aux05.Reduced (under G {t}) t y (Aux05.summed R)
    · have ht : t ∉ ancestors (under G {t}) (Aux05.summed R) := by
        intro ha
        obtain ⟨w,hw,p⟩ := anc_iff_reaches.mp ha
        rcases p.cases_head with e|⟨c,hc,_⟩
        · exact (Aux05.apart hr).2.1 (e ▸ hw)
        · exact (mem_sdiff.mp hc).2 (mem_singleton_self _)
      have hs := (Aux05.upstream_sep hG hr hv red ht).2
      have empty : Aux05.summed R = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        apply (red v hv).1
        simpa only [union_empty,erase_eq] using sepMove hs hv
      have a : R 2 = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => by
        have h : i ∈ Aux05.summed R := mem_union_left _ hi
        simp [empty] at h
      have b : R 3 = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => by
        have h : i ∈ Aux05.summed R := mem_union_right _ hi
        simp [empty] at h
      exact Crit.Pruned.base R (by simp [C_4_1,Crit.HoldsSets,a,b])
    · unfold Aux05.Reduced at red
      push Not at red
      obtain ⟨v,hin,h⟩ := red
      have pick : ∃ i : Fin 2, v ∈ R i.succ.succ := by
        rcases mem_union.mp hin with h|h
        · exact ⟨0,h⟩
        · exact ⟨1,h⟩
      obtain ⟨i,hi⟩ := pick
      have hd := (Aux05.drop_iff (under G {t}) hr i v hi).mpr (by tauto)
      apply Crit.Pruned.step R i v hi (transfer_drop hr i v hi hd)
      have lt : (Aux05.summed (remove R i v)).card < m := by
        rw [Aux05.summed_remove hr i v hi,← erase_eq]
        exact (card_erase_lt_of_mem hin).trans_eq hm
      refine ih _ lt (Aux05.removed hr i v) ?_ rfl
      intro card M x
      rw [← Aux05.removal_preserves hG hr i v hi hin hd,hv card M x]

/-- The proof in the sink graph depends only on the union of the sets. -/
theorem prune_partition (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ctx : Ctx G t y (R 2) (R 3))
    {S : Fin 4 → Finset (Fin n)} (hs : Binding S t y)
    (he : S 2 ∪ S 3 = R 2 ∪ R 3) : C_4_1.pruned D_4_1 n G S := by
  have hw : W_1.HoldsSets (under G {t}) R := by
    simp only [W_1,Crit.HoldsSets]
    exact Or.inr (by simpa [Mut.graphSets,roleUnion,hr.treatment] using ctx.sep_sink)
  have sub := under_sub' G {t}
  apply prune_to_empty hg hs
  intro card M x
  have heq : Aux05.summed S = Aux05.summed R := he
  rw [Aux05.eval_score hs,heq,← Aux05.eval_score hr,
    ← step1_eval (acyclic_subgraph hg sub) hr hw]
  exact (hv card).anti sub M x

end SinkTransfer

section LastStep
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

open Ctx

theorem partition_binding (h : Ctx G t y (R 2) (R 3))
    {S : Fin 4 → Finset (Fin n)}
    (h0 : S 0 = {t}) (h1 : S 1 = {y})
    (h2 : S 2 = B1 G t (R 2) (R 3))
    (h3 : S 3 = R 2 ∪ (R 3 \ B1 G t (R 2) (R 3))) :
    Binding S t y := by
  let X := B1 G t (R 2) (R 3)
  have hs : X ⊆ R 3 := B1_sub
  have tx : t ∉ X := fun e => h.tb (hs e)
  have yx : y ∉ X := fun e => h.yb (hs e)
  have ds : Disjoint X (R 2 ∪ (R 3 \ X)) := by
    refine disjoint_left.mpr fun i hi hi' => ?_
    rcases mem_union.mp hi' with ha|hb
    · exact disjoint_left.mp h.ab ha (hs hi)
    · exact (mem_sdiff.mp hb).2 hi
  change S 2 = X at h2
  change S 3 = R 2 ∪ (R 3 \ X) at h3
  refine ⟨h0,h1,?_⟩
  intro i j hij
  rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with rfl|rfl|rfl|rfl <;>
    rcases (show ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by decide) j with rfl|rfl|rfl|rfl <;>
    first | exact (hij rfl).elim | simp only [h0,h1,h2,h3]
  all_goals first | exact ds | exact ds.symm | simp [h.ty,h.ty.symm,tx,yx,h.ta,h.tb,h.ya,h.yb]

/-- Apply the last viaWhole step immediately after splitting off the
members of B first reached from the treatment. -/
theorem inner_step (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (h : Ctx G t y (R 2) (R 3))
    (P : Fin 6 → Finset (Fin n))
    (p0 : P 0 = {t}) (p1 : P 1 = {y}) (p2 : P 2 = R 2)
    (p3 : P 3 = B1 G t (R 2) (R 3))
    (p4 : P 4 = R 3 \ B1 G t (R 2) (R 3)) :
    H_4 n G P := by
  let X := B1 G t (R 2) (R 3)
  have sub : X ⊆ R 3 := B1_sub
  have eq : (R 3 \ X) ∪ X = R 3 := sdiff_union_of_subset sub
  have hw : W_4_1.HoldsSets G P := by
    simp only [W_4_1,Crit.HoldsSets,Mut.graphSets,roleUnion,
      List.toFinset_cons,List.toFinset_nil,biUnion_insert,biUnion_empty,union_empty,
      under_empty,p0,p1,p2,p3,p4]
    refine ⟨Or.inl ⟨⟨?_,?_⟩,?_⟩,?_⟩
    · rintro ⟨i,hi,ha⟩
      obtain rfl := mem_singleton.mp hi
      exact h.not_bar (anc_mono subset_union_left ha)
    · rintro ⟨i,hi,ha⟩
      obtain rfl := mem_singleton.mp hi
      exact h.not_bar (anc_mono (sdiff_subset.trans subset_union_right) ha)
    · change DSep (bar G (X ∪ {t})) {y} {t} (R 2 ∪ ((R 3 \ X) ∪ X))
      rw [eq]
      exact h.sep_iv
    · have cut : (under (bar G {t}) X).Sub (under G X) :=
        fun i j hj => mem_sdiff.mpr ⟨bar_sub' _ _ _ (mem_sdiff.mp hj).1,(mem_sdiff.mp hj).2⟩
      rw [← union_assoc,union_comm _ {t},singleton_union]
      exact sep_sub cut h.sep_i
  apply GraphCond.Pruned.base
  right
  refine ⟨hw,?_⟩
  let S := regroup ![[0],[1],[3],[2,4]] P
  have s0 : S 0 = {t} := by simp [S,regroup,roleUnion,p0]
  have s1 : S 1 = {y} := by simp [S,regroup,roleUnion,p1]
  have s2 : S 2 = X := by simp [S,regroup,roleUnion,p3,X]
  have s3 : S 3 = R 2 ∪ (R 3 \ X) := by simp [S,regroup,roleUnion,p2,p4,X]
  apply prune_partition hg hr hv h (partition_binding h s0 s1 s2 s3)
  rw [s2,s3,union_comm X,union_assoc,eq]

theorem split_step (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (h : Ctx G t y (R 2) (R 3)) :
    GraphCond.viaTwo 1 1 W_4 ![[0],[1],[2],[3],[5],[3,4,5]] H_4 n G R := by
  let X := B1 G t (R 2) (R 3)
  let U := R 3 \ X
  have sub : X ⊆ R 3 := B1_sub
  let Q := isolateSet (isolateSet R 1 ∅) (1 : Fin 3) U
  have q0 : Q 0 = {t} := hr.treatment
  have q1 : Q 1 = {y} := hr.outcome
  have q2 : Q 2 = R 2 := rfl
  have q3 : Q 3 = X := by
    change (R 3 \ ∅) \ U = X
    ext i
    have := @sub i
    simp only [U,mem_sdiff,notMem_empty,not_false_eq_true,and_true]
    tauto
  have q4 : Q 4 = ∅ := rfl
  have q5 : Q 5 = U := rfl
  have eq : X ∪ U = R 3 := (union_comm _ _).trans (sdiff_union_of_subset sub)
  have hw : W_4.HoldsSets G Q := by
    simp only [W_4,Crit.HoldsSets,Mut.graphSets,roleUnion,
      List.toFinset_cons,List.toFinset_nil,biUnion_insert,biUnion_empty,union_empty,
      bar_empty,under_empty,q0,q1,q2,q3,q4,q5]
    refine ⟨sepEmpty _ _ _,?_,h.sep_ii,?_⟩
    · rw [← union_assoc,union_comm _ {t},singleton_union]
      exact h.sep_i
    · rw [eq]
      exact h.sep_iii
  refine ⟨∅,empty_subset _,U,?_,hw,?_⟩
  · change R 3 \ X ⊆ R 3 \ ∅
    rw [sdiff_empty]
    exact sdiff_subset
  let P := regroup ![[0],[1],[2],[3],[5],[3,4,5]] Q
  apply inner_step hg hr hv h P
  · simp [P,regroup,roleUnion,q0]
  · simp [P,regroup,roleUnion,q1]
  · simp [P,regroup,roleUnion,q2]
  · simp [P,regroup,roleUnion,q3,X]
  · simp [P,regroup,roleUnion,q5,U,X]

end LastStep

/-- If the first reduction fails, validity forces the graphical
hypotheses for the split. -/
theorem context_of_valid {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y : Fin n} (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hn : ¬ W_1.HoldsSets G R) : Ctx G t y (R 2) (R 3) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  refine ⟨hg,ty,ta,tb,ya,yb,ab,?_,?_,?_,?_⟩
  · intro p
    exact no_directed_path_avoiding_sets hg hr hv
      (anc_iff_reaches.mpr ⟨y,mem_singleton_self _,p⟩)
  · rintro c hc tc k hk kw ⟨u,l,q⟩ d hd i hi iw li b hb hB
    exact Witness.exclude hg hr hv hc tc hk kw l q hd hi iw li hb hB
  · intro p u hp hs huy link
    apply no_posterior_color_bridge hr hv hp hs huy
    intro P pp hP
    exact link P (fun c hc i hi iz j hj jz => (hP c hc i hi iz j hj jz).mp) pp
  · intro d
    apply hn
    simp only [W_1,Crit.HoldsSets]
    exact Or.inl (by simpa [Mut.graphSets,roleUnion,hr.treatment,hr.outcome] using d.symm)

/-- Shape 15 is necessary for arbitrary disjoint sets. Step one handles
the observational reduction. Otherwise the split is certified by the
witnesses, and the pruning takes place inside the final step. -/
theorem necessary : Formula.SetNecessary F H := by
  classical
  intro n G hg R t y hr hv
  by_cases hw : W_1.HoldsSets G R
  · exact necessary_when_W1 hg hr hw hv
  apply GraphCond.Pruned.base
  exact Or.inr (Or.inr (Or.inr (Or.inr
    (split_step hg hr hv (context_of_valid hg hr hv hw)))))

end IdTheory.Discovered.Shape15

example : IdTheory.Formula.SetNecessary IdTheory.Discovered.Shape15.F IdTheory.Discovered.Shape15.H :=
  IdTheory.Discovered.Shape15.necessary

example : IdTheory.Formula.SetNecessaryMixed IdTheory.Discovered.Shape15.F IdTheory.Discovered.Shape15.H :=
  IdTheory.Formula.SetNecessary.mixed IdTheory.Discovered.Shape15.necessary

#print axioms IdTheory.Discovered.Shape15.necessary
