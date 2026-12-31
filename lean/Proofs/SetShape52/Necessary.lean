import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetNecessity

namespace IdTheory.Discovered.Shape52

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b) (sum_{t} P(t | a, b) P(y | a, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 ∅) (.sum {0} (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2}))))))

/-- The criterion: ((({Y} ⊥ {T} | {A} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {} in G) ∨ ({A} ⊥ {Y} | {} in G)) ∧ (({A} ⊥ {B} | {} in G) ∨ ({T} ⊥ {B} | {A} in G))) ∨ (({T} ⊥ {A} | {B} in G) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [0] [3] [2])))) (.and (.dsep ⟨[], []⟩ [0] [2] [3]) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], [2]⟩ [2] [1] [0]))))))

/-- When a variable `C` may be removed, from A: ((({T} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({Y} ⊥ {C} | {T, A} in G)) ∨ (({B} ⊥ {C} | {A} in G) ∧ ({B} ⊥ {C} | {T, A} in G) ∧ ({T} ⊥ {C} | {A} in G)) ∨ (({B} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A} in G) ∧ ({T, Y} ⊥ {C} | {A} in G)) ∨ (({B} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A} in G) ∧ ({Y} ⊥ {C} | {T, A} in G))); from B: (({A} ⊥ {C} | {B} in G) ∨ ({T} ⊥ {C} | {A, B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2])) (.or (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.and (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.dsep ⟨[], []⟩ [0] [4] [2]))) (.or (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [0, 1] [4] [2]))) (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2]))))))), (.or (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [0] [4] [2, 3]))]

/-- A step to Σ_{a} P(a | t) P(y | a): (({A} ⊥ {B} | {} in G) ∨ ({T} ⊥ {B} | {A} in G)). -/
def W_1 : Crit 4 := (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [0] [3] [2]))

/-- Its criterion: ((({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {A} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G))). -/
def C_1 : Crit 3 := (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [2] [])) (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))))

/-- Its removals: (({T} ⊥ {B} | {A} in G) ∨ ({Y} ⊥ {B} | {A} in G)). -/
def D_1 : Fin 1 → Crit 4 := ![(.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [3] [2]))]

/-- A step to the effect: (({T} ⊥ {C} | {} in G) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({T} ⊥ {Y} | {A, C} in G[bar T]) ∧ ({T} ⊥ {A, C} | {B} in G)). -/
def W_2 : Crit 5 := (.and (.dsep ⟨[], []⟩ [0] [4] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], []⟩ [0] [1] [2, 4]) (.dsep ⟨[], []⟩ [0] [2, 4] [3]))))

/-- Its criterion: true. -/
def C_2 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_2 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2]] (C_1.pruned D_1))
    (GraphCond.via 0 W_2 ![[0], [1], [2], [3]] (C_2.pruned D_2)))) D
/-
We use the one-set result from SetShape14 and the binary front-door
argument from SetShape17, followed by the observational averaging lemmas
from the set sufficiency proof. All observational separations are used
via the proved Markov theorem.

After pruning, suppose T and Y are connected given A and T and A
are connected given B. The four configurations in conflict rule out
a component of ancestral families feeding T that touches both A and B.
The construction adapts the costs and family links of SetShape09.
It follows that T cannot reach A or B and that each variable of A
is needed to predict T given A.

At a sink treatment, isolating one denominator in the formula now
forces the resampled treatment probability to equal the observational
conditional. Apply this identity to subgraphs in which T reads only B.
Keeping all ancestors of A and B, and the inputs from the B side to T,
gives the separations in Tight.sources. A last remaining B variable
would then be removable.
-/
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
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


end Short
namespace Front
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines
noncomputable section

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


theorem dichotomy (hg : Acyclic G) (ty : t ≠ y) (ht : t ∉ Z) (hy : y ∉ Z)
    (g : Good G t y Z) :
    (DSep G {t} {y} Z ∧ DSep (under G {t}) {t} {y} ∅) ∨
    (DSep (under G {t}) {t} Z ∅ ∧ DSep (bar G {t}) {t} {y} Z) := by
  have hb : DSep (bar G {t}) {t} {y} Z := by
    let H := under (bar G {t}) Z
    have hs : H.Sub G := fun i => (underSub _ _ i).trans (barSub _ _ i)
    have sink : Sinks H Z := fun _ hi _ e => (mem_sdiff.mp e).2 hi
    exact restore Z Subset.rfl (rootSep (acyclic_subgraph hg hs) (by simp [under,bar])
      ty ht hy sink (subGood hs g))
  have hu := acyclic_subgraph hg (underSub G {t})
  rcases underCase hu ty ht hy (by simp [under]) (subGood (underSub _ _) g) with h|⟨h,e⟩
  · exact .inr ⟨constantCond hu ht h,hb⟩
  · exact .inl ⟨combine hg ty ht h hb,e⟩

end

end Front
open IdTheory.SetTools
-- Ancestral sets and moral separation, adapted from SetShape20.
section GraphFacts

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G H : Graph ι} {A X Y Z S : Finset ι} {i j : ι}

/- The two closures used in moralization stabilize after at most |ι| steps. -/
private lemma saturated (f : Finset ι → Finset ι) (hf : ∀ s, s ⊆ f s) (s : Finset ι) :
    f (f^[Fintype.card ι] s) ⊆ f^[Fintype.card ι] s := by
  have bound (k : ℕ) (hne : f (f^[k] s) ≠ f^[k] s) : k < (f (f^[k] s)).card := by
    induction k with
    | zero =>
      exact lt_of_le_of_lt (Nat.zero_le _) (card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hf _, Ne.symm hne⟩))
    | succ k ih =>
      rw [Function.iterate_succ_apply'] at hne ⊢
      have prev := ih (fun e => hne (by rw [e, e]))
      exact lt_of_le_of_lt prev (card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hf _, Ne.symm hne⟩))
  by_cases h : f (f^[Fintype.card ι] s) = f^[Fintype.card ι] s
  · exact h.subset
  · exact ((card_le_univ _).not_gt (bound _ h)).elim

private lemma seed (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S := by
  unfold ancestors
  generalize Fintype.card ι = k
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact fun _ hi => mem_union_left _ (ih hi)

private lemma parentAnc (hi : i ∈ ancestors G S) (hj : j ∈ G i) : j ∈ ancestors G S := by
  apply saturated (addParents G) (fun _ _ h => mem_union_left _ h) S
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

private lemma ancInd {P : ι → Prop} (start : ∀ i ∈ S, P i)
    (step : ∀ i j, P i → j ∈ G i → P j) : ∀ i ∈ ancestors G S, P i := by
  unfold ancestors
  generalize Fintype.card ι = k
  induction k with
  | zero => exact start
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro j hj
    rcases mem_union.mp hj with old | new
    · exact ih j old
    · obtain ⟨_, i, hi, hij⟩ := mem_filter.mp new
      exact step i j (ih i hi) hij

private lemma ancMono (hg : G.Sub H) (hs : X ⊆ Y) : ancestors G X ⊆ ancestors H Y :=
  fun _ hi => ancInd (G := G) (S := X) (P := fun i => i ∈ ancestors H Y)
    (fun _ h => seed H Y (hs h)) (fun i _ h e => parentAnc h (hg i e)) _ hi

omit [Fintype ι] in
private lemma cutSub (G : Graph ι) (X : Finset ι) : (bar G X).Sub G := by
  intro i
  unfold bar
  split <;> simp

private def reachSet (G : Graph ι) (A Z S : Finset ι) :=
  (addNeighbours G A Z)^[Fintype.card ι] S

private lemma reachStart (G : Graph ι) (A Z S : Finset ι) : S ⊆ reachSet G A Z S := by
  unfold reachSet
  generalize Fintype.card ι = k
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact fun _ hi => mem_union_left _ (ih hi)

private lemma reachStep (hi : i ∈ reachSet G A Z S) (hz : j ∉ Z) (e : moralAdj G A i j) :
    j ∈ reachSet G A Z S := by
  apply saturated (addNeighbours G A Z) (fun _ _ h => mem_union_left _ h) S
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hz, i, hi, e⟩)

private lemma reachInd {P : ι → Prop} (start : ∀ i ∈ S, P i)
    (step : ∀ i j, P i → j ∉ Z → moralAdj G A i j → P j) :
    ∀ i ∈ reachSet G A Z S, P i := by
  unfold reachSet
  generalize Fintype.card ι = k
  induction k with
  | zero => exact start
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro j hj
    rcases mem_union.mp hj with old | new
    · exact ih j old
    · obtain ⟨_, hz, i, hi, hij⟩ := mem_filter.mp new
      exact step i j (ih i hi) hz hij

private lemma dirShrink {U V W : Finset ι} (d : DSepDir G X Y Z) (hg : H.Sub G)
    (hu : U ⊆ X) (hv : V ⊆ Y) (hz : Z ⊆ W) (hw : W ⊆ X ∪ Y ∪ Z) :
    DSepDir H U V W := by
  have ha := ancMono hg (union_subset
    (show U ∪ V ⊆ X ∪ Y ∪ Z from fun k h =>
      mem_union_left _ ((mem_union.mp h).elim
        (fun e => mem_union_left _ (hu e)) (fun e => mem_union_right _ (hv e)))) hw)
  let R := reachSet G (ancestors G (X ∪ Y ∪ Z)) Z (X \ Z)
  apply disjoint_left.mpr
  intro k hk he
  have hr : k ∈ R := by
    refine reachInd (G := H) (A := ancestors H (U ∪ V ∪ W)) (Z := W)
      (S := U \ W) (P := fun l => l ∈ R) ?_ ?_ k hk
    · intro l hl
      obtain ⟨hl, hn⟩ := mem_sdiff.mp hl
      exact reachStart _ _ _ _ (mem_sdiff.mpr ⟨hu hl, fun h => hn (hz h)⟩)
    · rintro l m hl hm ⟨al, am, e⟩
      refine reachStep hl (fun h => hm (hz h)) ⟨ha al, ha am, ?_⟩
      rcases e with e | e | ⟨c, ac, p, q⟩
      · exact .inl (hg _ e)
      · exact .inr (.inl (hg _ e))
      · exact .inr (.inr ⟨c, ha ac, hg _ p, hg _ q⟩)
  obtain ⟨hy, hn⟩ := mem_sdiff.mp he
  exact disjoint_left.mp d hr (mem_sdiff.mpr ⟨hv hy, fun h => hn (hz h)⟩)

private lemma sepShrink {U V W : Finset ι} (d : DSep G X Y Z) (hg : H.Sub G)
    (hu : U ⊆ X) (hv : V ⊆ Y) (hz : Z ⊆ W) (hw : W ⊆ X ∪ Y ∪ Z) :
    DSep H U V W :=
  ⟨dirShrink d.1 hg hu hv hz hw,
    dirShrink d.2 hg hv hu hz (by rw [union_comm Y X]; exact hw)⟩

private lemma sepDelete (d : DSep G X Y Z) (hg : H.Sub G) : DSep H X Y Z :=
  sepShrink d hg Subset.rfl Subset.rfl Subset.rfl (fun _ h => mem_union_right _ h)
end GraphFacts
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

/- Conditional kernels and their averages. -/
private def p (X Y U : Finset ι) (z : ∀ i, V i) : ℝ :=
  cond (M.doJoint X z) Y U z

private lemma p_obs (Y U : Finset ι) (z : ∀ i, V i) :
    p M ∅ Y U z = cond M.joint Y U z := by rw [p, M.doJoint_empty]

private lemma pf (hx : Disjoint A X) (hy : Disjoint A Y) (hu : Disjoint A U) :
    Free A (p M X Y U) := by
  intro x z e
  unfold p
  rw [M.doJoint_congr X (x0' := x) fun i hi => e i (disjoint_left.mp hx.symm hi)]
  apply cond_congr
  exact fun i hi => e i (disjoint_left.mp (disjoint_union_right.mpr ⟨hy,hu⟩).symm hi)

private lemma chain (X T Y U : Finset ι) :
    p M X T U * p M X Y (T ∪ U) = p M X (T ∪ Y) U := by
  funext x
  simp only [Pi.mul_apply, p, cond]
  rw [div_mul_div_comm, mul_comm (marg _ U x),
    mul_div_mul_left _ _ (M.marg_doJoint_pos X (T ∪ U) x).ne',
    union_left_comm Y T, union_assoc]

private lemma sm_p (hx : Disjoint A X) (hy : Disjoint A Y) (hu : Disjoint A U) :
    sm A (p M X (A ∪ Y) U) = p M X Y U := by
  funext x
  have h := congrFun (sm_marg (disjoint_union_right.mpr ⟨hy,hu⟩) (M.doJoint X x)) x
  simp only [p, cond, union_assoc, sm] at h ⊢
  rw [← h, Finset.sum_div]
  refine sum_congr rfl fun z hz => ?_
  have e := (mem_filter.mp hz).2
  rw [M.doJoint_congr X (x0' := x) fun i hi => e i (disjoint_left.mp hx.symm hi),
    marg_congr _ U (z' := x) fun i hi => e i (disjoint_left.mp hu.symm hi)]

private lemma p_empty (X U : Finset ι) : p M X ∅ U = 1 := by
  funext z
  simp only [p, cond, empty_union, Pi.one_apply, div_self (M.marg_doJoint_pos X U z).ne']

private lemma sm_one (hx : Disjoint A X) (hu : Disjoint A U) :
    sm A (p M X A U) = 1 := by
  simpa only [union_empty, p_empty] using sm_p M hx (Y := ∅) (by simp) hu

private lemma total (hx : Disjoint A X) (hy : Disjoint A Y) (hu : Disjoint A U) :
    sm A (p M X A U * p M X Y (A ∪ U)) = p M X Y U := by
  rw [chain, sm_p M hx hy hu]

/-- Average f over A with observational weights P(A | U). -/
private def av (A U : Finset ι) (f : (∀ i, V i) → ℝ) := sm A (p M ∅ A U * f)

private lemma av_free (ha : Disjoint Z A) (hu : Disjoint Z U) (hf : Free Z f) :
    Free Z (av M A U f) :=
  ((pf M (by simp) ha hu).mul hf).sm ha

private lemma av_const (hu : Disjoint A U) (hf : Free A f) : av M A U f = f := by
  rw [av, mul_comm, sm_mul hf, sm_one M (by simp) hu, mul_one]

private lemma av_total (hy : Disjoint A Y) (hu : Disjoint A U) :
    av M A U (p M ∅ Y (A ∪ U)) = p M ∅ Y U :=
  total M (by simp) hy hu

private lemma av_mul (hf : Free A f) (U : Finset ι) (g : (∀ i, V i) → ℝ) :
    av M A U (f * g) = f * av M A U g := by
  rw [av, av, mul_left_comm, sm_mul hf]

private lemma av_split (hab : Disjoint A B) (hbu : Disjoint B U)
    (f : (∀ i, V i) → ℝ) :
    av M (A ∪ B) U f = av M A U (av M B (A ∪ U) f) := by
  unfold av
  rw [← sm_mul (pf M (by simp) hab.symm hbu), ← mul_assoc, chain, sm_union hab]

private lemma av_comm (hab : Disjoint A B) (hbu : Disjoint B U) (haz : Disjoint A Z)
    (f : (∀ i, V i) → ℝ) :
    av M A U (av M B Z f) = av M B Z (av M A U f) := by
  unfold av
  rw [← sm_mul (pf M (by simp) hab.symm hbu), ← sm_mul (pf M (by simp) hab haz),
    sm_comm hab, mul_left_comm]

omit [Fintype ι] in
private lemma du (h : Disjoint A B) (k : Disjoint A U) : Disjoint A (B ∪ U) :=
  disjoint_union_right.mpr ⟨h,k⟩

private structure Sep (T Y A B : Finset ι) : Prop where
  ty : Disjoint T Y
  ta : Disjoint T A
  tb : Disjoint T B
  ya : Disjoint Y A
  yb : Disjoint Y B
  ab : Disjoint A B

section Rules
variable (hG : Acyclic G)
include hG

private lemma obs (_hyz : Disjoint Y Z) (_hyu : Disjoint Y U) (_hzu : Disjoint Z U)
    (h : DSep G Y Z U) : p M ∅ Y (Z ∪ U) = p M ∅ Y U := by
  funext z
  simp only [p_obs]
  exact markov hG M h z

private lemma obs0 (hyz : Disjoint Y Z) (h : DSep G Y Z ∅) :
    p M ∅ Y Z = p M ∅ Y ∅ := by
  simpa only [union_empty] using obs M hG hyz (by simp) (by simp) h

omit hG in
private lemma tot0 (hy : Disjoint A Y) : av M A ∅ (p M ∅ Y A) = p M ∅ Y ∅ := by
  simpa only [union_empty] using av_total M hy (U := ∅) (by simp)

private lemma av_drop (hyz : Disjoint Y Z) (hyu : Disjoint Y U) (hzu : Disjoint Z U)
    (h : DSep G Y Z U) (f : (∀ i, V i) → ℝ) :
    av M Y (Z ∪ U) f = av M Y U f := by
  unfold av
  rw [obs M hG hyz hyu hzu h]

-- In either case, averaging the last factor removes S from its conditioning set.
private lemma average (hts : Disjoint T S) (hys : Disjoint Y S)
    (hta : Disjoint T A) (hya : Disjoint Y A) (hsa : Disjoint S A)
    (h : DSep G T S A ∨ DSep G Y S A) :
    av M S (T ∪ A) (p M ∅ Y (S ∪ A)) = p M ∅ Y A := by
  rcases h with h | h
  · rw [av_drop M hG hts.symm hsa hta h.symm, av_total M hys.symm hsa]
  · rw [obs M hG hys hya hsa h, av_const M (du hts.symm hsa)
      (pf M (by simp) hys.symm hsa)]

private def simple (T Y A : Finset ι) := av M A T (p M ∅ Y A)

-- First sum over B, so the coefficient of each copied treatment is explicit.
private def weight (T A B : Finset ι) := av M B ∅ (p M ∅ T (A ∪ B))

private def value (T Y A B : Finset ι) :=
  av M A T (av M B ∅ (av M T (A ∪ B) (p M ∅ Y (T ∪ A))))

omit hG in
private lemma eval_value (R : Fin 4 → Finset ι) (d : Sep (R 0) (R 1) (R 2) (R 3))
    (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = value M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, ← p_obs]
  unfold value av
  rw [← sm_mul (pf M (by simp) d.ab.symm d.tb.symm), ← sm_union d.ab]
  rfl

omit hG in
private lemma reweight (hbt : Disjoint B T) (hf : Free B f) (U : Finset ι) :
    av M B ∅ (av M T U f) = sm T (av M B ∅ (p M ∅ T U) * f) := by
  unfold av
  rw [← sm_mul (pf M (by simp) hbt.symm (by simp)), sm_comm hbt,
    ← mul_assoc, mul_comm _ f, sm_mul hf, mul_comm f]

omit hG in
private lemma weighted (d : Sep T Y A B) :
    value M T Y A B =
      av M A T (sm T (weight M T A B * p M ∅ Y (T ∪ A))) := by
  rw [value, reweight M d.tb.symm (pf M (by simp) d.yb.symm (du d.tb.symm d.ab.symm))]
  rfl

private lemma weight_cond (d : Sep T Y A B)
    (hs : DSep G A B ∅ ∨ DSep G T B A) :
    weight M T A B = p M ∅ T A := by
  unfold weight
  rcases hs with h | h
  · have e : av M B ∅ (p M ∅ T (A ∪ B)) = av M B A (p M ∅ T (A ∪ B)) := by
      unfold av
      rw [obs0 M hG d.ab.symm h.symm]
    rw [e, union_comm A B, av_total M d.tb.symm d.ab.symm]
  · rw [union_comm A B, obs M hG d.tb d.ta d.ab.symm h,
      av_const M (by simp) (pf M (by simp) d.tb.symm d.ab.symm)]

private lemma weight_marg (d : Sep T Y A B) (h : DSep G T A B) :
    weight M T A B = p M ∅ T ∅ := by
  rw [weight, obs M hG d.ta d.tb d.ab h, tot0 M d.tb.symm]

private lemma reduce_simple (d : Sep T Y A B) (hs : DSep G A B ∅ ∨ DSep G T B A) :
    value M T Y A B = simple M T Y A := by
  rw [weighted M d, weight_cond M hG d hs, total M (by simp) d.ty d.ta]
  rfl

private lemma inner_indep (d : Sep T Y A B) (h : DSep G Y T A) :
    value M T Y A B = simple M T Y A := by
  rw [value, obs M hG d.ty.symm d.ya d.ta h,
    av_const M (du d.ta d.tb) (pf M (by simp) d.ty d.ta),
    av_const M (by simp) (pf M (by simp) d.yb.symm d.ab.symm)]
  rfl
-- Removing S from B changes only the coefficient of the copied treatment.
private lemma removeB (d : Sep T Y A B) (hst : Disjoint S T)
    (hsy : Disjoint S Y) (hsa : Disjoint S A) (hsb : Disjoint S B)
    (h : DSep G A S B ∨ DSep G T S (A ∪ B)) :
    value M T Y A (B ∪ S) = value M T Y A B := by
  have hw : weight M T A (B ∪ S) = weight M T A B := by
    have e : A ∪ (B ∪ S) = S ∪ (A ∪ B) := by ac_rfl
    rw [weight, weight, e, av_split M hsb.symm (by simp), union_empty]
    rcases h with h | h
    · rw [← av_drop M hG hsa hsb d.ab h.symm,
        av_total M hst (du hsa hsb)]
    · rw [obs M hG hst.symm (du d.ta d.tb) (du hsa hsb) h,
        av_const M hsb (pf M (by simp) hst (du hsa hsb))]
  have d' : Sep T Y A (B ∪ S) :=
    ⟨d.ty, d.ta, du d.tb hst.symm, d.ya, du d.yb hsy.symm, du d.ab hsa.symm⟩
  rw [weighted M d', weighted M d, hw]

-- If the treatment conditional ignores S, its sum can be moved outside
-- the S average once the outer treatment has been removed from that weight.
private lemma removeA_ignore (d : Sep T Y A B) (hst : Disjoint S T)
    (hsy : Disjoint S Y) (hsa : Disjoint S A) (hsb : Disjoint S B)
    (h : DSep G T S (A ∪ B)) (k : DSep G T S A ∨ DSep G Y S (T ∪ A)) :
    av M S (A ∪ T) (av M T (S ∪ (A ∪ B)) (p M ∅ Y (S ∪ (T ∪ A)))) =
      av M T (A ∪ B) (p M ∅ Y (T ∪ A)) := by
  rw [av_drop M hG hst.symm (du d.ta d.tb) (du hsa hsb) h, union_comm A T]
  rcases k with k | k
  · have e := av_drop M hG hst hsa d.ta k.symm
    rw [e, av_comm M hst d.ta (du hsa hsb), ← e,
      av_total M hsy (du hst hsa)]
  · rw [obs M hG hsy.symm (du d.ty.symm d.ya) (du hst hsa) k,
      av_const M (du hst hsa) (av_free M hst (du hsa hsb)
        (pf M (by simp) hsy (du hst hsa)))]

-- Otherwise combine the S and copied-treatment weights into a single
-- joint conditional given A,B, then factor it in the opposite order.
private lemma removeA_chain (d : Sep T Y A B) (hst : Disjoint S T)
    (hsy : Disjoint S Y) (hsa : Disjoint S A) (hsb : Disjoint S B)
    (hb : DSep G B S A) (ht : DSep G T S A)
    (k : DSep G B S (T ∪ A) ∨ DSep G Y S (T ∪ A)) :
    av M S (A ∪ T) (av M T (S ∪ (A ∪ B)) (p M ∅ Y (S ∪ (T ∪ A)))) =
      av M T (A ∪ B) (p M ∅ Y (T ∪ A)) := by
  have changeWeight (f : (∀ i, V i) → ℝ) : av M S (A ∪ T) f = av M S (A ∪ B) f := by
    rw [union_comm A T, union_comm A B, av_drop M hG hst hsa d.ta ht.symm,
      av_drop M hG hsb hsa d.ab.symm hb.symm]
  have e : T ∪ (A ∪ B) = B ∪ (T ∪ A) := by ac_rfl
  rw [changeWeight, ← av_split M hst (du d.ta d.tb), union_comm S T,
    av_split M hst.symm (du hsa hsb), e,
    average M hG hsb.symm hsy.symm (du d.tb.symm d.ab.symm)
      (du d.ty.symm d.ya) (du hst hsa) k]

private lemma removeA (d : Sep T Y A B) (hst : Disjoint S T)
    (hsy : Disjoint S Y) (hsa : Disjoint S A) (hsb : Disjoint S B)
    (h : (DSep G T S A ∧ DSep G T S (A ∪ B)) ∨
         (DSep G T S (A ∪ B) ∧ DSep G Y S (T ∪ A)) ∨
         (DSep G B S A ∧ DSep G B S (T ∪ A) ∧ DSep G T S A) ∨
         (DSep G B S A ∧ DSep G T S A ∧ DSep G (T ∪ Y) S A) ∨
         (DSep G B S A ∧ DSep G T S A ∧ DSep G Y S (T ∪ A))) :
    value M T Y (A ∪ S) B = value M T Y A B := by
  have e : (A ∪ S) ∪ B = S ∪ (A ∪ B) := by ac_rfl
  rw [value, value, av_split M hsa.symm hst, av_comm M hsb (du d.ab.symm d.tb.symm)
    (disjoint_empty_right _), e, show T ∪ (A ∪ S) = S ∪ (T ∪ A) by ac_rfl]
  apply congrArg (av M A T)
  apply congrArg (av M B ∅)
  rcases h with ⟨ht, h⟩ | ⟨h, hy⟩ | ⟨hb, h, ht⟩ | ⟨hb, ht, h⟩ | ⟨hb, ht, h⟩
  · exact removeA_ignore M hG d hst hsy hsa hsb h (.inl ht)
  · exact removeA_ignore M hG d hst hsy hsa hsb h (.inr hy)
  · exact removeA_chain M hG d hst hsy hsa hsb hb ht (.inl h)
  · have hy : DSep G Y S (T ∪ A) := by
      apply sepShrink h (fun _ => Subset.rfl) subset_union_right Subset.rfl subset_union_right
      exact union_subset_union (Subset.trans subset_union_left subset_union_left) Subset.rfl
    exact removeA_chain M hG d hst hsy hsa hsb hb ht (.inr hy)
  · exact removeA_chain M hG d hst hsy hsa hsb hb ht (.inr h)

end Rules

end

section Bindings
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (hG : Acyclic G)

private theorem binding_remove {k : ℕ} {R : Fin (k + 2) → Finset (Fin n)}
    (hR : Binding R t y) (i : Fin k) (v : Fin n) :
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

private lemma separate {R : Fin 4 → Finset (Fin n)} (hb : Binding R t y) :
    Sep (R 0) (R 1) (R 2) (R 3) :=
  ⟨hb.disjoint 0 1 (by decide), hb.disjoint 0 2 (by decide), hb.disjoint 0 3 (by decide),
    hb.disjoint 1 2 (by decide), hb.disjoint 1 3 (by decide), hb.disjoint 2 3 (by decide)⟩

include hG
private lemma remove_value (hr : Binding R t y) {i : Fin 2} {v : Fin n}
    (hv : v ∈ R i.succ.succ) (hd : (D i).HoldsSets G (isolateRole R i v)) :
    value M (R 0) (R 1) (R 2) (R 3) =
      value M (remove R i v 0) (remove R i v 1) (remove R i v 2) (remove R i v 3) := by
  have hw (j : Fin 4) : Disjoint {v} (remove R i v j) := by
    by_cases hj : j = i.succ.succ
    · subst j
      rw [remove, Function.update_self]
      exact disjoint_sdiff
    rw [remove, Function.update_of_ne hj]
    exact Finset.disjoint_of_subset_left (singleton_subset_iff.mpr hv)
      (hr.disjoint _ _ (Ne.symm hj))
  have d := separate (binding_remove hr i v)
  have hu : remove R i v i.succ.succ ∪ {v} = R i.succ.succ := by
    rw [union_comm, remove, Function.update_self, union_sdiff_of_subset (singleton_subset_iff.mpr hv)]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · simp only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at hd
    have e := removeA M hG d (hw 0) (hw 1) (hw 2) (hw 3) hd
    change remove R 0 v 2 ∪ {v} = R 2 at hu
    rw [hu] at e
    exact e
  · simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets,
      Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
      biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hd
    have e := removeB M hG d (hw 0) (hw 1) (hw 2) (hw 3) hd
    change remove R 1 v 3 ∪ {v} = R 3 at hu
    rw [hu] at e
    exact e

end Bindings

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

section Sets

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)}

private theorem joint_pos (M : Model G (fun i => Fin (card i)))
    (x : ∀ j, Fin (card j)) : 0 < M.joint x :=
  prod_pos (fun i _ => M.pos i x (x i))

private theorem positive_margin (M : Model G (fun i => Fin (card i)))
    (S : Finset (Fin n)) (x : ∀ j, Fin (card j)) : 0 < marg M.joint S x :=
  marg_pos (fun w => (joint_pos M w).le) S (joint_pos M x)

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

section Obstacles
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B S : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}


private noncomputable def score (P : (∀ i, Fin (card i)) → ℝ) (t y : Fin n)
    (A B : Finset (Fin n)) (x : ∀ i, Fin (card i)) :=
  ∑ z ∈ off (A ∪ B) x, cond P A {t} z * (cond P B ∅ z *
    ∑ w ∈ off {t} z, cond P {t} (A ∪ B) w * cond P {y} (insert t A) w)

private def Works (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) :=
  ∀ (card : Fin n → ℕ) (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)),
    score M.joint t y A B x = M.effect t y x

private theorem Works.sub (h : Works G t y A B) {J : Graph (Fin n)} (s : J.Sub G) :
    Works J t y A B := fun c M x => h c (M.lift s) x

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

private theorem outside {a b : Fin n} (hb : b ∉ S) (h : Reach (under G S) a b) : a ∉ S := by
  rcases h.cases_head with rfl|⟨_,e,_⟩
  · exact hb
  · exact (mem_sdiff.mp e).2

-- A final input has a positive-length path to y with no internal node in S.
private def Last (G : Graph (Fin n)) (S : Finset (Fin n)) (y a : Fin n) :=
  ∃ i, a ∈ G i ∧ Reach (under G S) i y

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

private theorem sub_under (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ hi => (mem_sdiff.mp hi).1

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


private theorem works (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    Works G t y (R 2) (R 3) := by
  intro card M x
  rw [← hv card M x]
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    hr.treatment, hr.outcome, singleton_union, SetFormula.eval_sum,
    SetFormula.eval_mul, SetFormula.eval_prob]
  rfl

end Obstacles

section
variable {n : ℕ} {G : Graph (Fin n)}
    {t y a b u c p v : Fin n} {A B S Z : Finset (Fin n)}
-- Assign an integer cost to each local table entry. At small positive e
-- the probability of a configuration is comparable to e raised to its cost.
private abbrev State (n : ℕ) := Fin n → Fin 6
private abbrev Fee (n : ℕ) := Fin n → State n → Fin 6 → ℕ
private def totalFee (f : Fee n) (x : State n) := ∑ i, f i x (x i)

-- A minimizer for the conditioning event also realizes the specified
-- values of X. Thus the conditional has a positive lower bound independent
-- of e, even if the conditioning event has vanishing probability.
private def Best (f : Fee n) (X Z : Finset (Fin n)) (z : State n) :=
  ∃ w : State n, (∀ i ∈ X ∪ Z, w i = z i) ∧ ∀ x, (∀ i ∈ Z, x i = z i) → totalFee f w ≤ totalFee f x

private theorem cost_test (hv : Works G t y A B) (f : Fee n)
    (hloc : ∀ i x x', (∀ j ∈ G i, x j = x' j) → f i x = f i x')
    (hd : ∀ i x, f i x 0 = 0)
    (z : State n) (ha : Best f A {t} z) (hb : Best f B ∅ z)
    (w : State n) (hw : w ∈ off {t} z) (ht : Best f {t} (A ∪ B) w)
    (hy : Best f {y} (insert t A) w)
    (bad : ∀ x, x t = z t → x y = z y → (∀ i, i ≠ t → f i x (x i) = 0) → False) :
    False := by
  classical
  let N : ℝ := Fintype.card (State n)
  let L : ℝ := (1/6 : ℝ)^n
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hl : 0 < L := pow_pos (by norm_num) _
  let b := L / N
  have bp : 0 < b := div_pos hl hn
  let e := min 1 ((b * (b * (b * b))) / N / 2)
  have ep : 0 < e := lt_min zero_lt_one (half_pos (div_pos
    (mul_pos bp (mul_pos bp (mul_pos bp bp))) hn))
  have es : e ≤ 1 := min_le_left _ _
  have small : N*e < b*(b*(b*b)) := by
    rw [mul_comm, ← lt_div_iff₀ hn]
    exact (min_le_right _ _).trans_lt (half_lt_self (div_pos (mul_pos bp (mul_pos bp (mul_pos bp bp))) hn))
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
  have lower (x) : e ^ totalFee f x * L ≤ M.joint x := by
    rw [show L = ∏ _i : Fin n, (1/6 : ℝ) by simp [L],totalFee,← prod_pow_eq_pow_sum,
      ← prod_mul_distrib]
    refine prod_le_prod₀ (fun _ _ => mul_nonneg (pow_nonneg ep.le _) (by norm_num)) ?_
    intro i _
    rw [← mul_div_assoc,mul_one]
    exact div_le_div₀ (pow_nonneg ep.le _) le_rfl (dp i x) (dhi i x)
  have up (z : State n) (P : State n → ℝ) (S : Finset (Fin n)) (c : ℝ) (cp : 0 ≤ c)
      (h : ∀ w, (∀ i ∈ S, w i = z i) → P w ≤ c) : marg P S z ≤ N * c := by
    rw [marg_eq_agree]
    calc
      _ ≤ ∑ _w ∈ agree S z, c := sum_le_sum fun w hw => h w (mem_agree.mp hw)
      _ ≤ ∑ _w : State n, c := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => cp)
      _ = _ := by simp [N]
  have lo {z : State n} (X Z : Finset (Fin n)) (h : Best f X Z z) : b ≤ cond M.joint X Z z := by
    obtain ⟨w,hw,mn⟩ := h
    have hu : marg M.joint Z z ≤ N * e ^ totalFee f w := by
      apply up z _ _ _ (pow_nonneg ep.le _)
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
    apply up z _ _ _ ep.le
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

  have hs (z : State n) : 0 ≤ ∑ v ∈ off {t} z,
      cond M.joint {t} (A ∪ B) v * cond M.joint {y} (insert t A) v :=
    sum_nonneg fun v _ => mul_nonneg (nn _ _ v) (nn _ _ v)
  have h := single_le_sum (s := off (A ∪ B) z) (f := fun z =>
      cond M.joint A {t} z * (cond M.joint B ∅ z * ∑ v ∈ off {t} z,
        cond M.joint {t} (A ∪ B) v * cond M.joint {y} (insert t A) v))
    (fun z _ => mul_nonneg (nn _ _ z) (mul_nonneg (nn _ _ z) (hs z)))
    (show z ∈ _ by simp [off])
  have k := single_le_sum (s := off {t} z) (f := fun v =>
      cond M.joint {t} (A ∪ B) v * cond M.joint {y} (insert t A) v)
    (fun v _ => mul_nonneg (nn _ _ v) (nn _ _ v)) hw
  exact (not_le_of_gt small) ((mul_le_mul (lo _ _ ha)
    (mul_le_mul (lo _ _ hb) ((mul_le_mul (lo _ _ ht) (lo _ _ hy) bp.le (nn _ _ w)).trans k)
      (mul_nonneg bp.le bp.le) (nn _ _ z))
    (mul_nonneg bp.le (mul_nonneg bp.le bp.le)) (nn _ _ z)).trans (h.trans u))

-- A collection of cost-zero rows forces choices throughout ancestral families.
private def Fits (G : Graph (Fin n)) (i : Fin n) (x w : State n) :=
  ∀ j ∈ insert i (G i), x j = w j

private theorem linkedChoice {x : State n} {Q : Fin n → Prop} {P : Fin 6 → Prop}
    (h : ∀ i ∈ ancestors G S, ∀ j ∈ insert i (G i), j ∉ S → (Q i ↔ P (x j)))
    (l : Link G S p c) (q : Q p) : Q c := by
  apply l Q _ q
  intro i hi j hj nj
  exact (h _ (ancestors_parent_closed _ _ hi hj) j (mem_insert_self _ _) nj).trans
    (h i hi j (mem_insert_of_mem hj) nj).symm

private theorem nonzeroAnc {x : State n}
    (init : ∀ i ∈ S, x i ≠ 0)
    (step : ∀ i, x i ≠ 0 → ∀ j ∈ G i, x j ≠ 0) :
    ∀ i ∈ ancestors G S, x i ≠ 0 :=
  back_prop G S _ init step

private theorem fourRows (hv : Works G t y A B)
    (z w wa wb wd we : State n) (hw : w ∈ off {t} z)
    (h₁ : ∀ i ∈ A ∪ {t}, wa i = z i) (h₂ : ∀ i ∈ B, wb i = z i)
    (h₃ : ∀ i ∈ insert t (A ∪ B), wd i = w i)
    (h₄ : ∀ i ∈ insert y (insert t A), we i = w i)
    (okD okE : Fin n → Prop)
    (badD : (∀ i, okD i) ∨ ∃ k, ∀ i, i ≠ k → okD i)
    (badE : (∀ i, okE i) ∨ ∃ k, ∀ i, i ≠ k → okE i)
    (fail : ∀ (x : State n) (H : Fin n → Prop),
      (∀ i, H i → x i ≠ 0 →
        Fits G i x wa ∨ Fits G i x wb ∨ (okD i ∧ Fits G i x wd) ∨ (okE i ∧ Fits G i x we)) →
      ((∀ i, H i) → (∀ i ∈ A ∪ B, x i = w i) → ∀ i, okD i) ∧
      ((∀ i, H i) → (∀ i ∈ insert t A, x i = w i) → ∀ i, okE i) ∧
      ((∀ i, i ≠ t → H i) → x t = z t → x y = z y → False)) : False := by
  classical
  let matchRow (i : Fin n) (x r : State n) (v : Fin 6) :=
    v = r i ∧ ∀ j ∈ G i, x j = r j
  let good (i : Fin n) (x : State n) (v : Fin 6) :=
    v = 0 ∨ matchRow i x wa v ∨ matchRow i x wb v ∨
      (okD i ∧ matchRow i x wd v) ∨ (okE i ∧ matchRow i x we v)
  let f : Fee n := fun i x v => if good i x v then 0 else 1
  have loc (i) (x x' : State n) (h : ∀ j ∈ G i, x j = x' j) : f i x = f i x' := by
    funext v
    have e (r : State n) : matchRow i x r v = matchRow i x' r v := by
      unfold matchRow
      congr 1
      exact propext (forall₂_congr fun j hj => by rw [h j hj])
    simp only [f,good,e]
  have zr (i x) : f i x (x i) = 0 ↔ good i x (x i) := by simp [f]
  have res (x : State n) := fail x (fun i => f i x (x i) = 0) (by
    intro i h ne
    have e (r) : matchRow i x r (x i) → Fits G i x r := by
      intro m j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact m.1
      exact m.2 _ hj
    exact (((zr i x).mp h).resolve_left ne).imp (e _) (Or.imp (e _)
      (Or.imp (And.imp_right (e _)) (And.imp_right (e _)))))
  have low (r x : State n) (Q : Fin n → Prop) (h : (∀ i, Q i) ∨ ∃ k, ∀ i, i ≠ k → Q i)
      (g : ∀ i, Q i → good i r (r i))
      (e : (∀ i, f i x (x i) = 0) → ∀ i, Q i) : totalFee f r ≤ totalFee f x := by
    by_cases a : ∀ i, Q i
    · have h0 : totalFee f r = 0 := sum_eq_zero fun i _ => (zr _ _).mpr (g i (a i))
      exact h0 ▸ Nat.zero_le _
    obtain ⟨k,hk⟩ := h.resolve_left a
    have l : totalFee f r = f k r (r k) :=
      sum_eq_single_of_mem k (mem_univ _) fun i _ ne => (zr _ _).mpr (g i (hk i ne))
    obtain ⟨j,hj⟩ := not_forall.mp (mt e a)
    rw [l]
    apply le_trans _ (single_le_sum (s := univ) (f := fun j => f j x (x j))
      (fun _ _ => Nat.zero_le _) (mem_univ j))
    have : f k r (r k) ≤ 1 := by unfold f; split <;> decide
    omega
  apply cost_test hv f loc (fun i x => ite_eq_left (Or.inl rfl : good i x 0)) z
    ⟨wa,h₁,fun x _ => low wa x (fun _ => True) (.inl fun _ => trivial)
      (fun _ _ => .inr (.inl ⟨rfl,fun _ _ => rfl⟩)) (fun _ _ => trivial)⟩
    ⟨wb,by simpa using h₂,fun x _ => low wb x (fun _ => True) (.inl fun _ => trivial)
      (fun _ _ => .inr (.inr (.inl ⟨rfl,fun _ _ => rfl⟩))) (fun _ _ => trivial)⟩ w hw
    ⟨wd,by simpa only [singleton_union] using h₃,fun x h => low wd x okD badD
      (fun _ hi => .inr (.inr (.inr (.inl ⟨hi,rfl,fun _ _ => rfl⟩)))) (fun eq => (res x).1 eq h)⟩
    ⟨we,by simpa only [singleton_union] using h₄,fun x h => low we x okE badE
      (fun _ hi => .inr (.inr (.inr (.inr ⟨hi,rfl,fun _ _ => rfl⟩)))) (fun eq => (res x).2.1 eq h)⟩
  exact fun x h k g => (res x).2.2 g h k
end

section
variable {n : ℕ} {G : Graph (Fin n)} {t y a b u c p v : Fin n} {A B S Z : Finset (Fin n)}

-- Two zero-cost configurations realize A and B separately. A third
-- realizes the copied treatment given both sets, and a fourth the outcome
-- given the copy and A. Each of the latter two may pay a single unit.
private theorem conflict (hv : Works G t y A B) (ty : t ≠ y) (ts : t ∉ A ∪ B)
    (ys : y ∉ A ∪ B) (ab : Disjoint A B)
    (path : Reach (under G A) u y)
    (caseH : u ≠ t →
      Live G (A ∪ B) t p ∧ a ∈ A ∧ b ∈ B ∧
      Touch G (A ∪ B) p a ∧ Touch G (A ∪ B) p b ∧
      Link G (A ∪ B) p c ∧ Link G (insert t A) u c ∧
      c ∈ ancestors G (insert t A) ∧
      (t ∈ insert c (G c) ∨ Reach (under G (A ∪ B)) c t)) : False := by
  classical
  let S := A ∪ B
  let Z := insert t A
  have ta : t ∉ A := fun h => ts (mem_union_left _ h)
  have tb : t ∉ B := fun h => ts (mem_union_right _ h)
  have ya : y ∉ A := fun h => ys (mem_union_left _ h)
  have yb : y ∉ B := fun h => ys (mem_union_right _ h)
  let wa : State n := fun i => if i ∈ B then 5 else 1
  let wb : State n := fun i => if i ∈ B then 1 else 2
  let wd : State n := fun i => if i ∈ S then 1 else 3
  let we : State n := fun i => if i ∈ A then 1 else if i = t then 3 else 4
  let z : State n := fun i => if i = y then 4 else 1
  let w : State n := fun i => if i = t then 3 else z i
  have wz (i) (hi : i ∈ S) : w i = 1 := by
    simp [w,z,ne_of_mem_of_not_mem hi ts,ne_of_mem_of_not_mem hi ys]
  have wt : w t = 3 := by simp [w]
  have zt : z t = 1 := by simp [z,ty]
  have zy : z y = 4 := by simp [z]
  let ok (j i : Fin n) := u = t ∨ i ≠ j
  refine fourRows hv z w wa wb wd we  (by
    simp only [off, mem_filter, mem_univ, true_and,mem_singleton]; intro i hi; simp [w,hi]) ?_ ?_ ?_ ?_ (ok c) (ok u)
    (.inr ⟨c,fun _ h => .inr h⟩) (.inr ⟨u,fun _ h => .inr h⟩) ?_
  ·
    intro i hi
    rcases mem_union.mp hi with h|h
    · simp [wa,z,disjoint_left.mp ab h,ne_of_mem_of_not_mem h ya]
    · rw [mem_singleton.mp h,zt]; exact ite_eq_right tb
  ·
    intro i hi
    simp [wb,z,hi,ne_of_mem_of_not_mem hi yb]
  ·
    intro i hi
    rcases mem_insert.mp hi with rfl|h
    · rw [wt]; exact ite_eq_right ts
    · rw [wz i h]; exact ite_eq_left h
  ·
    intro i hi
    rcases mem_insert.mp hi with rfl|h
    · simp [we,w,zy,ya,Ne.symm ty]
    rcases mem_insert.mp h with rfl|h
    · simp [we,wt,ta]
    · rw [wz i (mem_union_left _ h)]; exact ite_eq_left h
  intro x H rows
  let FA (i) := Fits G i x wa
  let FB (i) := Fits G i x wb
  let FD (i) := ok c i ∧ Fits G i x wd
  let FE (i) := ok u i ∧ Fits G i x we
  have nonzero (h : ∀ i, H i) (K : Finset (Fin n)) (init : ∀ i ∈ K, x i ≠ 0) :=
    nonzeroAnc (G := G) init (by
      intro i ne j hj
      have e : j ∈ insert i (G i) := mem_insert_of_mem hj
      rcases rows i (h i) ne with r|r|r|r
      · rw [r j e]; unfold wa; split <;> decide
      · rw [r j e]; unfold wb; split <;> decide
      · rw [r.2 j e]; unfold wd; split <;> decide
      · rw [r.2 j e]; unfold we; split_ifs <;> decide)
  have cols (i j) (e : j ∈ insert i (G i)) (nj : j ∉ S) :
      (FA i → x j = 1) ∧ (FB i → x j = 2) ∧ (FD i → x j = 3) ∧
        (FE i → x j = 3 ∨ x j = 4) := by
    have nb : j ∉ B := fun h => nj (mem_union_right _ h)
    have na : j ∉ A := fun h => nj (mem_union_left _ h)
    refine ⟨fun h => (h j e).trans (ite_eq_right nb),fun h => (h j e).trans (ite_eq_right nb),
      fun h => (h.2 j e).trans (ite_eq_right nj),fun h => ?_⟩
    rw [h.2 j e]; simp [we,na]; exact em _
  -- In the ancestors of Z the fourth choice is recognizable outside Z.
  have fourth (h : ∀ i, H i) (nz : ∀ i ∈ ancestors G Z, x i ≠ 0)
      (i) (hi : i ∈ ancestors G Z) (j) (e : j ∈ insert i (G i)) (nj : j ∉ Z) :
      FE i ↔ x j = 4 := by
    have na : j ∉ A := fun g => nj (mem_insert_of_mem g)
    have nt : j ≠ t := by rintro rfl; exact nj (mem_insert_self _ _)
    refine ⟨fun g => by rw [g.2 j e]; simp [we,na,nt],fun eq => ?_⟩
    rcases rows i (h i) (nz i hi) with r|r|r|r
    · rw [r j e] at eq; unfold wa at eq; split at eq <;> contradiction
    · rw [r j e] at eq; unfold wb at eq; split at eq <;> contradiction
    · rw [r.2 j e] at eq; unfold wd at eq; split at eq <;> contradiction
    exact r
  have block (ut : u ≠ t) (h : ∀ i, H i) (nz : ∀ i ∈ ancestors G Z, x i ≠ 0)
      (l : Link G Z u c) (f : FE c) : False := by
    have g := linkedChoice (Q := FE) (P := fun v => v = 4) (fourth h nz) l.symm f
    exact (g.1.resolve_left ut) rfl
  refine ⟨?_,?_,?_⟩
  · intro h hx k
    by_cases ut : u = t
    · exact .inl ut
    obtain ⟨live,ha,hb,⟨d,ld,ed⟩,⟨f,lf,ef⟩,lc,lu,_,_⟩ := caseH ut
    have nz := nonzero h S (fun i hi => by rw [hx i hi,wz i hi]; decide)
    have any (i) (hi : i ∈ ancestors G S) : FA i ∨ FB i ∨ FD i ∨ FE i :=
      rows i (h i) (nz i hi)
    have col (i) (hi : i ∈ ancestors G S) (j) (e : j ∈ insert i (G i)) (nj : j ∉ S) :
        (FA i ↔ x j = 1) ∧ (FB i ↔ x j = 2) := by
      obtain ⟨e1,e2,e3,e4⟩ := cols i j e nj
      rcases any i hi with r|r|r|r
      · have := e1 r; exact ⟨iff_of_true r this, ⟨e2,by omega⟩⟩
      · have := e2 r; exact ⟨⟨e1,by omega⟩,iff_of_true r this⟩
      · have := e3 r; exact ⟨⟨e1,by omega⟩,⟨e2,by omega⟩⟩
      · have := e4 r; exact ⟨⟨e1,by omega⟩,⟨e2,by omega⟩⟩
    exfalso
    rcases any c (lc.mem live.1) with r|r|r|r
    · have g := linkedChoice (Q := FA) (P := fun v => v = 1)
        (fun i hi j e nj => (col i hi j e nj).1) (show Link G S c f from
          fun P hh => (lf P hh) ∘ (lc.symm P hh)) r
      have hh := g b ef
      rw [hx b (mem_union_right _ hb),wz b (mem_union_right _ hb)] at hh
      simp [wa,hb] at hh
    · have g := linkedChoice (Q := FB) (P := fun v => v = 2)
        (fun i hi j e nj => (col i hi j e nj).2) (show Link G S c d from
          fun P hh => (ld P hh) ∘ (lc.symm P hh)) r
      have hh := g a ed
      rw [hx a (mem_union_left _ ha),wz a (mem_union_left _ ha)] at hh
      simp [wb,disjoint_left.mp ab ha] at hh
    · exact (r.1.resolve_left ut) rfl
    by_cases ht : t ∈ ancestors G S
    · apply block ut h _ lu r
      apply back_prop
      · intro i hi
        rcases mem_insert.mp hi with rfl|hi
        · exact nz _ ht
        exact nz _ (seed_mem_ancestors _ _ (mem_union_left _ hi))
      · intro i hi j hj
        exact nonzero h {i} (by simpa) j
          (ancestors_parent_closed _ _ (seed_mem_ancestors _ _ (mem_singleton_self _)) hj)
    have col4 (i) (hi : i ∈ ancestors G S) (j) (e : j ∈ insert i (G i)) (nj : j ∉ S) :
        FE i ↔ x j = 4 := by
      have nt : j ≠ t := ne_of_mem_of_not_mem
        ((insert_subset hi (fun _ hp => ancestors_parent_closed G _ hi hp)) e) ht
      have na : j ∉ A := fun hh => nj (mem_union_left _ hh)
      obtain ⟨e1,e2,e3,_⟩ := cols i j e nj
      refine ⟨fun g => by rw [g.2 j e]; simp [we,nt,na],fun eq => ?_⟩
      rcases any _ hi with g|g|g|g
      · have := e1 g; omega
      · have := e2 g; omega
      · have := e3 g; omega
      exact g
    have g := linkedChoice (Q := FE) (P := fun v => v = 4) col4
      (show Link G S c f from fun P hh => (lf P hh) ∘ (lc.symm P hh)) r
    have hh := g.2 b ef
    rw [hx b (mem_union_right _ hb),wz b (mem_union_right _ hb)] at hh
    simp [we,disjoint_right.mp ab hb,ne_of_mem_of_not_mem hb tb] at hh
  · intro h hx k
    by_cases ut : u = t
    · exact .inl ut
    obtain ⟨_,_,_,_,_,_,lu,hc,ec⟩ := caseH ut
    have nz := nonzero h Z (by
      intro i hi; rw [hx i hi]
      rcases mem_insert.mp hi with rfl|hi
      · rw [wt]; decide
      · rw [wz i (mem_union_left _ hi)]; decide)
    exfalso
    have seen : ∃ j ∈ insert c (G c), j ∉ B ∧ (x j = 3 ∨ x j = 4) := by
      have tt := (hx t (mem_insert_self _ _)).trans wt
      rcases ec with ec|ec
      · exact ⟨t,ec,tb,.inl tt⟩
      have tagged : ∀ i ∈ ancestors (under G S) {t}, i ∉ B ∧ (x i = 3 ∨ x i = 4) := by
        apply back_prop
        · intro i hi; rw [mem_singleton.mp hi]; exact ⟨tb,.inl tt⟩
        intro i hi j hj
        obtain ⟨e,ns⟩ := mem_sdiff.mp hj
        refine ⟨fun hh => ns (mem_union_right _ hh),?_⟩
        obtain ⟨_,_,g3,g4⟩ := cols i j (mem_insert_of_mem e) ns
        have self := mem_insert_self i (G i)
        rcases rows i (h i) (by rcases hi.2 with v|v <;> rw [v] <;> decide) with r|r|r|r
        · have g := r i self; simp [wa,hi.1] at g; rcases hi.2 with v|v <;> omega
        · have g := r i self; simp [wb,hi.1] at g; rcases hi.2 with v|v <;> omega
        · exact .inl (g3 r)
        · exact g4 r
      exact ⟨c,mem_insert_self _ _,tagged c ((mem_ancestors_singleton_iff _ _ _).mpr ec)⟩
    obtain ⟨j,ej,nj,xj⟩ := seen
    rcases rows c (h c) (nz c hc) with r|r|r|r
    · have g := r j ej; simp [wa,nj] at g; omega
    · have g := r j ej; simp [wb,nj] at g; omega
    · exact (r.1.resolve_left ut) rfl
    exact block ut h nz lu r
  · intro h xt xy
    have tag (i) (hi : x i = 4) : FE i := by
      have it : i ≠ t := by rintro rfl; rw [xt,zt] at hi; contradiction
      rcases rows i (h i it) (by rw [hi]; decide) with r|r|r|r
      · rw [r _ (mem_insert_self _ _)] at hi; unfold wa at hi; split at hi <;> contradiction
      · rw [r _ (mem_insert_self _ _)] at hi; unfold wb at hi; split at hi <;> contradiction
      · rw [r.2 _ (mem_insert_self _ _)] at hi; unfold wd at hi; split at hi <;> contradiction
      exact r
    have all : ∀ i ∈ ancestors (under G A) {y}, x i = 4 := by
      apply back_prop
      · simpa using xy.trans zy
      intro i hi j hj
      have g := (tag i hi).2 j (mem_insert_of_mem (mem_sdiff.mp hj).1)
      by_cases jt : j = t
      · subst j; rw [xt,zt] at g; simp [we,ta] at g
      simpa [we,(mem_sdiff.mp hj).2,jt] using g
    have xu := all u ((mem_ancestors_singleton_iff _ _ _).mpr path)
    have ut : u ≠ t := by rintro rfl; rw [xt,zt] at xu; contradiction
    exact ((tag u xu).1.resolve_left ut) rfl
end

section
variable {n : ℕ} {G : Graph (Fin n)} {t y a b u c p v : Fin n} {A B S Z : Finset (Fin n)}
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

private theorem Link.trans (h : Link G S u c) (k : Link G S c p) : Link G S u p :=
  fun P cl => (k P cl) ∘ (h P cl)

private theorem follow {i j : Fin n} (q : Reach (under G S) i j)
    (hj : j ∈ ancestors G S) : Link G S i j := by
  induction q with
  | refl => exact fun _ _ e => e
  | @tail v w q e ih =>
    obtain ⟨g,ne⟩ := mem_sdiff.mp e
    exact (ih (ancestors_parent_closed _ _ hj g)).trans (fun _ cl => (cl w hj v g ne).mp)

private theorem splitLive (hg : Acyclic G) (hv : Works G t y A B)
    (ty : t ≠ y) (ts : t ∉ A ∪ B) (ys : y ∉ A ∪ B) (ab : Disjoint A B)
    (bad : ¬ DSep G {t} {y} A)
    (live : Live G (A ∪ B) t p) (ha : a ∈ A) (hb : b ∈ B)
    (la : Touch G (A ∪ B) p a) (lb : Touch G (A ∪ B) p b) : False := by
  have ta : t ∉ A := fun h => ts (mem_union_left _ h)
  have yz : y ∉ insert t A := by simp [ty.symm,show y ∉ A from fun h => ys (mem_union_left _ h)]
  rcases covered (G := G) yz (mem_insert_self _ _) (by
      rw [← erase_eq,erase_insert ta]; exact fun d => bad d.symm) with
    ⟨i,e,q⟩|⟨u,⟨hu,uy⟩,d,l,ed⟩
  · have path : Reach (under G A) t y := (reach_mono
      (show (under G (insert t A)).Sub (under G A) from fun _ _ h =>
        mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun k => (mem_sdiff.mp h).2 (mem_insert_of_mem k)⟩)
      q).head (mem_sdiff.mpr ⟨e,ta⟩)
    exact conflict (p := p) (a := a) (b := b) (c := t) hv ty ts ys ab path fun ne => (ne rfl).elim
  have path := reach_mono
    (show (under G (insert t A)).Sub (under G A) from fun _ _ h =>
      mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun k => (mem_sdiff.mp h).2 (mem_insert_of_mem k)⟩) uy
  have hd := l.mem hu
  by_cases hs : t ∈ ancestors G (A ∪ B)
  · have ds : d ∈ ancestors G (A ∪ B) := by
      obtain ⟨j,hj,h⟩ := anc_iff_reaches.mp hd
      rcases mem_insert.mp hj with rfl|hj
      · obtain ⟨v,hv',g⟩ := anc_iff_reaches.mp hs
        exact anc_iff_reaches.mpr ⟨v,hv',h.trans g⟩
      exact anc_iff_reaches.mpr ⟨j,mem_union_left _ hj,h⟩
    have td : Link G (A ∪ B) t d := by
      rcases mem_insert.mp ed with e|e
      · rw [e]; exact fun _ _ g => g
      exact fun _ cl => (cl _ ds _ e ts).mp
    exact conflict hv ty ts ys ab path fun _ =>
      ⟨live,ha,hb,la,lb,(follow live.2 hs).trans td,l,hd,.inl ed⟩
  have dt : t = d := by
    rcases mem_insert.mp ed with e|e
    · exact e
    obtain ⟨j,hj,h⟩ := anc_iff_reaches.mp hd
    rcases mem_insert.mp hj with rfl|hj
    · exact (mem_parent_no_reverse hg e h).elim
    exact (hs (anc_iff_reaches.mpr ⟨j,mem_union_left _ hj,h.head e⟩)).elim
  subst d
  have pt : Reach (under G (insert t A)) p t := by
    obtain ⟨rank,r⟩ := hg
    have q := reach_under_of_rank
      (G := under G (A ∪ B)) (fun i j he => r i j (mem_sdiff.mp he).1) {t} live.2
      (fun j hj => .inl (by rw [mem_singleton.mp hj]))
    refine reach_mono ?_ q
    intro i j h
    obtain ⟨h,ne⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun k => (mem_insert.mp k).elim
      (fun eq => ne (mem_singleton.mpr eq)) (fun g => (mem_sdiff.mp h).2 (mem_union_left _ g))⟩
  exact conflict (c := p) hv ty ts ys ab path fun _ =>
    ⟨live,ha,hb,la,lb,(fun _ _ h => h),l.trans (follow pt hd).symm,
      anc_iff_reaches.mpr ⟨t,mem_insert_self _ _,reach_mono (sub_under _ _) pt⟩,.inr live.2⟩

private def Pure (G : Graph (Fin n)) (S B : Finset (Fin n)) (p : Fin n) :=
  ∀ b ∈ B, ¬ Touch G S p b

private theorem backMem (G : Graph (Fin n)) (S : Finset (Fin n)) (P : Fin n → Prop)
    (hs : ∀ i ∈ S, P i)
    (he : ∀ i ∈ ancestors G S, P i → ∀ j ∈ G i, P j) :
    ∀ i ∈ ancestors G S, P i := by
  have h := back_prop G S (fun i => i ∈ ancestors G S ∧ P i)
    (fun i hi => ⟨seed_mem_ancestors _ _ hi,hs i hi⟩)
    (fun i h j e => ⟨ancestors_parent_closed _ _ h.1 e,he i h.1 h.2 j e⟩)
  exact fun i hi => (h i hi).2

private theorem pureAnc (h : Pure G (A ∪ B) B p) (hp : p ∈ ancestors G (A ∪ B))
    (l : Link G (A ∪ B) p c) : c ∈ ancestors G A := by
  refine backMem G (A ∪ B) (fun i => Link G (A ∪ B) p i → i ∈ ancestors G A)
    ?_ ?_ c (l.mem hp) l
  · intro i hi k
    rcases mem_union.mp hi with hi|hi
    · exact seed_mem_ancestors _ _ hi
    exact (h i hi ⟨i,k,mem_insert_self _ _⟩).elim
  intro i ci ih j e lj
  by_cases js : j ∈ A ∪ B
  · rcases mem_union.mp js with ja|jb
    · exact seed_mem_ancestors _ _ ja
    exact (h j jb ⟨j,lj,mem_insert_self _ _⟩).elim
  exact ancestors_parent_closed G _ (ih ((Link.edge hp i ci j e js).mp lj)) e

private theorem pureLink (h : Pure G (A ∪ B) B p) (hp : p ∈ ancestors G (A ∪ B))
    (l : Link G (A ∪ B) p c) : Link G A p c := by
  intro P cl hP
  have aux : Shut G (A ∪ B) (fun i => Link G (A ∪ B) p i ∧ P i) := by
    intro i hi j e ne
    dsimp only
    rw [Link.edge hp i hi j e ne]
    exact and_congr_right fun li => cl _ (pureAnc h hp li) _ e (fun a => ne (mem_union_left _ a))
  exact (l _ aux ⟨fun _ _ v => v,hP⟩).2

private theorem liveDep (ta : t ∉ A) (ha : a ∈ A) (live : Live G A t p)
    (touch : Touch G A p a) : ¬ DSep G {t} {a} (A \ {a}) := by
  intro sep
  obtain ⟨P,hp,hn,cl⟩ := moral_region G sep
  rw [union_assoc,singleton_union a,← erase_eq,insert_erase ha,erase_eq] at cl
  have pos : ∀ i ∈ ancestors (under G A) {t}, i ∉ A ∧ P i := by
    apply backMem
    · intro i hi; rw [mem_singleton.mp hi]
      exact ⟨ta,hp _ (mem_singleton_self _) (fun h => ta (mem_sdiff.mp h).1)⟩
    intro i ci ih j e
    obtain ⟨e,nj⟩ := mem_sdiff.mp e
    exact ⟨nj,cl i (ancMono (sub_under G A) subset_union_left ci) i (mem_insert_self _ _) (fun h => ih.1 (mem_sdiff.mp h).1)
      j (mem_insert_of_mem e) (fun h => nj (mem_sdiff.mp h).1) ih.2⟩
  obtain ⟨np,pp⟩ := pos p (anc_iff_reaches.mpr ⟨t,mem_singleton_self _,live.2⟩)
  let Q (c) := ∀ i ∈ insert c (G c), i ∉ A \ {a} → P i
  have eq (c) (hc : c ∈ ancestors G A) (i) (hi : i ∈ insert c (G c)) (ni : i ∉ A) :
      Q c ↔ P i := by
    have g := ancMono (G := G) (H := G) (fun _ => Subset.rfl) (subset_union_right (s₁ := {t})) hc
    have e : i ∉ A \ {a} := fun m => ni (mem_sdiff.mp m).1
    exact ⟨fun q => q _ hi e,fun r j hj nj => cl _ g _ hi e _ hj nj r⟩
  have sh : Shut G A Q := fun c hc i e ni =>
    (eq i (ancestors_parent_closed _ _ hc e) i (mem_insert_self _ _) ni).trans
      (eq c hc i (mem_insert_of_mem e) ni).symm
  obtain ⟨d,l,ed⟩ := touch
  exact hn _ (mem_singleton_self _) (by simp) (l Q sh
    ((eq _ live.1 _ (mem_insert_self _ _) np).mpr pp) _ ed (by simp))

end

section
variable {n : ℕ} {G : Graph (Fin n)} {t y a b u c p v : Fin n} {A B S Z : Finset (Fin n)}

-- Intersection, by using the color of the t-component for all deletions.
private theorem allSep (ta : t ∉ A) (_ab : Disjoint A B) (tb : t ∉ B)
    (h : ∀ v ∈ A, DSep G {t} {v} ((A ∪ B) \ {v})) : DSep G {t} A B := by
  classical
  let L := ancestors G ({t} ∪ A ∪ B)
  let Good (P : Fin n → Prop) := P t ∧ ∀ c ∈ L,
    ∀ i ∈ insert c (G c), i ∉ A ∪ B → ∀ j ∈ insert c (G c), j ∉ A ∪ B → P i → P j
  let Q (i) := i ∉ A ∧ ∀ P, Good P → P i
  refine sep_coloring Q (by intro i hi; rw [mem_singleton.mp hi]; exact ⟨ta,fun _ g => g.1⟩)
    (fun _ hv g => g.1 hv) ?_
  intro c hc i hi ni j hj nj
  have step (i) (hi : i ∈ insert c (G c)) (ni : i ∉ B)
      (j) (hj : j ∈ insert c (G c)) (nj : j ∉ B) (qi : Q i) : Q j := by
    have is : i ∉ A ∪ B := fun e => (mem_union.mp e).elim qi.1 ni
    have ja : j ∉ A := by
      intro ja
      obtain ⟨P,hx,hy,cl⟩ := moral_region G (h j ja)
      have js : j ∈ A ∪ B := mem_union_left _ ja
      rw [union_assoc,singleton_union j,← erase_eq,insert_erase js,← union_assoc,erase_eq] at cl
      have gp : Good P :=
        ⟨hx _ (mem_singleton_self _) (by simp [ta,tb]),fun k hk l hl nl m hm nm =>
          cl k hk l hl (fun g => nl (mem_sdiff.mp g).1) m hm (fun g => nm (mem_sdiff.mp g).1)⟩
      exact hy _ (mem_singleton_self _) (by simp) (cl _ hc _ hi
        (fun g => is (mem_sdiff.mp g).1) _ hj (by simp) (qi.2 _ gp))
    exact ⟨ja,fun P gp => gp.2 c hc i hi is j hj (by simp [ja,nj]) (qi.2 _ gp)⟩
  exact ⟨step _ hi ni _ hj nj,step _ hj nj _ hi ni⟩

private theorem lastDep (ta : t ∉ A) (_ha : a ∈ A)
    (l : Last G (A ∪ B) t a) : ¬ DSep G {t} {a} (A \ {a}) := by
  obtain ⟨c,e,p⟩ := l
  have sub : (under G (A ∪ B)).Sub (under G (A \ {a})) :=
    fun _ _ h => mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun k =>
      (mem_sdiff.mp h).2 (mem_union_left _ (mem_sdiff.mp k).1)⟩
  exact not_sep_of_common_source G (under G (A \ {a})) (sub_under _ _) _ _ _
    (by simp [ta]) (by simp) (fun _ _ h => (mem_sdiff.mp h).2) a
    ((reach_mono sub p).head (mem_sdiff.mpr ⟨e,by simp⟩)) .refl

private theorem active (ts : t ∉ A ∪ B) (ha : a ∈ A)
    (split : ∀ p, Live G (A ∪ B) t p → Touch G (A ∪ B) p a → Pure G (A ∪ B) B p)
    (bad : ¬ DSep G {t} {a} ((A ∪ B) \ {a})) :
    ¬ DSep G {t} {a} (A \ {a}) := by
  have ta : t ∉ A := fun h => ts (mem_union_left _ h)
  rcases covered ts (mem_union_left _ ha) bad with l|⟨p,hp,touch⟩
  · exact lastDep ta ha l
  have pure := split p hp touch
  obtain ⟨c,l,e⟩ := touch
  exact liveDep ta ha ⟨pureAnc pure hp.1 (fun _ _ h => h),reach_mono
    (show (under G (A ∪ B)).Sub (under G A) from fun _ _ h =>
      mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun g => (mem_sdiff.mp h).2 (mem_union_left _ g)⟩)
    hp.2⟩ ⟨c,pureLink pure hp.1 l,e⟩

private theorem descTouch (_hg : Acyclic G) (ts : t ∉ S) (hs : t ∈ ancestors G S)
    (ha : a ∈ S) (bad : ¬ DSep G {t} {a} (S \ {a})) : Touch G S t a := by
  rcases covered ts ha bad with ⟨c,e,q⟩|⟨p,hp,c,l,e⟩
  · have hc : c ∈ ancestors G S := by
      obtain ⟨v,hv,r⟩ := anc_iff_reaches.mp hs
      exact anc_iff_reaches.mpr ⟨v,hv,(reach_mono (sub_under _ _) q).trans r⟩
    exact ⟨c,(follow q hs).symm,mem_insert_of_mem e⟩
  exact ⟨c,(follow hp.2 hs).symm.trans l,e⟩

private structure Tight (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) : Prop where
  ac : Acyclic G
  ty : t ≠ y
  ts : t ∉ A ∪ B
  ys : y ∉ A ∪ B
  ab : Disjoint A B
  valid : Works G t y A B
  bad : ¬ DSep G {t} {y} A
  back : ¬ DSep G {t} A B
  a : ∀ v ∈ A, DSep G {t} {v} (A \ {v}) → ¬ DSep G {t} {v} ((A ∪ B) \ {v})
  b : ∀ v ∈ B, ¬ DSep G A {v} (B \ {v}) ∧ ¬ DSep G {t} {v} ((A ∪ B) \ {v})
  ne : B.Nonempty

private theorem Tight.pureA (h : Tight G t y A B) (hp : Live G (A ∪ B) t p)
    (hb : b ∈ B) (touch : Touch G (A ∪ B) p b) : Pure G (A ∪ B) A p :=
  fun _ ha l => splitLive h.ac h.valid h.ty h.ts h.ys h.ab h.bad hp ha hb l touch

private theorem Tight.full (h : Tight G t y A B) (a) (ha : a ∈ A) :
    ¬ DSep G {t} {a} (A.erase a) := by
  rw [erase_eq]
  intro d
  exact active h.ts ha (fun p hp l b hb k => h.pureA hp hb k a ha l) (h.a a ha d) d

private theorem Tight.pre (h : Tight G t y A B) : t ∉ ancestors G (A ∪ B) := by
  intro hs
  obtain ⟨b,hb⟩ := h.ne
  have l := descTouch h.ac h.ts hs (mem_union_right _ hb) (h.b b hb).2
  apply h.back
  apply allSep (fun g => h.ts (mem_union_left _ g)) h.ab (fun g => h.ts (mem_union_right _ g))
  intro a ha
  by_contra hn
  exact h.pureA ⟨hs,.refl⟩ hb l a ha (descTouch h.ac h.ts hs (mem_union_left _ ha) hn)

private theorem Tight.noy (h : Tight G t y A B) : t ∉ ancestors G ({y} ∪ A) := by
  intro e
  obtain ⟨i,hi,g⟩ := anc_iff_reaches.mp e
  have no : t ∉ ancestors G A := fun ht =>
    h.pre (ancMono (G := G) (fun _ => Subset.rfl) subset_union_left ht)
  rcases mem_union.mp hi with hi|hi
  · rw [mem_singleton.mp hi] at g
    exact conflict (p := t) (a := t) (b := t) (c := t)
      h.valid h.ty h.ts h.ys h.ab ((reach_cut_last g).resolve_right no) (fun e => (e rfl).elim)
  exact no (anc_iff_reaches.mpr ⟨i,hi,g⟩)
end

namespace Pole
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
open Front
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
    {Z B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

def q (P : Law (Fin n)) (t : Fin n) (Z B : Finset (Fin n)) (z : X n) :=
  ∑ w ∈ off B z, marg P B w * cond P {t} (Z ∪ B) w

def K (P : Law (Fin n)) (Z B : Finset (Fin n)) (z : X n) :=
  ∏ w ∈ off B z, marg P (Z ∪ B) w

def W (P : Law (Fin n)) (t : Fin n) (Z B : Finset (Fin n)) (z : X n) :=
  ∑ w ∈ off B z, marg P B w * marg P (insert t (Z ∪ B)) w *
    ∏ v ∈ (off B z).erase w, marg P (Z ∪ B) v

theorem Wq (P : Law (Fin n)) (t : Fin n) (Z B : Finset (Fin n)) (z : X n)
    (h : ∀ w, marg P (Z ∪ B) w ≠ 0) :
    W P t Z B z = q P t Z B z * K P Z B z := by
  rw [q,sum_mul]
  refine sum_congr rfl fun w hw => ?_
  rw [K,← mul_prod_erase _ _ hw,← mul_assoc,cond,singleton_union,
    mul_assoc (marg P B w) (_ / _),div_mul_cancel₀ _ (h w)]

theorem Kp (M N : Net G) (Z B : Finset (Fin n)) (z : X n) :
    Poly (fun s => K (line M N s) Z B z) :=
  prodP _ (fun v s => marg (line M N s) (Z ∪ B) v) (fun _ _ => margPoly M N _ _)

theorem Wp (M N : Net G) (t : Fin n) (Z B : Finset (Fin n)) (z : X n) :
    Poly (fun s => W (line M N s) t Z B z) :=
  sumP _ (fun w s => marg (line M N s) B w * marg (line M N s) (insert t (Z ∪ B)) w *
    ∏ v ∈ (off B z).erase w, marg (line M N s) (Z ∪ B) v)
    (fun _ _ => ((margPoly M N _ _).mul (margPoly M N _ _)).mul
      (prodP _ (fun v s => marg (line M N s) (Z ∪ B) v) (fun _ _ => margPoly M N _ _)))

theorem Kpos (M : Net G) (Z B : Finset (Fin n)) (z : X n) :
    K M.joint Z B z ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => massPos M _ _

theorem qWeight (hg : Acyclic G) (M : Net G) (t : Fin n) (Z B : Finset (Fin n)) :
    weight M {t} Z B = q M.joint t Z B := by
  funext z
  simp only [weight,av,sm,Pi.mul_apply,p_obs,q,cond,union_empty,Front.total hg,div_one]

def Identity (G : Graph (Fin n)) (t y : Fin n) (Z B : Finset (Fin n)) :=
  ∀ (M : Net G) x, (∑ z ∈ off Z x, cond M.joint Z {t} z *
    ∑ u : Fin 2, q M.joint t Z B (Function.update z t u) *
      cond M.joint {y} (insert t Z) (Function.update z t u)) = M.effect t y x

theorem qSum (hg : Acyclic G) (ht : t ∉ Z) (tb : t ∉ B) (M : Net G) (z : X n) :
    ∑ u : Fin 2, q M.joint t Z B (Function.update z t u) = 1 := by
  rw [← qWeight hg]
  have h : sm {t} (weight M {t} Z B) = 1 := by
    unfold weight av
    rw [sm_comm (show Disjoint {t} B by simp [tb]),sm_mul (pf M (by simp)
      (by simp [tb]) (by simp)),sm_one M (by simp) (by simp [ht,tb]),mul_one,
      sm_one M (by simp) (by simp)]
  have e := congrFun h z
  unfold sm at e
  rw [← insert_empty_eq,sum_off_insert (notMem_empty t),off_empty,sum_singleton] at e
  exact e

def num (P : Law (Fin n)) (t y : Fin n) (Z B : Finset (Fin n)) (z : X n) :=
  marg P (insert t Z) (oneAt t z) * W P t Z B z * marg P (insert y (insert t Z)) z +
    marg P (insert t Z) z * (K P Z B z - W P t Z B z) *
      marg P (insert y (insert t Z)) (oneAt t z)

theorem equation (hg : Acyclic G) (ht : t ∉ Z) (tb : t ∉ B)
    (hv : Identity G t y Z B) (M : Net G) :
    let x := nil (Fin n)
    ∑ z ∈ off Z x, num M.joint t y Z B z / (marg M.joint (insert t Z) z * K M.joint Z B z) =
      marg M.joint {t} (oneAt t x) * M.effect t y (oneAt t x) := by
  intro x
  rw [← hv, sumOne ht,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have ez : z t = 0 := (memOff.mp hz) t ht
  have e₀ : Function.update (oneAt t z) t 0 = z := by
    rw [oneAt,Function.update_idem,← ez,Function.update_eq_self]
  have e₁ : Function.update (oneAt t z) t 1 = oneAt t z := Function.update_idem _ _ _
  have p₁ : marg M.joint {t} (oneAt t z) = marg M.joint {t} (oneAt t x) :=
    marg_congr _ _ (by simp [oneAt])

  have e := qSum hg ht tb M (oneAt t z)
  rw [Fin.sum_univ_two,e₀,e₁] at e ⊢
  rw [show q M.joint t Z B (oneAt t z) = 1 - q M.joint t Z B z by linarith only [e]]
  simp only [num,Wq _ _ _ _ _ (massPos M _),cond,union_comm Z {t},singleton_union,p₁]
  have p := massPos M {t} (oneAt t x)
  have r := massPos M (insert t Z) (oneAt t z)
  have d := massPos M (insert t Z) z
  have k := Kpos M Z B z
  rw [← mul_assoc (marg M.joint {t} (oneAt t x)),mul_div_cancel₀ _ p]
  have calcEq (a b c k e f : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hk : k ≠ 0) :
      (b * (c * k) * e + a * (k - c * k) * f) / (a*k) =
        b * (c * (e / a) + (1-c) * (f / b)) := by
    rw [div_eq_iff (mul_ne_zero ha hk)]
    calc
      _ = b * (c * k) * (e / a * a) + a * (k - c * k) * (f / b * b) := by
        rw [div_mul_cancel₀ _ ha,div_mul_cancel₀ _ hb]
      _ = _ := by ring
  exact calcEq _ _ _ _ _ _ d r k

theorem pole (ht : t ∉ Z) (tb : t ∉ B) (hg : Acyclic G) (hv : Identity G t y Z B)
    (M N : Net G) (u : ℝ)
    (hu : mass (line M N u) (insert t Z) = 0)
    (hn : ∀ z ∈ (off Z (nil (Fin n))).erase (nil _),
      marg (line M N u) (insert t Z) z ≠ 0)
    (hk : ∀ z, K (line M N u) Z B z ≠ 0) :
    marg (line M N u) (insert t Z) (oneAt t (nil _)) * W (line M N u) t Z B (nil _) *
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
  have he (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 1) : E s = (along M N s hs he).effect t y w := by
    unfold E Model.effect
    congr 1
    funext z
    simp only [Model.doJoint,along,mem_singleton,forall_eq]

  have h := isolateRatio (show x ∈ off Z x by simp [off])
    (fun z s => marg (line M N s) D z * K (line M N s) Z B z)
    (fun z s => num (line M N s) t y Z B z)
    (fun s => marg (line M N s) {t} w * E s) u ((margPoly M N _ _).mul ep)
    (fun z => (margPoly M N _ _).mul (Kp M N _ _ _))
    (fun z => (((margPoly M N _ _).mul (Wp M N _ _ _ _)).mul (margPoly M N _ _)).add
      (((margPoly M N _ _).mul ((Kp M N _ _ _).sub (Wp M N _ _ _ _))).mul (margPoly M N _ _)))
    (fun s hs he' => by rw [he s hs he']; exact equation hg ht tb hv (along M N s hs he'))
    (fun s hs he' i _ => mul_ne_zero (massPos (along M N s hs he') _ i)
      (Kpos (along M N s hs he') _ _ _)) (mul_eq_zero_of_left hu _)
    (fun z hz => mul_ne_zero (hn z hz) (hk z))
  change marg _ _ x = _ at hu
  rw [num,hu,zero_mul,zero_mul,add_zero] at h
  exact h

theorem exclude (hg : Acyclic G) (hb : t ∉ Z) (tb : t ∉ B) (hv : Identity G t y Z B)
    (ho : ∀ i, t ∉ G i) (ky : t ≠ y)
    (M : Net G) (hc : cross M.joint Z t y ≠ 0)
    (hd : ∀ z ∈ (off Z (nil (Fin n))).erase (nil _), Different Z t z M) :
    q M.joint t Z B (nil _) = cond M.joint {t} Z (nil _) := by
  let x := nil (Fin n)
  let r := cond M.joint {t} Z x
  have er : r = marg M.joint (insert t Z) x / marg M.joint Z x := by
    simp only [r,cond,singleton_union]
  have hr : 0 < r := er ▸ div_pos (pos _ _ _) (pos _ _ _)
  obtain ⟨N,u,hs,hu⟩ := shift M ho r
  have zx : x t = 0 := rfl
  have h₀ : mass (line M N u) (insert t Z) = 0 := by
    change marg _ _ x = _
    rw [hs _ hb,ite_eq_left zx,er,div_mul_cancel₀ _ (massPos M _ _),sub_self]
  have h₁ (z : X n) (hz : z ∈ off (insert t Z) x) (hn : z ≠ x) :
      marg (line M N u) (insert t Z) z ≠ 0 := by
    rw [hs _ hb]
    by_cases e : z t = 0
    · rw [ite_eq_left e]
      have h : z ∈ (off Z x).erase x := by
        refine mem_erase.mpr ⟨hn,memOff.mpr fun i hi => ?_⟩
        by_cases p : i = t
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

  have ts : t ∉ Z ∪ B := by simp [hb,tb]
  have hp (z) : marg (line M N u) (Z ∪ B) z ≠ 0 := by rw [hu _ ts]; exact massPos _ _ _
  have hk (z) : K (line M N u) Z B z ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => hp i)
  have hz := pole hb tb hg hv M N u h₀ (by
    intro z hz
    exact h₁ z (memOff.mpr fun i hi =>
      memOff.mp (mem_of_mem_erase hz) i (fun h => hi (mem_insert_of_mem h))) (ne_of_mem_erase hz)) hk
  have zero : W (line M N u) t Z B x = 0 := by
    by_contra ne
    have hy := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero h₂ ne)
    change marg _ _ x = 0 at hy
    rw [insert_comm y t,hs _ (by simp [ky,hb]),ite_eq_left zx,er,sub_eq_zero,div_mul_eq_mul_div,
        eq_div_iff (massPos M _ _)] at hy
    exact hc (sub_eq_zero.mpr hy)

  rw [Wq _ _ _ _ _ hp] at zero
  have eq := (mul_eq_zero.mp zero).resolve_right (hk x)
  have eq' : q (line M N u) t Z B x = q M.joint t Z B x - r := by
    have s : ∑ w ∈ off B x, marg M.joint B w = 1 := by
      simpa only [union_empty,Front.total hg] using sumMargSet M.joint (disjoint_empty_right B) x
    unfold q
    conv_rhs => rhs; rw [← one_mul r,← s,sum_mul]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun w hw => ?_
    have ew : w t = 0 := memOff.mp hw _ tb
    rw [hu B tb,cond,singleton_union,hs _ ts,ite_eq_left ew,hu _ ts,sub_div,
      mul_div_cancel_right₀ _ (massPos M _ _),mul_sub,cond,singleton_union]
  exact sub_eq_zero.mp (eq'.symm.trans eq)

-- The copied-treatment coefficient agrees at zero for every binary law.
-- Clear the denominators before combining the generic inequalities.
theorem fixed (hg : Acyclic G) (ht : t ∉ Z) (tb : t ∉ B) (ty : t ≠ y)
    (ho : ∀ i, t ∉ G i) (hv : Identity G t y Z B)
    (full : ∀ v ∈ Z, ¬ DSep G {t} {v} (Z.erase v)) (bad : ¬ DSep G {t} {y} Z)
    (L : Net G) : q L.joint t Z B (nil _) = cond L.joint {t} Z (nil _) := by
  by_contra ne
  obtain ⟨M,hc,hd⟩ := Binary.separate hg ht full bad
  have g : Generic G (fun M => cross M.joint Z t y ≠ 0) :=
    genLaw _ (fun P => cross P Z t y) (fun _ => Iff.rfl) (fun _ _ => crossPoly _ _ _ _ _)
  have e := genMany ((off Z (nil (Fin n))).erase (nil _)) (Different (G := G) Z t)
    (fun _ _ => genDiff _ _ _ _) (fun i hi => ⟨M,hd i hi⟩)
  have f : Generic G (fun M => q M.joint t Z B (nil _) ≠ cond M.joint {t} Z (nil _)) := by
    apply genLaw _ (fun P => W P t Z B (nil _) * mass P Z -
      mass P (insert t Z) * K P Z B (nil _))
    · intro N
      unfold mass
      rw [Wq _ _ _ _ _ (massPos N _),cond,singleton_union,ne_eq,
        eq_div_iff (massPos N _ _),ne_eq,sub_eq_zero,mul_right_comm]
      exact not_congr ⟨fun h => congrArg (· * _) h,fun h => mul_right_cancel₀ (Kpos N Z B (nil _)) h⟩
    · exact fun M N => ((Wp M N _ _ _ _).mul (massPoly M N _)).sub
        ((massPoly M N _).mul (Kp M N _ _ _))
  obtain ⟨N,⟨c,d⟩,p⟩ := meet (genAnd g e.1) f ⟨M,hc,hd⟩ ⟨L,ne⟩
  exact p (exclude hg ht tb hv ho ty N c d)

theorem identity (hg : Acyclic G) (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    Identity G t y (R 2) (R 3) := by
  intro M x
  rw [← hv (fun _ => 2) M x, eval_value M R (Shape52.separate hr),weighted M (Shape52.separate hr),
    hr.treatment,hr.outcome,qWeight hg,singleton_union]
  have eq (z : X n) (f : X n → ℝ) :
      ∑ w ∈ off {t} z, f w = ∑ u, f (Function.update z t u) := by
    rw [← insert_empty_eq,sum_off_insert (notMem_empty t),off_empty,sum_singleton]
  simp only [av,sm,Pi.mul_apply,p_obs,eq]

end
end Pole

section
variable {n : ℕ} {G J : Graph (Fin n)} {t y a b u c p v : Fin n} {A B S : Finset (Fin n)}

-- In a subgraph on which the copied treatment reads only B, its averaged
-- coefficient is marginal. The pole identity then forces marginal separation.
private theorem Tight.subSep (h : Tight G t y A B) (idn : Pole.Identity G t y A B)
    (sub : J.Sub G) (d : DSep J {t} A B) : DSep J {t} A ∅ := by
  have ta : t ∉ A := fun e => h.ts (mem_union_left _ e)
  have tb : t ∉ B := fun e => h.ts (mem_union_right _ e)
  let K := under G {t}
  let L := under J {t}
  have sk := sub_under G {t}
  have sl := sub_under J {t}
  have lk : L.Sub K := fun _ _ e => mem_sdiff.mpr ⟨sub _ (mem_sdiff.mp e).1,(mem_sdiff.mp e).2⟩
  have ak := acyclic_subgraph h.ac sk
  have al := acyclic_subgraph ak lk
  have full (a) (ha : a ∈ A) : ¬ DSep K {t} {a} (A.erase a) := by
    intro g
    apply h.full a ha
    apply uncutTreatment h.ac _ g
    rw [singleton_union,insert_erase ha]
    exact fun e => h.pre (ancMono (G := G) (fun _ => Subset.rfl) subset_union_left e)
  have bad : ¬ DSep K {t} {y} A := fun g => h.bad (uncutTreatment h.ac h.noy g)
  have idk : Pole.Identity K t y A B := fun M => idn (M.lift sk)
  have aux (M : Binary.Net L) :
      cond M.joint {t} A (Binary.nil _) = marg M.joint {t} (Binary.nil _) := by
    have eq := Pole.fixed ak ta tb h.ty (by simp [under]) idk full bad (M.lift lk)
    have e : Pole.q M.joint t A B (Binary.nil _) = cond M.joint {t} A (Binary.nil _) := eq
    have s : Sep {t} ∅ A B := ⟨by simp,by simp [ta],by simp [tb],by simp,by simp,h.ab⟩
    rw [← e,← Pole.qWeight al,weight_marg M al s (sepDelete d sl),p_obs,Front.margT al]
  apply uncutTreatment (acyclic_subgraph h.ac sub)
  · rw [union_empty]
    exact fun e => h.pre (ancMono sub subset_union_left e)
  apply allSep ta (disjoint_empty_right _) (notMem_empty _)
  intro a ha
  rw [union_empty,← erase_eq]
  by_contra hn
  obtain ⟨M,e⟩ := Front.differs al ta ha hn
  exact e (aux M)

private theorem pureIff (hc : c ∈ ancestors G S) (e : p ∈ G c) (np : p ∉ S) :
    Pure G S A p ↔ Pure G S A c := by
  have l : Link G S p c := fun _ cl => (cl _ hc _ e np).mp
  exact ⟨fun g a ha ⟨d,k,h⟩ => g a ha ⟨d,l.trans k,h⟩,
    fun g a ha ⟨d,k,h⟩ => g a ha ⟨d,l.symm.trans k,h⟩⟩

-- Preserve the entire ancestral graph of A and B, and pass information
-- from the B side alone to the remaining vertices.
private theorem Tight.sources (h : Tight G t y A B) (idn : Pole.Identity G t y A B) :
    (∀ b ∈ B, Last G (A ∪ B) t b →
      ∀ i ∈ ancestors G A, ¬ Reach G i b) ∧
    (∀ i, Live G (A ∪ B) t i → Pure G (A ∪ B) A i → i ∉ ancestors G A) := by
  classical
  let S := A ∪ B
  let U := ancestors G S
  let P (i) := i ∉ U ∨ (i ∉ S ∧ Pure G S A i)
  let J : Graph (Fin n) := fun i => if i ∈ U then G i else (G i).filter (fun j => j ∈ B ∨ P j)
  have sub : J.Sub G := by
    intro i; unfold J; split
    · exact Subset.rfl
    · exact filter_subset _ _
  have keep (i j) (e : j ∈ G i) (ok : i ∈ U ∨ j ∈ B ∨ P j) : j ∈ J i := by
    by_cases hi : i ∈ U
    · simpa [J,hi] using e
    simpa [J,hi,e] using ok.resolve_left hi
  have jt : P t := .inl h.pre
  have ja : ∀ i ∈ A, ¬ P i := fun i hi =>
    not_or.mpr ⟨not_not.mpr (seed_mem_ancestors _ _ (mem_union_left _ hi)),
      fun g => g.1 (mem_union_left _ hi)⟩
  have ds : DSep J {t} A B := by
    refine sep_coloring P (by simpa using jt) ja ?_
    intro c _ i hi ni j hj nj
    by_cases cu : c ∈ U
    · have test (i) (hi : i ∈ insert c (J c)) (ni : i ∉ B) : P i ↔ Pure G S A c := by
        have gi : i ∈ insert c (G c) := insert_subset_insert c (sub c) hi
        have iu : i ∈ U := (insert_subset cu (fun _ e => ancestors_parent_closed _ _ cu e)) gi
        by_cases ai : i ∈ A
        · exact iff_of_false (ja i ai) (fun g => g i ai ⟨c,fun _ _ v => v,gi⟩)
        have ns : i ∉ S := by simp [S,ai,ni]
        simp only [P,iu,not_true_eq_false,false_or,ns,not_false_eq_true,true_and]
        rcases mem_insert.mp gi with rfl|e
        · exact Iff.rfl
        exact pureIff cu e ns
      exact (test i hi ni).trans (test j hj nj).symm
    have yes (k) (hk : k ∈ insert c (J c)) (nk : k ∉ B) : P k := by
      rcases mem_insert.mp hk with rfl|e
      · exact .inl cu
      rw [show J c = _ from ite_eq_right cu] at e
      exact ((mem_filter.mp e).2).resolve_left nk
    exact iff_of_true (yes i hi ni) (yes j hj nj)
  have dep (i) (ia : i ∈ ancestors G A) (pt : Reach J i t) : False := by
    obtain ⟨a,ha,q⟩ := anc_iff_reaches.mp ia
    have aux {j} (q : Reach G i j) (hj : j ∈ U) : Reach J i j := by
      induction q with
      | refl => exact .refl
      | tail q e ih => exact (ih (ancestors_parent_closed _ _ hj e)).tail (keep _ _ e (.inl hj))
    have r := aux q (seed_mem_ancestors _ _ (mem_union_left _ ha))
    have ss := sepShrink (h.subSep idn sub ds) (H := J) (fun _ => Subset.rfl)
      Subset.rfl (singleton_subset_iff.mpr ha) Subset.rfl subset_union_right
    exact not_sep_of_common_source J J (fun _ => Subset.rfl) t a ∅ (by simp) (by simp)
      (fun _ _ _ => notMem_empty _) i pt r ss
  have lift {i} (path : Reach (under G S) i t) (ok : P i) : Reach J i t := by
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | @head i j e q ih =>
      obtain ⟨e,ni⟩ := mem_sdiff.mp e
      have pj : P j := by
        by_cases ju : j ∈ U
        · have iu : i ∈ U := ancestors_parent_closed _ _ ju e
          exact .inr ⟨outside h.ts q,(pureIff ju e ni).mp (ok.resolve_left (not_not.mpr iu)).2⟩
        exact .inl ju
      exact (ih pj).head (keep _ _ e (.inr (.inr ok)))
  constructor
  · rintro b hb ⟨c,e,q⟩ i ia p
    have pc : P c := by
      by_cases cu : c ∈ U
      · exact .inr ⟨outside h.ts q,h.pureA ⟨cu,q⟩ hb ⟨c,fun _ _ g => g,mem_insert_of_mem e⟩⟩
      exact .inl cu
    have r : Reach J i b := by
      have aux {j} (q : Reach G i j) (hj : j ∈ U) : Reach J i j := by
        induction q with
        | refl => exact .refl
        | tail q e ih => exact (ih (ancestors_parent_closed _ _ hj e)).tail (keep _ _ e (.inl hj))
      exact aux p (seed_mem_ancestors _ _ (mem_union_right _ hb))
    exact dep i ia (r.trans ((lift q pc).head (keep _ _ e (.inr (.inl hb)))))
  · exact fun i l pure ia => dep i ia (lift l.2 (.inr ⟨outside h.ts l.2,pure⟩))

end

section
variable {n : ℕ} {G : Graph (Fin n)} {t y a b u c p v : Fin n} {A B S : Finset (Fin n)}

-- A sink b in the ancestors of the two roles must itself feed the
-- treatment. Otherwise the component at b gives the first B removal.
private theorem Tight.sink (h : Tight G t y A B) (hb : b ∈ B)
    (sink : ∀ c ∈ ancestors G (A ∪ B), b ∉ G c) : Last G (A ∪ B) t b := by
  rcases covered h.ts (mem_union_right _ hb) (h.b b hb).2 with g|⟨u,live,touch⟩
  · exact g
  have pure := h.pureA live hb touch
  obtain ⟨c,l,e⟩ := touch
  have eq := (mem_insert.mp e).resolve_right (sink c (l.mem live.1))
  have lb : Link G (A ∪ B) u b := eq.symm ▸ l
  let P (i) := Link G (A ∪ B) u i ∧ (i ∉ A ∪ B ∨ i = b)
  exfalso
  apply (h.b b hb).1
  apply DSep.symm
  refine sep_coloring P (by intro i hi; rw [mem_singleton.mp hi]; exact ⟨lb,.inr rfl⟩)
    (fun i hi g => pure _ hi ⟨i,g.1,mem_insert_self _ _⟩) ?_
  rw [union_comm {b},union_assoc,singleton_union b,← erase_eq,insert_erase hb,erase_eq]
  intro c hc i hi ni j hj nj
  have aux (k) (hk : k ∈ insert c (G c)) (nk : k ∉ B \ {b}) :
      P k ↔ Link G (A ∪ B) u c := by
    have free (l : Link G (A ∪ B) u c) : k ∉ A ∪ B ∨ k = b := by
      by_cases kb : k = b
      · exact .inr kb
      exact .inl (fun m => (mem_union.mp m).elim (fun a => pure k a ⟨c,l,hk⟩)
        (fun d => nk (mem_sdiff.mpr ⟨d,by simp [kb]⟩)))
    rcases mem_insert.mp hk with rfl|e
    · exact ⟨And.left,fun l => ⟨l,free l⟩⟩
    have ne : k ≠ b := by intro ek; exact sink _ hc (ek ▸ e)
    exact ⟨fun g => (Link.edge live.1 c hc k e (g.2.resolve_right ne)).mp g.1,
      fun l => ⟨(Link.edge live.1 c hc k e ((free l).resolve_right ne)).mpr l,free l⟩⟩
  exact (aux i hi ni).trans (aux j hj nj).symm

private theorem Tight.impossible (h : Tight G t y A B) (idn : Pole.Identity G t y A B) : False := by
  classical
  obtain ⟨last,source⟩ := h.sources idn
  let L := ancestors G A
  let S := A ∪ B
  have terminal (b) (hb : b ∈ B) (bn : b ∉ L) :
      ∃ d ∈ B, Reach G b d ∧ Last G S t d := by
    obtain ⟨r,rank⟩ := h.ac
    let T := B.filter (fun i => Reach G b i)
    obtain ⟨d,hd,mx⟩ := T.exists_max_image r ⟨b,mem_filter.mpr ⟨hb,.refl⟩⟩
    obtain ⟨db,bd⟩ := mem_filter.mp hd
    refine ⟨d,db,bd,h.sink db ?_⟩
    intro c hc e
    obtain ⟨z,hz,p⟩ := anc_iff_reaches.mp hc
    have q : Reach G b z := bd.trans (p.head e)
    rcases mem_union.mp hz with za|zb
    · exact bn (anc_iff_reaches.mpr ⟨z,za,q⟩)
    exact (not_lt_of_ge (mx _ (mem_filter.mpr ⟨zb,q⟩))) ((rank _ _ e).trans_le (reach_rank rank p))
  have closed (c) (hc : c ∈ ancestors G S) (j) (e : j ∈ G c) :
      j ∈ L ↔ c ∈ L := by
    refine ⟨fun jl => ?_,fun cl => ancestors_parent_closed _ _ cl e⟩
    obtain ⟨z,hz,q⟩ := anc_iff_reaches.mp hc
    rcases mem_union.mp hz with za|zb
    · exact anc_iff_reaches.mpr ⟨z,za,q⟩
    by_cases zl : z ∈ L
    · obtain ⟨a,ha,p⟩ := anc_iff_reaches.mp zl
      exact anc_iff_reaches.mpr ⟨a,ha,q.trans p⟩
    obtain ⟨d,db,zd,k⟩ := terminal z zb zl
    exact (last d db k j jl ((q.head e).trans zd)).elim
  have all (b) (hb : b ∈ B) : b ∈ L := by
    by_contra hn
    apply (h.b b hb).1
    refine sep_coloring (· ∈ L) (seed_mem_ancestors _ _) (by simpa) ?_
    rw [union_assoc,singleton_union b,← erase_eq,insert_erase hb]
    intro c hc i hi _ j hj _
    have aux (v) (hv : v ∈ insert c (G c)) : v ∈ L ↔ c ∈ L := by
      rcases mem_insert.mp hv with rfl|e
      · rfl
      exact closed _ hc _ e
    exact (aux _ hi).trans (aux _ hj).symm
  obtain ⟨b,hb⟩ := h.ne
  rcases covered h.ts (mem_union_right _ hb) (h.b b hb).2 with l|⟨u,live,touch⟩
  · exact last b hb l b (all b hb) .refl
  apply source u live (h.pureA live hb touch)
  obtain ⟨z,hz,p⟩ := anc_iff_reaches.mp live.1
  rcases mem_union.mp hz with za|zb
  · exact anc_iff_reaches.mpr ⟨z,za,p⟩
  obtain ⟨a,ha,q⟩ := anc_iff_reaches.mp (all z zb)
  exact anc_iff_reaches.mpr ⟨a,ha,p.trans q⟩
end

section
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n} {R : Fin 4 → Finset (Fin n)}

private theorem shortCase (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hw : DSep G (R 2) (R 3) ∅ ∨ DSep G {t} (R 3) (R 2)) :
    H n G R := by
  have hw' : DSep G (R 2) (R 3) ∅ ∨ DSep G (R 0) (R 3) (R 2) := by
    rw [hr.treatment]; exact hw
  apply GraphCond.Pruned.base
  refine Or.inr (Or.inl ⟨?_,?_⟩)
  · simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion] using hw'
  let Q : Fin 3 → Finset (Fin n) := regroup ![[0], [1], [2]] R
  have he : ∀ i : Fin 3, Q i = R i.castSucc := by
    simp [Fin.forall_fin_succ, Q, regroup, roleUnion]
  have hq : Binding Q t y := by
    refine ⟨(he 0).trans hr.treatment, (he 1).trans hr.outcome, ?_⟩
    intro i j hij
    rw [he, he]
    exact hr.disjoint _ _ (fun e => hij (Fin.ext (congrArg (@Fin.val 4) e)))
  apply Short.necessary n G hg Q t y hq
  intro card M x
  rw [← hv card M x,eval_value M R (separate hr),reduce_simple M hg (separate hr) hw']
  simp only [Short.F,Formula.bindSets,SetFormula.eval_sum,SetFormula.eval_mul,SetFormula.eval_prob,
    singleton_biUnion,simple,av,sm,Pi.mul_apply,p_obs,he]
  rfl

private theorem directCase (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (d : DSep G {t} {y} (R 2)) : H n G R := by
  have sep := separate hr
  have obsEq (M : Binary.Net G) (x : Fin n → Fin 2) :
      cond M.joint {y} {t} x = M.effect t y x := by
    have ds : DSep G (R 1) (R 0) (R 2) := by rw [hr.treatment,hr.outcome]; exact d.symm
    rw [← hv (fun _ => 2) M x,eval_value M R sep,inner_indep M hg sep ds,simple,
      ← obs M hg sep.ty.symm sep.ya sep.ta ds,union_comm (R 0) (R 2),
      av_total M sep.ya.symm sep.ta.symm,p_obs,hr.treatment,hr.outcome]
  have hu := noObsBias hg (apart hr).1.symm obsEq
  apply GraphCond.Pruned.base
  left
  simp [Crit.sets,C,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome]
  exact .inl ⟨d.symm,hu⟩

private theorem frontCase (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (bad : ¬ DSep G {t} {y} (R 2))
    (d : DSep G {t} (R 2) (R 3)) : H n G R := by
  obtain ⟨ty,ta,_,ya,_,_⟩ := apart hr
  have good : Front.Good G t y (R 2) := by
    intro M x
    have ds : DSep G (R 0) (R 2) (R 3) := by rw [hr.treatment]; exact d
    rw [← hv (fun _ => 2) M x,eval_value M R (separate hr),weighted M (separate hr),
      weight_marg M hg (separate hr) ds,hr.treatment,hr.outcome,singleton_union]
    have eq (z : Front.X n) (f : Front.X n → ℝ) :
        ∑ w ∈ off {t} z, f w = ∑ u, f (Function.update z t u) := by
      rw [← insert_empty_eq,sum_off_insert (notMem_empty t),off_empty,sum_singleton]
    simp only [Front.score,av,sm,Pi.mul_apply,p_obs,eq]
  obtain ⟨hu,hb⟩ := (Front.dichotomy hg ty ta ya good).resolve_left (fun h => bad h.1)
  apply GraphCond.Pruned.base
  refine Or.inr (Or.inr ⟨∅,empty_subset _,?_,Crit.Pruned.base _ (by trivial)⟩)
  simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty]
  change DSep G (R 0) ∅ ∅ ∧ DSep (under G (R 0)) (R 2 \ ∅) (R 0) ∅ ∧
    DSep (bar G (R 0)) (R 0) (R 1) ((R 2 \ ∅) ∪ ∅) ∧
    DSep G (R 0) ((R 2 \ ∅) ∪ ∅) (R 3)
  rw [hr.treatment,hr.outcome,sdiff_empty,union_empty]
  exact ⟨sepEmpty _ _ _,hu.symm,hb,d⟩

private theorem reducedCase (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : ¬ ∃ i : Fin 2, ∃ v ∈ R i.succ.succ, (D i).HoldsSets G (isolateRole R i v)) :
    H n G R := by
  classical
  by_cases hn : (R 3).Nonempty
  case neg =>
    apply shortCase hg hr hv
    rw [not_nonempty_iff_eq_empty.mp hn]
    exact Or.inl (sepEmpty _ _ _)
  by_cases d : DSep G {t} {y} (R 2)
  · exact directCase hg hr hv d
  by_cases e : DSep G {t} (R 2) (R 3)
  · exact frontCase hg hr hv d e
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  exfalso
  refine Tight.impossible ⟨hg,ty,by simp [ta,tb],by simp [ya,yb],ab,works hr hv,d,e,?_,?_,hn⟩
    (Pole.identity hg hr hv)
  · intro v ha h1 h2
    apply red
    refine ⟨0,v,ha,?_⟩
    simp only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty]
    left
    change DSep G (R 0) {v} (R 2 \ {v}) ∧ DSep G (R 0) {v} ((R 2 \ {v}) ∪ R 3)
    have eq : (R 2 \ {v}) ∪ R 3 = (R 2 ∪ R 3) \ {v} := by
      ext i
      by_cases hv : i = v
      · simp [hv,disjoint_left.mp ab ha]
      · simp [hv]
    rw [hr.treatment,eq]
    exact ⟨h1,h2⟩
  · intro v hb
    apply not_or.mp
    intro hh
    apply red
    refine ⟨1,v,hb,?_⟩
    simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets,
      Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
      biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty]
    change DSep G (R 2) {v} (R 3 \ {v}) ∨ DSep G (R 0) {v} (R 2 ∪ (R 3 \ {v}))
    have eq : R 2 ∪ (R 3 \ {v}) = (R 2 ∪ R 3) \ {v} := by
      ext i
      by_cases hv : i = v
      · simp [hv,disjoint_right.mp ab hb]
      · simp [hv]
    rw [hr.treatment,eq]
    exact hh
end

theorem necessary : Formula.SetNecessary F H := by
  intro n G hg R t y hr hv
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases rem : ∃ i : Fin 2, ∃ v ∈ R i.succ.succ,
        (D i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i,v,hin,hd⟩ := rem
      apply GraphCond.Pruned.step R i v hin hd
      have h := binding_remove hr i v
      refine ih _ ((size_remove i v hin).trans_eq hm) _ h ?_ rfl
      intro card M x
      rw [← hv card M x,eval_value M R (separate hr),remove_value M hg hr hin hd,
        eval_value M _ (separate h)]
    · exact reducedCase hg hr hv rem

end IdTheory.Discovered.Shape52

example : IdTheory.Formula.SetNecessary IdTheory.Discovered.Shape52.F IdTheory.Discovered.Shape52.H :=
  IdTheory.Discovered.Shape52.necessary

example : IdTheory.Formula.SetNecessaryMixed IdTheory.Discovered.Shape52.F IdTheory.Discovered.Shape52.H :=
  IdTheory.Formula.SetNecessary.mixed IdTheory.Discovered.Shape52.necessary

#print axioms IdTheory.Discovered.Shape52.necessary
