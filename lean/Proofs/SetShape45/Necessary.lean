import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetNecessity

namespace IdTheory.Discovered.Shape45

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b) P(b | t) (sum_{t} P(t | a) P(y | b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {3}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 {2}) (.prob 1 {0, 3}))))))

/-- The criterion: ((({T} ⊥ {Y} | {B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ ((({T} ⊥ {A} | {} in G) ∨ ({B} ⊥ {A} | {} in G)) ∧ (¬(T ∈ An(Y) in G[bar B]) ∧ ({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G[under B]))) ∨ (¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {B} | {A} in G) ∧ ({B} ⊥ {Y} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {} in G) ∨ ({B} ⊥ {A} | {} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({B} ⊥ {Y} | {T} in G))) ∨ (¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({B} ⊥ {Y} | {T} in G))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [1] [3]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.or (.and (.or (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [3] [2] [])) (.and (.not (.anc ⟨[3], []⟩ 0 1)) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.dsep ⟨[], [3]⟩ [3] [1] [0])))) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [3] [1] []))) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [3] [2] [])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [3] [1] [0])))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [3] [1] [0])))))))

/-- When a variable `C` may be removed, from A: (({B} ⊥ {C} | {A} in G) ∨ ({T} ⊥ {C} | {A} in G)); from B: ((({A} ⊥ {C} | {B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({A} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({T, Y} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, B} in G))). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [0, 1] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 3])))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b | t) [Σ_{t'} P(t') P(y | a, b, t')]: ({T} ⊥ {A} | {} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [0] [2] [])

/-- Its criterion: ((({T} ⊥ {Y} | {A, B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({T} ⊥ {A, B} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T]))). -/
def C_1 : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [2, 3] []) (.dsep ⟨[0], []⟩ [0] [1] [2, 3])))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to Σ_{a} P(a | t) P(y | a): ({T} ⊥ {B} | {A} in G). -/
def W_2 : Crit 4 := (.dsep ⟨[], []⟩ [0] [3] [2])

/-- Its criterion: ((({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {A} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G))). -/
def C_2 : Crit 3 := (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [2] [])) (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))))

/-- Its removals: (({T} ⊥ {B} | {A} in G) ∨ ({Y} ⊥ {B} | {A} in G)). -/
def D_2 : Fin 1 → Crit 4 := ![(.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [3] [2]))]

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [3], []] (C_1.pruned D_1))
    (GraphCond.viaWhole W_2 ![[0], [1], [3]] (C_2.pruned D_2)))) D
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

def expr (T Y A B : Finset ι) :=
  mix B (p M B T) (mix A (p M A B) (mix T (p M T A) (p M Y (T ∪ B))))

theorem expr_swap (htA : Disjoint T A) (htB : Disjoint T B)
    (hAY : Disjoint A Y) (hAB : Disjoint A B) :
    expr M T Y A B =
      mix B (p M B T) (mix T (mix A (p M A B) (p M T A)) (p M Y (T ∪ B))) := by
  unfold expr
  rw [mix_swap M _ htA.symm htB hAY (disjoint_union_right.mpr ⟨htA.symm, hAB⟩)]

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

theorem mix_average (hTA : Disjoint T A) (hYA : Disjoint Y A)
    (hTW : Disjoint T W) (hYW : Disjoint Y W) (hAW : Disjoint A W)
    (hs : DSep G T A W ∨ DSep G Y A W) :
    mix A (p M A (T ∪ W)) (p M Y (A ∪ W)) = p M Y W :=
  funext (average M hG hTA hYA hTW hYW hAW hs)

theorem copy_marginal (hta : Disjoint T A) (hba : Disjoint B A)
    (d : DSep G T A ∅ ∨ DSep G B A ∅) :
    mix A (p M A B) (p M T A) = p M T ∅ := by
  simpa only [union_empty] using mix_average M hG hba hta
    (disjoint_empty_right _) (disjoint_empty_right _) (disjoint_empty_right _) d.symm

theorem copy_conditional (hta : Disjoint T A) (hba : Disjoint B A)
    (htb : Disjoint T B) (d : DSep G T B A) :
    mix A (p M A B) (p M T A) = p M T B := by
  rw [← indep M hG htb.symm hba hta d.symm, union_comm B A]
  exact p_total M hta.symm hba.symm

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

section Removals
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) (hG : Acyclic G)
variable {T Y A B W : Finset ι}
include hG

-- After moving the A sum into the weight of the copy, the rule for
-- removing W from A is precisely the conditional averaging identity.
theorem removeA (htA : Disjoint T A) (htB : Disjoint T B)
    (hAY : Disjoint A Y) (hAB : Disjoint A B)
    (hWT : Disjoint W T) (hWY : Disjoint W Y) (hWA : Disjoint W A) (hWB : Disjoint W B)
    (d : DSep G B W A ∨ DSep G T W A) :
    expr M T Y (W ∪ A) B = expr M T Y A B := by
  rw [expr_swap M (disjoint_union_right.mpr ⟨hWT.symm, htA⟩) htB
        (disjoint_union_left.mpr ⟨hWY, hAY⟩) (disjoint_union_left.mpr ⟨hWB, hAB⟩),
      expr_swap M htA htB hAY hAB, mix_split M hWA hWB,
      union_comm A B, mix_average M hG hWB.symm hWT.symm hAB.symm htA hWA d]

-- Recover the outcome conditional by cancelling the positive treatment
-- factor in the joint conditional of treatment and outcome.
theorem drop_joint (hWT : Disjoint W T) (hWY : Disjoint W Y)
    (hWB : Disjoint W B) (htB : Disjoint T B) (hYB : Disjoint Y B)
    (dt : DSep G T W B) (dj : DSep G (T ∪ Y) W B) :
    p M Y (W ∪ (T ∪ B)) = p M Y (T ∪ B) := by
  have et := obs_rule1 M hG hWT.symm htB hWB dt
  have ej := obs_rule1 M hG (disjoint_union_left.mpr ⟨hWT.symm, hWY.symm⟩)
    (disjoint_union_left.mpr ⟨htB, hYB⟩) hWB dj
  funext z
  have e := chain M T Y (W ∪ B) z
  rw [union_left_comm T W B, et z, ej z, ← chain M T Y B z] at e
  exact mul_left_cancel₀ (div_ne_zero (marg_ne M _ z) (marg_ne M _ z)) e

-- If Y ignores W, we need only eliminate W from the distribution
-- of A. Either independence in d permits this averaging.
theorem removeB_ignore (htA : Disjoint T A) (htB : Disjoint T B)
    (hAY : Disjoint A Y) (hAB : Disjoint A B)
    (hWT : Disjoint W T) (hWY : Disjoint W Y) (hWA : Disjoint W A) (hWB : Disjoint W B)
    (d : DSep G T W B ∨ DSep G A W B)
    (e : p M Y (W ∪ (T ∪ B)) = p M Y (T ∪ B)) :
    expr M T Y A (W ∪ B) = expr M T Y A B := by
  rw [expr_swap M htA (disjoint_union_right.mpr ⟨hWT.symm, htB⟩) hAY
        (disjoint_union_right.mpr ⟨hWA.symm, hAB⟩),
      expr_swap M htA htB hAY hAB, union_left_comm T W B, e, mix_split M hWB hWT,
      union_comm B T]
  -- W's weight can depend on the *outer* treatment. Only when it is
  -- independent of treatment may we swap W with the treatment copy.
  rcases d with dt | da
  · rw [indep M hG hWT.symm htB hWB dt,
        mix_swap M _ hWT htB hWY (disjoint_union_right.mpr ⟨hWT, hWB⟩),
        mix_swap M _ hWA hAB hWT hWA, p_total M hWA hWB]
  · rw [indep M hG hWA hWB hAB da.symm]
    rw [← mix_swap M _ htA.symm htB hAY (disjoint_union_right.mpr ⟨htA.symm, hAB⟩)]
    congr 1
    apply mix_ignore M (disjoint_union_right.mpr ⟨hWT, hWB⟩)
    exact mix_fixed M hWA hWB
      (mix_fixed M hWT hWA (p_fixed M hWY (disjoint_union_right.mpr ⟨hWT,hWB⟩)))

theorem removeB (htY : Disjoint T Y) (htA : Disjoint T A)
    (htB : Disjoint T B) (hAY : Disjoint A Y) (hAB : Disjoint A B) (hYB : Disjoint Y B)
    (hWT : Disjoint W T) (hWY : Disjoint W Y) (hWA : Disjoint W A) (hWB : Disjoint W B)
    (d : (DSep G A W B ∧ DSep G T W B) ∨
         (DSep G A W B ∧ DSep G Y W (T ∪ B)) ∨
         (DSep G T W B ∧ DSep G (T ∪ Y) W B) ∨
         (DSep G T W B ∧ DSep G Y W (T ∪ B))) :
    expr M T Y A (W ∪ B) = expr M T Y A B := by
  have ignore := removeB_ignore M hG htA htB hAY hAB hWT hWY hWA hWB
  have dropY := indep M hG hWY (disjoint_union_right.mpr ⟨hWT, hWB⟩)
    (disjoint_union_right.mpr ⟨htY.symm, hYB⟩)
  rcases d with ⟨da, dt⟩ | ⟨da, dy⟩ | ⟨dt, dj⟩ | ⟨dt, dy⟩
  · -- Move W through both sums and average the outcome at the copy.
    have et := indep M hG hWT.symm htB hWB dt
    rw [expr, expr, mix_split M hWB hWT, union_comm B T, et,
      indep M hG hWA hWB hAB da.symm, mix_comm M hWA hAB hWB,
      mix_comm M hWT htB hWA, ← et, union_left_comm T W B,
      p_total M hWY (disjoint_union_right.mpr ⟨hWT, hWB⟩)]
  · exact ignore (.inr da) (dropY dy.symm)
  · exact ignore (.inl dt) (drop_joint M hG hWT hWY hWB htB hYB dt dj)
  · exact ignore (.inl dt) (dropY dy.symm)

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
    (hw : DSep G {t} (R 2) ∅) : H n G R := by
  apply GraphCond.Pruned.base
  right
  left
  have d : W_1.HoldsSets G R := by
    simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hR.treatment] using hw
  refine ⟨d, ?_⟩
  let S := regroup ![[0], [1], [3], []] R
  have e0 : S 0 = R 0 := by change roleUnion R [0] = _; simp [roleUnion]
  have e1 : S 1 = R 1 := by change roleUnion R [1] = _; simp [roleUnion]
  have e2 : S 2 = R 3 := by change roleUnion R [3] = _; simp [roleUnion]
  have e3 : S 3 = ∅ := by change roleUnion R [] = _; simp [roleUnion]
  let r : Fin 4 → Fin 4 := ![0, 1, 3, 2]
  have hr : ∀ i j, i ≠ j → r i ≠ r j := by decide
  have sub (i : Fin 4) : S i ⊆ R (r i) := by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl | rfl | rfl | rfl
    · rw [e0]; exact Subset.rfl
    · rw [e1]; exact Subset.rfl
    · rw [e2]; exact Subset.rfl
    · rw [e3]; exact empty_subset _
  have hs : Binding S t y := ⟨e0.trans hR.treatment, e1.trans hR.outcome,
    fun i j hij => disjoint_of_subset_left (sub i)
      (disjoint_of_subset_right (sub j) (hR.disjoint _ _ (hr _ _ hij)))⟩

  apply Front.necessary n G hG S t y hs
  intro card M x
  rw [← hv card M x, eval_expr M hR, expr_swap M (hR.disjoint 0 2 (by decide))
        (hR.disjoint 0 3 (by decide)) (hR.disjoint 2 1 (by decide)) (hR.disjoint 2 3 (by decide)),
      copy_marginal M hG (hR.disjoint 0 2 (by decide))
        (hR.disjoint 3 2 (by decide)) (.inl (by rwa [hR.treatment]))]
  simp only [Front.F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob,e0,e1,e2,e3,
    union_empty]
  apply sum_congr rfl
  intro z _
  have eh : cond M.joint ∅ (R 0) z = 1 := by
    rw [cond,empty_union,div_self (massPos M _ _)]
  rw [eh,one_mul]
  rfl

theorem via14 (hG : Acyclic G) (hR : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hw : DSep G {t} (R 3) (R 2)) : H n G R := by
  apply GraphCond.Pruned.base
  right
  right
  have d : W_2.HoldsSets G R := by
    simpa [W_2,Crit.HoldsSets,Mut.graphSets,roleUnion,hR.treatment] using hw
  refine ⟨d, ?_⟩
  let S := regroup ![[0], [1], [3]] R
  have e0 : S 0 = R 0 := by change roleUnion R [0] = _; simp [roleUnion]
  have e1 : S 1 = R 1 := by change roleUnion R [1] = _; simp [roleUnion]
  have e2 : S 2 = R 3 := by change roleUnion R [3] = _; simp [roleUnion]
  let r : Fin 3 → Fin 4 := ![0, 1, 3]
  have hr : ∀ i j, i ≠ j → r i ≠ r j := by decide
  have eq (i : Fin 3) : S i = R (r i) := by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · exact e0
    · exact e1
    · exact e2
  have hs : Binding S t y := ⟨e0.trans hR.treatment, e1.trans hR.outcome,
    fun i j hij => by rw [eq i, eq j]; exact hR.disjoint _ _ (hr _ _ hij)⟩

  apply Short.necessary n G hG S t y hs
  intro card M x
  rw [← hv card M x, eval_expr M hR, expr_swap M (hR.disjoint 0 2 (by decide))
        (hR.disjoint 0 3 (by decide)) (hR.disjoint 2 1 (by decide)) (hR.disjoint 2 3 (by decide)),
      copy_conditional M hG (hR.disjoint 0 2 (by decide))
        (hR.disjoint 3 2 (by decide)) (hR.disjoint 0 3 (by decide)) (by rwa [hR.treatment]),
      p_total M (hR.disjoint 0 1 (by decide)) (hR.disjoint 0 3 (by decide))]
  simp only [Short.F,Formula.bindSets,singleton_biUnion,SetFormula.eval_sum,SetFormula.eval_mul,
    SetFormula.eval_prob,e0,e1,e2]
  rfl

theorem directObs (hG : Acyclic G) (hR : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hw : DSep G {t} {y} (R 3)) : H n G R := by
  have d : DSep (under G {t}) {t} {y} ∅ := by
    apply noObsBias hG (by simpa [hR.treatment,hR.outcome] using hR.disjoint 1 0 (by decide))
    intro M x
    rw [← hv (fun _ => 2) M x,eval_expr M hR]
    have s : p M (R 1) (R 0 ∪ R 3) = p M (R 1) (R 3) :=
      funext (markov hG M (by rw [hR.treatment,hR.outcome]; exact hw.symm))
    rw [expr,s,p_skip M (hR.disjoint 0 2 (by decide)) (hR.disjoint 0 1 (by decide))
      (hR.disjoint 0 3 (by decide)),p_skip M (hR.disjoint 2 3 (by decide))
      (hR.disjoint 2 1 (by decide)) (hR.disjoint 2 3 (by decide)),← s,
      union_comm (R 0), p_total M (hR.disjoint 3 1 (by decide)) (hR.disjoint 3 0 (by decide)),
      hR.treatment,hR.outcome]
    rfl
  apply GraphCond.Pruned.base
  left
  exact Or.inl (by simpa [Crit.HoldsSets,Mut.graphSets,roleUnion,hR.treatment,hR.outcome]
    using And.intro hw d)

def Reduced (G : Graph (Fin n)) (R : Fin 4 → Finset (Fin n)) :=
  ∀ (i : Fin 2) (v : Fin n), v ∈ R i.succ.succ → ¬ (D i).HoldsSets G (isolateRole R i v)

theorem reduce (hG : Acyclic G)
    (main : ∀ (S : Fin 4 → Finset (Fin n)), Binding S t y →
      SetFormula.ValidAll G (F.bindSets S) t y → Reduced G S →
      ¬ DSep G {t} (S 2) ∅ → ¬ DSep G {t} (S 3) (S 2) →
      ¬ DSep G {t} {y} (S 3) → H n G S)
    (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y) : H n G R := by
  induction hm : (R 2 ∪ R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases h : Reduced G R
    · by_cases a : DSep G {t} (R 2) ∅
      · exact via17 hG hr hv a
      by_cases b : DSep G {t} (R 3) (R 2)
      · exact via14 hG hr hv b
      by_cases c : DSep G {t} {y} (R 3)
      · exact directObs hG hr hv c
      exact main R hr hv h a b c
    unfold Reduced at h
    push Not at h
    obtain ⟨i,v,hin,hd⟩ := h
    apply GraphCond.Pruned.step R i v hin hd
    obtain ⟨eu,hu⟩ := union_remove hr i v hin
    rw [eu,card_insert_of_notMem hu] at hm
    have hs := binding_remove hr i v
    refine ih _ (Nat.lt_succ_self _ |>.trans_eq hm) hs ?_ rfl
    intro card M x
    rw [eval_expr M hs,← removal hG M hr i v hin hd,← eval_expr M hr,hv card M x]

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
theorem wvalid (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (sc : Screens G y (insert t (R 3)) Z) (hy : y ∉ Z)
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
    rw [eval_score hr,Model.effect,M.doJoint_congr {t} (x0' := x)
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

theorem fullTransfer (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (sc : Screens G y (insert t (R 3)) Z) (hy : y ∉ Z)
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
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (sc : Screens G y (insert t (R 3)) Z) (hy : y ∉ Z) (ht : t ∈ Z)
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
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (sc : Screens G y (insert t (R 3)) Z) (hy : y ∉ Z) (ht : t ∈ Z)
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
  obtain ⟨a,ha,mu⟩ := hasSilent hg hr hv s hz tz N (cov _ tz)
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
open Tags
theorem necessary : Formula.SetNecessary F H := by
  intro n G hg R t y hr hv
  refine reduce hg ?_ hr hv
  intro S hs val red nta ntb ny
  obtain ⟨h,st⟩ := finalStable hg hs val red ny
  by_cases ht : t ∈ ancestors G (S 3)
  · exact (nta (downstream hg h st ht)).elim
  exact (ntb (screen (G₀ := G) hg h.ab.symm h.tb h.ta ht ⟨h,st⟩).symm).elim

end IdTheory.Discovered.Shape45

example : IdTheory.Formula.SetNecessary IdTheory.Discovered.Shape45.F IdTheory.Discovered.Shape45.H :=
  IdTheory.Discovered.Shape45.necessary

example : IdTheory.Formula.SetNecessaryMixed IdTheory.Discovered.Shape45.F IdTheory.Discovered.Shape45.H :=
  IdTheory.Formula.SetNecessary.mixed IdTheory.Discovered.Shape45.necessary

#print axioms IdTheory.Discovered.Shape45.necessary
