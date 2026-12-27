import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetNecessity

namespace IdTheory.Discovered.Shape00

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b) P(b | t) P(y | a)). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {3}) (.mul (.prob 3 {0}) (.prob 1 {2}))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {B} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({B} ⊥ {A} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {Y} | {} in G)) ∨ ((T ∈ An(Y) in G) ∧ ¬(T ∈ An(Y) in G[bar B]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ (B ∈ An(A) in G) ∧ ({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {A} | {} in G[under B]) ∧ ({A} ⊥ {Y} | {} in G[under A]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [3] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [3] [2] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.anc ⟨[], []⟩ 0 1) (.and (.not (.anc ⟨[3], []⟩ 0 1)) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.and (.anc ⟨[], []⟩ 3 2) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.and (.dsep ⟨[], [3]⟩ [3] [2] []) (.dsep ⟨[], [2]⟩ [2] [1] []))))))))))

/-- When a variable `C` may be removed, from A: (({B} ⊥ {C} | {A} in G) ∨ ({Y} ⊥ {C} | {A} in G)); from B: (({A} ⊥ {C} | {B} in G) ∨ ({T} ⊥ {C} | {B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [2])), (.or (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [0] [4] [3]))]

/-- A step to Σ_{a} P(a | t) P(y | a): ({A} ⊥ {T} | {B} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [2] [0] [3])

/-- Its criterion: ((({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {A} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G))). -/
def C_1 : Crit 3 := (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [2] [])) (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))))

/-- Its removals: (({T} ⊥ {B} | {A} in G) ∨ ({Y} ⊥ {B} | {A} in G)). -/
def D_1 : Fin 1 → Crit 4 := ![(.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [3] [2]))]

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.viaWhole W_1 ![[0], [1], [2]] (C_1.pruned D_1))) D
/- Proof outline

After each permitted removal we retain validity for every choice of
finite state spaces. In the reduced graph the three-assignment witnesses
constrain the ancestral families that can connect the two roles.

If the outcome component at A does not reach B, the opposite component
cannot reach A either. The one-set step or the separation branch of C
then applies. Otherwise escapeZone constructs connections between the
terminal families in the two roles.

For these families we perturb a product model with independent signs.
The endpoint regressions and intervention average stay fixed. Expanding
the remaining joint moment forces it to vanish for centered local tests.
Independent coordinates for different terminals reduce this constraint
to one terminal. Varying its binary table and isolating a denominator
then gives a separation that contradicts its connection to the endpoint.
-/

-- The necessary direction for the one-set step, from SetShape14.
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
    simp only [chain M A B v, he, const_cond M.joint ha hb]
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
    simp only [chain M B {t} v, he, const_cond M.joint hb htB]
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

private theorem dropA_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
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

private theorem reduce_necessary (hG : Acyclic G)
    (base : ∀ R : Fin 4 → Finset (Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y →
      Reduced G t y (R 2) (R 3) → H n G R)
    (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    H n G R := by
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases rem : ∃ i : Fin 2, ∃ v ∈ R i.succ.succ,
        (D i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i,v,hin,hd⟩ := rem
      apply GraphCond.Pruned.step R i v hin hd
      refine ih _ ((size_remove i v hin).trans_eq hm) (removed hr i v) ?_ rfl
      intro card M x
      rw [← removal_preserves hG hr i v hin hd, hv card M x]
    · refine base R hr hv ⟨?_,?_⟩
      · intro v h
        exact not_or.mp (fun hh => rem ⟨0,v,h,(dropA_iff G hr v).mpr hh⟩)
      · intro v h
        exact not_or.mp (fun hh => rem ⟨1,v,h,(dropB_iff G hr v).mpr hh⟩)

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

private theorem viaA (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (h : DSep G (R 2) {t} (R 3)) :
    H n G R := by
  obtain ⟨_,_,tb,_,yb,ab⟩ := apart hr
  let S : Fin 3 → Finset (Fin n) := regroup ![[0], [1], [2]] R
  have he (i : Fin 3) : S i = R i.castSucc := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> simp [S,regroup,roleUnion]
  have hs : Binding S t y := by
    refine ⟨(he 0).trans hr.treatment,(he 1).trans hr.outcome,fun i j hij => ?_⟩
    rw [he,he]
    exact hr.disjoint _ _ (fun e => hij (Fin.castSucc_injective _ e))
  apply GraphCond.Pruned.base
  right
  refine ⟨?_,Short.necessary n G hG S t y hs ?_⟩
  · simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment] using h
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
    (right : ¬ Crossing G (R 2) (R 3) y) : H n G R := by
  obtain ⟨_,_,tb,ya,_,ab⟩ := apart hr
  by_cases a : t ∈ ancestors G (R 3)
  · exact viaA hG hr hv (via_noCross left ab.symm a)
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
  apply GraphCond.Pruned.base
  left
  change C.HoldsSets G R
  simp [C,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome,
    mem_ancestors_singleton_iff,ty,sep]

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

theorem necessary : Formula.SetNecessary F H := by
  intro n G hG R t y hr hv
  refine reduce_necessary hG ?_ hr hv
  intro S hs val red
  obtain ⟨_,_,tb,ya,_,ab⟩ := apart hs
  by_cases crossing : Crossing G (S 2) (S 3) y
  case neg =>
    have left := reverseCross hG ab ya red.1 crossing
      (fun _ => leftContact hG hs val) (fun _ => leftEnd hG hs val)
    exact noCrossCase hG hs val red left crossing
  obtain ⟨N⟩ := existsPatch hG hs val red crossing
  obtain ⟨i,lt,mu⟩ := quietTip hG hs val N
  rcases N.tips i lt with ⟨a,c⟩|⟨b,c⟩
  · exact (noQuiet hG lt.1 a ya c mu).elim
  exact (noQuiet hG lt.1 b tb c (mirrorQuiet mu)).elim

end IdTheory.Discovered.Shape00

example : IdTheory.Formula.SetNecessary IdTheory.Discovered.Shape00.F IdTheory.Discovered.Shape00.H :=
  IdTheory.Discovered.Shape00.necessary

example : IdTheory.Formula.SetNecessaryMixed IdTheory.Discovered.Shape00.F IdTheory.Discovered.Shape00.H :=
  IdTheory.Formula.SetNecessary.mixed IdTheory.Discovered.Shape00.necessary

#print axioms IdTheory.Discovered.Shape00.necessary
