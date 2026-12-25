import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula

namespace IdTheory.Discovered.Shape09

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

end IdTheory.Discovered.Shape09

example : IdTheory.Formula.SetNecessary IdTheory.Discovered.Shape09.F (IdTheory.Crit.pruned IdTheory.Discovered.Shape09.C IdTheory.Discovered.Shape09.D) :=
  IdTheory.Discovered.Shape09.necessary

example : IdTheory.Formula.SetNecessaryMixed IdTheory.Discovered.Shape09.F (IdTheory.Crit.pruned IdTheory.Discovered.Shape09.C IdTheory.Discovered.Shape09.D) :=
  IdTheory.Formula.SetNecessary.mixed IdTheory.Discovered.Shape09.necessary

#print axioms IdTheory.Discovered.Shape09.necessary
