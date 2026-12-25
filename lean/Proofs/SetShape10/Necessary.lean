import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula

namespace IdTheory.Discovered.Shape10

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b | t) P(y | a, b, t)). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 {0}) (.prob 1 {0, 2, 3}))))

/-- The criterion: (({Y} ⊥ {T} | {} in G[under T]) ∧ (({A} ⊥ {B} | {T} in G) ∨ ({Y} ⊥ {A} | {B, T} in G) ∨ ({Y} ⊥ {B} | {A, T} in G))). -/
def C : Crit 4 := (.and (.dsep ⟨[], [0]⟩ [1] [0] []) (.or (.dsep ⟨[], []⟩ [2] [3] [0]) (.or (.dsep ⟨[], []⟩ [1] [2] [3, 0]) (.dsep ⟨[], []⟩ [1] [3] [2, 0]))))

/-- When a variable `C` may be removed, from A: (({B} ⊥ {C} | {T, A} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); from B: (({A} ⊥ {C} | {T, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]
/-!
## Necessity for Shape 10

The Markov, interpolation and support lemmas are adapted from SetShape06.
The fork argument is adapted from the single-variable proof of Shape10.

After the removal induction it suffices to treat reduced bindings. The fork
argument forces the observational identity. In the rest of the proof write
S for the two summed sets together with t, and U for the ancestors of S.

* `good_front` propagates the observational identity from y back to the
  variables in U that can send information to y from the boundary of U.
* `mono_block` restricts the graph to one connected group of families
  containing such a variable outside S. The pole argument shows that the
  group cannot touch both A and B.
* `independent` separates the two resulting parts of the boundary.
  `reduced_sep` extends the separation to all of A and B by showing that
  every ancestral sink outside the treatment must lie on the boundary.
-/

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
    cond P A {t} z * (cond P B {t} z * cond P {y} (insert t (A ∪ B)) z)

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

private theorem score_swap (P : (∀ i, Fin (card i)) → ℝ) (x : ∀ i, Fin (card i)) :
    score P t y A B x = score P t y B A x := by
  unfold score
  rw [union_comm B]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

private theorem delA (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hd : DSep G B {v} (insert t A) ∨ DSep G {y} {v} (insert t (A ∪ B)))
    (x : ∀ i, Fin (card i)) :
    score M.joint t y (insert v A) B x = score M.joint t y A B x := by
  have ht' : v ∉ ({t} : Finset (Fin n)) := by simp [ht]
  have hy' : v ∉ ({y} : Finset (Fin n)) := by simp [hy]
  have hu : v ∉ insert t (A ∪ B) := by simp [ht,ha,hb]
  unfold score
  rw [insert_union, sum_off_insert (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  simp only [const_cond M.joint hb ht', insert_comm t v]
  rcases hd with hd | hd
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {v} (A ∪ {t}) w = cond M.joint {v} (insert t (A ∪ B)) w := by
      rw [union_comm A, singleton_union, union_comm A B, ← union_insert]
      exact (globalMarkov hG M hd.symm w).symm
    simp only [chain M A {t} v, he, const_cond M.joint ha ht']
    rw [← tot M {y} _ hy' hu z, mul_sum, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {y} (insert v (insert t (A ∪ B))) w =
          cond M.joint {y} (insert t (A ∪ B)) w := globalMarkov hG M hd w
    simp only [he, const_cond M.joint hy' hu, ← sum_mul]
    rw [sum_cond_added _ _ _ ha ht']

private theorem delB (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hd : DSep G A {v} (insert t B) ∨ DSep G {y} {v} (insert t (A ∪ B)))
    (x : ∀ i, Fin (card i)) :
    score M.joint t y A (insert v B) x = score M.joint t y A B x := by
  rw [score_swap,score_swap (A := A) (B := B)]
  rw [union_comm] at hd
  exact delA hG M hb ha ht hy hd x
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
    DSep G (R 2) {v} (insert t (R 3 \ {v})) ∨ DSep G {y} {v} (insert t (R 2 ∪ (R 3 \ {v}))) := by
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
  (∀ v ∈ B, ¬ DSep G A {v} (insert t (B \ {v})) ∧ ¬ DSep G {y} {v} (insert t (A ∪ (B \ {v}))))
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
    DSep (under G {t}) {y} {t} ∅ ∧
    (DSep G (R 2) (R 3) {t} ∨ DSep G {y} (R 2) (insert t (R 3)) ∨
      DSep G {y} (R 3) (insert t (R 2))) := by
  simp [C, Crit.HoldsSets, Mut.graphSets, roleUnion, hr.treatment, hr.outcome]
end Sets
private def Via {n : ℕ} (G : Graph (Fin n)) :=
  Relation.ReflTransGen (fun i j => i ∈ G j)

private theorem iterate_mem_closed {α : Type*} [DecidableEq α]
    (f : Finset α → Finset α) (P : α → Prop)
    (hstep : ∀ S, (∀ i ∈ S, P i) → ∀ i ∈ f S, P i)
    (k : ℕ) (S : Finset α) (hS : ∀ i ∈ S, P i) :
    ∀ i ∈ f^[k] S, P i := by
  induction k with
  | zero => exact hS
  | succ k hk =>
    rw [Function.iterate_succ_apply']
    exact hstep _ hk

/-- A moral path between two marginally connected vertices implies a
common directed ancestor. -/
private theorem marginal_sep_of_no_fork {n : ℕ} (G : Graph (Fin n)) (x y : Fin n)
    (hne : ¬ ∃ i, Via G i x ∧ Via G i y) : DSep G {x} {y} ∅ := by
  have one (u v : Fin n) (h : ¬ ∃ i, Via G i u ∧ Via G i v) :
      DSepDir G {u} {v} ∅ := by
    let S : Finset (Fin n) := ancestors G ({u} ∪ {v} ∪ ∅)
    have hS : ∀ i ∈ S, Via G i u ∨ Via G i v := by
      apply iterate_mem_closed
      · intro U hU i hi
        simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hi
        rcases hi with hi | hi
        · exact hU _ hi
        · obtain ⟨j, hj, hij⟩ := hi
          exact (hU j hj).imp (fun hju => hju.head hij) (fun hjv => hjv.head hij)
      · intro i hi
        rcases (show i = u ∨ i = v by simpa using hi) with rfl | rfl
        · exact Or.inl Relation.ReflTransGen.refl
        · exact Or.inr Relation.ReflTransGen.refl
    have hstep : ∀ U : Finset (Fin n), (∀ i ∈ U, Via G i u) →
        ∀ i ∈ addNeighbours G S ∅ U, Via G i u := by
      intro U hU j hj
      simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and] at hj
      rcases hj with hj | hj
      · exact hU _ hj
      · obtain ⟨_, i, hi, hiS, hjS, hadj⟩ := hj
        have hiu := hU i hi
        have promote (c : Fin n) (hc : c ∈ S) (hic : i ∈ G c) : Via G c u :=
          (hS c hc).resolve_right (fun hcv => h ⟨i, hiu, hcv.head hic⟩)
        rcases hadj with hji | hij | ⟨c, hc, hic, hjc⟩
        · exact hiu.head hji
        · exact promote j hjS hij
        · exact (promote c hc hic).head hjc
    unfold DSepDir
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hiv : i = v := by simpa using hj
    subst i
    apply h
    refine ⟨v, ?_, Relation.ReflTransGen.refl⟩
    exact iterate_mem_closed _ _ hstep _ _
      (fun j hj => by have : j = u := by simpa using hj
                      subst j; exact Relation.ReflTransGen.refl) _ hi
  exact ⟨one x y hne, one y x (fun ⟨i, hiy, hix⟩ => hne ⟨i, hix, hiy⟩)⟩

private theorem binary_copy_norm (m : ℕ) (hm : m = 2) (u : Fin m) (e : ℝ) :
    (∑ v : Fin m, if v.val = u.val then 1 - e else e) = 1 := by
  subst m
  rw [Fin.sum_univ_two]
  have hu : u = 0 ∨ u = 1 := by omega
  rcases hu with rfl | rfl <;> norm_num

private theorem forced_zero_cond {n : ℕ} {d : Fin n → ℕ}
    (P : (∀ i, Fin (d i)) → ℝ) (x : ∀ i, Fin (d i)) (L E : ℝ) (t : Fin n)
    (hL : 0 < L) (hE0 : 0 ≤ E) (hPx : L ≤ P x) (hP : ∀ z, 0 ≤ P z)
    (hE : (Fintype.card (∀ i, Fin (d i)) : ℝ) * E ≤ L / 8)
    (hsmall : ∀ u z, z t = x t → z u ≠ x u → P z ≤ E)
    (u : Finset (Fin n)) (D : Finset (Fin n)) (ht : t ∈ D) :
    7 / 8 ≤ cond P u D x := by
  classical
  let K := fun z : ∀ i, Fin (d i) => ∀ i ∈ D, z i = x i
  let W : Finset (∀ i, Fin (d i)) := univ.filter K
  let R : ℝ := ∑ z ∈ W.filter (fun z => ¬ ∀ i ∈ u, z i = x i), P z
  have hdecomp : marg P (u ∪ D) x + R = marg P D x := by
    calc
      marg P (u ∪ D) x + R = (∑ z ∈ W.filter (fun z => ∀ i ∈ u, z i = x i), P z) + R := by
        congr 1
        unfold marg
        apply sum_congr _ (fun _ _ => rfl)
        ext z
        simp [W, K, and_comm, or_imp, forall_and]
      _ = ∑ z ∈ W, P z := by
        simpa only [R] using (sum_filter_add_sum_filter_not W (fun z => ∀ i ∈ u, z i = x i) P)
      _ = marg P D x := by
        unfold marg
        apply sum_congr _ (fun _ _ => rfl)
        ext z
        simp [W, K]
  have hden : L ≤ marg P D x := hPx.trans (single_le_sum (fun z _ => hP z) (by simp))
  have hR : R ≤ L / 8 := by
    let Q := W.filter (fun z => ¬ ∀ i ∈ u, z i = x i)
    have hs : ∑ z ∈ Q, P z ≤ ∑ z ∈ Q, E := by
      apply sum_le_sum
      intro z hz
      obtain ⟨hzD, hzu⟩ := mem_filter.mp hz
      push Not at hzu
      obtain ⟨i,_,ne⟩ := hzu
      exact hsmall i z ((mem_filter.mp hzD).2 t ht) ne
    have hc : (Q.card : ℝ) ≤ (Fintype.card (∀ i, Fin (d i)) : ℝ) := by
      exact_mod_cast (Finset.card_le_univ Q)
    exact hs.trans (by simpa using (mul_le_mul_of_nonneg_right hc hE0).trans hE)
  rw [cond, le_div_iff₀ (hL.trans_le hden)]
  linarith

private theorem effect_half_by_flip {n : ℕ} {d : Fin n → ℕ}
    {G : Graph (Fin n)} (M : Model G fun i => Fin (d i)) (hG : Acyclic G)
    (t y : Fin n) (x : ∀ i, Fin (d i))
    (hy : d y = 2) (hxy : (x y).val = 0)
    (flip : (∀ i, Fin (d i)) → (∀ i, Fin (d i)))
    (hinv : Function.Involutive flip)
    (hyflip : ∀ z, (flip z) y = (z y).rev)
    (hpres : ∀ z, M.doJoint {t} x (flip z) = M.doJoint {t} x z) :
    M.effect t y x = 1 / 2 := by
  classical
  let P := M.doJoint {t} x
  let p := fun z : ∀ i, Fin (d i) => z y = x y
  have hswap : ∀ z, p z ↔ ¬ p (flip z) := by
    intro z
    have hval : ((flip z) y).val = 2 - ((z y).val + 1) := by
      rw [hyflip, Fin.val_rev]
      omega
    have hlt := (z y).isLt
    simp only [p, Fin.ext_iff, hxy, hval]
    omega
  have heq : ∑ z ∈ univ.filter p, P z = ∑ z ∈ univ.filter (fun z => ¬ p z), P z := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Fintype.sum_equiv (hinv.toPerm flip) _ _ (fun z => ?_)
    change (if p z then P z else 0) = if ¬ p (flip z) then P (flip z) else 0
    rw [show P (flip z) = P z from hpres z]
    simp only [← hswap]
  have htotal := sum_filter_add_sum_filter_not (univ : Finset (∀ i, Fin (d i))) p P
  rw [← heq, M.sum_doJoint hG] at htotal
  calc
    M.effect t y x = ∑ z ∈ univ.filter p, P z := by
      unfold Model.effect marg
      apply sum_congr _ (fun _ _ => rfl)
      ext z
      simp [p]
    _ = 1 / 2 := by linarith

/-- On the descendants of the common ancestor, use noisy binary copies
along a selected parent at each node. Every other node has one value. -/
private theorem not_valid_of_fork {n : ℕ} (G : Graph (Fin n))
    (hG : Acyclic G) {R : Fin 4 → Finset (Fin n)} {t y : Fin n} (hr : Binding R t y)
    (fork : ∃ s, Via (under G {t}) s t ∧ Via (under G {t}) s y) :
    ¬ SetFormula.ValidAll G (F.bindSets R) t y := by
  classical
  obtain ⟨s, hsT, hsY⟩ := fork
  let a := R 2
  let b := R 3
  have hty : t ≠ y := (apart hr).1
  let H := under G {t}
  have no_t (i : Fin n) : t ∉ H i := by simp [H, under]
  obtain ⟨rk, hrk⟩ := hG
  have hsub : H.Sub G := fun _ _ hi => (mem_sdiff.mp hi).1
  have hH : Acyclic H := ⟨rk, fun i j hj => hrk i j (hsub i hj)⟩
  let S := fun i => Via H s i
  let active := fun i => S i ∧ i ≠ s
  have hp_exists : ∀ i, active i → ∃ j, S j ∧ j ∈ H i := by
    intro i hi
    exact hi.1.cases_tail.resolve_left hi.2
  let p := fun i => if h : active i then (hp_exists i h).choose else s
  have hp (i : Fin n) (hi : active i) : S (p i) ∧ p i ∈ H i := by
    simpa [p, hi] using (hp_exists i hi).choose_spec
  let d := fun i => if S i then 2 else 1
  have dpos (i : Fin n) : 0 < d i := by simp only [d]; split <;> decide
  have d2 (i : Fin n) (hi : S i) : d i = 2 := ite_eq_left hi
  let x : ∀ i, Fin (d i) := fun i => ⟨0, dpos i⟩
  let L : ℝ := (1 / 2) ^ n
  have hL : 0 < L := pow_pos (by norm_num) _
  have hL1 : L ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let N : ℝ := Fintype.card (∀ i, Fin (d i))
  have hN : 0 ≤ N := Nat.cast_nonneg _
  let e : ℝ := L / (8 * (N + 1))
  have hNd : 0 < 8 * (N + 1) := by linarith
  have he0 : 0 < e := div_pos hL hNd
  have he2 : e ≤ 1 / 2 := by
    apply (div_le_iff₀ hNd).mpr
    linarith
  let table := fun (i : Fin n) (z : ∀ i, Fin (d i)) (v : Fin (d i)) =>
    if active i then (if v.val = (z (p i)).val then 1 - e else e) else (d i : ℝ)⁻¹
  let M : Model H (fun i => Fin (d i)) := {
    cpt := table
    local_ i z z' h := by
      funext v
      by_cases hi : active i
      · simp [table, hi, h (p i) (hp i hi).2]
      · simp [table, hi]
    pos i z v := by
      unfold table
      split_ifs
      · linarith
      · exact he0
      · exact inv_pos.mpr (Nat.cast_pos.mpr (dpos i))
    norm i z := by
      by_cases hi : active i
      · simp only [table, hi, ite_true]
        exact binary_copy_norm (d i) (d2 i hi.1)
          ⟨(z (p i)).val, by
            have hj := (z (p i)).isLt
            have h₁ := d2 (p i) (hp i hi).1
            have h₂ := d2 i hi.1
            omega⟩ e
      · simp only [table, hi, ite_false, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (dpos i)))
    }
  have htab_le (i : Fin n) (z : ∀ i, Fin (d i)) : M.cpt i z (z i) ≤ 1 := by
    change table i z (z i) ≤ 1
    unfold table
    split_ifs
    · linarith
    · linarith
    · exact inv_le_one_of_one_le₀ (by exact_mod_cast dpos i)
  have hPx : L ≤ M.joint x := by
    unfold Model.joint L
    have hprod : (∏ _i : Fin n, (1 / 2 : ℝ)) = (1 / 2) ^ n := by simp
    rw [← hprod]
    apply prod_le_prod₀ (fun _ _ => by norm_num)
    intro i _
    change 1 / 2 ≤ table i x (x i)
    by_cases hi : active i
    · simp only [table, hi, ite_true, x]
      linarith
    · simp only [table, hi, ite_false]
      unfold d
      split <;> norm_num
  have hsmall : ∀ u z, z t = x t → z u ≠ x u → M.joint z ≤ e := by
    intro u z hzt hzu
    have huS : S u := by
      by_contra hu
      have hlt := (z u).isLt
      have hd : d u = 1 := ite_eq_right hu
      apply hzu
      apply Fin.ext
      change (z u).val = 0
      omega
    have hbad : ∃ i, active i ∧ (z i).val ≠ (z (p i)).val := by
      by_contra! heq
      have hall : ∀ k i, rk i = k → S i → (z i).val = (z s).val := by
        intro k
        induction k using Nat.strong_induction_on with
        | ind k ih =>
          intro i hik hi
          by_cases his : i = s
          · exact congrArg (fun j => (z j).val) his
          · let ha : active i := ⟨hi, his⟩
            have hpk : rk (p i) < k := by
              have := hrk i (p i) (hsub i (hp i ha).2)
              omega
            exact (heq i ha).trans (ih _ hpk _ rfl (hp i ha).1)
      have hv := (hall _ _ rfl huS).trans (hall _ _ rfl hsT).symm
      apply hzu
      apply Fin.ext
      rw [hv, hzt]
    obtain ⟨i, hi, hzi⟩ := hbad
    have hti : M.cpt i z (z i) = e := by
      change table i z (z i) = e
      simp [table, hi, hzi]
    unfold Model.joint
    rw [← prod_erase_mul _ _ (mem_univ i), hti]
    exact mul_le_of_le_one_left he0.le
      (prod_le_one₀ (fun j _ => (M.pos j z (z j)).le) (fun j _ => htab_le j z))
  have hNE : N * e ≤ L / 8 := by
    change N * (L / (8 * (N + 1))) ≤ L / 8
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hNd).mpr
    linarith
  have hcond (i : Finset (Fin n)) (D : Finset (Fin n)) (ht : t ∈ D) :
      7 / 8 ≤ cond M.joint i D x :=
    forced_zero_cond _ _ _ _ _ hL he0.le hPx
      (fun z => prod_nonneg (fun j _ => (M.pos j z (z j)).le)) hNE hsmall _ _ ht
  let flip := fun (z : ∀ i, Fin (d i)) i => if i = t then z i else (z i).rev
  have hflip : Function.Involutive flip := by
    intro z
    funext i
    by_cases hi : i = t <;> simp [flip, hi]
  have hpres (z : ∀ i, Fin (d i)) :
      M.doJoint {t} x (flip z) = M.doJoint {t} x z := by
    unfold Model.doJoint
    simp only [mem_singleton, forall_eq, flip, ite_true]
    split_ifs <;> try rfl
    apply prod_congr rfl
    intro i hi
    have hit : i ≠ t := by simpa using hi
    change table i (flip z) (flip z i) = table i z (z i)
    by_cases ha : active i
    · have hpt : p i ≠ t := fun h => no_t i (by simpa [h] using (hp i ha).2)
      have hcard := d2 i ha.1
      have hcardp := d2 (p i) (hp i ha).1
      have hval (j : Fin n) (hj : j ≠ t) (hj2 : d j = 2) :
          (flip z j).val = 2 - ((z j).val + 1) := by
        simp only [flip, hj, ite_false, Fin.val_rev]
        omega
      have heq : ((flip z i).val = (flip z (p i)).val) ↔ (z i).val = (z (p i)).val := by
        rw [hval i hit hcard, hval (p i) hpt hcardp]
        have hlti := (z i).isLt
        have hltp := (z (p i)).isLt
        omega
      simp [table, ha, heq]
    · simp [table, ha]
  have heffect : M.effect t y x = 1 / 2 :=
    effect_half_by_flip M hH t y x (d2 y hsY) rfl flip hflip
      (fun _ => ite_eq_right hty.symm) hpres
  intro hv
  have hvx := hv d (M.lift hsub) x
  rw [eval_score hr] at hvx
  change score M.joint t y a b x = M.effect t y x at hvx
  have hcond_nonneg (i : Finset (Fin n)) (D : Finset (Fin n)) (z : ∀ i, Fin (d i)) :
      0 ≤ cond M.joint i D z := by
    unfold cond marg Model.joint
    exact div_nonneg (sum_nonneg fun w _ => prod_nonneg fun j _ => (M.pos j w (w j)).le)
      (sum_nonneg fun w _ => prod_nonneg fun j _ => (M.pos j w (w j)).le)
  have hlower : (7 / 8 : ℝ) ^ 3 ≤ score M.joint t y a b x := by
    calc
      (7 / 8 : ℝ) ^ 3 ≤ cond M.joint a {t} x * cond M.joint b {t} x *
          cond M.joint {y} (insert t (a ∪ b)) x := by
        rw [pow_succ, pow_two]
        exact mul_le_mul
          (mul_le_mul (hcond a _ (by simp)) (hcond b _ (by simp))
            (by norm_num) (hcond_nonneg a _ x))
          (hcond {y} _ (by simp)) (by norm_num) (mul_nonneg (hcond_nonneg a _ x) (hcond_nonneg b _ x))
      _ ≤ score M.joint t y a b x := by
        simp only [score, ← mul_assoc]
        apply single_le_sum (fun z _ => mul_nonneg
          (mul_nonneg (hcond_nonneg _ _ _) (hcond_nonneg _ _ _)) (hcond_nonneg _ _ _))
        simp [off]
  rw [hvx, heffect] at hlower
  norm_num at hlower

private theorem sum_off_mul_disjoint {n : ℕ} {d : Fin n → ℕ}
    (U W : Finset (Fin n)) (hUW : Disjoint U W) (x : ∀ i, Fin (d i))
    (f g : (∀ i, Fin (d i)) → ℝ)
    (hf : ∀ z z', (∀ i ∉ W, z i = z' i) → f z = f z')
    (hg : ∀ z z', (∀ i ∉ U, z i = z' i) → g z = g z') :
    (∑ z ∈ off (U ∪ W) x, f z * g z) =
      (∑ z ∈ off U x, f z) * (∑ z ∈ off W x, g z) := by
  classical
  let restrict := fun (S : Finset (Fin n)) (z : ∀ i, Fin (d i)) i =>
    if i ∈ S then z i else x i
  let merge := fun (p : (∀ i, Fin (d i)) × (∀ i, Fin (d i))) i =>
    if i ∈ U then p.1 i else p.2 i
  rw [sum_mul_sum, ← sum_product']
  refine sum_nbij' (fun z => (restrict U z, restrict W z)) merge ?_ ?_ ?_ ?_ ?_
  · intro z _
    simp only [mem_product, off, mem_filter, mem_univ, true_and]
    exact ⟨fun i hi => ite_eq_right hi, fun i hi => ite_eq_right hi⟩
  · intro p hp
    simp only [mem_product, off, mem_filter, mem_univ, true_and] at hp ⊢
    intro i hi
    have hu : i ∉ U := fun hh => hi (mem_union_left _ hh)
    exact (ite_eq_right hu).trans (hp.2 i (fun hh => hi (mem_union_right _ hh)))
  · intro z hz
    simp only [off, mem_filter, mem_univ, true_and] at hz
    funext i
    by_cases hi : i ∈ U
    · simp [merge, restrict, hi]
    · by_cases hw : i ∈ W
      · simp [merge, restrict, hi, hw]
      · simp [merge, restrict, hi, hw, hz i (by simp [hi, hw])]
  · intro p hp
    simp only [mem_product, off, mem_filter, mem_univ, true_and] at hp
    apply Prod.ext <;> funext i
    · by_cases hi : i ∈ U
      · simp [restrict, merge, hi]
      · simp [restrict, merge, hi, hp.1 i hi]
    · by_cases hw : i ∈ W
      · have hu : i ∉ U := fun hi => disjoint_left.mp hUW hi hw
        simp [restrict, merge, hu, hw]
      · simp [restrict, merge, hw, hp.2 i hw]
  · intro z hz
    simp only [off, mem_filter, mem_univ, true_and] at hz
    congr 1
    · apply hf
      intro i hi
      by_cases hu : i ∈ U
      · simp [restrict, hu]
      · simp [restrict, hu, hz i (by simp [hu, hi])]
    · apply hg
      intro i hi
      by_cases hw : i ∈ W
      · simp [restrict, hw]
      · simp [restrict, hw, hz i (by simp [hw, hi])]

/-- Marginalization can eliminate all tables outside a parent-closed set
of the free variables, while keeping an integrand that depends on the
retained and fixed variables. -/
private theorem sum_off_eliminate {n : ℕ} {V : Fin n → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    {G : Graph (Fin n)} (M : Model G V) (hG : Acyclic G)
    (x : ∀ i, V i) (U : Finset (Fin n))
    (f : (∀ i, V i) → ℝ)
    (R : Finset (Fin n)) (hRU : R ⊆ U)
    (hf : ∀ z z', (∀ i ∉ U \ R, z i = z' i) → f z = f z')
    (hR : ∀ i ∈ R, ∀ j ∈ G i, j ∈ U → j ∈ R) :
    (∑ z ∈ off U x, f z * ∏ i ∈ U, M.cpt i z (z i)) =
      ∑ z ∈ off R x, f z * ∏ i ∈ R, M.cpt i z (z i) := by
  classical
  obtain ⟨rk, hrk⟩ := hG
  induction U using Finset.strongInduction with
  | H U ih =>
    by_cases heq : U = R
    · subst U
      rfl
    have hex : (U \ R).Nonempty := by
      apply ne_empty_iff_nonempty.mp
      exact fun h => heq (Subset.antisymm (sdiff_eq_empty_iff_subset.mp h) hRU)
    obtain ⟨m, hm, hmax⟩ := (U \ R).exists_max_image rk hex
    have hmU : m ∈ U := (mem_sdiff.mp hm).1
    have hmR : m ∉ R := (mem_sdiff.mp hm).2
    have hchild : ∀ i ∈ U.erase m, m ∉ G i := by
      intro i hi hmi
      by_cases hiR : i ∈ R
      · exact hmR (hR i hiR m hmi hmU)
      · have hi' : i ∈ U \ R := mem_sdiff.mpr ⟨mem_of_mem_erase hi, hiR⟩
        exact (not_lt_of_ge (hmax i hi')) (hrk i m hmi)
    have hsum : (∑ z ∈ off U x, f z * ∏ i ∈ U, M.cpt i z (z i)) =
        ∑ z ∈ off (U.erase m) x, f z * ∏ i ∈ U.erase m, M.cpt i z (z i) := by
      conv_lhs => rw [← insert_erase hmU, sum_off_insert (notMem_erase m U)]
      apply sum_congr rfl
      intro z _
      calc
        (∑ v : V m, f (Function.update z m v) *
            ∏ i ∈ insert m (U.erase m),
              M.cpt i (Function.update z m v) (Function.update z m v i)) =
          (∑ v : V m, M.cpt m z v) * (f z * ∏ i ∈ U.erase m, M.cpt i z (z i)) := by
          rw [sum_mul]
          apply sum_congr rfl
          intro v _
          have hfv : f (Function.update z m v) = f z := hf _ _ fun i hi =>
            Function.update_of_ne (by rintro rfl; exact hi hm) ..
          have hvm : M.cpt m (Function.update z m v) = M.cpt m z :=
            M.local_ m _ _ fun j hj =>
              Function.update_of_ne (fun h : j = m => lt_irrefl _ (hrk m m (h ▸ hj))) ..
          have hvi : ∀ i ∈ U.erase m,
              M.cpt i (Function.update z m v) (Function.update z m v i) =
                M.cpt i z (z i) := by
            intro i hi
            rw [Function.update_of_ne (ne_of_mem_erase hi)]
            exact congrFun (M.local_ i (Function.update z m v) z fun j hj =>
              Function.update_of_ne (fun h : j = m => hchild i hi (h ▸ hj)) ..) (z i)
          rw [hfv, prod_insert (notMem_erase m U), hvm, Function.update_self,
            prod_congr rfl hvi]
          ac_rfl
        _ = f z * ∏ i ∈ U.erase m, M.cpt i z (z i) := by rw [M.norm, one_mul]
    rw [hsum]
    exact ih _ (erase_ssubset hmU)
      (fun i hi => mem_erase.mpr ⟨fun he => hmR (he ▸ hi), hRU hi⟩)
      (fun z z' h => hf z z' fun i hi => h i (fun hi' =>
        hi (mem_sdiff.mpr ⟨mem_of_mem_erase (mem_sdiff.mp hi').1, (mem_sdiff.mp hi').2⟩)))
      (fun i hi j hj hjU => hR i hi j hj (mem_of_mem_erase hjU))

/-- The parent-closed groups relevant to the treatment likelihood and
outcome separate once the treatment coordinate is fixed. -/
private theorem cond_eq_effect_of_no_fork {n : ℕ} {d : Fin n → ℕ}
    {G : Graph (Fin n)} (M : Model G fun i => Fin (d i)) (hG : Acyclic G)
    (t y : Fin n) (x : ∀ i, Fin (d i))
    (hno : ¬ ∃ i, Via (under G {t}) i t ∧ Via (under G {t}) i y) :
    cond M.joint {y} {t} x = M.effect t y x := by
  classical
  let H := under G {t}
  let U : Finset (Fin n) := univ \ {t}
  let P := U.filter (fun i => Via H i t)
  let Q := U.filter (fun i => Via H i y)
  have hyt : y ≠ t := fun h => hno ⟨y, h ▸ Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  have hyQ : y ∈ Q := mem_filter.mpr ⟨by simpa [U], Relation.ReflTransGen.refl⟩
  have hPQ : Disjoint P Q := disjoint_left.mpr fun i hp hq =>
    hno ⟨i, (mem_filter.mp hp).2, (mem_filter.mp hq).2⟩
  have hPU : P ⊆ U := filter_subset _ _
  have hQU : Q ⊆ U := filter_subset _ _
  have hclosed (w : Fin n) (i : Fin n) (hi : i ∈ U.filter (fun j => Via H j w))
      (j : Fin n) (hj : j ∈ G i) (hjU : j ∈ U) : j ∈ U.filter (fun j => Via H j w) := by
    apply mem_filter.mpr
    refine ⟨hjU, (mem_filter.mp hi).2.head ?_⟩
    exact mem_sdiff.mpr ⟨hj, (mem_sdiff.mp hjU).2⟩
  let f := fun z : ∀ i, Fin (d i) => M.cpt t z (x t)
  let g := fun z : ∀ i, Fin (d i) => if z y = x y then (1 : ℝ) else 0
  let one := fun _ : ∀ i, Fin (d i) => (1 : ℝ)
  let pr := fun (K : Finset (Fin n)) (z : ∀ i, Fin (d i)) => ∏ i ∈ K, M.cpt i z (z i)
  let S := fun (K : Finset (Fin n)) (p : (∀ i, Fin (d i)) → ℝ) =>
    ∑ z ∈ off K x, p z * pr K z
  have hsplit (f' g' : (∀ i, Fin (d i)) → ℝ)
      (hf' : ∀ z z', (∀ i ∈ insert t P, z i = z' i) → f' z = f' z')
      (hg' : ∀ z z', (∀ i ∈ insert t Q, z i = z' i) → g' z = g' z') :
      S U (fun z => f' z * g' z) = S P f' * S Q g' := by
    have hR : ∀ i ∈ P ∪ Q, ∀ j ∈ G i, j ∈ U → j ∈ P ∪ Q := by
      intro i hi j hj hjU
      rcases mem_union.mp hi with hi | hi
      · exact mem_union_left _ (hclosed t i hi j hj hjU)
      · exact mem_union_right _ (hclosed y i hi j hj hjU)
    have hp0 : ∀ i ∈ insert t P, i ∉ U \ (P ∪ Q) := by
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · simp [U]
      · exact fun hx => (mem_sdiff.mp hx).2 (mem_union_left _ hi)
    have hq0 : ∀ i ∈ insert t Q, i ∉ U \ (P ∪ Q) := by
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · simp [U]
      · exact fun hx => (mem_sdiff.mp hx).2 (mem_union_right _ hi)
    have hlocal : ∀ z z' : ∀ i, Fin (d i),
        (∀ i ∉ U \ (P ∪ Q), z i = z' i) → f' z * g' z = f' z' * g' z' :=
      fun z z' h => by rw [hf' z z' fun i hi => h i (hp0 i hi),
        hg' z z' fun i hi => h i (hq0 i hi)]
    have hclosedP : ∀ i ∈ P, ∀ j ∈ G i, j ∈ insert t P := by
      intro i hi j hj
      by_cases hjt : j = t
      · exact mem_insert.mpr (Or.inl hjt)
      · exact mem_insert_of_mem (hclosed t i hi j hj (by simp [U, hjt]))
    have hclosedQ : ∀ i ∈ Q, ∀ j ∈ G i, j ∈ insert t Q := by
      intro i hi j hj
      by_cases hjt : j = t
      · exact mem_insert.mpr (Or.inl hjt)
      · exact mem_insert_of_mem (hclosed y i hi j hj (by simp [U, hjt]))
    have hread (R W : Finset (Fin n)) (hRW : Disjoint (insert t R) W)
        (hcl : ∀ i ∈ R, ∀ j ∈ G i, j ∈ insert t R)
        (k : (∀ i, Fin (d i)) → ℝ)
        (hk : ∀ z z', (∀ i ∈ insert t R, z i = z' i) → k z = k z')
        (z z' : ∀ i, Fin (d i)) (hz : ∀ i ∉ W, z i = z' i) :
        k z * pr R z = k z' * pr R z' := by
      have hzR : ∀ i ∈ insert t R, z i = z' i :=
        fun i hi => hz i (fun hw => disjoint_left.mp hRW hi hw)
      rw [hk _ _ hzR]
      congr 1
      refine prod_congr rfl fun i hi => ?_
      rw [M.local_ i z z' (fun j hj => hzR j (hcl i hi j hj)), hzR i (mem_insert_of_mem hi)]
    have hpq' : Disjoint (insert t P) Q := by
      rw [disjoint_insert_left]
      exact ⟨fun hi => by simpa [U] using hQU hi, hPQ⟩
    have hqp' : Disjoint (insert t Q) P := by
      rw [disjoint_insert_left]
      exact ⟨fun hi => by simpa [U] using hPU hi, hPQ.symm⟩
    calc
      _ = S (P ∪ Q) (fun z => f' z * g' z) :=
        sum_off_eliminate M hG x U _ (P ∪ Q) (union_subset hPU hQU) hlocal hR
      _ = ∑ z ∈ off (P ∪ Q) x, (f' z * pr P z) * (g' z * pr Q z) := by
        apply sum_congr rfl
        intro z _
        dsimp [pr]
        rw [prod_union hPQ]
        ac_rfl
      _ = _ := sum_off_mul_disjoint P Q hPQ x _ _ (hread P Q hpq' hclosedP _ hf')
        (hread Q P hqp' hclosedQ _ hg')
  have hf : ∀ z z', (∀ i ∈ insert t P, z i = z' i) → f z = f z' := by
    intro z z' heq
    have hp : ∀ j ∈ G t, j ∈ insert t P := by
      intro j hj
      by_cases hjt : j = t
      · exact mem_insert.mpr (Or.inl hjt)
      · apply mem_insert_of_mem
        exact mem_filter.mpr ⟨by simp [U, hjt], Relation.ReflTransGen.single
          (mem_sdiff.mpr ⟨hj, by simpa⟩)⟩
    exact congrFun (M.local_ t z z' fun j hj => heq j (hp j hj)) (x t)
  have hg : ∀ z z', (∀ i ∈ insert t Q, z i = z' i) → g z = g z' := by
    intro z z' hz
    unfold g
    rw [hz y (mem_insert_of_mem hyQ)]
  have hoff : ∀ z : ∀ i, Fin (d i), z ∈ off U x ↔ z t = x t := by
    intro z
    simp [off, U]
  have herase : univ.erase t = U := by ext i; simp [U]
  have obs : marg M.joint {t} x = S U (fun z => f z * one z) := by
    unfold marg S
    apply sum_congr
    · ext z
      simpa using (hoff z).symm
    · intro z hz
      have ht := (hoff z).mp hz
      simp only [Model.joint, f, one, mul_one, pr]
      have hprod := prod_erase_mul univ (fun i => M.cpt i z (z i)) (mem_univ t)
      rw [ht] at hprod
      rw [← hprod, herase, mul_comm]
  have obsY : marg M.joint ({y} ∪ {t}) x = S U (fun z => f z * g z) := by
    unfold marg S
    refine Eq.trans (b := ∑ z ∈ (off U x).filter (fun z => z y = x y), M.joint z)
      (sum_congr ?_ (fun _ _ => rfl)) ?_
    · ext z
      simp [hoff, and_comm]
    · rw [Finset.sum_filter]
      apply sum_congr rfl
      intro z hz
      have ht := (hoff z).mp hz
      by_cases hzy : z y = x y
      · simp only [hzy, ite_true, g, mul_one, f, pr, Model.joint]
        have hprod := prod_erase_mul univ (fun i => M.cpt i z (z i)) (mem_univ t)
        rw [ht] at hprod
        rw [← hprod, herase, mul_comm]
      · simp [g, hzy]
  have doY : M.effect t y x = S U (fun z => one z * g z) := by
    unfold Model.effect marg S
    rw [Finset.sum_filter]
    rw [show off U x = univ.filter (fun z => z t = x t) by ext z; simp [hoff]]
    rw [Finset.sum_filter]
    apply sum_congr rfl
    intro z _
    by_cases ht : z t = x t <;> by_cases hy : z y = x y <;>
      simp [Model.doJoint, pr, U, g, one, ht, hy]
  have doTotal : (1 : ℝ) = S U (fun z => one z * one z) := by
    rw [← M.sum_doJoint hG {t} x]
    unfold S
    rw [show off U x = univ.filter (fun z => z t = x t) by ext z; simp [hoff]]
    rw [Finset.sum_filter]
    apply sum_congr rfl
    intro z _
    by_cases ht : z t = x t <;> simp [Model.doJoint, U, pr, one, ht]
  have hpos : 0 < marg M.joint {t} x := marg_pos
    (fun z => prod_nonneg fun i _ => (M.pos i z (z i)).le) {t}
    (by exact prod_pos fun i _ => M.pos i x (x i))
  unfold cond
  apply (div_eq_iff hpos.ne').mpr
  rw [obs, obsY, doY]
  rw [hsplit _ _ hf hg, hsplit _ _ hf (fun _ _ _ => rfl),
    hsplit _ _ (fun _ _ _ => rfl) hg]
  have hone : S P one * S Q one = 1 := by
    rw [← hsplit _ _ (fun _ _ _ => rfl) (fun _ _ _ => rfl)]
    exact doTotal.symm
  calc
    _ = (S P f * S Q g) * (S P one * S Q one) := by rw [hone, mul_one]
    _ = _ := by ring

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
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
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

private theorem back_prop (G : Graph (Fin n)) (S : Finset (Fin n))
    (P : Fin n → Prop) (hs : ∀ i ∈ S, P i)
    (he : ∀ i, P i → ∀ j ∈ G i, P j) : ∀ i ∈ ancestors G S, P i := by
  intro i hi
  obtain ⟨k,hk,h⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  exact Relation.ReflTransGen.head_induction_on h (hs k hk) (fun e _ ih => he _ ih _ e)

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

variable {m : ℕ} {a : Fin n}
private abbrev Tables (n m : ℕ) := Fin n → (Fin n → Fin m) → Fin m → ℝ

private def LocalTables (G : Graph (Fin n)) (P : Tables n m) : Prop :=
  ∀ i w w', (∀ j ∈ G i, w j = w' j) → P i w = P i w'

private noncomputable def law (P : Tables n m) (w : Fin n → Fin m) : ℝ := ∏ i, P i w (w i)

private abbrev Vec (n m : ℕ) := Fin n → Fin m
private abbrev State (n : ℕ) := Fin n → Fin 4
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

variable {v i : Fin n} {S U : Finset (Fin n)}

/-- The relative masses of an atom before and after forgetting v. -/
private noncomputable def gap (v : Fin n) (S U : Finset (Fin n)) (x z : State n)
    (P : Tables n 4) :=
  marg (law P) U z * marg (law P) (S.erase v) x -
    marg (law P) S x * marg (law P) (U.erase v) z

private theorem gap_strict (hv : v ∈ S) (hi : i ∈ S) (iv : i ≠ v)
    (hd : ¬ DSep G {v} {i} ((S.erase v).erase i)) (vu : v ∈ U) (ni : i ∉ U)
    (x : State n) : ∃ P, Normal G P ∧ gap v S U x x P ≠ 0 := by
  let Z := (S.erase v).erase i
  let w : State n := fun j => if j ∈ U ∨ j ∈ Z then x j else
    (distinct_color (by decide : 3 ≤ 4) (x j) (x j)).choose
  let u : State n := fun j => if j ∈ S.erase v then x j else
    (distinct_color (by decide : 3 ≤ 4) (w j) (w j)).choose
  let d : State n := fun j => (distinct_color (by decide : 3 ≤ 4) (w j) (u j)).choose
  have dif (j) (hj : j ∉ Z) : w j ≠ u j := by
    by_cases h : j ∈ S.erase v
    · have e : j = i := by_contra fun e => hj (mem_erase.mpr ⟨e,h⟩)
      subst j
      simp only [u,ite_eq_left h]
      unfold w
      rw [ite_eq_right (not_or.mpr ⟨ni,hj⟩)]
      exact (distinct_color (by decide : 3 ≤ 4) _ _).choose_spec.1
    unfold u; rw [ite_eq_right h]
    exact (distinct_color (by decide : 3 ≤ 4) _ _).choose_spec.1.symm
  obtain ⟨P,pn,pw,pu,zero⟩ := colored_support (by simp [Z] : Disjoint ({i} : Finset _) Z)
    hd w u d (fun _ => (distinct_color (by decide : 3 ≤ 4) _ _).choose_spec) dif
  have e := zero x (by simp [w,vu]) (by simp [u,iv,hi])
    (fun j hj => Or.inl (by simp [w,show j ∈ Z from hj]))
  rw [union_assoc,singleton_union i,insert_erase (mem_erase.mpr ⟨iv,hi⟩),
    singleton_union,insert_erase hv] at e
  refine ⟨P,pn,?_⟩
  rw [gap,e,zero_mul,sub_zero,
    marg_congr (law P) U (z := x) (z' := w) (fun j hj => (ite_eq_left (Or.inl hj : j ∈ U ∨ j ∈ Z)).symm),
    marg_congr (law P) (S.erase v) (z := x) (z' := u) (fun j hj => (ite_eq_left hj).symm)]
  exact (mul_pos (normal_law pn pw _) (normal_law pn pu _)).ne'

private theorem gap_state (hv : v ∈ S) (hi : i ∈ S) (iv : i ≠ v)
    (hd : ¬ DSep G {v} {i} ((S.erase v).erase i)) (x z : State n)
    (ev : z v = x v) (ei : z i ≠ x i) : ∃ P, Normal G P ∧ gap v S S x z P ≠ 0 := by
  let Z := (S.erase v).erase i
  let u : State n := fun j => if j ∈ S.erase v then z j else
    (distinct_color (by decide : 3 ≤ 4) (x j) (x j)).choose
  let d : State n := fun j => (distinct_color (by decide : 3 ≤ 4) (x j) (u j)).choose
  have dif (j) (hj : j ∉ Z) : x j ≠ u j := by
    by_cases h : j ∈ S.erase v
    · have e : j = i := by_contra fun e => hj (mem_erase.mpr ⟨e,h⟩)
      subst j
      simpa [u,iv,hi] using ei.symm
    unfold u; rw [ite_eq_right h]
    exact (distinct_color (by decide : 3 ≤ 4) _ _).choose_spec.1.symm
  obtain ⟨P,pn,pw,pu,zero⟩ := colored_support (by simp [Z] : Disjoint ({i} : Finset _) Z)
    hd x u d (fun _ => (distinct_color (by decide : 3 ≤ 4) _ _).choose_spec) dif
  have e := zero z (by simpa using ev) (by simp [u,iv,hi])
    (fun j hj => Or.inr (by unfold u; rw [ite_eq_left (mem_erase.mp hj).2]))
  rw [union_assoc,singleton_union i,insert_erase (mem_erase.mpr ⟨iv,hi⟩),
    singleton_union,insert_erase hv] at e
  refine ⟨P,pn,?_⟩
  rw [gap,e,zero_mul,zero_sub,neg_ne_zero,
    marg_congr (law P) (S.erase v) (z := z) (z' := u) (fun j hj => (ite_eq_left hj).symm)]
  exact (mul_pos (normal_law pn pw _) (normal_law pn pu _)).ne'

private abbrev Four {n : ℕ} (G : Graph (Fin n)) := Model G (fun _ => Fin 4)

private theorem thin_sink (M : Four G) (v : Fin n) (sink : ∀ i, v ∉ G i)
    (x : State n) (s : ℝ) (hs : 0 < s) (he : s < 1) :
    ∃ N : Four G, ∀ U z, marg N.joint U z =
      s * marg M.joint U z + (1-s) *
        (if v ∈ U ∧ z v ≠ x v then 0 else marg M.joint (U.erase v) z) := by
  let N : Four G := {
    cpt := fun i w b => if i = v then s * M.cpt i w b +
      (if b = x v then 1-s else 0) else M.cpt i w b
    local_ := by intro i w z e; rw [M.local_ i w z e]
    pos := by
      intro i w b; split
      · exact add_pos_of_pos_of_nonneg (mul_pos hs (M.pos _ _ _)) (by split <;> linarith)
      exact M.pos _ _ _
    norm := by
      intro i w
      by_cases hi : i = v <;> simp [hi,sum_add_distrib,← mul_sum,M.norm]
  }
  let f (w : State n) := ∏ i ∈ univ.erase v, M.cpt i w (w i)
  have const (w : State n) (b : Fin 4) : f (Function.update w v b) = f w := by
    apply prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (mem_erase.mp hi).1,
      M.local_ i (Function.update w v b) w (fun j hj =>
        Function.update_of_ne (ne_of_mem_of_not_mem hj (sink _)) _ _)]
  have je (w : State n) : M.joint w = M.cpt v w (w v) * f w :=
    (mul_prod_erase _ _ (mem_univ v)).symm
  have ne (w : State n) : N.joint w =
      s * M.joint w + (1-s) * (if w v = x v then f w else 0) := by
    rw [je,Model.joint,← mul_prod_erase _ _ (mem_univ v)]
    have e : (∏ i ∈ univ.erase v, N.cpt i w (w i)) = f w :=
      prod_congr rfl fun i hi => ite_eq_right (mem_erase.mp hi).1
    rw [e]
    simp only [N,ite_true]; split <;> ring
  let g (w : State n) := if w v = x v then f w else 0
  have me (U : Finset (Fin n)) (z : State n) (h : v ∉ U) :
      marg g U z = marg M.joint U z := by
    -- Sum the two tables over the free coordinate first.
    have sumv (F : State n → ℝ) : marg F U z =
        ∑ w ∈ off (univ \ insert v U) z, ∑ b, F (Function.update w v b) := by
      rw [← sum_off_insert (by simp), show insert v (univ \ insert v U) = univ \ U by
        ext i; by_cases e : i = v <;> simp [e,h]]
      unfold marg off
      simp
    rw [sumv g,sumv M.joint]
    apply sum_congr rfl
    intro w _
    have ev (b : Fin 4) : M.cpt v (Function.update w v b) = M.cpt v w :=
      M.local_ _ _ _ (fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj (sink _)) _ _)
    simp [je,g,const,ev,← sum_mul,M.norm]
  refine ⟨N,fun U z => ?_⟩
  have ea : marg N.joint U z = s * marg M.joint U z + (1-s) * marg g U z := by
    simp only [marg,ne,g,sum_add_distrib,mul_sum]
  rw [ea]
  by_cases hv : v ∈ U
  · rw [← me _ _ (notMem_erase _ _)]
    by_cases e : z v = x v
    · simp only [e,ne_eq,not_true_eq_false,and_false,ite_false]
      congr 2
      rw [← sum_marg_insert g (notMem_erase v U) z,insert_erase hv, sum_eq_single (z v)]
      · simp
      · intro b _ hb
        rw [marg_eq_agree]
        apply sum_eq_zero
        intro w hw
        have eq := mem_agree.mp hw v hv
        simp only [Function.update_self] at eq
        simp [g,eq,← e,hb]
      · simp
    rw [ite_eq_left ⟨hv,e⟩]
    have eq : marg g U z = 0 := by
      rw [marg_eq_agree]
      exact sum_eq_zero fun w hw => ite_eq_right (by rw [mem_agree.mp hw v hv]; exact e)
    rw [eq]
  simp [hv,me U z hv]

private theorem pol_sub {f g : ℝ → ℝ} (hf : Pol f) (hg : Pol g) :
    Pol (fun s => f s - g s) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using
    pol_add hf (pol_mul (show Pol (fun _ => -1) from ⟨0,deg_const 0 _⟩) hg)

private theorem pol_val (c : ℝ) : Pol (fun _ => c) := ⟨0,deg_const 0 _⟩

/-- Vary one sink table between its original law and a point mass.
The denominator for a particular assignment is affine in the parameter.
The support witnesses and interpolation give a common positive model
where its root differs from the roots of the other denominators and
all three numerator factors. Clearing denominators contradicts validity. -/
private theorem sink_obstruction (ha : A.Nonempty) (hb : B.Nonempty) (tab : Disjoint A B)
    (ta : t ∉ A) (tb : t ∉ B) (hS : S = insert t (A ∪ B)) (ys : y ∉ S)
    (hv : v ∈ S) (sink : ∀ i, v ∉ G i)
    (conn : ∀ i ∈ A ∪ B, i ≠ v → ¬ DSep G {v} {i} ((S.erase v).erase i))
    (cy : ¬ DSep G {v} {y} (S.erase v))
    (obs : ∀ (M : Four G) (x : State n), score M.joint t y A B x = cond M.joint {y} {t} x) :
    False := by
  classical
  let x : State n := fun _ => 0
  let L := A ∪ {t}
  let R' := B ∪ {t}
  let Y := insert y S
  let W := off (A ∪ B) x
  let D := (insert (L,x) (insert (R',x) (insert (Y,x)
    (((W.erase x).filter fun z => z v = x v).image fun z => (S,z))))).filter
      (fun p => v ∈ p.1)
  let f (p : Finset (Fin n) × State n) := gap v S p.1 x p.2
  have sub : A ∪ B ⊆ S := hS.symm ▸ subset_insert _ _
  have wit (p : Finset (Fin n) × State n) (hp : p ∈ D) :
      ∃ P, Normal G P ∧ f p P ≠ 0 := by
    obtain ⟨h,ev⟩ := mem_filter.mp hp
    rcases mem_insert.mp h with rfl | h
    · obtain ⟨i,hi⟩ := hb
      have ni : i ∉ L := by simp [L,disjoint_right.mp tab hi,ne_of_mem_of_not_mem hi tb]
      have iv := ne_of_mem_of_not_mem ev ni |>.symm
      have hi' := mem_union_right A hi
      exact gap_strict hv (sub hi') iv (conn _ hi' iv) ev ni x
    rcases mem_insert.mp h with rfl | h
    · obtain ⟨i,hi⟩ := ha
      have ni : i ∉ R' := by simp [R',disjoint_left.mp tab hi,ne_of_mem_of_not_mem hi ta]
      have iv := ne_of_mem_of_not_mem ev ni |>.symm
      have hi' := mem_union_left B hi
      exact gap_strict hv (sub hi') iv (conn _ hi' iv) ev ni x
    rcases mem_insert.mp h with rfl | h
    · have yv := (ne_of_mem_of_not_mem hv ys).symm
      have hd : ¬ DSep G {v} {y} ((Y.erase v).erase y) := by
        simpa only [Y,erase_right_comm,erase_insert ys] using
          (show ¬ DSep G {v} {y} (((insert y S).erase y).erase v) by rw [erase_insert ys]; exact cy)
      obtain ⟨P,pn,ne⟩ := gap_strict (mem_insert_of_mem hv) (mem_insert_self y S)
        yv hd hv ys x
      refine ⟨P,pn,fun e => ne ?_⟩
      unfold f gap at e
      unfold gap
      dsimp only at e
      exact sub_eq_zero.mpr (sub_eq_zero.mp e).symm
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨hz,ez⟩ := mem_filter.mp hz
    obtain ⟨ne,hw⟩ := mem_erase.mp hz
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    simp only [W,off,mem_filter,mem_univ,true_and] at hw
    have ui : i ∈ A ∪ B := by_contra fun e => hi (hw i e)
    have iv : i ≠ v := by rintro rfl; exact hi ez
    exact gap_state hv (sub ui) iv (conn _ ui iv) x z ez hi
  obtain ⟨M,test⟩ := algebraic_exists (G := G) (by decide : 0 < 4) D f
    (fun _ => alg_sub (alg_mul (alg_margin _ _) (alg_margin _ _))
      (alg_mul (alg_margin _ _) (alg_margin _ _))) wit
  let r := marg M.joint (S.erase v) x
  let p := marg M.joint S x
  have rp : 0 < r := positive_margin _ _ _
  have lt : p < r := by
    unfold r
    rw [← sum_marg_insert M.joint (notMem_erase v S) x,insert_erase hv]
    have h := positive_margin M S (Function.update x v 1)
    have j : Function.update x v 0 = x := Function.update_eq_self _ _
    simp only [Fin.sum_univ_succ,j,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    unfold p
    exact lt_add_of_pos_right _ (add_pos (positive_margin _ _ _) (add_pos
      (positive_margin _ _ _) (positive_margin _ _ _)))
  let b := r / (r-p)
  have bp : 0 < b := div_pos rp (sub_pos.mpr lt)
  let m (U : Finset (Fin n)) (z : State n) (s : ℝ) :=
    s * marg M.joint U z + (1-s) *
      (if v ∈ U ∧ z v ≠ x v then 0 else marg M.joint (U.erase v) z)
  have pm (U z) : Pol (m U z) := by
    have ps : Pol (fun s => s) := ⟨1,fun _ => ⟨_,deg_const 0 1,fun _ => by ring⟩⟩
    exact pol_add (pol_mul ps (pol_val _)) (pol_mul (pol_sub (pol_val 1) ps) (pol_val _))
  have mb (U z) (e : z v = x v) :
      m U z b * (r-p) = marg M.joint U z * r - p * marg M.joint (U.erase v) z := by
    have be : b * (r-p) = r := div_mul_cancel₀ _ (sub_pos.mpr lt).ne'
    simp only [m,e,ne_eq,not_true_eq_false,and_false,ite_false]
    have h := congrArg ((marg M.joint U z - marg M.joint (U.erase v) z) * ·) be
    linarith only [h]
  have zero : m S x b = 0 := by
    apply mul_right_cancel₀ (sub_pos.mpr lt).ne'
    rw [mb _ _ rfl,zero_mul]; exact sub_self _
  have good (U z) (h : v ∈ U → (U,z) ∈ D) : m U z b ≠ 0 := by
    by_cases vu : v ∈ U
    case neg =>
      simp only [m,vu,false_and,ite_false,erase_eq_of_notMem vu]
      convert (positive_margin M U z).ne' using 1
      ring
    by_cases e : z v = x v
    · intro eq
      apply test _ (h vu)
      change marg M.joint U z * r - p * marg M.joint (U.erase v) z = 0
      rw [← mb U z e,eq,zero_mul]
    simp only [m,vu,e,ne_eq,not_false_eq_true,and_self,ite_true,mul_zero,add_zero]
    exact (mul_pos bp (positive_margin _ _ _)).ne'
  let g (z : State n) := m S z
  let q (z : State n) (s : ℝ) := m L z s * (m R' z s * m Y z s) -
    g z s * (if z = x then m {t} x s * m (insert y {t}) x s else 0)
  have poly (z) : Pol (q z) := by
    refine pol_sub (pol_mul (pm _ _) (pol_mul (pm _ _) (pm _ _))) (pol_mul (pm _ _) ?_)
    by_cases e : z = x
    · simp only [e,ite_true]; exact pol_mul (pm _ _) (pm _ _)
    simp only [ite_eq_right e]; exact pol_val _
  have ex (s) (hs : 0 < s) (he : s < 1) : ∃ N : Four G, ∀ U z, marg N.joint U z = m U z s :=
    thin_sink M v sink x s hs he
  have hx : x ∈ W := by simp [W,off]
  have eq (s) (hs : 0 < s) (he : s < 1) : ∑ z ∈ W, q z s / g z s = 0 := by
    obtain ⟨N,en⟩ := ex s hs he
    have ht := (positive_margin N {t} x).ne'
    have e (z) (hz : z ∈ W) : q z s / g z s =
        marg N.joint {t} x ^ 2 *
        (cond N.joint A {t} z * (cond N.joint B {t} z *
          cond N.joint {y} (insert t (A ∪ B)) z)) -
        (if z = x then marg N.joint {t} x * marg N.joint (insert y {t}) x else 0) := by
      simp only [W,off,mem_filter,mem_univ,true_and] at hz
      have tz : marg N.joint {t} z = marg N.joint {t} x :=
        marg_congr _ _ (by simpa using hz t (by simp [ta,tb]))
      have nz := (positive_margin N S z).ne'
      simp only [q,g,← en,cond,tz,← hS,singleton_union,Y,L,R']
      rw [sub_div,mul_div_cancel_left₀ _ nz,div_mul_div_comm,div_mul_div_comm,
        ← mul_assoc (marg N.joint {t} x), ← pow_two, div_mul_eq_div_div, ← mul_div_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 ht)]
    rw [sum_congr rfl e, sum_sub_distrib, ← mul_sum, sum_ite_eq' W x,ite_eq_left hx]
    change _ * score N.joint t y A B x - _ = 0
    rw [obs N x,cond,singleton_union]
    rw [pow_two,mul_assoc,mul_div_cancel₀ _ ht,sub_self]
  have he (z) (hz : z ∈ W.erase x) : g z b ≠ 0 := by
    by_cases e : z v = x v
    · exact good S z fun h => mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem
        (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨hz,e⟩)))),h⟩
    simp only [g,m,hv,e,ne_eq,not_false_eq_true,and_self,ite_true,mul_zero,add_zero]
    exact (mul_pos bp (positive_margin _ _ _)).ne'
  have hh := single_pole W q g poly (pm S) (by
    intro z _ s hs ht
    obtain ⟨N,en⟩ := ex s hs ht
    unfold g; rw [← en]; exact (positive_margin _ _ _).ne') eq x hx b zero he
  simp only [q,g,zero,zero_mul,sub_zero] at hh
  exact (mul_ne_zero (good L x (by intro h; simp [D,h])) (mul_ne_zero
    (good R' x (by intro h; simp [D,h])) (good Y x (by intro h; simp [D,h])))) hh

/-- Tests on a set of variables for which resampling the two blocks
independently preserves every marginal at the specified treatment. -/
private noncomputable def event (E : Finset (Fin n)) (x : State n) (P : State n → ℝ)
    (w : State n) := if w ∈ agree E x then P w else 0

private noncomputable def avg (M : Four G) (t : Fin n) (A B : Finset (Fin n))
    (x : State n) (g : State n → ℝ) :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint A {t} z * (cond M.joint B {t} z *
    (marg g (insert t (A ∪ B)) z / marg M.joint (insert t (A ∪ B)) z))

private def Good (G : Graph (Fin n)) (t : Fin n) (A B X : Finset (Fin n)) :=
  ∀ (M : Four G) (x : State n) (E : Finset (Fin n)), E ⊆ X →
    avg M t A B x (event E x M.joint) =
      marg (event E x M.joint) {t} x / marg M.joint {t} x

private theorem ev_marg (P : State n → ℝ) (E Z : Finset (Fin n)) (x z : State n)
    (h : ∀ i ∈ E, z i = x i) :
    marg (event E x P) Z z = marg P (E ∪ Z) z := by
  rw [marg_eq_agree,marg_eq_agree]
  unfold event
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext w
  simp only [mem_filter,mem_agree,mem_union,or_imp,forall_and]
  rw [and_comm]
  exact and_congr (forall₂_congr fun i hi => by rw [h i hi]) Iff.rfl

private theorem ev_single (M : Four G) (x : State n) (hy : y ∉ A ∪ B) :
    avg M t A B x (event {y} x M.joint) = score M.joint t y A B x := by
  apply sum_congr rfl
  intro z hz
  simp only [off,mem_filter,mem_univ,true_and] at hz
  rw [ev_marg _ _ _ _ _ (by simpa using hz y hy)]
  rfl

private theorem weights (M : Four G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (x : State n) :
    ∑ z ∈ off (A ∪ B) x, cond M.joint A {t} z * cond M.joint B {t} z = 1 := by
  induction A using Finset.induction_on with
  | empty =>
    have he (z : State n) : cond M.joint ∅ {t} z = 1 := by
      simp [cond,(positive_margin M {t} z).ne']
    simp only [he,one_mul,empty_union]
    clear ab
    induction B using Finset.induction_on with
    | empty => simp [off_empty,he]
    | @insert v B hv ih =>
      have vt : v ∉ ({t} : Finset (Fin n)) := by simp [ne_of_mem_of_not_mem (mem_insert_self v B) tb]
      rw [sum_off_insert hv]
      simp only [sum_cond_added (card := fun _ => 4) M.joint B {t} hv vt]
      exact ih (fun h => tb (mem_insert_of_mem h))
  | @insert v A hv ih =>
    rw [disjoint_insert_left] at ab
    have vt : v ∉ ({t} : Finset (Fin n)) := by simp [ne_of_mem_of_not_mem (mem_insert_self v A) ta]
    rw [insert_union,sum_off_insert (by simp [hv,ab.1])]
    simp only [const_cond _ ab.1 vt,← sum_mul,sum_cond_added (card := fun _ => 4) M.joint A {t} hv vt]
    exact ih (fun h => ta (mem_insert_of_mem h)) ab.2

private theorem good_start (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (hy : y ∉ A ∪ B)
    (obs : ∀ (M : Four G) (x : State n), score M.joint t y A B x = cond M.joint {y} {t} x) :
    Good G t A B {y} := by
  intro M x E he
  by_cases h : y ∈ E
  · rw [Subset.antisymm he (singleton_subset_iff.mpr h),ev_single M x hy,obs,
      ev_marg _ _ _ _ _ (fun _ _ => rfl)]
    rfl
  have e : E = ∅ := eq_empty_of_forall_notMem fun i hi => h (mem_singleton.mp (he hi) ▸ hi)
  have ee : event E x M.joint = M.joint := by funext w; simp [event,e,mem_agree]
  have p (Z z) := (positive_margin M Z z).ne'
  simp only [ee,avg,div_self (p _ _),mul_one,weights M ta tb ab]

private theorem marg_free (F : State n → ℝ) (hv : v ∉ U) (z : State n) :
    marg F U z = ∑ w ∈ off (univ \ insert v U) z, ∑ b, F (Function.update w v b) := by
  rw [← sum_off_insert (by simp), show insert v (univ \ insert v U) = univ \ U by
    ext i; by_cases e : i = v <;> simp [e,hv]]
  unfold marg off
  simp

/-- Replace one tested variable outside S by its parents. Set its table
to report the chosen parent event with probability 1/2 on the event and
1/4 off it. Subtract the identity for the other tested variables. -/
private theorem good_expand {X : Finset (Fin n)} (hg : Good G t A B X)
    (vt : v ∉ insert t (A ∪ B)) (vx : v ∈ X) (vg : v ∉ G v) :
    Good (under G {v}) t A B (X.erase v ∪ G v) := by
  classical
  intro M x E sub
  let C := E ∩ X.erase v
  let D := E ∩ G v
  have union : C ∪ D = E := by
    ext i
    have h (e : i ∈ E) := mem_union.mp (sub e)
    simp only [C,D,mem_union,mem_inter]; tauto
  have vc : v ∉ C := by simp [C]
  have vd : v ∉ D := by simp [D,vg]
  let val (w : State n) := if w ∈ agree D x then (1/2 : ℝ) else 1/4
  let N : Four G := {
    cpt := fun i w b => if i = v then
      (if b = x v then val w else (1-val w)/3) else M.cpt i w b
    local_ := by
      intro i w z e
      by_cases h : i = v
      · subst i
        have eq : w ∈ agree D x ↔ z ∈ agree D x := by
          simp only [mem_agree]
          exact forall₂_congr fun j hj => by rw [e _ (mem_inter.mp hj).2]
        simp only [val,eq,ite_true]
      simp only [ite_eq_right h,M.local_ i w z (fun _ hj => e _ (mem_sdiff.mp hj).1)]
    pos := by
      intro i w b
      unfold val
      split_ifs <;> norm_num
      exact M.pos _ _ _
    norm := by
      intro i w
      by_cases h : i = v
      · simp only [h,ite_true]
        have eq : ∀ a : Fin 4, ∑ b : Fin 4, (if b = a then val w else (1-val w)/3) = 1 := by
          intro a
          rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl <;>
            norm_num [Fin.sum_univ_succ] <;> ring
        exact eq _
      simp [h,M.norm]
  }
  let f (w : State n) := ∏ j ∈ univ.erase v, M.cpt j w (w j)
  have fix (w : State n) (b : Fin 4) (i : Fin n) :
      M.cpt i (Function.update w v b) = M.cpt i w :=
    M.local_ _ _ _ fun j hj => Function.update_of_ne (by simpa using (mem_sdiff.mp hj).2) _ _
  have keep (w : State n) (b : Fin 4) (i : Fin n) :
      N.cpt i (Function.update w v b) = N.cpt i w :=
    by
      by_cases e : i = v
      · subst i
        exact N.local_ _ _ _ fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj vg) _ _
      simp only [N,ite_eq_right e,fix]
  have jm (w : State n) (b : Fin 4) : M.joint (Function.update w v b) = M.cpt v w b * f w := by
    rw [Model.joint,← mul_prod_erase _ _ (mem_univ v),fix,Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [fix,Function.update_of_ne (mem_erase.mp hj).1]
  have jn (w : State n) (b : Fin 4) : N.joint (Function.update w v b) = N.cpt v w b * f w := by
    rw [Model.joint,← mul_prod_erase _ _ (mem_univ v),keep,Function.update_self]
    congr 1
    apply prod_congr rfl
    intro j hj
    have e := (mem_erase.mp hj).1
    rw [keep,Function.update_of_ne e]
    simp [N,e]
  have same (Z : Finset (Fin n)) (hv : v ∉ Z) (z : State n) :
      marg N.joint Z z = marg M.joint Z z := by
    rw [marg_free _ hv,marg_free M.joint hv]
    simp only [jm,jn,← sum_mul,M.norm,N.norm]
  have ev (U : Finset (Fin n)) (hu : v ∉ U) (w : State n) (b : Fin 4) :
      Function.update w v b ∈ agree U x ↔ w ∈ agree U x := by
    simp only [mem_agree]
    exact forall₂_congr fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hu)]
  have trans (Z : Finset (Fin n)) (hv : v ∉ Z) (z : State n) :
      marg (event (insert v C) x N.joint) Z z =
        (marg (event E x M.joint) Z z + marg (event C x M.joint) Z z)/4 := by
    rw [marg_free _ hv,marg_free _ hv,marg_free _ hv,← sum_add_distrib,sum_div]
    apply sum_congr rfl
    intro w _
    have e (b : Fin 4) : Function.update w v b ∈ agree (insert v C) x ↔
        b = x v ∧ w ∈ agree C x := by
      rw [← ev C vc w b]; simp [mem_agree]
    have ec : w ∈ agree E x ↔ w ∈ agree C x ∧ w ∈ agree D x := by
      rw [← union]; simp [mem_agree,or_imp,forall_and]
    have ve : v ∉ E := by rw [← union]; simp [vc,vd]
    simp only [event,e,ev C vc,ev E ve,ec,jm,jn,ite_and]
    by_cases hc : w ∈ agree C x <;> by_cases hd : w ∈ agree D x <;>
      simp [hc,hd,← sum_mul,M.norm,N,val] <;> ring
  have ht : v ∉ ({t} : Finset (Fin n)) := fun e => vt (singleton_subset_iff.mpr (mem_insert_self t _) e)
  have one := hg N x (insert v C) (insert_subset vx (inter_subset_right.trans (erase_subset _ _)))
  have two := hg (M.lift (show (under G {v}).Sub G from fun _ _ e => (mem_sdiff.mp e).1))
      x C (inter_subset_right.trans (erase_subset _ _))
  change avg M t A B x (event C x M.joint) = marg (event C x M.joint) {t} x / marg M.joint {t} x at two
  have left : avg N t A B x (event (insert v C) x N.joint) =
      (avg M t A B x (event E x M.joint) + avg M t A B x (event C x M.joint))/4 := by
    unfold avg
    rw [← sum_add_distrib,sum_div]
    apply sum_congr rfl
    intro z _
    simp only [cond,same _ ht,same _ vt,same (A ∪ {t}) (by simp only [mem_union,mem_singleton]; simp only [mem_insert,mem_union] at vt; tauto),
      same (B ∪ {t}) (by simp only [mem_union,mem_singleton]; simp only [mem_insert,mem_union] at vt; tauto),trans _ vt]
    ring
  rw [left,trans _ ht,same _ ht,two] at one
  rw [div_right_comm _ 4,add_div _ _ (marg M.joint {t} x)] at one
  linarith only [one]

private def Front (G : Graph (Fin n)) (U : Finset (Fin n)) (y : Fin n) :=
  U ∩ insert y ((ancestors G (insert y U) \ U).biUnion G)

/-- Repeatedly expand until all remaining tests lie in U. All the
tables in U retain their original parents. -/
private theorem good_front (hG : Acyclic G) (start : Good G t A B {y})
    (su : insert t (A ∪ B) ⊆ U) (cl : ∀ i ∈ U, G i ⊆ U) :
    ∃ H : Graph (Fin n), Good H t A B (Front G U y) ∧ H.Sub G ∧ ∀ i ∈ U, H i = G i := by
  classical
  obtain ⟨r,hr⟩ := hG
  let X (P : Finset (Fin n)) := insert y (P.biUnion G) \ P
  suffices work : ∀ P : Finset (Fin n), Disjoint P U → Good (under G P) t A B (X P) →
      ∃ H : Graph (Fin n), Good H t A B (Front G U y) ∧ H.Sub G ∧ ∀ i ∈ U, H i = G i from
    work ∅ (by simp) (by simpa [X] using start)
  intro P
  induction hm : n - P.card using Nat.strong_induction_on generalizing P with
  | ind k ih =>
    intro pu ok
    by_cases sub : X P ⊆ U
    · have anc : ancestors G (insert y U) ⊆ P ∪ U := by
        have aux (i) (h : i ∈ insert y (P.biUnion G)) : i ∈ P ∪ U :=
          mem_union.mpr (or_iff_not_imp_left.mpr fun n => sub (mem_sdiff.mpr ⟨h,n⟩))
        exact fun i hi => back_prop G _ (fun i => i ∈ P ∪ U)
          (fun j hj => (mem_insert.mp hj).elim (fun e => aux j (mem_insert.mpr (Or.inl e)))
            (mem_union_right _))
          (fun j hj k hk => (mem_union.mp hj).elim (fun m => aux k
            (mem_insert_of_mem (mem_biUnion.mpr ⟨j,m,hk⟩))) (fun m => mem_union_right _ (cl _ m hk))) i hi
      refine ⟨under G P,fun M x E he => ok M x E (he.trans ?_),
        fun _ _ e => (mem_sdiff.mp e).1,?_⟩
      · intro i hi
        obtain ⟨iu,h⟩ := mem_inter.mp hi
        refine mem_sdiff.mpr ⟨?_,disjoint_right.mp pu iu⟩
        rcases mem_insert.mp h with eq|h
        · exact mem_insert.mpr (Or.inl eq)
        obtain ⟨j,hj,e⟩ := mem_biUnion.mp h
        obtain ⟨ja,ju⟩ := mem_sdiff.mp hj
        exact mem_insert_of_mem (mem_biUnion.mpr ⟨j,(mem_union.mp (anc ja)).resolve_right ju,e⟩)
      · intro i hi
        ext j
        exact mem_sdiff.trans (and_iff_left_of_imp (fun e => disjoint_right.mp pu (cl _ hi e)))
    obtain ⟨v,hv,nu⟩ := not_subset.mp sub
    have np := (mem_sdiff.mp hv).2
    have nv : v ∉ (under G P) v := fun e => lt_irrefl _ (hr v v (mem_sdiff.mp e).1)
    have hnxt := good_expand ok (fun h => nu (su h)) hv nv
    have smaller : n - (insert v P).card < k := by
      have h := card_le_univ (insert v P)
      rw [Fintype.card_fin,card_insert_of_notMem np] at h
      rw [card_insert_of_notMem np]; omega
    refine ih _ smaller (insert v P) rfl (disjoint_insert_left.mpr ⟨nu,pu⟩) ?_
    have g : under (under G P) {v} = under G (insert v P) := by
      funext j; ext k; simp [under]; tauto
    have e : (X P).erase v ∪ (under G P) v = X (insert v P) := by
      ext j
      have ne (h : j ∈ G v) : j ≠ v := by rintro rfl; exact lt_irrefl _ (hr _ _ h)
      simp only [X,under,mem_union,mem_erase,mem_sdiff,mem_insert,biUnion_insert]; tauto
    rwa [g,e] at hnxt

private theorem iso_score (hG : Acyclic G) (ta : t ∉ A) (ya : y ∉ A)
    (ab : Disjoint A B) (W : Finset (Fin n))
    (iso : ∀ v ∈ A, v ∉ W → G v = ∅ ∧ ∀ i, v ∉ G i)
    (M : Four G) (x : State n) :
    score M.joint t y A B x = score M.joint t y (A ∩ W) B x := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : A ⊆ W
    · rw [inter_eq_left.mpr h]
    obtain ⟨v,hv,nw⟩ := not_subset.mp h
    obtain ⟨gv,out⟩ := iso v hv nw
    have vt := ne_of_mem_of_not_mem hv ta
    have vy := ne_of_mem_of_not_mem hv ya
    have sep : DSep G B {v} (insert t (A.erase v)) := by
      apply sep_coloring (fun i => i ≠ v)
      · exact fun i hi => ne_of_mem_of_not_mem hi (disjoint_left.mp ab hv)
      · simp
      intro c _ i hi _ j hj _
      have q (k) (hk : k ∈ insert c (G c)) : k = v ↔ c = v := by
        rcases mem_insert.mp hk with rfl|e
        · rfl
        exact iff_of_false (ne_of_mem_of_not_mem e (out _)) fun eq => by simp [eq,gv] at e
      exact not_congr ((q _ hi).trans (q _ hj).symm)
    have de := delA hG M (notMem_erase v A) (disjoint_left.mp ab hv) vt vy (Or.inl sep) x
    rw [insert_erase hv] at de
    have eq : A.erase v ∩ W = A ∩ W := by
      ext i
      by_cases e : i = v <;> simp [e,nw]
    rw [de,← eq]
    exact ih _ (erase_ssubset hv) (fun h => ta (mem_of_mem_erase h))
      (fun h => ya (mem_of_mem_erase h)) (ab.mono_left (erase_subset _ _))
      (fun _ h => iso _ (mem_of_mem_erase h))

/-- Connectivity of the families of the ancestral graph, joining a
parent's family to its child's when the parent is outside S. -/
private def Block (G : Graph (Fin n)) (S U : Finset (Fin n)) (x i : Fin n) :=
  ∀ P : Fin n → Prop, P x →
    (∀ c ∈ U, ∀ j ∈ G c, j ∉ S → (P j ↔ P c)) → P i

private def Touch (G : Graph (Fin n)) (S U : Finset (Fin n)) (x i : Fin n) :=
  ∃ c, Block G S U x c ∧ i ∈ insert c (G c)

variable {x c j : Fin n}

private theorem block_self : Block G S U x x := fun _ h _ => h

private theorem block_edge (hc : c ∈ U) (e : j ∈ G c) (nj : j ∉ S) :
    Block G S U x j ↔ Block G S U x c :=
  ⟨fun h P px cl => (cl _ hc _ e nj).mp (h P px cl),
    fun h P px cl => (cl _ hc _ e nj).mpr (h P px cl)⟩

private theorem block_in (xu : x ∈ U) (cl : ∀ i ∈ U, G i ⊆ U) (h : Block G S U x c) :
    c ∈ U := h (· ∈ U) xu (fun _ hc _ e _ => iff_of_true (cl _ hc e) hc)

private theorem block_same (h : Block G S U x c) : Block G S U c i ↔ Block G S U x i := by
  have sym : Block G S U c x := by
    intro P pc cl
    by_contra np
    exact h (fun i => ¬ P i) np (fun a ha b e nb => not_congr (cl _ ha _ e nb)) pc
  exact ⟨fun b P p l => b P (h P p l) l,fun b P p l => b P (sym P p l) l⟩

private theorem block_color {J : Graph (Fin n)} {Z : Finset (Fin n)}
    (zs : Z ⊆ S)
    (eq : ∀ i, Block G S U x i → J i = G i)
    (anc : ∀ i, Block G S U x i → i ∈ ancestors J ({v} ∪ {j} ∪ Z))
    (tv : Touch G S U x v) (tj : Touch G S U x j)
    (vz : v ∉ Z) (jz : j ∉ Z) : ¬ DSep J {v} {j} Z := by
  intro sep
  obtain ⟨P,pv,pj,step⟩ := moral_region J sep
  let Q (k) := ∀ u ∈ insert k (G k), u ∉ Z → P u
  have gen (k) (hk : Block G S U x k) (a) (e : a ∈ insert k (G k)) (na : a ∉ Z)
      (pa : P a) : Q k := by
    intro u hu nu
    rw [← eq _ hk] at e hu
    exact step k (anc _ hk) _ e na _ hu nu pa
  obtain ⟨b,hb,eb⟩ := tv
  obtain ⟨a,ha,ea⟩ := tj
  have qb := gen b hb _ eb vz (pv _ (mem_singleton_self _) vz)
  have qa : Q a := by
    refine ((block_same hb).mpr ha (fun k => Block G S U x k → Q k) (fun _ => qb) ?_) ha
    intro d hd u e ns
    have hl := block_edge (x := x) hd e ns
    have nz : u ∉ Z := fun h => ns (zs h)
    constructor
    · intro q l
      have lu := hl.mpr l
      exact gen _ l _ (mem_insert_of_mem e) nz (q lu _ (mem_insert_self _ _) nz)
    · intro q lu
      exact gen _ lu _ (mem_insert_self _ _) nz (q (hl.mp lu) _ (mem_insert_of_mem e) nz)
  exact pj _ (mem_singleton_self _) jz (qa _ ea jz)

/-- Keep only tables in the chosen component. Variables outside its
families become isolated and can be summed out. A last table in the
component then gives the sink required by the pole argument. -/
private theorem mono_block {H : Graph (Fin n)} {X : Finset (Fin n)}
    (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (hs : S = insert t (A ∪ B)) (hu : U = ancestors G S)
    (good : Good H t A B X) (eq : ∀ i ∈ U, H i = G i)
    (xx : x ∈ X) (xu : x ∈ U) (xs : x ∉ S)
    (ha : ∃ a ∈ A, Touch G S U x a) (hb : ∃ b ∈ B, Touch G S U x b) : False := by
  classical
  let L := Block G S U x
  let W := univ.filter (Touch G S U x)
  let J : Graph (Fin n) := fun c => if L c then G c else ∅
  let A' := A ∩ W
  let B' := B ∩ W
  let S' := insert t (A' ∪ B')
  have sub : S' ⊆ S := by
    rw [hs]
    exact insert_subset_insert _ (union_subset_union inter_subset_left inter_subset_left)
  have cl : ∀ i ∈ U, G i ⊆ U := by
    rw [hu]; exact fun _ hi _ hj => ancestors_parent_closed _ _ hi hj
  have lu (i) (h : L i) := block_in xu cl h
  have jl (i) (h : L i) : J i = G i := ite_eq_left h
  have js : J.Sub H := by
    intro i
    by_cases hi : L i
    · rw [jl i hi,eq i (lu i hi)]
    simp [J,hi]
  obtain ⟨r,hr⟩ := hG
  have ac : Acyclic J := ⟨r,fun i j e => hr _ _ (by
    by_cases hi : L i
    · rwa [jl i hi] at e
    simp [J,hi] at e)⟩
  have anc (i) (h : L i) : i ∈ ancestors J S' := by
    have ii := lu i h
    rw [hu] at ii
    obtain ⟨k,hk,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp ii
    have first (d) (hd : L d) (ds : d ∈ S) : d ∈ ancestors J S' := by
      have dw : d ∈ W := mem_filter.mpr ⟨mem_univ _,d,hd,mem_insert_self _ _⟩
      apply seed_mem_ancestors
      rw [hs] at ds
      simp only [S',A',B',mem_insert,mem_union,mem_inter] at ds ⊢
      tauto
    clear ii
    revert h
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun h => first _ h hk
    | @head i j e p ih =>
      intro h
      by_cases is : i ∈ S
      · exact first _ h is
      have ju : j ∈ U := by rw [hu]; exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨k,hk,p⟩
      have lj := (block_edge ju e is).mp h
      exact ancestors_parent_closed J _ (ih lj) (by rw [jl _ lj]; exact e)
  obtain ⟨v,hv,mx⟩ := (univ.filter L).exists_max_image r
    ⟨x,mem_filter.mpr ⟨mem_univ _,block_self⟩⟩
  have lv := (mem_filter.mp hv).2
  have sink (i) : v ∉ J i := by
    by_cases hi : L i
    · rw [jl i hi]
      exact fun e => (not_lt_of_ge (mx i (mem_filter.mpr ⟨mem_univ _,hi⟩))) (hr _ _ e)
    simp [J,hi]
  have vs : v ∈ S' := by
    obtain ⟨k,hk,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp (anc _ lv)
    rcases p.cases_head with rfl | ⟨j,e,_⟩
    · exact hk
    exact (sink j e).elim
  have tv : Touch G S U x v := ⟨v,lv,mem_insert_self _ _⟩
  have nx : x ∉ S' := fun h => xs (sub h)
  have xt : x ≠ t := fun e => nx (by simp [e,S'])
  have xa : x ∉ A := fun h => xs (by rw [hs]; simp [h])
  have xb : x ∉ B := fun h => xs (by rw [hs]; simp [h])
  have iso (i) (ni : i ∉ W) : J i = ∅ ∧ ∀ j, i ∉ J j := by
    have ne : ¬ Touch G S U x i := fun e => ni (mem_filter.mpr ⟨mem_univ _,e⟩)
    refine ⟨ite_eq_right (fun h => ne ⟨i,h,mem_insert_self _ _⟩),?_⟩
    intro j
    by_cases hj : L j
    · rw [jl j hj]
      exact fun e => ne ⟨j,hj,mem_insert_of_mem e⟩
    simp [J,hj]
  obtain ⟨a,ha,wa⟩ := ha
  obtain ⟨b,hb,wb⟩ := hb
  refine sink_obstruction (G := J) (A := A') (B := B') (t := t) (y := x)
    ⟨a,mem_inter.mpr ⟨ha,mem_filter.mpr ⟨mem_univ _,wa⟩⟩⟩
    ⟨b,mem_inter.mpr ⟨hb,mem_filter.mpr ⟨mem_univ _,wb⟩⟩⟩
    (ab.mono inter_subset_left inter_subset_left)
    (fun e => ta (mem_inter.mp e).1) (fun e => tb (mem_inter.mp e).1)
    rfl nx vs sink ?_ ?_ ?_
  · intro j hj jv
    have jw : j ∈ W := (mem_union.mp hj).elim (fun h => (mem_inter.mp h).2)
      (fun h => (mem_inter.mp h).2)
    have js' : j ∈ S' := mem_insert_of_mem hj
    refine block_color ((erase_subset _ _).trans ((erase_subset _ _).trans sub))
      jl ?_ tv (mem_filter.mp jw).2 (by simp) (by simp)
    intro i hi
    rw [union_assoc,singleton_union j,insert_erase (mem_erase.mpr ⟨jv,js'⟩),
      singleton_union,insert_erase vs]
    exact anc i hi
  · refine block_color ((erase_subset _ _).trans sub) jl ?_ tv
      ⟨x,block_self,mem_insert_self _ _⟩ (by simp) (fun h => nx (mem_of_mem_erase h))
    intro i hi
    obtain ⟨k,hk,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp (anc _ hi)
    apply (mem_ancestors_iff_reaches _ _ _).mpr
    exact ⟨k,by
      by_cases e : k = v
      · simp [e]
      exact mem_union_right _ (mem_erase.mpr ⟨e,hk⟩),p⟩
  · intro M z
    have e := good (M.lift js) z {x} (singleton_subset_iff.mpr xx)
    rw [ev_single _ _ (by simp [xa,xb]), ev_marg _ _ _ _ _ (fun _ _ => rfl)] at e
    change score M.joint t x A B z = cond M.joint {x} {t} z at e
    rw [iso_score ac ta xa ab W (fun i _ => iso i),score_swap,
      iso_score ac tb xb (ab.symm.mono_right inter_subset_left) W (fun i _ => iso i),
      score_swap] at e
    exact e

variable {X Z : Finset (Fin n)}

private theorem ev_zero (P : State n → ℝ) (x z : State n)
    (h : ¬ ∀ i ∈ X, i ∈ S → z i = x i) : marg (event X x P) S z = 0 := by
  rw [marg_eq_agree]
  apply sum_eq_zero
  intro w hw
  exact ite_eq_right fun h' => h fun i hi si =>
    (mem_agree.mp hw i si).symm.trans (mem_agree.mp h' i hi)

private theorem ev_product (hG : Acyclic G) (M : Four G) (x z : State n)
    (hS : S = insert t (A ∪ B)) (ab : Disjoint X B) (ba : Disjoint Z A)
    (sx : DSep G X (B ∪ Z) (insert t A)) (sz : DSep G Z A (insert t B)) :
    marg (event (X ∪ Z) x M.joint) S z / marg M.joint S z =
      marg (event X x M.joint) (insert t A) z / marg M.joint (insert t A) z *
      (marg (event Z x M.joint) (insert t B) z / marg M.joint (insert t B) z) := by
  by_cases ha : ∀ i ∈ X, i ∈ insert t A → z i = x i
  case neg =>
    rw [ev_zero M.joint x z ha,ev_zero (X := X ∪ Z) (S := S) M.joint x z
      (fun h => ha fun i hi m => h i (mem_union_left _ hi) (by
        rw [hS]; simp only [mem_insert,mem_union] at *; tauto)),zero_div,zero_div,zero_mul]
  by_cases hb : ∀ i ∈ Z, i ∈ insert t B → z i = x i
  case neg =>
    rw [ev_zero M.joint x z hb,ev_zero (X := X ∪ Z) (S := S) M.joint x z
      (fun h => hb fun i hi m => h i (mem_union_right _ hi) (by
        rw [hS]; simp only [mem_insert,mem_union] at *; tauto)),zero_div,zero_div,mul_zero]
  let u (i : Fin n) := if i ∈ X ∪ Z then x i else z i
  have eu (i) (hi : i ∈ X ∪ Z) : u i = x i := ite_eq_left hi
  have us (i) (hi : i ∈ S) : u i = z i := by
    unfold u; split
    next h =>
      symm
      rw [hS] at hi
      rcases mem_union.mp h with h|h
      · apply ha _ h
        have := disjoint_left.mp ab h
        simp only [mem_insert,mem_union] at hi ⊢; tauto
      apply hb _ h
      have := disjoint_left.mp ba h
      simp only [mem_insert,mem_union] at hi ⊢; tauto
    rfl
  have ez (E D : Finset (Fin n)) (he : E ⊆ X ∪ Z) (hd : D ⊆ S) :
      marg (event E x M.joint) D z / marg M.joint D z = cond M.joint E D u := by
    have du (i) (hi : i ∈ D) := (us _ (hd hi)).symm
    rw [marg_congr _ _ du, marg_congr M.joint _ du, ev_marg _ _ _ _ _ (fun i hi => eu i (he hi))]
    rfl
  rw [ez _ _ Subset.rfl Subset.rfl,
    ez _ _ subset_union_left (by rw [hS]; exact insert_subset_insert _ subset_union_left),
    ez _ _ subset_union_right (by rw [hS]; exact insert_subset_insert _ subset_union_right)]
  rw [← globalMarkov hG M sx u,← globalMarkov hG M sz u,
    show B ∪ Z ∪ insert t A = Z ∪ S by rw [hS]; ext; simp; tauto,
    show A ∪ insert t B = S by rw [hS,union_insert]]
  simp only [cond,union_assoc]
  rw [div_mul_div_cancel₀ (positive_margin _ _ _).ne']

private theorem sum_pair_marg (P Q : State n → ℝ) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (x : State n) :
    ∑ z ∈ off (A ∪ B) x, marg P (insert t A) z * marg Q (insert t B) z =
      marg P {t} x * marg Q {t} x := by
  induction A using Finset.induction_on with
  | empty =>
    rw [empty_union,insert_empty]
    clear ab
    induction B using Finset.induction_on with
    | empty => simp [off_empty]
    | @insert v B hv ih =>
      have vt := ne_of_mem_of_not_mem (mem_insert_self v B) tb
      rw [sum_off_insert hv,insert_comm t v]
      have e (w : State n) (b : Fin 4) : marg P {t} (Function.update w v b) = marg P {t} w :=
        marg_congr _ _ (by simp [Ne.symm vt])
      simp only [e,← mul_sum]
      refine Eq.trans (sum_congr rfl ?_) (ih (fun h => tb (mem_insert_of_mem h)))
      intro w _
      rw [sum_marg_insert Q (by simp [vt,hv] : v ∉ insert t B) w]
  | @insert v A hv ih =>
    rw [disjoint_insert_left] at ab
    have vt := ne_of_mem_of_not_mem (mem_insert_self v A) ta
    rw [insert_union,sum_off_insert (by simp [hv,ab.1]),insert_comm t v]
    have e (w : State n) (b : Fin 4) :
        marg Q (insert t B) (Function.update w v b) = marg Q (insert t B) w :=
      marg_congr _ _ fun i hi => Function.update_of_ne
        (ne_of_mem_of_not_mem hi (by simp [vt,ab.1] : v ∉ insert t B)) _ _
    simp only [e,← sum_mul]
    refine Eq.trans (sum_congr rfl ?_) (ih (fun h => ta (mem_insert_of_mem h)) ab.2)
    intro w _
    rw [sum_marg_insert P (by simp [vt,hv] : v ∉ insert t A) w]

/-- Given S the event probability factors into a term depending on
A and t and one depending on B and t. Independent resampling thus
produces a product. The boundary identity makes this product equal to
the observational joint conditional for every model with four values. -/
private theorem independent (hG : Acyclic G) (good : Good G t A B U)
    (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (xs : X ⊆ U) (zs : Z ⊆ U) (xt : t ∉ X) (zt : t ∉ Z)
    (xb : Disjoint X B) (za : Disjoint Z A) (xz : Disjoint X Z)
    (sx : DSep G X (B ∪ Z) (insert t A)) (sz : DSep G Z A (insert t B)) :
    DSep G X Z {t} := by
  apply completeSep xz (disjoint_singleton_right.mpr xt) (disjoint_singleton_right.mpr zt)
  intro M x
  let P := event X x M.joint
  let Q := event Z x M.joint
  let d := marg M.joint {t} x
  have h := good M x (X ∪ Z) (union_subset xs zs)
  have e : avg M t A B x (event (X ∪ Z) x M.joint) =
      (marg P {t} x * marg Q {t} x) / (d*d) := by
    rw [← sum_pair_marg P Q ta tb ab, sum_div]
    unfold avg
    apply sum_congr rfl
    intro z hz
    simp only [off,mem_filter,mem_univ,true_and] at hz
    have eq : marg M.joint {t} z = d :=
      marg_congr _ _ (by simpa using hz t (by simp [ta,tb]))
    rw [ev_product hG M x z rfl xb za sx sz]
    simp only [cond,eq,union_comm _ ({t} : Finset _),singleton_union]
    change _ * (_ * (marg P _ _ / _ * (marg Q _ _ / _))) = _
    rw [← mul_assoc, mul_mul_mul_comm, div_mul_div_comm,div_mul_div_comm,
      mul_comm d, mul_div_mul_left _ _ (positive_margin M (insert t A) z).ne',
      mul_comm d (marg M.joint (insert t B) z),mul_div_mul_left _ _ (positive_margin M (insert t B) z).ne',div_mul_div_comm]
  unfold P Q d at e
  rw [e,ev_marg _ _ _ _ _ (fun _ _ => rfl),ev_marg _ _ _ _ _ (fun _ _ => rfl),
    ev_marg _ _ _ _ _ (fun _ _ => rfl),union_assoc] at h
  have dt := (positive_margin M {t} x).ne'
  rw [div_mul_eq_div_div] at h
  unfold cond
  rw [div_eq_div_iff (positive_margin _ _ _).ne' dt]
  exact ((div_eq_iff dt).mp ((div_left_inj₀ dt).mp h)).symm

private noncomputable def Side (G : Graph (Fin n)) (S U F A : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact F.filter (fun x => x ∈ A ∨ (x ∉ S ∧ ∃ a ∈ A, Touch G S U x a))

private theorem side_mem {T : Finset (Fin n)} :
    x ∈ Side G S U T A ↔ x ∈ T ∧ (x ∈ A ∨ (x ∉ S ∧ ∃ a ∈ A, Touch G S U x a)) := by
  classical
  exact mem_filter

private theorem side_not (hs : S = insert t (A ∪ B)) (ta : t ∉ A)
    (ab : Disjoint A B) {T : Finset (Fin n)} :
    t ∉ Side G S U T A ∧ Disjoint (Side G S U T A) B := by
  constructor
  · intro h
    rcases (side_mem.mp h).2 with e|e
    · exact ta e
    exact e.1 (by simp [hs])
  refine disjoint_left.mpr fun i hi hb => ?_
  rcases (side_mem.mp hi).2 with e|e
  · exact disjoint_left.mp ab e hb
  exact e.1 (by simp [hs,hb])

private def Active (G : Graph (Fin n)) (S U X : Finset (Fin n)) (i : Fin n) :=
  ∃ x ∈ X, x ∉ S ∧ Block G S U x i

private theorem active_edge (hc : c ∈ U) (e : j ∈ G c) (nj : j ∉ S) :
    Active G S U X j ↔ Active G S U X c := by
  unfold Active
  exact exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => block_edge hc e nj

private theorem active_family (hc : c ∈ U) (e : j ∈ insert c (G c)) (nj : j ∉ S) :
    Active G S U X j ↔ Active G S U X c := by
  rcases mem_insert.mp e with rfl|e
  · rfl
  exact active_edge hc e nj

private theorem anc_subset (cl : ∀ i ∈ U, G i ⊆ U) (su : S ⊆ U) :
    ancestors G S ⊆ U := fun _ hi =>
  back_prop G S (· ∈ U) (fun _ h => su h) (fun i h _ e => cl i h e) _ hi

private theorem separates_side {H : Graph (Fin n)} {T : Finset (Fin n)}
    (hs : S = insert t (A ∪ B)) (su : S ⊆ U) (cl : ∀ i ∈ U, G i ⊆ U)
    (eq : ∀ i ∈ U, H i = G i) (ta : t ∉ A) (ab : Disjoint A B)
    (tu : T ⊆ U)
    (mono : ∀ x ∈ T, x ∉ S → (∃ a ∈ A, Touch G S U x a) →
      (∃ b ∈ B, Touch G S U x b) → False)
    (other : Z ⊆ Side G S U T B) :
    DSep H (Side G S U T A) (B ∪ Z) (insert t A) := by
  classical
  let X := Side G S U T A
  let P (i) := i ∈ A ∨ (i ∉ S ∧ Active G S U X i)
  have bs (i) (hi : i ∈ B) : i ∈ S := by simp [hs,hi]
  have sa (i) (hi : i ∈ A) : i ∈ S := by simp [hs,hi]
  have ts : t ∈ S := by simp [hs]
  have bad (i) (hi : i ∈ B) : ¬ P i := fun h => h.elim
    (fun ha => disjoint_left.mp ab ha hi) (fun h => h.1 (bs i hi))
  apply sep_coloring P
  · intro i hi
    rcases (side_mem.mp hi).2 with h|h
    · exact Or.inl h
    exact Or.inr ⟨h.1,i,hi,h.1,block_self⟩
  · intro i hi
    rcases mem_union.mp hi with h|h
    · exact bad i h
    obtain ⟨it,hb|⟨ns,b,hb,e⟩⟩ := side_mem.mp (other h)
    · exact bad i hb
    intro hp
    obtain ⟨_,x,hx,nx,l⟩ := hp.resolve_left (fun ha => ns (sa i ha))
    obtain ⟨xt,q⟩ := side_mem.mp hx
    obtain ⟨d,ld,ed⟩ := e
    exact mono x xt nx ((q.resolve_left fun ha => nx (sa _ ha)).2)
      ⟨b,hb,d,(block_same l).mp ld,ed⟩
  have sub : ancestors H (X ∪ (B ∪ Z) ∪ insert t A) ⊆ U := by
    apply anc_subset (fun i hi => by rw [eq _ hi]; exact cl _ hi)
    intro i hi
    simp only [mem_union,mem_insert] at hi
    rcases hi with (h|h|h)|rfl|h
    · exact tu (side_mem.mp h).1
    · exact su (bs _ h)
    · exact tu (side_mem.mp (other h)).1
    · exact su ts
    exact su (sa _ h)
  intro c hc
  have cu := sub hc
  rw [eq c cu]
  have one (j) (e : j ∈ insert c (G c)) (nj : j ∉ insert t A) :
      P j ↔ Active G S U X c := by
    have na : j ∉ A := fun h => nj (mem_insert_of_mem h)
    constructor
    · intro p
      obtain ⟨ns,q⟩ := p.resolve_left na
      exact (active_family cu e ns).mp q
    intro ac
    have ns : j ∉ S := by
      intro js
      rw [hs] at js
      have jb := (mem_union.mp ((mem_insert.mp js).resolve_left
        (fun h => nj (mem_insert.mpr (Or.inl h))))).resolve_left na
      obtain ⟨x,hx,nx,l⟩ := ac
      obtain ⟨xt,q⟩ := side_mem.mp hx
      exact mono x xt nx ((q.resolve_left fun ha => nx (sa _ ha)).2) ⟨j,jb,c,l,e⟩
    exact Or.inr ⟨ns,(active_family cu e ns).mpr ac⟩
  exact fun i hi ni j hj nj => (one i hi ni).trans (one j hj nj).symm

/-- If a variable is connected to y given the rest of S, it either
belongs to the boundary or occurs in a family joined to the boundary
through variables outside S. -/
private theorem covered (su : S ⊆ U) (cl : ∀ i ∈ U, G i ⊆ U)
    (ys : y ∉ S) (ha : a ∈ S) (conn : ¬ DSep G {y} {a} (S.erase a)) :
    a ∈ Front G U y ∨ ∃ x ∈ Front G U y, x ∉ S ∧ Touch G S U x a := by
  classical
  by_contra! hn
  let T := Front G U y
  let P (i) := i ∉ S ∧ (i ∉ U ∨ Active G S U T i)
  have front (i) (hi : i ∈ T) : P i ∨ i ∈ S := by
    by_cases h : i ∈ S
    · exact Or.inr h
    exact Or.inl ⟨h,Or.inr ⟨i,hi,h,block_self⟩⟩
  apply conn
  apply sep_coloring P
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    refine ⟨ys,or_iff_not_imp_left.mpr fun h => ?_⟩
    exact ⟨i,mem_inter.mpr ⟨not_not.mp h,mem_insert_self _ _⟩,ys,block_self⟩
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact fun h => h.1 ha
  rw [union_assoc,singleton_union a,insert_erase ha,singleton_union]
  intro c hc
  by_cases cu : c ∈ U
  · have one (i) (e : i ∈ insert c (G c)) (ni : i ∉ S.erase a) :
        P i ↔ Active G S U T c := by
      have iu : i ∈ U := (insert_subset cu (cl c cu)) e
      constructor
      · intro p
        exact (active_family cu e p.1).mp (p.2.resolve_left (not_not.mpr iu))
      intro ac
      have ns : i ∉ S := by
        intro is
        have ia : i = a := by_contra fun h => ni (mem_erase.mpr ⟨h,is⟩)
        obtain ⟨x,hx,nx,l⟩ := ac
        exact hn.2 x hx nx ⟨c,l,ia ▸ e⟩
      exact ⟨ns,Or.inr ((active_family cu e ns).mpr ac)⟩
    exact fun i hi ni j hj nj => (one i hi ni).trans (one j hj nj).symm
  have cv : c ∈ ancestors G (insert y U) := by
    obtain ⟨j,hj,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨j,insert_subset_insert _ su hj,p⟩
  have one (i) (e : i ∈ insert c (G c)) (ni : i ∉ S.erase a) : P i := by
    by_cases iu : i ∈ U
    case neg => exact ⟨fun h => iu (su h),Or.inl iu⟩
    have it : i ∈ T := mem_inter.mpr ⟨iu,mem_insert_of_mem (mem_biUnion.mpr
      ⟨c,mem_sdiff.mpr ⟨cv,cu⟩,(mem_insert.mp e).resolve_left (ne_of_mem_of_not_mem iu cu)⟩)⟩
    exact (front i it).resolve_right fun h => ni (mem_erase.mpr
      ⟨fun eq => hn.1 (eq ▸ it),h⟩)
  exact fun i hi ni j hj nj => iff_of_true (one i hi ni) (one j hj nj)

private def Covers (G : Graph (Fin n)) (S U X A : Finset (Fin n)) :=
  ∀ a ∈ A, a ∈ X ∨ ∃ x ∈ X, x ∉ S ∧ Touch G S U x a

private theorem cover_side (su : S ⊆ U) (cl : ∀ i ∈ U, G i ⊆ U)
    (ys : y ∉ S) (sa : A ⊆ S)
    (conn : ∀ a ∈ A, ¬ DSep G {y} {a} (S.erase a)) :
    Covers G S U (Side G S U (Front G U y) A) A := by
  intro a ha
  rcases covered su cl ys (sa ha) (conn a ha) with h|⟨i,hi,ni,e⟩
  · exact Or.inl (side_mem.mpr ⟨h,Or.inl ha⟩)
  exact Or.inr ⟨i,side_mem.mpr ⟨hi,Or.inr ⟨ni,a,ha,e⟩⟩,ni,e⟩

private theorem sink_side (hs : S = insert t (A ∪ B)) (su : S ⊆ U)
    (cl : ∀ i ∈ U, G i ⊆ U) (ab : Disjoint A B)
    (cov : Covers G S U X A) (xu : X ⊆ U)
    (mono : ∀ x ∈ X, x ∉ S → ∀ b ∈ B, ¬ Touch G S U x b)
    (ha : a ∈ A) (sink : ∀ c ∈ U, a ∉ G c)
    (link : ¬ DSep G B {a} (insert t (A \ {a}))) : a ∈ X := by
  rcases cov a ha with h|⟨x,hx,nx,c,l,e⟩
  · exact h
  exfalso
  apply link
  apply DSep.symm
  have cu := block_in (xu hx) cl l
  have ac := (mem_insert.mp e).resolve_right (sink c cu)
  subst c
  let P (i) := i ∉ B ∧ Active G S U X i
  apply sep_coloring P
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact ⟨disjoint_left.mp ab ha,x,hx,nx,l⟩
  · exact fun i hi h => h.1 hi
  have eq : {a} ∪ B ∪ insert t (A \ {a}) = S := by
    rw [hs]
    ext i
    by_cases h : i = a <;> simp [h,ha]
    tauto
  rw [eq]
  intro d hd
  have du := anc_subset cl su hd
  have one (i) (e : i ∈ insert d (G d)) (ni : i ∉ insert t (A \ {a})) :
      P i ↔ Active G S U X d := by
    have aux (nb : i ∉ B) : Active G S U X i ↔ Active G S U X d := by
      by_cases ns : i ∈ S
      · have ia : i = a := by
          by_contra ne
          simp only [hs,mem_insert,mem_union] at ns
          simp only [mem_insert,mem_sdiff,mem_singleton] at ni
          tauto
        have id := (mem_insert.mp e).resolve_right (by rw [ia]; exact sink d du)
        rw [id]
      exact active_family du e ns
    constructor
    · exact fun p => (aux p.1).mp p.2
    intro ad
    have nb : i ∉ B := by
      obtain ⟨j,hj,nj,lj⟩ := ad
      exact fun ib => mono j hj nj i ib ⟨d,lj,e⟩
    exact ⟨nb,(aux nb).mpr ad⟩
  exact fun i hi ni j hj nj => (one i hi ni).trans (one j hj nj).symm

private theorem transport_color {P : Fin n → Prop} (pt : t ∉ A) (xs : X ⊆ U)
    (cl : ∀ i ∈ U, G i ⊆ U) (cov : Covers G S U X A) (ts : t ∈ S)
    (step : ∀ c ∈ U, ∀ i ∈ insert c (G c), i ≠ t →
      ∀ j ∈ insert c (G c), j ≠ t → (P i ↔ P j))
    (onX : ∀ i ∈ X, P i) : ∀ i ∈ A, P i := by
  intro i hi
  rcases cov i hi with h|⟨x,hx,nx,c,l,e⟩
  · exact onX _ h
  let Q (c) := ∀ j ∈ insert c (G c), j ≠ t → P j
  have gen (c) (hc : c ∈ U) (i) (e : i ∈ insert c (G c)) (ne : i ≠ t)
      (pi : P i) : Q c := fun j hj nj => (step _ hc _ e ne _ hj nj).mp pi
  have qx : Q x := gen _ (xs hx) x (mem_insert_self _ _) (ne_of_mem_of_not_mem ts nx).symm (onX _ hx)
  have qc : Q c := by
    apply l Q qx
    intro d hd j ej nj
    have jt := (ne_of_mem_of_not_mem ts nj).symm
    exact ⟨fun q => gen _ hd _ (mem_insert_of_mem ej) jt (q _ (mem_insert_self _ _) jt),
      fun q => gen _ (cl _ hd ej) _ (mem_insert_self _ _) jt (q _ (mem_insert_of_mem ej) jt)⟩
  exact qc i e (ne_of_mem_of_not_mem hi pt)

/-- Color the boundary according to which summed set is touched.
Every ancestral sink other than t must be on its own side of the
boundary, since otherwise its separation from the other side would
permit removal. This lets the boundary separation color all families. -/
private theorem reduced_sep (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (hs : S = insert t (A ∪ B)) (hu : U = ancestors G S) (ys : y ∉ S)
    (good : Good G t A B {y}) (red : Reduced G t y A B) :
    DSep G A B {t} := by
  classical
  have su : S ⊆ U := by rw [hu]; exact seed_mem_ancestors _ _
  have cl : ∀ i ∈ U, G i ⊆ U := by
    rw [hu]; exact fun _ hi _ hj => ancestors_parent_closed _ _ hi hj
  have ts : t ∈ S := by simp [hs]
  have sa : A ⊆ S := by rw [hs]; exact subset_union_left.trans (subset_insert _ _)
  have sb : B ⊆ S := by rw [hs]; exact subset_union_right.trans (subset_insert _ _)
  have hs' : S = insert t (B ∪ A) := by rw [hs,union_comm]
  let T := Front G U y
  let X := Side G S U T A
  let Z := Side G S U T B
  have tu : T ⊆ U := inter_subset_left
  have xu : X ⊆ U := fun _ h => tu (side_mem.mp h).1
  have zu : Z ⊆ U := fun _ h => tu (side_mem.mp h).1
  obtain ⟨H,hgood,sub,eh⟩ := good_front hG good (by rw [← hs]; exact su) cl
  have mono (x) (hx : x ∈ T) (nx : x ∉ S) := mono_block hG ta tb ab hs hu hgood eh hx (tu hx) nx
  have mx (x) (hx : x ∈ X) (nx : x ∉ S) (b) (hb : b ∈ B) (h : Touch G S U x b) : False :=
    mono x (side_mem.mp hx).1 nx (((side_mem.mp hx).2.resolve_left fun e => nx (sa e)).2) ⟨b,hb,h⟩
  have mz (x) (hx : x ∈ Z) (nx : x ∉ S) (a) (ha : a ∈ A) (h : Touch G S U x a) : False :=
    mono x (side_mem.mp hx).1 nx ⟨a,ha,h⟩ (((side_mem.mp hx).2.resolve_left fun e => nx (sb e)).2)
  obtain ⟨xt,xb⟩ := side_not (G := G) (U := U) (T := T) hs ta ab
  obtain ⟨zt,za⟩ := side_not (G := G) (U := U) (T := T) hs' tb ab.symm
  have xz : Disjoint X Z := by
    refine disjoint_left.mpr fun i hi hz => ?_
    rcases (side_mem.mp hz).2 with h|⟨ns,b,hb,e⟩
    · exact disjoint_left.mp xb hi h
    exact mx i hi ns b hb e
  have sx := separates_side hs su cl eh ta ab tu mono (Subset.refl Z)
  have sz : DSep H Z A (insert t B) := by
    have e := separates_side hs' su cl eh tb ab.symm tu
      (fun x h n b a => mono x h n a b) (empty_subset _)
    rwa [union_empty] at e
  obtain ⟨r,hr⟩ := hG
  have indep : DSep H X Z {t} := independent
    ⟨r,fun i j h => hr i j (sub _ h)⟩ hgood ta tb ab
      (fun _ h => (side_mem.mp h).1) (fun _ h => (side_mem.mp h).1) xt zt xb za xz sx sz
  have ca : Covers G S U X A := by
    apply cover_side su cl ys sa
    intro a ha
    have e : S.erase a = insert t ((A \ {a}) ∪ B) := by
      rw [hs]
      have at' := ne_of_mem_of_not_mem ha ta
      have nb := disjoint_left.mp ab ha
      ext i
      by_cases h : i = a <;> simp [h,at',nb]
    rw [e]; exact (red.1 _ ha).2
  have cb : Covers G S U Z B := by
    apply cover_side su cl ys sb
    intro b hb
    have e : S.erase b = insert t (A ∪ (B \ {b})) := by
      rw [hs]
      have bt := ne_of_mem_of_not_mem hb tb
      have na := disjoint_right.mp ab hb
      ext i
      by_cases h : i = b <;> simp [h,bt,na]
    rw [e]; exact (red.2 _ hb).2
  let V := ancestors H (X ∪ Z ∪ {t})
  have uv : U ⊆ V := by
    by_contra no
    obtain ⟨i,hi,ni⟩ := not_subset.mp no
    obtain ⟨a,ha,m⟩ := (U \ V).exists_max_image r ⟨i,mem_sdiff.mpr ⟨hi,ni⟩⟩
    obtain ⟨au,na⟩ := mem_sdiff.mp ha
    have sink (c) (cu : c ∈ U) (e : a ∈ G c) : False := by
      have nv : c ∉ V := fun h => na (ancestors_parent_closed H _ h (by rw [eh c cu];exact e))
      exact (not_lt_of_ge (m c (mem_sdiff.mpr ⟨cu,nv⟩))) (hr _ _ e)
    have as : a ∈ S := by
      rw [hu] at au
      obtain ⟨j,hj,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp au
      rcases p.cases_head with rfl | ⟨k,e,q⟩
      · exact hj
      exact (sink k (by rw [hu]; exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨j,hj,q⟩) e).elim
    apply na
    apply seed_mem_ancestors
    rw [hs] at as
    rcases mem_insert.mp as with h|h
    · simp [h]
    apply mem_union_left
    rcases mem_union.mp h with h|h
    · exact mem_union_left _ (sink_side hs su cl ab ca xu mx h sink (red.1 _ h).1)
    exact mem_union_right _ (sink_side hs' su cl ab.symm cb zu mz h sink (red.2 _ h).1)
  obtain ⟨P,px,pz,step⟩ := moral_region H indep
  have color (c) (hc : c ∈ U) (i) (hi : i ∈ insert c (G c)) (it : i ≠ t)
      (j) (hj : j ∈ insert c (G c)) (jt : j ≠ t) : P i ↔ P j := by
    rw [← eh _ hc] at hi hj
    exact ⟨step _ (uv hc) _ hi (by simpa) _ hj (by simpa),
      step _ (uv hc) _ hj (by simpa) _ hi (by simpa)⟩
  apply sep_coloring P
  · exact transport_color ta xu cl ca ts color (fun i h => px i h
      (by simpa using ne_of_mem_of_not_mem h xt))
  · exact transport_color tb zu cl cb ts (fun c h i hi ni j hj nj =>
      not_congr (color c h i hi ni j hj nj)) (fun i h => pz i h
      (by simpa using ne_of_mem_of_not_mem h zt))
  rw [union_comm _ {t},singleton_union,← hs,← hu]
  exact fun c h i hi ni j hj nj => color c h i hi (by simpa using ni) j hj (by simpa using nj)

end Obstacles

theorem necessary : Formula.SetNecessary F (C.pruned D) := by
  intro n G hG R t y hr hv
  refine reduce_necessary hG ?_ hr hv
  intro Q hq valid red
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hq
  have no : ¬ ∃ i, Via (under G {t}) i t ∧ Via (under G {t}) i y :=
    fun h => not_valid_of_fork G hG hq h valid
  have obs (M : Four G) (x : State n) :
      score M.joint t y (Q 2) (Q 3) x = cond M.joint {y} {t} x := by
    rw [← eval_score hq,valid (fun _ => 4) M x,cond_eq_effect_of_no_fork M hG t y x no]
  rw [criterion_iff G hq]
  refine ⟨(marginal_sep_of_no_fork _ t y no).symm, Or.inl ?_⟩
  exact reduced_sep hG ta tb ab rfl rfl (by simp [ty.symm,ya,yb])
    (good_start ta tb ab (by simp [ya,yb]) obs) red

end IdTheory.Discovered.Shape10

example : IdTheory.Formula.SetNecessary IdTheory.Discovered.Shape10.F (IdTheory.Crit.pruned IdTheory.Discovered.Shape10.C IdTheory.Discovered.Shape10.D) :=
  IdTheory.Discovered.Shape10.necessary

example : IdTheory.Formula.SetNecessaryMixed IdTheory.Discovered.Shape10.F (IdTheory.Crit.pruned IdTheory.Discovered.Shape10.C IdTheory.Discovered.Shape10.D) :=
  IdTheory.Formula.SetNecessary.mixed IdTheory.Discovered.Shape10.necessary

#print axioms IdTheory.Discovered.Shape10.necessary
