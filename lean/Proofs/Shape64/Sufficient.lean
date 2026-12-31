import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape64

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b) P(b | t) (P(t | a, b, y) P(y | a)) / ((sum_{y} P(t | a, b, y) P(y | a)))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {3}) (.mul (.prob 3 {0}) (.div (.mul (.prob 0 {1, 2, 3}) (.prob 1 {2})) (.sum {1} (.mul (.prob 0 {1, 2, 3}) (.prob 1 {2})))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {A, B} in G) ∧ (({T} ⊥ {B} | {} in G) ∨ ({A} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {A} | {} in G))) ∨ (({T} ⊥ {B} | {A, Y} in G) ∧ ({A} ⊥ {Y} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({T} ⊥ {B} | {A, Y} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G[under T]) ∧ (({T} ⊥ {B} | {} in G) ∨ ({A} ⊥ {B} | {} in G))) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {T} | {B} in G) ∧ (({T} ⊥ {B} | {A, Y} in G) ∨ ({B} ⊥ {Y} | {A} in G)))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [1] [2] []))))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] [2, 1]) (.and (.dsep ⟨[], []⟩ [2] [1] [0]) (.dsep ⟨[], [0]⟩ [0] [1] []))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] [2, 1]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.and (.dsep ⟨[], [0]⟩ [0] [1] [2]) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [2] [3] []))))) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.and (.dsep ⟨[], []⟩ [2] [0] [3]) (.or (.dsep ⟨[], []⟩ [0] [3] [2, 1]) (.dsep ⟨[], []⟩ [3] [1] [2])))))))
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Graph ι}

/-- Iterating the parent operation to the cardinal bound gives a closed set. -/
private theorem parents_closed (G : Graph ι) (S : Finset ι) :
    addParents G (ancestors G S) = ancestors G S := by
  let f := addParents G
  have grow (U : Finset ι) : U ⊆ f U := subset_union_left
  have step (k : ℕ) : f (f^[k] S) = f^[k] S ∨ k ≤ (f^[k] S).card := by
    induction k with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      by_cases e : f (f^[k] S) = f^[k] S
      · exact Or.inl (congrArg f e)
      · have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨grow (f^[k] S), Ne.symm e⟩)
        exact Or.inr (Nat.succ_le_of_lt (lt_of_le_of_lt (ih.resolve_left e) lt))
  change f (ancestors G S) = ancestors G S
  by_contra h
  have lo : Fintype.card ι ≤ (ancestors G S).card :=
    (step (Fintype.card ι)).resolve_left h
  have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨grow (ancestors G S), Ne.symm h⟩)
  exact (not_lt_of_ge (card_le_univ _)) (lt_of_le_of_lt lo lt)

/-- A property shared by the endpoints of every moral edge is preserved
by all the iterations in the reachability test. -/
private theorem reach_property (H : Graph ι) (A : Finset ι) (p : ι → Prop)
    (edge : ∀ i j, moralAdj H A i j → (p i ↔ p j)) (u : ι) (k : ℕ) :
    ∀ v ∈ (addNeighbours H A ∅)^[k] {u}, p u ↔ p v := by
  induction k with
  | zero =>
    intro v hv
    have : v = u := mem_singleton.mp hv
    rw [this]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro v hv
    rcases mem_union.mp hv with h | h
    · exact ih v h
    · obtain ⟨i, hi, hi'⟩ := (mem_filter.mp h).2.2
      exact (ih i hi).trans (edge i v hi')

/-- After deleting incoming edges at t, t is isolated in the moral graph
on the ancestors of t and any non-descendant v. -/
private theorem sep_bar {t v : ι} (htv : t ≠ v) (hn : t ∉ ancestors G {v}) :
    DSep (bar G {t}) {t} {v} ∅ := by
  let H := bar G {t}
  let A := ancestors H {t, v}
  have hv (k : ℕ) : v ∈ (addParents G)^[k] {v} := by
    induction k with
    | zero => exact mem_singleton_self _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact mem_union_left _ ih
  have par (i j : ι) (hi : i ∈ insert t (ancestors G {v})) (hj : j ∈ H i) :
      j ∈ ancestors G {v} := by
    by_cases h : i = t
    · simp [H, bar, h] at hj
    have hi' := (mem_insert.mp hi).resolve_left h
    have hj' : j ∈ G i := by simpa [H, bar, h] using hj
    rw [← parents_closed G {v}]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi', hj'⟩)
  have sub (k : ℕ) :
      (addParents H)^[k] {t, v} ⊆ insert t (ancestors G {v}) := by
    induction k with
    | zero =>
      simp only [Function.iterate_zero_apply, insert_subset_iff, singleton_subset_iff]
      exact ⟨mem_insert_self _ _, mem_insert_of_mem (hv _)⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with h | h
      · exact ih h
      · obtain ⟨i, hi, hj'⟩ := (mem_filter.mp h).2
        exact mem_insert_of_mem (par i j (ih hi) hj')
  have noChild (i : ι) (hi : i ∈ A) : t ∉ H i :=
    fun h => hn (par i t (sub (Fintype.card ι) hi) h)
  have edge (i j : ι) (he : moralAdj H A i j) : i = t ↔ j = t := by
    obtain ⟨hi, hj, h | h | ⟨c, hc, hic, hjc⟩⟩ := he
    · exact iff_of_false (by rintro rfl; simp [H, bar] at h)
        (by rintro rfl; exact noChild i hi h)
    · exact iff_of_false (by rintro rfl; exact noChild j hj h)
        (by rintro rfl; simp [H, bar] at h)
    · exact iff_of_false (by rintro rfl; exact noChild c hc hic)
        (by rintro rfl; exact noChild c hc hjc)
  have reach := reach_property H A (fun i => i = t) edge
  unfold DSep DSepDir
  simp only [union_empty, sdiff_empty, ← Finset.insert_eq, pair_comm v t,
    disjoint_singleton_right]
  exact ⟨fun h => htv ((reach t _ v h).mp rfl).symm,
         fun h => htv ((reach v _ t h).mpr rfl).symm⟩

end

noncomputable section
open Function
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {t y a b : ι}

private theorem positive (S : Finset ι) (x : ∀ i, V i) :
    0 < marg M.joint S x := by
  rw [← M.doJoint_empty x]
  exact M.marg_doJoint_pos ∅ S x

private theorem ignore_update {v w : ι} {D : Finset ι}
    (hw : w ∉ insert v D) (x : ∀ i, V i) (u : V w) :
    cond M.joint {v} D (update x w u) = cond M.joint {v} D x := by
  refine cond_congr _ _ _ fun i hi => update_of_ne ?_ _ _
  rintro rfl
  rw [← Finset.insert_eq] at hi
  exact hw hi

private theorem sum_single (v : ι) (f : (∀ i, V i) → ℝ) (x : ∀ i, V i) :
    ∑ z ∈ off {v} x, f z = ∑ u : V v, f (update x v u) := by
  have e := sum_off_insert (notMem_empty v) x f
  rwa [LawfulSingleton.insert_empty_eq, off_empty, sum_singleton] at e

private theorem sum_pair {v w : ι} (h : v ≠ w) (f : (∀ i, V i) → ℝ) (x : ∀ i, V i) :
    ∑ z ∈ off {v, w} x, f z =
      ∑ u : V w, ∑ s : V v, f (update (update x w u) v s) := by
  rw [sum_off_insert (show v ∉ ({w} : Finset ι) by simp [h]), sum_single]

private theorem total {v w : ι} {D : Finset ι} (hw : w ∉ D) (hvw : v ≠ w)
    (x : ∀ i, V i) :
    ∑ u : V w, cond M.joint {w} D (update x w u) *
      cond M.joint {v} (insert w D) (update x w u) = cond M.joint {v} D x :=
  (cond_total _ hw hvw x fun _ => positive M _ _).symm

private theorem unit_sum {v : ι} {D : Finset ι} (hv : v ∉ D) (x : ∀ i, V i) :
    ∑ u : V v, cond M.joint {v} D (update x v u) = 1 :=
  sum_cond_one _ hv x (positive M _ _)

private def normalize (y : ι) (q : (∀ i, V i) → ℝ) (x : ∀ i, V i) : ℝ :=
  q x / ∑ z ∈ off {y} x, q z

private def ratio (t y a b : ι) : (∀ i, V i) → ℝ :=
  normalize y (fun z => cond M.joint {t} {y, a, b} z * cond M.joint {y} {a} z)

private def mix (t a b : ι) (f : (∀ i, V i) → ℝ) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off {a, b} x, cond M.joint {a} {b} z * (cond M.joint {b} {t} z * f z)

/-- A positive factor constant in y cancels from the normalization. -/
private theorem normalize_product {D E : Finset ι} (he : y ∉ insert t E) (hd : y ∉ D)
    {q : (∀ i, V i) → ℝ}
    (eq : ∀ z, q z = cond M.joint {t} E z * cond M.joint {y} D z) :
    normalize y q = cond M.joint {y} D := by
  funext x
  have hp : 0 < cond M.joint {t} E x := div_pos (positive M _ _) (positive M _ _)
  unfold normalize
  rw [sum_single]
  simp only [eq, ignore_update M he, ← Finset.mul_sum, unit_sum M hd, mul_one]
  exact mul_div_cancel_left₀ _ hp.ne'

/-- Reverse the two factors by the chain rule before normalizing. -/
private theorem normalize_bayes {D : Finset ι} (hyt : y ≠ t) (hy : y ∉ D)
    {q : (∀ i, V i) → ℝ}
    (eq : ∀ z, q z = cond M.joint {t} (insert y D) z * cond M.joint {y} D z) :
    normalize y q = cond M.joint {y} (insert t D) := by
  have h : y ∉ insert t D := by simp [hyt, hy]
  apply normalize_product M h h
  intro z
  rw [eq, mul_comm, cond_mul_cond _ _ _ _ _ (positive M _ _).ne',
      cond_mul_cond _ _ _ _ _ (positive M _ _).ne', Finset.insert_comm]

section Rules
variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private theorem drop_obs {v w : ι} {D : Finset ι}
    (hs : DSep G {v} {w} D) (hvw : v ≠ w) (hv : v ∉ D) (hw : w ∉ D)
    (z : ∀ i, V i) :
    cond M.joint {v} (insert w D) z = cond M.joint {v} D z := by
  have e := dc.rule1 G hG M ∅ {v} {w} D z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hvw]) (by simp [hv]) (by simp [hw])
    (by simpa using hs)
  simpa only [M.doJoint_empty, ← Finset.insert_eq] using e

private theorem exchange {D : Finset ι}
    (hs : DSep (under G {t}) {t} {y} D) (hty : t ≠ y) (ht : t ∉ D) (hy : y ∉ D)
    (z : ∀ i, V i) :
    cond M.joint {y} (insert t D) z = cond (M.doJoint {t} z) {y} D z := by
  have e := dc.rule2 G hG M ∅ {y} {t} D z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hty.symm]) (by simp [hy]) (by simp [ht])
    (by simpa using hs.symm)
  simpa only [M.doJoint_empty, empty_union, ← Finset.insert_eq] using e

private theorem no_effect (hn : t ∉ ancestors G {y}) (hty : t ≠ y) (z : ∀ i, V i) :
    cond (M.doJoint {t} z) {y} ∅ z = cond M.joint {y} ∅ z := by
  have e := dc.rule3 G hG M ∅ {y} {t} ∅ z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hty.symm]) (by simp) (by simp)
    (by simpa using (sep_bar hty hn).symm)
  simpa only [M.doJoint_empty, empty_union] using e

end Rules

/-- When the outcome conditional does not read b, sum over b first. -/
private theorem mix_reduce {D E : Finset ι} (hab : a ≠ b) (hb : b ∉ insert y E)
    (weight : ∀ z, ∑ u : V b, cond M.joint {b} {t} (update z b u) *
        cond M.joint {a} {b} (update z b u) = cond M.joint {a} D z)
    (x : ∀ i, V i) :
    mix M t a b (cond M.joint {y} E) x =
      ∑ s : V a, cond M.joint {a} D (update x a s) *
        cond M.joint {y} E (update x a s) := by
  unfold mix
  rw [pair_comm a b, sum_pair hab.symm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← weight, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [ignore_update M hb, ← mul_assoc, mul_comm (cond M.joint {a} {b} _)]

/-- Alternatively sum over a first, pulling out the conditional for b. -/
private theorem mix_by_a (hta : t ≠ a) (hab : a ≠ b) (f : (∀ i, V i) → ℝ)
    (x : ∀ i, V i) :
    mix M t a b f x =
      ∑ u : V b, cond M.joint {b} {t} (update x b u) *
        ∑ s : V a, cond M.joint {a} {b} (update (update x b u) a s) *
          f (update (update x b u) a s) := by
  unfold mix
  rw [sum_pair hab]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ignore_update M (show a ∉ ({b, t} : Finset ι) by simp [hab, hta.symm]),
      mul_left_comm]

private theorem mix_constant {D : Finset ι} (hta : t ≠ a) (htb : t ≠ b) (hab : a ≠ b)
    (ha : a ∉ insert y D) (hb : b ∉ insert y D) (x : ∀ i, V i) :
    mix M t a b (cond M.joint {y} D) x = cond M.joint {y} D x := by
  have ha' : a ∉ ({b} : Finset ι) := by simp [hab]
  have hb' : b ∉ ({t} : Finset ι) := by simp [htb.symm]
  rw [mix_by_a M hta hab]
  simp only [ignore_update M ha, ignore_update M hb, ← Finset.sum_mul,
    unit_sum M ha', unit_sum M hb', one_mul]

section Identification
variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

/-- Either independence gives the observational marginal of a as the weight. -/
private theorem marginal_weight (htb : t ≠ b) (hab : a ≠ b)
    (hs : DSep G {t} {b} ∅ ∨ DSep G {a} {b} ∅) (z : ∀ i, V i) :
    ∑ u : V b, cond M.joint {b} {t} (update z b u) *
      cond M.joint {a} {b} (update z b u) = cond M.joint {a} ∅ z := by
  rcases hs with h | h
  · have e := drop_obs M dc hG h.symm htb.symm (by simp) (by simp)
    simp only [LawfulSingleton.insert_empty_eq] at e
    simp only [e]
    exact total M (notMem_empty b) hab z
  · have e := drop_obs M dc hG h hab (by simp) (by simp)
    simp only [LawfulSingleton.insert_empty_eq] at e
    have hb : b ∉ insert a (∅ : Finset ι) := by simp [hab.symm]
    have hb' : b ∉ ({t} : Finset ι) := by simp [htb.symm]
    simp only [e, ignore_update M hb, ← Finset.sum_mul, unit_sum M hb', one_mul]

private theorem conditional_weight (hta : t ≠ a) (htb : t ≠ b) (hab : a ≠ b)
    (hs : DSep G {a} {t} {b}) (z : ∀ i, V i) :
    ∑ u : V b, cond M.joint {b} {t} (update z b u) *
      cond M.joint {a} {b} (update z b u) = cond M.joint {a} {t} z := by
  have e := drop_obs M dc hG hs hta.symm (by simp [hab]) (by simp [htb])
  rw [pair_comm t b] at e
  simpa only [e] using total M (show b ∉ ({t} : Finset ι) by simp [htb.symm]) hab z

/-- Adjustment over a, with the intervention fixed while a varies. -/
private theorem adjust (hty : t ≠ y) (hta : t ≠ a) (hya : y ≠ a)
    (hn : t ∉ ancestors G {a}) (hs : DSep (under G {t}) {t} {y} {a})
    (x : ∀ i, V i) :
    ∑ s : V a, cond M.joint {a} ∅ (update x a s) *
        cond M.joint {y} {t, a} (update x a s) =
      cond (M.doJoint {t} x) {y} ∅ x := by
  have same (s : V a) : M.doJoint {t} (update x a s) = M.doJoint {t} x := by
    apply M.doJoint_congr
    intro i hi
    obtain rfl := mem_singleton.mp hi
    exact update_of_ne hta _ _
  have tot := cond_total (M.doJoint {t} x) (notMem_empty a) hya x fun s => by
    rw [← same s]
    exact M.marg_doJoint_pos _ _ _
  rw [tot]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← same s, no_effect M dc hG hn hta,
    exchange M dc hG hs hty (by simp [hta]) (by simp [hya])]
  rfl

/-- The common refactorization for the second, third and fourth branches. -/
private theorem ratio_ta (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hs : DSep G {t} {b} {a, y}) :
    ratio M t y a b = cond M.joint {y} {t, a} := by
  have e := drop_obs M dc hG hs htb (by simp [hta, hty]) (by simp [hab.symm, hyb.symm])
  rw [pair_comm a y, Finset.insert_comm b y, pair_comm b a] at e
  unfold ratio
  apply normalize_bayes M hty.symm (by simp [hya])
  intro z
  rw [e]

/-- When the ratio retains b, expand the outcome conditional first
over b and then over a. -/
private theorem mix_full (hta : t ≠ a) (htb : t ≠ b) (hya : y ≠ a)
    (hyb : y ≠ b) (hab : a ≠ b) (hs : DSep G {a} {t} {b}) (x : ∀ i, V i) :
    mix M t a b (cond M.joint {y} {t, a, b}) x = cond M.joint {y} {t} x := by
  have e := drop_obs M dc hG hs hta.symm (by simp [hab]) (by simp [htb])
  rw [pair_comm t b] at e
  rw [mix_by_a M hta hab, ← total M (show b ∉ ({t} : Finset ι) by simp [htb.symm]) hyb]
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1
  rw [← total M (show a ∉ ({b, t} : Finset ι) by simp [hab, hta.symm]) hya]
  simp only [Finset.insert_comm t a, pair_comm t b, e]

end Identification
end

theorem sufficient : Formula.Sufficient F C := by
  intro dc n G hG r hr hc card M x
  have rules := dc n card
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  simp only [F, Formula.map, image_insert, image_singleton, Formula.eval_sum,
    Formula.eval_div, Formula.eval_mul, Formula.eval_prob]
  change mix M (r 0) (r 2) (r 3) (ratio M (r 0) (r 1) (r 2) (r 3)) x =
    M.effect (r 0) (r 1) x
  have hty : r 0 ≠ r 1 := hr.ne (by decide)
  have hta : r 0 ≠ r 2 := hr.ne (by decide)
  have htb : r 0 ≠ r 3 := hr.ne (by decide)
  have hya : r 1 ≠ r 2 := hr.ne (by decide)
  have hyb : r 1 ≠ r 3 := hr.ne (by decide)
  have hab : r 2 ≠ r 3 := hr.ne (by decide)
  generalize r 0 = t, r 1 = y, r 2 = a, r 3 = b at *
  have bayes := ratio_ta M rules hG hty hta htb hya hyb hab
  have weight := marginal_weight M rules hG htb hab
  have direct (hs : DSep (under G {t}) {t} {y} ∅) :
      cond M.joint {y} {t} x = cond (M.doJoint {t} x) {y} ∅ x :=
    exchange M rules hG hs hty (by simp) (by simp) x
  rw [M.effect_eq_cond hG]
  rcases hc with ⟨hn, hs, h⟩ | ⟨hs, ha, hd⟩ | ⟨hs, hn, hd, h⟩ | ⟨hd, ha, h⟩
  · -- The treatment factor cancels, leaving P(y | a).
    have eq : ratio M t y a b = cond M.joint {y} {a} := by
      unfold ratio
      apply normalize_product M (t := t) (E := {a, b})
        (by simp [hty.symm, hya, hyb]) (by simp [hya])
      intro z
      rw [drop_obs M rules hG hs hty (by simp [hta, htb]) (by simp [hya, hyb])]
    rw [eq, no_effect M rules hG hn hty]
    rcases or_assoc.mpr h with hw | hy
    · rw [mix_reduce M (y := y) (E := {a}) hab (by simp [hyb.symm, hab.symm]) (weight hw)]
      exact total M (notMem_empty a) hya x
    · have e : cond M.joint {y} {a} = cond M.joint {y} ∅ := by
        funext z
        simpa only [LawfulSingleton.insert_empty_eq] using
          drop_obs M rules hG hy hya (by simp) (by simp) z
      rw [e]
      exact mix_constant M hta htb hab (by simp [hya.symm]) (by simp [hyb.symm]) x
  · -- The ratio equals P(y | t), independent of both summed values.
    have e : cond M.joint {y} {t, a} = cond M.joint {y} {t} := by
      rw [pair_comm t a]
      funext z
      exact drop_obs M rules hG ha.symm hya (by simp [hty.symm]) (by simp [hta.symm]) z
    rw [bayes hs, e, ← direct hd]
    exact mix_constant M hta htb hab (by simp [hya.symm, hta.symm])
      (by simp [hyb.symm, htb.symm]) x
  · -- The b sum supplies P(a) for adjustment.
    rw [bayes hs, mix_reduce M (y := y) (E := {t, a}) hab
      (by simp [hyb.symm, htb.symm, hab.symm]) (weight h)]
    exact adjust M rules hG hty hta hya hn hd x
  · rw [← direct hd]
    rcases h with hs | hs
    · -- The b sum now supplies P(a | t).
      rw [bayes hs, mix_reduce M (y := y) (E := {t, a}) hab (by simp [hyb.symm, htb.symm, hab.symm])
        (conditional_weight M rules hG hta htb hab ha), pair_comm t a]
      exact total M (by simp [hta.symm]) hya x
    · -- Insert b in the outcome factor before reversing the product.
      have eq : ratio M t y a b = cond M.joint {y} {t, a, b} := by
        unfold ratio
        apply normalize_bayes M hty.symm (by simp [hya, hyb])
        intro z
        have e := drop_obs M rules hG hs.symm hyb (by simp [hya]) (by simp [hab.symm])
        rw [pair_comm b a] at e
        rw [e]
      rw [eq]
      exact mix_full M rules hG hta htb hya hyb hab ha x

end IdTheory.Discovered.Shape64

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape64.F IdTheory.Discovered.Shape64.C :=
  IdTheory.Discovered.Shape64.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape64.F IdTheory.Discovered.Shape64.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape64.sufficient

#print axioms IdTheory.Discovered.Shape64.sufficient
