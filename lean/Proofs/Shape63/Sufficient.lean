import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape63

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a) P(b) (P(t | a, y) P(y | a, b)) / ((sum_{y} P(t | a, y) P(y | a, b)))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 ∅) (.mul (.prob 3 ∅) (.div (.mul (.prob 0 {1, 2}) (.prob 1 {2, 3})) (.sum {1} (.mul (.prob 0 {1, 2}) (.prob 1 {2, 3})))))))

/-- The criterion: ((({B} ⊥ {Y} | {A} in G) ∧ ((¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G[under T])) ∨ (({Y} ⊥ {A} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])))) ∨ (¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {A} in G) ∧ (({A} ⊥ {B} | {} in G) ∨ ({A} ⊥ {Y} | {B} in G)))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [3] [1] [2]) (.or (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [0] [1] [2])) (.and (.dsep ⟨[], []⟩ [1] [2] [0]) (.dsep ⟨[], [0]⟩ [0] [1] [])))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [0] [1] [2]) (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [2] [1] [3])))))
section Graph

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Graph ι}

/-- Until the parent closure stabilizes, every iteration increases its size. -/
private lemma parents_fixed (G : Graph ι) (v : ι) :
    addParents G (ancestors G {v}) = ancestors G {v} := by
  have grow (n : ℕ) :
      let S := (addParents G)^[n] {v}
      addParents G S = S ∨ n < S.card := by
    induction n with
    | zero => right; simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      let R := (addParents G)^[n] {v}
      by_cases h : addParents G R = R
      · left
        change addParents G (addParents G R) = addParents G R
        rw [h, h]
      · right
        have hlt : R.card < (addParents G R).card :=
          card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, Ne.symm h⟩)
        exact Nat.succ_lt_succ (ih.resolve_left h) |>.trans_le hlt
  exact (grow (Fintype.card ι)).resolve_right (not_lt_of_ge (card_le_univ _))

/-- In the ancestral moral graph after intervention, the treatment is isolated
    whenever it was not an ancestor of the other endpoint. -/
private lemma sep_bar {t v : ι} (htv : t ≠ v) (hn : t ∉ ancestors G {v}) :
    DSep (bar G {t}) {v} {t} ∅ := by
  let H := bar G {t}
  let A := ancestors H ({t} ∪ {v})
  have ht : H t = ∅ := by simp [H, bar]
  have sub (n : ℕ) : (addParents H)^[n] ({t} ∪ {v}) ⊆
      insert t ((addParents G)^[n] {v}) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with hj | hj
      · rcases mem_insert.mp (ih hj) with rfl | h
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_union_left _ h)
      · obtain ⟨i, hi, hp⟩ := (mem_filter.mp hj).2
        by_cases he : i = t
        · simp [he, ht] at hp
        have hi' := (mem_insert.mp (ih hi)).resolve_left he
        have hp' : j ∈ G i := by simpa [H, bar, he] using hp
        exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr
          ⟨mem_univ _, i, hi', hp'⟩))
  have noChild (i : ι) (hi : i ∈ A) : t ∉ H i := by
    by_cases e : i = t
    · simp [e, ht]
    intro hp
    have hi' : i ∈ ancestors G {v} :=
      (mem_insert.mp (sub (Fintype.card ι) hi)).resolve_left e
    apply hn
    rw [← parents_fixed G v]
    exact mem_union_right _ (mem_filter.mpr
      ⟨mem_univ _, i, hi', by simpa [H, bar, e] using hp⟩)
  have isolated (i j : ι) (h : moralAdj H A i j) : i ≠ t ∧ j ≠ t := by
    obtain ⟨hi, hj, h⟩ := h
    rcases h with h | h | ⟨c, hc, h, h'⟩
    · exact ⟨fun e => by rw [e, ht] at h; exact notMem_empty _ h,
        fun e => noChild i hi (e ▸ h)⟩
    · exact ⟨fun e => noChild j hj (e ▸ h),
        fun e => by rw [e, ht] at h; exact notMem_empty _ h⟩
    · exact ⟨fun e => noChild c hc (e ▸ h), fun e => noChild c hc (e ▸ h')⟩
  have reach (s : ι) (n : ℕ) (j : ι)
      (hj : j ∈ (addNeighbours H A ∅)^[n] {s}) : j = t ↔ s = t := by
    induction n generalizing j with
    | zero =>
      have : j = s := mem_singleton.mp hj
      rw [this]
    | succ n ih =>
      rw [Function.iterate_succ_apply'] at hj
      rcases mem_union.mp hj with h | h
      · exact ih j h
      obtain ⟨i, hi, hadj⟩ := (mem_filter.mp h).2.2
      obtain ⟨h1, h2⟩ := isolated i j hadj
      exact iff_of_false h2 (fun e => h1 ((ih i hi).mpr e))
  unfold DSep DSepDir
  simp only [union_empty, sdiff_empty, union_comm ({v} : Finset ι) {t},
    disjoint_singleton_right]
  exact ⟨fun h => htv ((reach v _ t h).mp rfl).symm,
    fun h => htv ((reach t _ v h).mpr rfl).symm⟩

end Graph

noncomputable section

open Function (update)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) {t y a b : ι}

private lemma obs_pos (S : Finset ι) (z : ∀ i, V i) : 0 < marg M.joint S z := by
  simpa only [M.doJoint_empty] using M.marg_doJoint_pos ∅ S z

private lemma cond_update {w v : ι} {D : Finset ι} (hwv : w ≠ v) (hw : w ∉ D)
    (z : ∀ i, V i) (u : V w) :
    cond M.joint {v} D (update z w u) = cond M.joint {v} D z := by
  apply cond_congr
  intro i hi
  exact Function.update_of_ne (by rintro rfl; simp [hwv, hw] at hi) _ _

/-- Average a function of an assignment over the marginal of a single node. -/
private def average (w : ι) (f : (∀ i, V i) → ℝ) (x : ∀ i, V i) : ℝ :=
  ∑ u : V w, cond M.joint {w} ∅ (update x w u) * f (update x w u)

private lemma average_drop {w : ι} {D : Finset ι} (hwy : w ≠ y) (hw : w ∉ D) :
    average M w (cond M.joint {y} D) = cond M.joint {y} D := by
  funext x
  simp only [average, cond_update M hwy hw, ← Finset.sum_mul]
  rw [sum_cond_one _ (notMem_empty w) x (obs_pos M _ x), one_mul]

private lemma average_total {w : ι} {D : Finset ι} (hyw : y ≠ w) (hw : w ∉ D)
    (h : ∀ z, cond M.joint {w} D z = cond M.joint {w} ∅ z) :
    average M w (cond M.joint {y} (insert w D)) = cond M.joint {y} D := by
  funext x
  have e := cond_total M.joint hw hyw x (fun _ => obs_pos M _ _)
  simp only [h] at e
  exact e.symm

private lemma average_marginal {w : ι} (hyw : y ≠ w) :
    average M w (cond M.joint {y} {w}) = cond M.joint {y} ∅ := by
  simpa only [LawfulSingleton.insert_empty_eq] using
    average_total M hyw (notMem_empty w) (fun _ => rfl)

private def normalized (y : ι) (q : (∀ i, V i) → ℝ) (z : ∀ i, V i) : ℝ :=
  q z / ∑ u : V y, q (update z y u)

private def kernel (t y a b : ι) (z : ∀ i, V i) : ℝ :=
  cond M.joint {t} {y, a} z * cond M.joint {y} {a, b} z

/-- The common factor P(t | a) survives the sum over y and is positive. -/
private lemma normalize_kernel {D : Finset ι} (hty : t ≠ y) (hya : y ≠ a)
    (hy : y ∉ D) (h : ∀ z, kernel M t y a b z =
      cond M.joint {t} {a} z * cond M.joint {y} D z) :
    normalized y (kernel M t y a b) = cond M.joint {y} D := by
  funext z
  have hp : 0 < cond M.joint {t} {a} z := div_pos (obs_pos M _ z) (obs_pos M _ z)
  simp only [normalized, h, cond_update M hty.symm (show y ∉ ({a} : Finset ι) by simp [hya]),
    ← Finset.mul_sum]
  rw [sum_cond_one _ hy z (obs_pos M _ z), mul_one, mul_div_cancel_left₀ _ hp.ne']

private lemma sum_off_one (v : ι) (x : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ z ∈ off {v} x, f z = ∑ u : V v, f (update x v u) := by
  rw [← LawfulSingleton.insert_empty_eq, sum_off_insert (notMem_empty v), off_empty,
    sum_singleton]

private lemma sum_pair (hab : a ≠ b) (q : (∀ i, V i) → ℝ) (x : ∀ i, V i) :
    (∑ z ∈ off {a, b} x, cond M.joint {a} ∅ z * (cond M.joint {b} ∅ z * q z)) =
      average M a (average M b q) x := by
  rw [Finset.pair_comm a b, sum_off_insert (o := b) (S := {a}) (by simp [hab.symm]), sum_off_one]
  simp only [average, cond_update M hab.symm (notMem_empty b), Finset.mul_sum]

private lemma eval_sum_off (S : Finset ι) (f : Formula ι) (x : ∀ i, V i) :
    (Formula.sum S f).eval M.joint x = ∑ z ∈ off S x, f.eval M.joint z := rfl

private lemma eval_shape (r : Fin 4 → ι) (hab : r 2 ≠ r 3) (x : ∀ i, V i) :
    (F.map r).eval M.joint x =
      average M (r 2) (average M (r 3)
        (normalized (r 1) (kernel M (r 0) (r 1) (r 2) (r 3)))) x := by
  simp only [F, Formula.map, image_empty, image_insert, image_singleton,
    eval_sum_off, sum_off_one, Formula.eval_mul, Formula.eval_div, Formula.eval_prob]
  exact sum_pair M hab (normalized (r 1) (kernel M (r 0) (r 1) (r 2) (r 3))) x

variable (dc : DoCalculus ι V) (hG : Acyclic G)

include dc hG

private lemma drop_obs {v w : ι} {D : Finset ι}
    (hvw : v ≠ w) (hv : v ∉ D) (hw : w ∉ D) (hs : DSep G {v} {w} D)
    (z : ∀ i, V i) :
    cond M.joint {v} (insert w D) z = cond M.joint {v} D z := by
  have e := dc.rule1 G hG M ∅ {v} {w} D z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hvw])
    (disjoint_singleton_left.mpr hv) (disjoint_singleton_left.mpr hw)
    (by simpa using hs)
  simpa only [M.doJoint_empty, singleton_union] using e

private lemma exchange {D : Finset ι}
    (hty : t ≠ y) (ht : t ∉ D) (hy : y ∉ D)
    (hs : DSep (under G {t}) {t} {y} D) (z : ∀ i, V i) :
    cond M.joint {y} (insert t D) z = cond (M.doJoint {t} z) {y} D z := by
  have e := dc.rule2 G hG M ∅ {y} {t} D z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hty.symm])
    (disjoint_singleton_left.mpr hy) (disjoint_singleton_left.mpr ht)
    (by simpa using hs.symm)
  simpa only [M.doJoint_empty, singleton_union, empty_union] using e

private lemma remove_do (hty : t ≠ y) (hn : t ∉ ancestors G {y}) (z : ∀ i, V i) :
    cond (M.doJoint {t} z) {y} ∅ z = cond M.joint {y} ∅ z := by
  have e := dc.rule3 G hG M ∅ {y} {t} ∅ z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hty.symm]) (by simp) (by simp)
    (by simpa using sep_bar hty hn)
  simpa only [empty_union, M.doJoint_empty] using e

/-- Adjust for A using total probability under the intervention. -/
private lemma adjustment (hty : t ≠ y) (hta : t ≠ a) (hya : y ≠ a)
    (hn : t ∉ ancestors G {a}) (hs : DSep (under G {t}) {t} {y} {a})
    (x : ∀ i, V i) :
    average M a (cond M.joint {y} {t, a}) x = M.effect t y x := by
  have shift (u : V a) : M.doJoint {t} (update x a u) = M.doJoint {t} x := by
    apply M.doJoint_congr
    intro i hi
    obtain rfl := mem_singleton.mp hi
    exact Function.update_of_ne hta _ _
  have tot := cond_total (M.doJoint {t} x) (notMem_empty a) hya x (fun u => by
    rw [← shift u]
    exact M.marg_doJoint_pos _ _ _)
  rw [M.effect_eq_cond hG, tot]
  unfold average
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← shift u, remove_do M dc hG hta hn, LawfulSingleton.insert_empty_eq,
    exchange M dc hG hty (by simp [hta]) (by simp [hya]) hs]

/-- With Y independent of B given A, the numerator is P(t | a) P(y | t,a). -/
private lemma via_adjustment (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hb : DSep G {b} {y} {a})
    (hc : (t ∉ ancestors G {a} ∧ DSep (under G {t}) {t} {y} {a}) ∨
      (DSep G {y} {a} {t} ∧ DSep (under G {t}) {t} {y} ∅))
    (x : ∀ i, V i) :
    average M a (average M b (normalized y (kernel M t y a b))) x =
      M.effect t y x := by
  have ratio : normalized y (kernel M t y a b) = cond M.joint {y} {t, a} := by
    apply normalize_kernel M hty hya (by simp [hty.symm, hya])
    intro z
    unfold kernel
    rw [Finset.pair_comm a b,
      drop_obs M dc hG hyb (by simp [hya]) (by simp [hab.symm]) hb.symm,
      mul_comm, cond_mul_cond _ _ _ _ _ (obs_pos M _ _).ne',
      cond_mul_cond _ _ _ _ _ (obs_pos M _ _).ne', Finset.insert_comm t y]
  rw [ratio, average_drop M hyb.symm (D := {t, a}) (by simp [htb.symm, hab.symm])]
  rcases hc with ⟨hn, hs⟩ | ⟨ha, hs⟩
  · exact adjustment M dc hG hty hta hya hn hs x
  · have e := funext (drop_obs M dc hG hya (by simp [hty.symm]) (by simp [hta.symm]) ha)
    rw [Finset.pair_comm t a, e, average_drop M hya.symm (D := {t}) (by simp [hta.symm]),
      M.effect_eq_cond hG]
    simpa only [LawfulSingleton.insert_empty_eq] using
      exchange M dc hG hty (notMem_empty t) (notMem_empty y) hs x

/-- With T independent of Y given A, normalization leaves P(y | a,b). -/
private lemma via_marginal (hty : t ≠ y) (hta : t ≠ a)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hn : t ∉ ancestors G {y}) (hs : DSep G {t} {y} {a})
    (hc : DSep G {a} {b} ∅ ∨ DSep G {a} {y} {b})
    (x : ∀ i, V i) :
    average M a (average M b (normalized y (kernel M t y a b))) x =
      M.effect t y x := by
  have ratio : normalized y (kernel M t y a b) = cond M.joint {y} {a, b} := by
    apply normalize_kernel M hty hya (by simp [hya, hyb])
    intro z
    unfold kernel
    rw [drop_obs M dc hG hty (by simp [hta]) (by simp [hya]) hs]
  rw [ratio, M.effect_eq_cond hG, remove_do M dc hG hty hn]
  rcases hc with h | h
  · have e : ∀ z, cond M.joint {b} {a} z = cond M.joint {b} ∅ z := by
      simpa only [LawfulSingleton.insert_empty_eq] using
        drop_obs M dc hG hab.symm (notMem_empty b) (notMem_empty a) h.symm
    rw [Finset.pair_comm a b, average_total M hyb (by simp [hab.symm]) e,
      average_marginal M hya]
  · have e := funext (drop_obs M dc hG hya (by simp [hyb]) (by simp [hab]) h.symm)
    rw [e, average_marginal M hyb, average_drop M hya.symm (notMem_empty a)]

end

theorem sufficient : Formula.Sufficient F C := by
  intro dc n G hG r hr hc card M x
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  have hty : r 0 ≠ r 1 := hr.ne (by decide)
  have hta : r 0 ≠ r 2 := hr.ne (by decide)
  have htb : r 0 ≠ r 3 := hr.ne (by decide)
  have hya : r 1 ≠ r 2 := hr.ne (by decide)
  have hyb : r 1 ≠ r 3 := hr.ne (by decide)
  have hab : r 2 ≠ r 3 := hr.ne (by decide)
  rw [eval_shape M r hab]
  rcases hc with ⟨hb, h⟩ | ⟨hn, hs, h⟩
  · exact via_adjustment M (dc n card) hG hty hta htb hya hyb hab hb h x
  · exact via_marginal M (dc n card) hG hty hta hya hyb hab hn hs h x

end IdTheory.Discovered.Shape63

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape63.F IdTheory.Discovered.Shape63.C :=
  IdTheory.Discovered.Shape63.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape63.F IdTheory.Discovered.Shape63.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape63.sufficient

#print axioms IdTheory.Discovered.Shape63.sufficient
