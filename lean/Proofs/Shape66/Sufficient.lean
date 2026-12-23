import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape66

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b) (P(t | a, b, y) P(y | a)) / ((sum_{y} P(t | a, b, y) P(y | a)))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.div (.mul (.prob 0 {1, 2, 3}) (.prob 1 {2})) (.sum {1} (.mul (.prob 0 {1, 2, 3}) (.prob 1 {2})))))))

/-- The criterion: ((({Y} ⊥ {B} | {A} in G) ∧ ((¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({Y} ⊥ {B} | {T} in G)))) ∨ (({T} ⊥ {B} | {A, Y} in G) ∧ ({T} ⊥ {Y} | {} in G[under T]) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {A} | {T} in G))) ∨ (({Y} ⊥ {T} | {A, B} in G) ∧ ¬(T ∈ An(Y) in G) ∧ (({A} ⊥ {Y} | {} in G) ∨ ({T} ⊥ {A} | {B} in G)))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [3] [2]) (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [1] [3] [0])))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] [2, 1]) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [1] [2] [0])))) (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [2] [1] []) (.dsep ⟨[], []⟩ [0] [2] [3]))))))
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Graph ι}

/-- The ascending sequence used in the definition of ancestors stabilizes
within the number of vertices. -/
private theorem parents_closed (v : ι) :
    addParents G (ancestors G {v}) = ancestors G {v} := by
  let f := addParents G
  have grow (n : ℕ) : f (f^[n] {v}) = f^[n] {v} ∨ n < #(f^[n] {v}) := by
    induction n with
    | zero => right; simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      by_cases h : f (f^[n] {v}) = f^[n] {v}
      · left; rw [h, h]
      · have hs : f^[n] {v} ⊆ f (f^[n] {v}) := subset_union_left
        have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs, Ne.symm h⟩)
        exact Or.inr (lt_of_le_of_lt (ih.resolve_left h) lt)
  exact (grow (Fintype.card ι)).resolve_right (not_lt_of_ge (card_le_univ _))

private theorem iter_prop {α : Type*} (f : α → α) (P : α → Prop) {x : α}
    (hx : P x) (step : ∀ s, P s → P (f s)) (n : ℕ) : P (f^[n] x) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact step _ ih

/-- After cutting the arrows into t, it is isolated in the moral graph
on the ancestors of t and v whenever t is not an ancestor of v. -/
private theorem sep_bar {t v : ι} (htv : t ≠ v) (hn : t ∉ ancestors G {v}) :
    DSep (bar G {t}) {v} {t} ∅ := by
  let H := bar G {t}
  let A := ancestors H ({v} ∪ {t})
  have hv : v ∈ ancestors G {v} :=
    iter_prop (addParents G) (fun s => v ∈ s) (x := {v}) (by simp)
      (fun _ hi => mem_union_left _ hi) _
  have parent {i j : ι} (hi : i ∈ ancestors G {v}) (hj : j ∈ G i) :
      j ∈ ancestors G {v} := by
    rw [← parents_closed v]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)
  have cut {i j : ι} (hi : i ∈ insert t (ancestors G {v})) (hj : j ∈ H i) :
      j ∈ ancestors G {v} := by
    by_cases h : i = t
    · simp [H, bar, h] at hj
    · exact parent ((mem_insert.mp hi).resolve_left h) (by simpa [H, bar, h] using hj)
  have sub : A ⊆ insert t (ancestors G {v}) := by
    refine iter_prop (addParents H) (fun s => s ⊆ insert t (ancestors G {v}))
      (x := {v} ∪ {t}) (by simp [Finset.insert_subset_iff, hv]) ?_ (Fintype.card ι)
    intro s hs j hj
    rcases mem_union.mp hj with h | h
    · exact hs h
    · obtain ⟨_, i, hi, hji⟩ := mem_filter.mp h
      exact mem_insert_of_mem (cut (hs hi) hji)
  have noChild {i : ι} (hi : i ∈ A) : t ∉ H i :=
    fun h => hn (cut (sub hi) h)
  have isolated {i j : ι} (h : moralAdj H A i j) : i ≠ t ∧ j ≠ t := by
    obtain ⟨hi, hj, hij | hji | ⟨c, hc, hic, hjc⟩⟩ := h
    · exact ⟨by rintro rfl; simp [H, bar] at hij, by rintro rfl; exact noChild hi hij⟩
    · exact ⟨by rintro rfl; exact noChild hj hji, by rintro rfl; simp [H, bar] at hji⟩
    · exact ⟨by rintro rfl; exact noChild hc hic, by rintro rfl; exact noChild hc hjc⟩
  have reach (u : ι) :
      ∀ j ∈ (addNeighbours H A ∅)^[Fintype.card ι] {u}, j = t ↔ u = t := by
    refine iter_prop (addNeighbours H A ∅) (fun s => ∀ j ∈ s, j = t ↔ u = t)
      (x := {u}) (by simp) ?_ _
    intro s hs j hj
    rcases mem_union.mp hj with h | h
    · exact hs j h
    · obtain ⟨_, _, i, hi, hadj⟩ := mem_filter.mp h
      obtain ⟨hit, hjt⟩ := isolated hadj
      exact iff_of_false hjt (fun h => hit ((hs i hi).mpr h))
  unfold DSep DSepDir
  simp only [union_empty, sdiff_empty, disjoint_singleton_right]
  constructor
  · exact fun h => htv.symm ((reach v t h).mp rfl)
  · rw [union_comm ({t} : Finset ι) {v}]
    exact fun h => htv.symm ((reach t v h).mpr rfl)

variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
variable {t y a b v w : ι} {D : Finset ι}

include dc hG in
private theorem drop_obs (hvw : v ≠ w) (hv : v ∉ D) (hw : w ∉ D)
    (hs : DSep G {v} {w} D) (x : ∀ j, V j) :
    cond M.joint {v} (insert w D) x = cond M.joint {v} D x := by
  simpa only [Model.doJoint_empty, singleton_union] using
    dc.rule1 G hG M ∅ {v} {w} D x x (by simp) (by simp) (by simp) (by simp)
      (by simp [hvw]) (by simp [hv]) (by simp [hw]) (by simpa using hs)

include dc hG in
private theorem exchange (hty : t ≠ y) (ht : t ∉ D) (hy : y ∉ D)
    (hs : DSep (under G {t}) {t} {y} D) (x : ∀ j, V j) :
    cond M.joint {y} (insert t D) x = cond (M.doJoint {t} x) {y} D x := by
  simpa only [Model.doJoint_empty, singleton_union, empty_union] using
    dc.rule2 G hG M ∅ {y} {t} D x x (by simp) (by simp) (by simp) (by simp)
      (by simp [hty.symm]) (by simp [hy]) (by simp [ht]) (by simpa using hs.symm)

include dc hG in
private theorem no_action (htv : t ≠ v) (hn : t ∉ ancestors G {v}) (x : ∀ j, V j) :
    cond M.joint {v} ∅ x = cond (M.doJoint {t} x) {v} ∅ x := by
  symm
  simpa only [Model.doJoint_empty, empty_union] using
    dc.rule3 G hG M ∅ {v} {t} ∅ x x (by simp) (by simp) (by simp) (by simp)
      (by simp [htv.symm]) (by simp) (by simp) (by simpa using sep_bar htv hn)

private theorem pos_marg (D : Finset ι) (x : ∀ j, V j) : 0 < marg M.joint D x := by
  simpa only [Model.doJoint_empty] using M.marg_doJoint_pos ∅ D x

private theorem pos_cond (v : ι) (D : Finset ι) (x : ∀ j, V j) :
    0 < cond M.joint {v} D x :=
  div_pos (pos_marg M _ _) (pos_marg M _ _)

private theorem off_single (w : ι) (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off {w} x, f z = ∑ u : V w, f (Function.update x w u) := by
  simpa only [LawfulSingleton.insert_empty_eq, off_empty, sum_singleton] using
    sum_off_insert (notMem_empty w) x f

private theorem off_pair (hab : a ≠ b) (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off {a, b} x, f z = ∑ u ∈ off {b} x, ∑ z ∈ off {a} u, f z := by
  rw [sum_off_insert (show a ∉ ({b} : Finset ι) by simp [hab])]
  simp only [off_single]

private theorem same_cond (hvw : v ≠ w) (hw : w ∉ D)
    {x z : ∀ j, V j} (hz : z ∈ off {w} x) :
    cond M.joint {v} D z = cond M.joint {v} D x := by
  apply cond_congr
  intro i hi
  apply (mem_filter.mp hz).2
  rw [mem_singleton]
  rintro rfl
  simp [hvw.symm, hw] at hi

private theorem one_sum (hw : w ∉ D) (x : ∀ j, V j) :
    ∑ z ∈ off {w} x, cond M.joint {w} D z = 1 := by
  rw [off_single, sum_cond_one _ hw x (pos_marg M _ _)]

private theorem total (hvw : v ≠ w) (hw : w ∉ D) (x : ∀ j, V j) :
    ∑ z ∈ off {w} x, cond M.joint {w} D z * cond M.joint {v} (insert w D) z =
      cond M.joint {v} D x := by
  rw [off_single]
  exact (cond_total _ hw hvw x (fun _ => pos_marg M _ _)).symm

private theorem swap_cond (t y : ι) (D : Finset ι) (x : ∀ j, V j) :
    cond M.joint {t} (insert y D) x * cond M.joint {y} D x =
      cond M.joint {t} D x * cond M.joint {y} (insert t D) x := by
  rw [mul_comm, cond_mul_cond _ y t D x (pos_marg M _ _).ne',
    cond_mul_cond _ t y D x (pos_marg M _ _).ne', Finset.insert_comm]

/-- Normalize the numerator of the inner ratio over all values of y. -/
private noncomputable def ratio (t y a b : ι) (x : ∀ j, V j) : ℝ :=
  (cond M.joint {t} {y, a, b} x * cond M.joint {y} {a} x) /
    ∑ z ∈ off {y} x, cond M.joint {t} {y, a, b} z * cond M.joint {y} {a} z

/-- In each branch the numerator factors as a positive term independent
of y times a conditional distribution of y. -/
private theorem ratio_eq {W : Finset ι} (hty : t ≠ y) (hd : y ∉ D) (hw : y ∉ W)
    (fac : ∀ z, cond M.joint {t} {y, a, b} z * cond M.joint {y} {a} z =
      cond M.joint {t} D z * cond M.joint {y} W z) :
    ratio M t y a b = cond M.joint {y} W := by
  funext x
  unfold ratio
  have den : ∑ z ∈ off {y} x, cond M.joint {t} {y, a, b} z * cond M.joint {y} {a} z =
      cond M.joint {t} D x * ∑ z ∈ off {y} x, cond M.joint {y} W z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [fac, same_cond M hty hd hz]
  rw [den, one_sum M hw, mul_one, fac, mul_div_cancel_left₀ _ (pos_cond M _ _ _).ne']

/-- Average a response over a and b, using the specified conditioning sets. -/
private noncomputable def average (a b : ι) (D E : Finset ι)
    (f : (∀ j, V j) → ℝ) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off {a, b} x, cond M.joint {a} D z * (cond M.joint {b} E z * f z)

/-- Integrate out a first when the response is conditioned on a, t, b. -/
private theorem average_inner (hab : a ≠ b) (hya : y ≠ a) (ha : a ∉ D)
    (x : ∀ j, V j) :
    average M a b D ∅ (cond M.joint {y} (insert a D)) x =
      ∑ u ∈ off {b} x, cond M.joint {b} ∅ u * cond M.joint {y} D u := by
  unfold average
  rw [off_pair hab]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← total M hya ha u, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [same_cond M hab.symm (notMem_empty a) hz, mul_left_comm]

/-- Integrate out b first when the weights form the conditional joint of
a and b given D and the response is conditioned on a and D. -/
private theorem average_total (hab : a ≠ b) (hya : y ≠ a) (ha : a ∉ D) (hb : b ∉ D)
    (hyb : y ≠ b) (x : ∀ j, V j) :
    average M a b (insert b D) D (cond M.joint {y} (insert a D)) x =
      cond M.joint {y} D x := by
  unfold average
  rw [Finset.pair_comm a b, off_pair hab.symm, ← total M hya ha x]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← total M hab hb u, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [same_cond M hyb (show b ∉ insert a D by simp [hab.symm, hb]) hz,
    ← mul_assoc, mul_comm (cond _ {a} _ _)]

private theorem average_constant {U : Finset ι} (hab : a ≠ b) (ha : a ∉ U)
    (hya : y ≠ a) (hyb : y ≠ b) (had : a ∉ D) (hbd : b ∉ D) (x : ∀ j, V j) :
    average M a b U ∅ (cond M.joint {y} D) x = cond M.joint {y} D x := by
  unfold average
  rw [off_pair hab]
  have inner (u : ∀ j, V j) :
      ∑ z ∈ off {a} u, cond M.joint {a} U z *
        (cond M.joint {b} ∅ z * cond M.joint {y} D z) =
      cond M.joint {b} ∅ u * cond M.joint {y} D u := by
    conv => rhs; rw [← one_mul (cond _ {b} _ _ * _), ← one_sum M ha u, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [same_cond M hab.symm (notMem_empty a) hz, same_cond M hya had hz]
  simp only [inner]
  conv => rhs; rw [← one_mul (cond _ {y} _ _), ← one_sum M (notMem_empty b) x, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [same_cond M hyb hbd hu]

include dc hG in
private theorem adjust (hty : t ≠ y) (htb : t ≠ b) (hyb : y ≠ b)
    (h : (t ∉ ancestors G {b} ∧ DSep (under G {t}) {t} {y} {b}) ∨
      (DSep (under G {t}) {t} {y} ∅ ∧ DSep G {y} {b} {t})) (x : ∀ j, V j) :
    ∑ z ∈ off {b} x, cond M.joint {b} ∅ z * cond M.joint {y} {t, b} z =
      cond (M.doJoint {t} x) {y} ∅ x := by
  rcases h with ⟨hn, hs⟩ | ⟨hs, hi⟩
  · have agree (u : V b) : M.doJoint {t} (Function.update x b u) = M.doJoint {t} x := by
      apply M.doJoint_congr
      intro i hi
      rw [mem_singleton] at hi
      subst i
      exact Function.update_of_ne htb _ _
    have pos (u : V b) :
        0 < marg (M.doJoint {t} x) (insert b ∅) (Function.update x b u) := by
      rw [← agree u]
      exact M.marg_doJoint_pos _ _ _
    rw [off_single, cond_total _ (notMem_empty b) hyb x pos]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [no_action dc hG M htb hn, exchange dc hG M hty (by simp [htb]) (by simp [hyb]) hs,
      agree, LawfulSingleton.insert_empty_eq]
  · rw [← exchange dc hG M hty (notMem_empty _) (notMem_empty _) hs,
      LawfulSingleton.insert_empty_eq]
    conv => rhs; rw [← one_mul (cond _ {y} _ _), ← one_sum M (notMem_empty b) x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [Finset.pair_comm t b, drop_obs dc hG M hyb (by simp [hty.symm]) (by simp [htb.symm]) hi,
      same_cond M hyb (show b ∉ ({t} : Finset ι) by simp [htb.symm]) hz]

include dc hG in
private theorem first_case (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hi : DSep G {y} {b} {a})
    (h : (t ∉ ancestors G {b} ∧ DSep (under G {t}) {t} {y} {b}) ∨
      (DSep (under G {t}) {t} {y} ∅ ∧ DSep G {y} {b} {t})) (x : ∀ j, V j) :
    average M a b {t, b} ∅ (ratio M t y a b) x = cond (M.doJoint {t} x) {y} ∅ x := by
  have post : ratio M t y a b = cond M.joint {y} {t, a, b} := by
    apply ratio_eq M (D := {a, b}) hty (by simp [hya, hyb]) (by simp [hty.symm, hya, hyb])
    intro z
    have e : cond M.joint {y} {a, b} z = cond M.joint {y} {a} z := by
      rw [Finset.pair_comm a b]
      exact drop_obs dc hG M hyb (by simp [hya]) (by simp [hab.symm]) hi z
    rw [← e, swap_cond]
  rw [post, Finset.insert_comm t a {b},
    average_inner M hab hya (by simp [hta.symm, hab])]
  exact adjust dc hG M hty htb hyb h x

include dc hG in
private theorem second_case (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hi : DSep G {t} {b} {a, y}) (hs : DSep (under G {t}) {t} {y} ∅)
    (h : DSep G {t} {b} ∅ ∨ DSep G {y} {a} {t}) (x : ∀ j, V j) :
    average M a b {t, b} ∅ (ratio M t y a b) x = cond (M.doJoint {t} x) {y} ∅ x := by
  have post : ratio M t y a b = cond M.joint {y} {t, a} := by
    apply ratio_eq M (D := {a}) hty (by simp [hya]) (by simp [hty.symm, hya])
    intro z
    rw [Finset.pair_comm a y] at hi
    rw [Finset.pair_comm a b, Finset.insert_comm y b {a},
      drop_obs dc hG M htb (by simp [hty, hta]) (by simp [hyb.symm, hab.symm]) hi,
      swap_cond]
  rw [post, ← exchange dc hG M hty (notMem_empty _) (notMem_empty _) hs,
    LawfulSingleton.insert_empty_eq, Finset.pair_comm t a]
  rcases h with htb' | hya'
  · have e : cond M.joint {b} {t} = cond M.joint {b} ∅ := by
      funext z
      simpa only [LawfulSingleton.insert_empty_eq] using
        drop_obs dc hG M htb.symm (notMem_empty _) (notMem_empty _) htb'.symm z
    rw [Finset.pair_comm t b]
    unfold average
    rw [← e]
    exact average_total M hab hya (by simp [hta.symm]) (by simp [htb.symm]) hyb x
  · have e : cond M.joint {y} {a, t} = cond M.joint {y} {t} :=
      funext (drop_obs dc hG M hya (by simp [hty.symm]) (by simp [hta.symm]) hya')
    rw [e]
    exact average_constant M hab (by simp [hta.symm, hab]) hya hyb
      (by simp [hta.symm]) (by simp [htb.symm]) x

include dc hG in
private theorem third_case (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hi : DSep G {y} {t} {a, b}) (hn : t ∉ ancestors G {y})
    (h : DSep G {a} {y} ∅ ∨ DSep G {t} {a} {b}) (x : ∀ j, V j) :
    average M a b {t, b} ∅ (ratio M t y a b) x = cond (M.doJoint {t} x) {y} ∅ x := by
  have post : ratio M t y a b = cond M.joint {y} {a} := by
    apply ratio_eq M (D := {a, b}) hty (by simp [hya, hyb]) (by simp [hya])
    intro z
    rw [drop_obs dc hG M hty (by simp [hta, htb]) (by simp [hya, hyb]) hi.symm]
  rw [post, ← no_action dc hG M hty hn]
  rcases h with hay | hta'
  · have e : cond M.joint {y} {a} = cond M.joint {y} ∅ := by
      funext z
      simpa only [LawfulSingleton.insert_empty_eq] using
        drop_obs dc hG M hya (notMem_empty _) (notMem_empty _) hay.symm z
    rw [e]
    exact average_constant M hab (by simp [hta.symm, hab]) hya hyb
      (notMem_empty _) (notMem_empty _) x
  · have e : cond M.joint {a} {t, b} = cond M.joint {a} {b} :=
      funext (drop_obs dc hG M hta.symm (by simp [hab]) (by simp [htb]) hta'.symm)
    unfold average
    rw [e]
    simpa only [average, LawfulSingleton.insert_empty_eq] using
      average_total M hab hya (notMem_empty _) (notMem_empty _) hyb x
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
  rw [M.effect_eq_cond hG]
  simp only [F, Formula.map, image_insert, image_singleton, image_empty,
    Formula.eval_sum, Formula.eval_mul, Formula.eval_div, Formula.eval_prob]
  change average M (r 2) (r 3) {r 0, r 3} ∅ (ratio M (r 0) (r 1) (r 2) (r 3)) x = _
  rcases hc with ⟨hi, h⟩ | ⟨hi, hs, h⟩ | ⟨hi, hn, h⟩
  · exact first_case (dc n card) hG M hty hta htb hya hyb hab hi h x
  · exact second_case (dc n card) hG M hty hta htb hya hyb hab hi hs h x
  · exact third_case (dc n card) hG M hty hta htb hya hyb hab hi hn h x

end IdTheory.Discovered.Shape66

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape66.F IdTheory.Discovered.Shape66.C :=
  IdTheory.Discovered.Shape66.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape66.F IdTheory.Discovered.Shape66.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape66.sufficient

#print axioms IdTheory.Discovered.Shape66.sufficient
