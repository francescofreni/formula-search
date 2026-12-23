import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape61

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b) (P(t | b, y) P(y | a, b)) / ((sum_{y} P(t | b, y) P(y | a, b)))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 ∅) (.div (.mul (.prob 0 {1, 3}) (.prob 1 {2, 3})) (.sum {1} (.mul (.prob 0 {1, 3}) (.prob 1 {2, 3})))))))

/-- The criterion: ((({A} ⊥ {Y} | {B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (({T} ⊥ {A} | {B, Y} in G) ∧ ({A} ⊥ {B} | {T} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (({T} ⊥ {A} | {B, Y} in G) ∧ ({B} ⊥ {Y} | {A, T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ ({Y} ⊥ {T, A, B} | {} in G)). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [2] [1] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))) (.or (.and (.dsep ⟨[], []⟩ [0] [2] [3, 1]) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3])))) (.or (.and (.dsep ⟨[], []⟩ [0] [2] [3, 1]) (.and (.dsep ⟨[], []⟩ [3] [1] [2, 0]) (.dsep ⟨[], [0]⟩ [0] [1] []))) (.dsep ⟨[], []⟩ [1] [0, 2, 3] []))))
section GraphFacts

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G H : Graph ι}

private theorem iter_preserve {α : Type*} {f : α → α} {P : α → Prop} {x : α}
    (base : P x) (step : ∀ s, P s → P (f s)) (k : ℕ) : P (f^[k] x) := by
  induction k with
  | zero => exact base
  | succ k ih => rw [Function.iterate_succ_apply']; exact step _ ih

-- The parent closure of a singleton stabilizes after at most card ι steps.
private theorem parents_closed (G : Graph ι) (b : ι) :
    addParents G (ancestors G {b}) = ancestors G {b} := by
  have grow (k : ℕ) :
      let S := (addParents G)^[k] {b}
      addParents G S = S ∨ k < S.card := by
    induction k with
    | zero => exact Or.inr (by simp)
    | succ k ih =>
      dsimp only at ih ⊢
      rw [Function.iterate_succ_apply']
      rcases ih with he | hlt
      · rw [he]
        exact Or.inl he
      · let S := (addParents G)^[k] {b}
        by_cases he : addParents G S = S
        · exact Or.inl (by rw [he]; exact he)
        · have hs : S ⊂ addParents G S :=
            Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, Ne.symm he⟩
          exact Or.inr (Nat.succ_le_of_lt (lt_of_le_of_lt hlt (Finset.card_lt_card hs)))
  exact (grow (Fintype.card ι)).resolve_right (Nat.not_lt.mpr (Finset.card_le_univ _))

private theorem isolated_dir {u v t : ι} (hne : u ≠ v) (ht : u = t ∨ v = t)
    (hi : ∀ i ∈ ancestors G ({u} ∪ {v} ∪ ∅), t ∉ G i)
    (hroot : G t = ∅) : DSepDir G {u} {v} ∅ := by
  let A := ancestors G ({u} ∪ {v} ∪ ∅)
  have hp : ∀ i ∈ A, t ∉ G i := hi
  have edge : ∀ i j, moralAdj G A i j → i ≠ t ∧ j ≠ t := by
    rintro i j ⟨hi', hj', h | h | ⟨c, hc, hic, hjc⟩⟩
    · exact ⟨fun eq => by rw [eq, hroot] at h; exact notMem_empty _ h,
        fun eq => hp i hi' (eq ▸ h)⟩
    · exact ⟨fun eq => hp j hj' (eq ▸ h),
        fun eq => by rw [eq, hroot] at h; exact notMem_empty _ h⟩
    · exact ⟨fun eq => hp c hc (eq ▸ hic), fun eq => hp c hc (eq ▸ hjc)⟩
  unfold DSepDir
  simp only [sdiff_empty]
  rw [Finset.disjoint_singleton_right]
  let P := fun R : Finset ι => ∀ i ∈ R, i = t ↔ u = t
  have step (R : Finset ι) (hr : P R) : P (addNeighbours G A ∅ R) := by
    intro j hj
    rcases mem_union.mp hj with h | h
    · exact hr j h
    obtain ⟨i, hiR, hij⟩ := (mem_filter.mp h).2.2
    obtain ⟨hit, hjt⟩ := edge i j hij
    exact iff_of_false hjt (fun hut => hit ((hr i hiR).mpr hut))
  have base : P {u} := by simp [P]
  intro hv
  have e := iter_preserve base step (Fintype.card ι) v hv
  rcases ht with hu | hv'
  · exact hne (hu.trans (e.mpr hu).symm)
  · exact hne ((e.mp hv').trans hv'.symm)

-- After cutting the incoming edges at t, t is isolated in the relevant
-- ancestral moral graph if it is not an ancestor of b.
private theorem sep_bar {t b : ι} (hne : t ≠ b) (h : t ∉ ancestors G {b}) :
    DSep (bar G {t}) {b} {t} ∅ := by
  let R := ancestors G {b}
  have hb : b ∈ R :=
    iter_preserve (P := fun S => b ∈ S) (by simp)
      (fun _ hi => mem_union_left _ hi) _
  have closed (i) (hi : i ∈ R) : G i ⊆ R := by
    intro j hj
    change j ∈ ancestors G {b}
    rw [← parents_closed]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)
  have sub (i) (hi : i ∈ insert t R) : bar G {t} i ⊆ R := by
    by_cases e : i = t
    · simp [bar, e]
    · simpa [bar, e] using closed i ((mem_insert.mp hi).resolve_left e)
  have bound : ancestors (bar G {t}) ({t} ∪ {b} ∪ ∅) ⊆ insert t R := by
    unfold ancestors
    refine iter_preserve (P := fun S => S ⊆ insert t R) (by simp [hb]) ?_ _
    intro S hs j hj
    rcases mem_union.mp hj with h1 | h1
    · exact hs h1
    obtain ⟨i, hi, hji⟩ := (mem_filter.mp h1).2
    exact mem_insert_of_mem (sub i (hs hi) hji)
  have iso : ∀ i ∈ ancestors (bar G {t}) ({t} ∪ {b} ∪ ∅), t ∉ bar G {t} i :=
    fun i hi hj => h (sub i (bound hi) hj)
  have root : bar G {t} t = ∅ := by simp [bar]
  exact ⟨isolated_dir hne.symm (Or.inr rfl)
      (by rw [union_comm ({b} : Finset ι) {t}]; exact iso) root,
    isolated_dir hne (Or.inl rfl) iso root⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem iter_sub {f g : Finset ι → Finset ι} {S R : Finset ι} (hs : S ⊆ R)
    (step : ∀ U W, U ⊆ W → f U ⊆ g W) (k : ℕ) : f^[k] S ⊆ g^[k] R := by
  induction k with
  | zero => exact hs
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact step _ _ ih

-- Starting from unconditional separation, deleting edges and moving some
-- endpoints into the conditioning set can only shrink the reachable set.
private theorem restrict_dir {X Y X' Y' Z : Finset ι} (h : DSepDir G X Y ∅)
    (hg : H.Sub G) (hx : X' ⊆ X) (hy : Y' ⊆ Y) (hz : Z ⊆ X ∪ Y) :
    DSepDir H X' Y' Z := by
  let A := ancestors H (X' ∪ Y' ∪ Z)
  let B := ancestors G (X ∪ Y ∪ ∅)
  have ha : A ⊆ B := by
    refine iter_sub ?_ ?_ _
    · rw [union_empty]
      exact union_subset (union_subset_union hx hy) hz
    intro U W hw j hj
    rcases mem_union.mp hj with h1 | h1
    · exact mem_union_left _ (hw h1)
    obtain ⟨i, hi, hj'⟩ := (mem_filter.mp h1).2
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hw hi, hg i hj'⟩)
  have hm : ∀ i j, moralAdj H A i j → moralAdj G B i j := by
    rintro i j ⟨hi, hj, e⟩
    refine ⟨ha hi, ha hj, ?_⟩
    rcases e with e | e | ⟨c, hc, ei, ej⟩
    · exact Or.inl (hg i e)
    · exact Or.inr (Or.inl (hg j e))
    · exact Or.inr (Or.inr ⟨c, ha hc, hg c ei, hg c ej⟩)
  unfold DSepDir at h ⊢
  simp only [sdiff_empty] at h
  refine Finset.disjoint_of_subset_right (sdiff_subset.trans hy)
    (Finset.disjoint_of_subset_left (iter_sub (sdiff_subset.trans hx) ?_ _) h)
  intro U W hw j hj
  rcases mem_union.mp hj with h1 | h1
  · exact mem_union_left _ (hw h1)
  obtain ⟨i, hi, hij⟩ := (mem_filter.mp h1).2.2
  exact mem_union_right _ (mem_filter.mpr
    ⟨mem_univ _, notMem_empty _, i, hw hi, hm i j hij⟩)

private theorem restrict_sep {X Y Y' Z : Finset ι} (h : DSep G X Y ∅)
    (hg : H.Sub G) (hy : Y' ⊆ Y) (hz : Z ⊆ Y) : DSep H X Y' Z :=
  ⟨restrict_dir h.1 hg (Subset.refl _) hy (hz.trans subset_union_right),
    restrict_dir h.2 hg hy (Subset.refl _) (hz.trans subset_union_left)⟩

end GraphFacts

section Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) {t y a b : ι}

private theorem positive (S : Finset ι) (z : ∀ i, V i) : 0 < marg M.joint S z := by
  rw [← M.doJoint_empty z]
  exact M.marg_doJoint_pos _ _ _

private theorem off_one (v : ι) (z : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ w ∈ off {v} z, f w = ∑ u : V v, f (Function.update z v u) := by
  simpa only [off_empty, sum_singleton, LawfulSingleton.insert_empty_eq] using
    sum_off_insert (notMem_empty v) z f

private noncomputable def ratio (p : (∀ i, V i) → ℝ) (t y a b : ι) (z : ∀ i, V i) : ℝ :=
  (cond p {t} {y,b} z * cond p {y} {a,b} z) /
    ∑ w ∈ off {y} z, cond p {t} {y,b} w * cond p {y} {a,b} w

private noncomputable def average (p : (∀ i, V i) → ℝ) (t y a b : ι) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off {a,b} x, cond p {a} {t} z * (cond p {b} ∅ z * ratio p t y a b z)

-- Identify the two factors with a chain rule product given D. Its sum over
-- y is P(t | D), which is positive, so normalization is Bayes' rule.
private theorem bayes {D : Finset ι} (hty : t ≠ y) (hy : y ∉ D)
    (chain : ∀ z, cond M.joint {t} {y,b} z * cond M.joint {y} {a,b} z =
      cond M.joint {y} D z * cond M.joint {t} (insert y D) z)
    (z : ∀ i, V i) :
    ratio M.joint t y a b z = cond M.joint {y} (insert t D) z := by
  have den := cond_total M.joint hy hty z (fun _ => positive M _ _)
  have hpos : 0 < cond M.joint {t} D z :=
    div_pos (positive M _ z) (positive M _ z)
  simp only [ratio, off_one, chain, ← den]
  rw [div_eq_iff hpos.ne', mul_comm (cond M.joint {y} (insert t D) z),
      cond_mul_cond _ _ _ _ _ (positive M _ _).ne',
      cond_mul_cond _ _ _ _ _ (positive M _ _).ne', Finset.insert_comm t y]

private theorem unchanged {v w : ι} {D : Finset ι} (h : w ∉ insert v D)
    (z : ∀ i, V i) (u : V w) :
    cond M.joint {v} D (Function.update z w u) = cond M.joint {v} D z := by
  apply cond_congr
  rw [singleton_union]
  intro i hi
  exact Function.update_of_ne (by rintro rfl; exact h hi) _ _

-- Sum out the first variable when neither remaining factor reads it.
private theorem drop_weight {w v : ι} {D E L : Finset ι}
    (hw : w ∉ D) (hv : w ∉ insert v E) (hy : w ∉ insert y L) (x : ∀ i, V i) :
    ∑ z ∈ off {w,v} x, cond M.joint {w} D z *
        (cond M.joint {v} E z * cond M.joint {y} L z) =
      ∑ z ∈ off {v} x, cond M.joint {v} E z * cond M.joint {y} L z := by
  have hwv : w ∉ ({v} : Finset ι) :=
    fun h => hv (mem_insert.mpr (Or.inl (mem_singleton.mp h)))
  rw [sum_off_insert hwv]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [unchanged M hv, unchanged M hy, ← Finset.sum_mul,
    sum_cond_one M.joint hw z (positive M _ _), one_mul]

private theorem total_obs {w : ι} {D : Finset ι} (hw : w ∉ D) (hyw : y ≠ w)
    (x : ∀ i, V i) :
    ∑ z ∈ off {w} x, cond M.joint {w} D z * cond M.joint {y} (insert w D) z =
      cond M.joint {y} D x := by
  rw [off_one]
  exact (cond_total M.joint hw hyw x (fun _ => positive M _ _)).symm

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private theorem obs_rule {v w : ι} {D : Finset ι} (hvw : v ≠ w) (hv : v ∉ D) (hw : w ∉ D)
    (hs : DSep G {v} {w} D) (z : ∀ i, V i) :
    cond M.joint {v} (insert w D) z = cond M.joint {v} D z := by
  have e := dc.rule1 G hG M ∅ {v} {w} D z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hvw])
    (disjoint_singleton_left.mpr hv) (disjoint_singleton_left.mpr hw) (by simpa using hs)
  simpa only [M.doJoint_empty, singleton_union] using e

private theorem exchange {D : Finset ι} (hty : t ≠ y) (ht : t ∉ D) (hy : y ∉ D)
    (hs : DSep (under G {t}) {t} {y} D) (z : ∀ i, V i) :
    cond M.joint {y} (insert t D) z = cond (M.doJoint {t} z) {y} D z := by
  have e := dc.rule2 G hG M ∅ {y} {t} D z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hty.symm])
    (disjoint_singleton_left.mpr hy) (disjoint_singleton_left.mpr ht)
    (by simpa using hs.symm)
  simpa only [M.doJoint_empty, singleton_union, empty_union] using e

private theorem remove_do (hty : t ≠ y) (hs : DSep (bar G {t}) {y} {t} ∅)
    (z : ∀ i, V i) :
    cond (M.doJoint {t} z) {y} ∅ z = cond M.joint {y} ∅ z := by
  have e := dc.rule3 G hG M ∅ {y} {t} ∅ z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hty.symm])
    (by simp) (by simp) (by simpa using hs)
  simpa only [M.doJoint_empty, empty_union] using e

private theorem adjust (hty : t ≠ y) (htb : t ≠ b) (hyb : y ≠ b)
    (hn : t ∉ ancestors G {b}) (hs : DSep (under G {t}) {t} {y} {b})
    (x : ∀ i, V i) :
    ∑ z ∈ off {b} x, cond M.joint {b} ∅ z * cond M.joint {y} {t,b} z =
      M.effect t y x := by
  have fixed (u : V b) : M.doJoint {t} (Function.update x b u) = M.doJoint {t} x := by
    apply M.doJoint_congr
    simpa using Function.update_of_ne htb u x
  have hp (u : V b) :
      0 < marg (M.doJoint {t} x) (insert b ∅) (Function.update x b u) := by
    rw [← fixed u]
    exact M.marg_doJoint_pos _ _ _
  rw [off_one, M.effect_eq_cond hG, cond_total _ (notMem_empty b) hyb x hp]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← remove_do M dc hG htb (sep_bar htb hn),
    exchange M dc hG hty (by simp [htb]) (by simp [hyb]) hs, fixed u,
    LawfulSingleton.insert_empty_eq]

-- In cases 1 and 4 the ratio is P(y | t,b), so the A weight sums out.
private theorem reduce_to_b (hty : t ≠ y) (hta : t ≠ a) (hya : y ≠ a)
    (hyb : y ≠ b) (hab : a ≠ b) (hs : DSep G {y} {a} {b}) (x : ∀ i, V i) :
    average M.joint t y a b x =
      ∑ z ∈ off {b} x, cond M.joint {b} ∅ z * cond M.joint {y} {t,b} z := by
  have eq (z : ∀ i, V i) : ratio M.joint t y a b z = cond M.joint {y} {t,b} z := by
    refine bayes M hty (by simp [hyb]) ?_ z
    intro w
    rw [obs_rule M dc hG hya (by simp [hyb]) (by simp [hab]) hs, mul_comm]
  simp only [average, eq]
  exact drop_weight M (by simp [hta.symm]) (by simp [hab])
    (by simp [hya.symm, hta.symm, hab]) x

-- In cases 2 and 3 the treatment conditional can include A as a given.
private theorem ratio_full (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hs : DSep G {t} {a} {b,y}) (z : ∀ i, V i) :
    ratio M.joint t y a b z = cond M.joint {y} {t,a,b} z := by
  refine bayes M hty (by simp [hya, hyb]) ?_ z
  intro w
  rw [Finset.pair_comm b y] at hs
  rw [Finset.insert_comm y a, obs_rule M dc hG hta (by simp [hty, htb])
    (by simp [hab, hya.symm]) hs, mul_comm]

-- Expand P(y | t,b) over A and use P(a | t,b) = P(a | t).
private theorem case_two (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hs : DSep G {t} {a} {b,y}) (hind : DSep G {a} {b} {t})
    (hn : t ∉ ancestors G {b}) (hback : DSep (under G {t}) {t} {y} {b})
    (x : ∀ i, V i) :
    average M.joint t y a b x = M.effect t y x := by
  refine Eq.trans ?_ (adjust M dc hG hty htb hyb hn hback x)
  unfold average
  have hsub : a ∉ ({t,b} : Finset ι) := by simp [hta.symm, hab]
  rw [sum_off_insert (show a ∉ ({b} : Finset ι) by simp [hab])]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [cond_total _ hsub hya z (fun _ => positive M _ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have ea (w : ∀ i, V i) : cond M.joint {a} {t,b} w = cond M.joint {a} {t} w := by
    rw [Finset.pair_comm t b]
    exact obs_rule M dc hG hab (by simp [hta.symm]) (by simp [htb.symm]) hind w
  rw [ratio_full M dc hG hty hta htb hya hyb hab hs, Finset.insert_comm t a,
    unchanged M (v := b) (D := ∅) (w := a) (by simp [hab]), ea, mul_left_comm]

-- Drop B from the outcome conditional and sum over A to recover P(y | t).
private theorem case_three (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hs : DSep G {t} {a} {b,y}) (hind : DSep G {b} {y} {a,t})
    (hback : DSep (under G {t}) {t} {y} ∅) (x : ∀ i, V i) :
    average M.joint t y a b x = M.effect t y x := by
  have eq (z : ∀ i, V i) : ratio M.joint t y a b z = cond M.joint {y} {a,t} z := by
    rw [ratio_full M dc hG hty hta htb hya hyb hab hs,
      Finset.pair_comm a b, Finset.insert_comm t b, Finset.pair_comm t a]
    exact obs_rule M dc hG hyb (by simp [hya, hty.symm])
      (by simp [hab.symm, htb.symm]) hind.symm z
  have e (z : ∀ i, V i) :
      cond M.joint {a} {t} z * (cond M.joint {b} ∅ z * ratio M.joint t y a b z) =
      cond M.joint {b} ∅ z * (cond M.joint {a} {t} z * cond M.joint {y} {a,t} z) := by
    rw [eq, mul_left_comm]
  simp only [average, e]
  rw [Finset.pair_comm a b, drop_weight M (notMem_empty b)
    (by simp [hab.symm, htb.symm]) (by simp [hyb.symm, hab.symm, htb.symm]),
    total_obs M (by simp [hta.symm]) hya, M.effect_eq_cond hG]
  exact exchange M dc hG hty (notMem_empty _) (notMem_empty _) hback x

-- Both the adjusted expression and the intervention reduce to P(y).
private theorem case_four (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hs : DSep G {y} {t,a,b} ∅) (x : ∀ i, V i) :
    average M.joint t y a b x = M.effect t y x := by
  have sub : G.Sub G := fun _ => Subset.refl _
  have cut : (bar G {t}).Sub G := by
    intro i
    unfold bar
    split
    · exact empty_subset _
    · exact Subset.refl _
  have hA : DSep G {y} {a} {b} := restrict_sep hs sub (by simp) (by simp)
  have hT : DSep G {y} {t} {b} := restrict_sep hs sub (by simp) (by simp)
  have hdo : DSep (bar G {t}) {y} {t} ∅ := restrict_sep hs cut (by simp) (empty_subset _)
  rw [reduce_to_b M dc hG hty hta hya hyb hab hA, M.effect_eq_cond hG,
    remove_do M dc hG hty hdo]
  simp only [obs_rule M dc hG hty.symm (by simp [hyb]) (by simp [htb]) hT]
  exact total_obs M (notMem_empty b) hyb x

end Probability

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
  simp only [F, Formula.map, image_insert, image_singleton, image_empty]
  change average M.joint (r 0) (r 1) (r 2) (r 3) x = M.effect (r 0) (r 1) x
  have rules := dc n card
  rcases hc with ⟨ha, hn, hs⟩ | ⟨ht, ha, hn, hs⟩ | ⟨ht, hb, hs⟩ | hs
  · exact (reduce_to_b M rules hG hty hta hya hyb hab ha.symm x).trans
      (adjust M rules hG hty htb hyb hn hs x)
  · exact case_two M rules hG hty hta htb hya hyb hab ht ha hn hs x
  · exact case_three M rules hG hty hta htb hya hyb hab ht hb hs x
  · exact case_four M rules hG hty hta htb hya hyb hab hs x

end IdTheory.Discovered.Shape61

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape61.F IdTheory.Discovered.Shape61.C :=
  IdTheory.Discovered.Shape61.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape61.F IdTheory.Discovered.Shape61.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape61.sufficient

#print axioms IdTheory.Discovered.Shape61.sufficient
