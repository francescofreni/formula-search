import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape54

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b) (P(t | b, y) P(y | a, b)) / ((sum_{y} P(t | b, y) P(y | a, b)))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.div (.mul (.prob 0 {1, 3}) (.prob 1 {2, 3})) (.sum {1} (.mul (.prob 0 {1, 3}) (.prob 1 {2, 3})))))))

/-- The criterion: (((¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({Y} ⊥ {B} | {T} in G))) ∧ (({T} ⊥ {A} | {B, Y} in G) ∨ ({A} ⊥ {Y} | {B} in G))). -/
def C : Crit 4 := (.and (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [1] [3] [0]))) (.or (.dsep ⟨[], []⟩ [0] [2] [3, 1]) (.dsep ⟨[], []⟩ [2] [1] [3])))
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Graph ι}

private theorem iter_preserves {α : Type*} (f : α → α) (P : α → Prop) (s : α)
    (hs : P s) (step : ∀ u, P u → P (f u)) (k : ℕ) : P (f^[k] s) := by
  induction k with
  | zero => exact hs
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact step _ ih

-- The finite iteration in the definition of ancestors reaches a fixed point.
private theorem anc_closed (G : Graph ι) (b : ι) :
    b ∈ ancestors G {b} ∧ addParents G (ancestors G {b}) = ancestors G {b} := by
  let f := addParents G
  have sub (S : Finset ι) : S ⊆ f S := subset_union_left
  have grow (k : ℕ) : f (f^[k] {b}) = f^[k] {b} ∨ k < (f^[k] {b}).card := by
    induction k with
    | zero => right; simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      by_cases h : f (f^[k] {b}) = f^[k] {b}
      · left
        rw [h]
        exact h
      · right
        have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub (f^[k] {b}), Ne.symm h⟩)
        exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (ih.resolve_left h)) hlt
  exact ⟨iter_preserves f (fun S => b ∈ S) {b} (by simp) (fun S h => sub S h) _,
    (grow (Fintype.card ι)).resolve_right (not_lt.mpr (card_le_univ _))⟩

-- In the ancestral moral graph after cutting edges into t, t is isolated.
private theorem sep_bar_of_not_anc {t b : ι} (ht : t ∉ ancestors G {b}) :
    DSep (bar G {t}) {t} {b} ∅ := by
  let A := ancestors G {b}
  let H := bar G {t}
  obtain ⟨hb, hclosed⟩ := anc_closed G b
  have parent (c : ι) (hc : c ∈ insert t A) (i : ι) (hi : i ∈ H c) :
      c ∈ A ∧ i ∈ A := by
    by_cases he : c = t
    · simp [H, bar, he] at hi
    have hc' : c ∈ A := (mem_insert.mp hc).resolve_left he
    have hG : i ∈ G c := by simpa [H, bar, he] using hi
    refine ⟨hc', ?_⟩
    change i ∈ ancestors G {b}
    rw [← hclosed]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, c, hc', hG⟩)
  have reach (v w : ι) (hv : v ∈ insert t A) (hw : w ∈ insert t A)
      (hne : ¬ (v = t ↔ w = t)) : DSepDir H {v} {w} ∅ := by
    let U := ancestors H ({v} ∪ {w} ∪ ∅)
    have hU : U ⊆ insert t A := by
      apply iter_preserves (addParents H) (fun S => S ⊆ insert t A)
      · simp only [union_empty, union_subset_iff, singleton_subset_iff, hv, hw, and_self]
      · intro S hs i hi
        rcases mem_union.mp hi with h | h
        · exact hs h
        obtain ⟨_, c, hc, hic⟩ := mem_filter.mp h
        exact mem_insert_of_mem (parent c (hs hc) i hic).2
    have adj (i j : ι) (h : moralAdj H U i j) : i = t ↔ j = t := by
      have hij : i ∈ A ∧ j ∈ A := by
        rcases h with ⟨hi, hj, h | h | ⟨c, hc, hic, hjc⟩⟩
        · exact parent i (hU hi) j h
        · exact (parent j (hU hj) i h).symm
        · exact ⟨(parent c (hU hc) i hic).2, (parent c (hU hc) j hjc).2⟩
      exact ⟨fun e => (ht (e ▸ hij.1)).elim, fun e => (ht (e ▸ hij.2)).elim⟩
    let P := fun R : Finset ι => ∀ i ∈ R, v = t ↔ i = t
    have step (R : Finset ι) (hR : P R) : P (addNeighbours H U ∅ R) := by
      intro j hj
      rcases mem_union.mp hj with h | h
      · exact hR j h
      obtain ⟨_, _, i, hi, ha⟩ := mem_filter.mp h
      exact (hR i hi).trans (adj i j ha)
    have hR := iter_preserves (addNeighbours H U ∅) P {v} (by simp [P]) step
      (Fintype.card ι)
    unfold DSepDir
    simp only [sdiff_empty, disjoint_singleton_right]
    exact fun h => hne (hR w h)
  have hbt : b ≠ t := fun e => ht (e ▸ hb)
  have hb' : b ∈ insert t A := mem_insert_of_mem hb
  exact ⟨reach t b (mem_insert_self ..) hb' (by simp [hbt]),
    reach b t hb' (mem_insert_self ..) (by simp [hbt])⟩

variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private theorem obs_pos (M : Model G V) (S : Finset ι) (x : ∀ i, V i) :
    0 < marg M.joint S x := by
  simpa only [M.doJoint_empty] using M.marg_doJoint_pos ∅ S x

private theorem sum_one_var (y : ι) (x : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ z ∈ off {y} x, f z = ∑ u : V y, f (Function.update x y u) := by
  simpa only [LawfulSingleton.insert_empty_eq, off_empty, sum_singleton] using
    sum_off_insert (notMem_empty y) x f

-- Normalize a product proportional to the conditional law of y given t and D.
private theorem bayes (M : Model G V) {t y : ι} {D : Finset ι}
    (hty : t ≠ y) (hy : y ∉ D) (q : (∀ i, V i) → ℝ)
    (hq : ∀ w, q w = cond M.joint {t} (insert y D) w * cond M.joint {y} D w)
    (x : ∀ i, V i) :
    q x / (∑ z ∈ off {y} x, q z) = cond M.joint {y} (insert t D) x := by
  have den : (∑ z ∈ off {y} x, q z) = cond M.joint {t} D x := by
    rw [sum_one_var, cond_total M.joint hy hty x (fun _ => obs_pos M _ _)]
    exact sum_congr rfl fun u _ => (hq _).trans (mul_comm _ _)
  have num : q x = cond M.joint {t} D x * cond M.joint {y} (insert t D) x := by
    rw [hq x, mul_comm, cond_mul_cond M.joint y t D x (obs_pos M _ _).ne',
      cond_mul_cond M.joint t y D x (obs_pos M _ _).ne', Finset.insert_comm y t]
  have ht : 0 < cond M.joint {t} D x :=
    div_pos (obs_pos M _ _) (obs_pos M _ _)
  rw [den, num, mul_div_cancel_left₀ _ ht.ne']

private theorem average_const (M : Model G V) {v : ι} {D : Finset ι}
    (hv : v ∉ D) (x : ∀ i, V i) (c : ℝ) :
    (∑ u : V v, cond M.joint {v} D (Function.update x v u) * c) = c := by
  rw [← sum_mul, sum_cond_one M.joint hv x (obs_pos M _ _), one_mul]

private theorem obs_drop (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {v w : ι} {D : Finset ι} (hvw : v ≠ w) (hv : v ∉ D) (hw : w ∉ D)
    (hs : DSep G {v} {w} D) (x : ∀ i, V i) :
    cond M.joint {v} (insert w D) x = cond M.joint {v} D x := by
  have h := dc.rule1 G hG M ∅ {v} {w} D x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hvw])
    (disjoint_singleton_left.mpr hv) (disjoint_singleton_left.mpr hw)
    (by simpa only [bar_empty, empty_union] using hs)
  simpa only [M.doJoint_empty, singleton_union] using h

private theorem obs_do (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {t y : ι} {D : Finset ι} (hty : t ≠ y) (ht : t ∉ D) (hy : y ∉ D)
    (hs : DSep (under G {t}) {t} {y} D) (x : ∀ i, V i) :
    cond M.joint {y} (insert t D) x = cond (M.doJoint {t} x) {y} D x := by
  have h := dc.rule2 G hG M ∅ {y} {t} D x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hty.symm])
    (disjoint_singleton_left.mpr hy) (disjoint_singleton_left.mpr ht)
    (by simpa only [bar_empty, empty_union] using hs.symm)
  simpa only [M.doJoint_empty, empty_union, singleton_union] using h

private theorem do_drop (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {t b : ι} (htb : t ≠ b) (hn : t ∉ ancestors G {b}) (x : ∀ i, V i) :
    cond (M.doJoint {t} x) {b} ∅ x = cond M.joint {b} ∅ x := by
  have h := dc.rule3 G hG M ∅ {b} {t} ∅ x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [htb.symm]) (by simp) (by simp)
    (by simpa only [bar_empty, empty_union, ancestors_empty, sdiff_empty] using
      (sep_bar_of_not_anc hn).symm)
  simpa only [M.doJoint_empty, empty_union] using h

private theorem cond_update (f : (∀ j, V j) → ℝ) {S D : Finset ι} {v : ι}
    (hv : v ∉ S ∪ D) (x : ∀ i, V i) (u : V v) :
    cond f S D (Function.update x v u) = cond f S D x :=
  cond_congr f S D fun i hi => Function.update_of_ne (by rintro rfl; exact hv hi) _ _

-- Either of the first two graphical cases validates adjustment by b.
private theorem adjust (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {t y b : ι} (hty : t ≠ y) (htb : t ≠ b) (hyb : y ≠ b)
    (hc : (t ∉ ancestors G {b} ∧ DSep (under G {t}) {t} {y} {b}) ∨
      (DSep (under G {t}) {t} {y} ∅ ∧ DSep G {y} {b} {t}))
    (x : ∀ i, V i) :
    (∑ u : V b, cond M.joint {b} ∅ (Function.update x b u) *
      cond M.joint {y} {t,b} (Function.update x b u)) = M.effect t y x := by
  rw [M.effect_eq_cond hG]
  rcases hc with ⟨hn, hs⟩ | ⟨hs, hi⟩
  · have hdo (u : V b) : M.doJoint {t} (Function.update x b u) = M.doJoint {t} x := by
      apply M.doJoint_congr
      intro i hi
      rw [mem_singleton.mp hi, Function.update_of_ne htb]
    rw [cond_total (M.doJoint {t} x) (notMem_empty b) hyb x (fun u => by
      rw [← hdo u]
      exact M.marg_doJoint_pos _ _ _)]
    refine sum_congr rfl fun u _ => ?_
    rw [← hdo u, do_drop dc hG M htb hn, obs_do dc hG M hty
      (by simp [htb]) (by simp [hyb]) hs]
    rfl
  · rw [← obs_do dc hG M hty (notMem_empty t) (notMem_empty y) hs]
    refine Eq.trans ?_ (average_const M (notMem_empty b) x (cond M.joint {y} {t} x))
    refine sum_congr rfl fun u _ => ?_
    rw [Finset.pair_comm t b, obs_drop dc hG M hyb
      (by simp [hty.symm]) (by simp [htb.symm]) hi]
    rw [cond_update M.joint (S := {y}) (D := {t}) (v := b)
      (by simp [hyb.symm, htb.symm]) x u]

private noncomputable def weight (M : Model G V) (t y a b : ι) (x : ∀ i, V i) : ℝ :=
  cond M.joint {t} {y,b} x * cond M.joint {y} {a,b} x

private noncomputable def ratio (M : Model G V) (t y a b : ι) (x : ∀ i, V i) : ℝ :=
  weight M t y a b x / ∑ z ∈ off {y} x, weight M t y a b z

-- In the first case the ratio conditions on a. In the second it is constant in a.
private theorem average_ratio (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {t y a b : ι} (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hc : DSep G {t} {a} {b,y} ∨ DSep G {a} {y} {b})
    (x : ∀ i, V i) :
    (∑ u : V a, cond M.joint {a} {t,b} (Function.update x a u) *
      ratio M t y a b (Function.update x a u)) = cond M.joint {y} {t,b} x := by
  have ha : a ∉ ({t,b} : Finset ι) := by simp [hta.symm, hab]
  rcases hc with hi | hi
  · rw [Finset.pair_comm b y] at hi
    have eq (z : ∀ i, V i) :
        ratio M t y a b z = cond M.joint {y} (insert a {t,b}) z := by
      rw [Finset.insert_comm a t]
      apply bayes M hty (by simp [hya, hyb]) (weight M t y a b)
      intro w
      unfold weight
      rw [Finset.insert_comm y a, obs_drop dc hG M hta
        (by simp [hty, htb]) (by simp [hya.symm, hab]) hi]
    rw [cond_total M.joint ha hya x (fun _ => obs_pos M _ _)]
    simp only [eq]
  · have eq (z : ∀ i, V i) :
        ratio M t y a b z = cond M.joint {y} {t,b} z := by
      apply bayes M hty (by simp [hyb]) (weight M t y a b)
      intro w
      unfold weight
      rw [obs_drop dc hG M hya (by simp [hyb]) (by simp [hab]) hi.symm]
    refine Eq.trans ?_ (average_const M ha x (cond M.joint {y} {t,b} x))
    refine sum_congr rfl fun u _ => ?_
    rw [eq, cond_update M.joint (S := {y}) (D := {t,b}) (v := a)
      (by simp [hya.symm, hta.symm, hab]) x u]

private theorem identify (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {t y a b : ι} (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (h₁ : (t ∉ ancestors G {b} ∧ DSep (under G {t}) {t} {y} {b}) ∨
      (DSep (under G {t}) {t} {y} ∅ ∧ DSep G {y} {b} {t}))
    (h₂ : DSep G {t} {a} {b,y} ∨ DSep G {a} {y} {b}) (x : ∀ i, V i) :
    (∑ z ∈ off {a,b} x, cond M.joint {a} {t,b} z *
      (cond M.joint {b} ∅ z * ratio M t y a b z)) = M.effect t y x := by
  rw [sum_off_insert (o := a) (S := {b}) (by simp [hab]), sum_one_var]
  refine Eq.trans ?_ (adjust dc hG M hty htb hyb h₁ x)
  refine sum_congr rfl fun u _ => ?_
  rw [← average_ratio dc hG M hty hta htb hya hyb hab h₂, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [cond_update M.joint (S := {b}) (D := ∅) (v := a) (by simp [hab])
    (Function.update x b u) v, mul_left_comm]
end

theorem sufficient : Formula.Sufficient F C := by
  intro dc n G hG r hr hc card M x
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  simp only [F, Formula.map, image_insert, image_singleton, image_empty,
    Formula.eval_sum, Formula.eval_mul, Formula.eval_prob, Formula.eval_div]
  exact identify (dc n card) hG M (t := r 0) (y := r 1) (a := r 2) (b := r 3)
    (hr.ne (by decide)) (hr.ne (by decide)) (hr.ne (by decide))
    (hr.ne (by decide)) (hr.ne (by decide)) (hr.ne (by decide)) hc.1 hc.2 x

end IdTheory.Discovered.Shape54

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape54.F IdTheory.Discovered.Shape54.C :=
  IdTheory.Discovered.Shape54.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape54.F IdTheory.Discovered.Shape54.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape54.sufficient

#print axioms IdTheory.Discovered.Shape54.sufficient
