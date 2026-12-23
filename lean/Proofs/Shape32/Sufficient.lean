import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape32

open IdTheory Finset

/-- The shape: (sum_{a} P(a) ((sum_{b} P(b) P(t | a, b) P(y | a, b, t))) / ((sum_{b, y} P(b) P(t | a, b) P(y | a, b, t)))). -/
def F : Formula (Fin 4) := (.sum {2} (.mul (.prob 2 ∅) (.div (.sum {3} (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2, 3})))) (.sum {1, 3} (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2, 3})))))))

/-- The criterion: ((((({T} ⊥ {A} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {A} in G[under T])) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G))) ∧ (({A} ⊥ {B} | {} in G) ∨ ({B} ⊥ {Y} | {T, A} in G) ∨ (({T} ⊥ {B} | {A} in G) ∧ ({A} ⊥ {Y} | {T, B} in G)))) ∨ (({A} ⊥ {B} | {} in G[bar A]) ∧ ({A} ⊥ {T, Y} | {B} in G[under A]) ∧ ({T} ⊥ {Y} | {A} in G[bar A; under T]) ∧ ({A} ⊥ {Y} | {T} in G[bar T,A]))). -/
def C : Crit 4 := (.or (.and (.or (.and (.dsep ⟨[0], []⟩ [0] [2] []) (.dsep ⟨[], [0]⟩ [0] [1] [2])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [0]))) (.or (.dsep ⟨[], []⟩ [2] [3] []) (.or (.dsep ⟨[], []⟩ [3] [1] [0, 2]) (.and (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [2] [1] [0, 3]))))) (.and (.dsep ⟨[2], []⟩ [2] [3] []) (.and (.dsep ⟨[], [2]⟩ [2] [0, 1] [3]) (.and (.dsep ⟨[2], [0]⟩ [0] [1] [2]) (.dsep ⟨[0, 2], []⟩ [2] [1] [0])))))

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

open Function (update)

-- A sum over one coordinate, and its conditional weighted version.
def sumAt (i : ι) (f : (∀ j, V j) → ℝ) (x : ∀ j, V j) : ℝ :=
  ∑ u : V i, f (update x i u)

def avg (p : (∀ j, V j) → ℝ) (i : ι) (D : Finset ι)
    (f : (∀ j, V j) → ℝ) (x : ∀ j, V j) : ℝ :=
  sumAt i (fun z => cond p {i} D z * f z) x

theorem off_one (i : ι) (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off {i} x, f z = sumAt i f x := by
  simpa only [off_empty, sum_singleton, sumAt, LawfulSingleton.insert_empty_eq] using
    (sum_off_insert (notMem_empty i) x f)

theorem off_two {i j : ι} (h : i ≠ j) (x : ∀ k, V k) (f : (∀ k, V k) → ℝ) :
    ∑ z ∈ off {i,j} x, f z = sumAt i (sumAt j f) x := by
  rw [Finset.pair_comm i j, sum_off_insert (notMem_singleton.mpr h.symm), off_one]
  rfl

theorem sumAt_comm {i j : ι} (h : i ≠ j) (f : (∀ k, V k) → ℝ) (x : ∀ k, V k) :
    sumAt i (sumAt j f) x = sumAt j (sumAt i f) x := by
  rw [← off_two h, ← off_two h.symm, Finset.pair_comm]

theorem cond_update (p : (∀ j, V j) → ℝ) {S D : Finset ι} {i : ι}
    (hi : i ∉ S ∪ D) (x : ∀ j, V j) (u : V i) :
    cond p S D (update x i u) = cond p S D x :=
  cond_congr _ _ _ fun k hk =>
    Function.update_of_ne (by rintro rfl; exact hi hk) _ _

theorem obs_pos (M : Model G V) (D : Finset ι) (x : ∀ j, V j) :
    0 < marg M.joint D x := by
  rw [← M.doJoint_empty x]
  exact M.marg_doJoint_pos _ _ _

theorem prob_pos (M : Model G V) (S D : Finset ι) (x : ∀ j, V j) :
    0 < cond M.joint S D x :=
  div_pos (obs_pos M _ _) (obs_pos M _ _)

theorem avg_const (M : Model G V) (i : ι) (f : (∀ j, V j) → ℝ) (x : ∀ j, V j)
    (c : ℝ) (h : ∀ u, f (update x i u) = c) :
    avg M.joint i ∅ f x = c := by
  simp only [avg, sumAt, h, ← Finset.sum_mul,
    sum_cond_one M.joint (notMem_empty i) x (obs_pos M ∅ x), one_mul]

-- Total probability for a set of outcomes, including the pair {T,Y}.
theorem avg_total (p : (∀ j, V j) → ℝ) {i : ι} {S D : Finset ι}
    (hi : i ∉ S) (hd : i ∉ D) (x : ∀ j, V j)
    (hp : ∀ u, 0 < marg p (insert i D) (update x i u)) :
    avg p i D (cond p S (insert i D)) x = cond p S D x := by
  have eqD : ∀ u, marg p D (update x i u) = marg p D x := fun u =>
    marg_congr _ _ fun k hk => Function.update_of_ne (by rintro rfl; exact hd hk) _ _
  unfold avg sumAt cond
  rw [← sum_marg_insert p (show i ∉ S ∪ D from by simp [hi, hd]) x, Finset.sum_div]
  refine sum_congr rfl fun u _ => ?_
  simp only [Finset.singleton_union, Finset.union_insert, eqD]
  rw [div_mul_div_comm,
    mul_comm (marg p D x), mul_div_mul_left _ _ (hp u).ne']

theorem pair_chain (p : (∀ j, V j) → ℝ) (t y : ι) (D : Finset ι) (x : ∀ j, V j)
    (hp : 0 < marg p (insert t D) x) :
    cond p {t,y} D x = cond p {t} D x * cond p {y} (insert t D) x := by
  rw [cond_mul_cond _ _ _ _ _ hp.ne']
  simp only [cond, Finset.insert_union, Finset.singleton_union, Finset.insert_comm t y]

theorem sum_pair (p : (∀ j, V j) → ℝ) {t y : ι} {D : Finset ι}
    (hy : y ≠ t) (hd : y ∉ D) (x : ∀ j, V j) :
    sumAt y (cond p {t,y} D) x = cond p {t} D x := by
  have eqD : ∀ u, marg p D (update x y u) = marg p D x := fun u =>
    marg_congr _ _ fun k hk => Function.update_of_ne (by rintro rfl; exact hd hk) _ _
  simp only [sumAt, cond, Finset.insert_union, Finset.singleton_union, Finset.insert_comm t y,
    eqD, ← Finset.sum_div]
  exact congrArg (· / marg p D x) (sum_marg_insert p (by simp [hy, hd]) x)

theorem sumAt_avg (p : (∀ j, V j) → ℝ) {y b : ι} (hy : y ≠ b)
    (f : (∀ j, V j) → ℝ) (x : ∀ j, V j) :
    sumAt y (avg p b ∅ f) x = avg p b ∅ (sumAt y f) x := by
  unfold avg
  rw [sumAt_comm hy]
  have e := cond_update p (S := {b}) (D := ∅) (i := y) (by simp [hy])
  simp only [sumAt, e, Finset.mul_sum]

-- Marginalize A in the weights P(a)P(b|a) when f does not read A.
theorem avg_chain (M : Model G V) {a b : ι} (hab : a ≠ b)
    (f : (∀ j, V j) → ℝ) (hf : ∀ z u, f (update z a u) = f z) (x : ∀ j, V j) :
    avg M.joint a ∅ (avg M.joint b {a} f) x = avg M.joint b ∅ f x := by
  have ea := cond_update M.joint (S := {a}) (D := ∅) (i := b) (by simp [hab.symm])
  have inner (z : ∀ j, V j) :
      cond M.joint {a} ∅ z * avg M.joint b {a} f z =
      sumAt b (fun w => cond M.joint {a} ∅ w * cond M.joint {b} {a} w * f w) z := by
    simp only [avg, sumAt, ea, Finset.mul_sum, mul_assoc]
  change sumAt a (fun z => cond M.joint {a} ∅ z * avg M.joint b {a} f z) x = _
  simp only [inner]
  rw [sumAt_comm hab]
  have outer (z : ∀ j, V j) :
      sumAt a (fun w => cond M.joint {a} ∅ w * cond M.joint {b} {a} w * f w) z =
      cond M.joint {b} ∅ z * f z := by
    simp only [sumAt, hf, ← Finset.sum_mul]
    exact congrArg (· * f z) (avg_total M.joint (notMem_singleton.mpr hab)
      (notMem_empty a) z (fun _ => obs_pos M _ _))
  exact congrArg (fun g => sumAt b g x) (funext outer)

-- Normalize the B-weighted joint law by summing out Y.
def ratio (p : (∀ j, V j) → ℝ) (t y a b : ι) (x : ∀ j, V j) : ℝ :=
  let q := avg p b ∅ (cond p {t,y} {a,b})
  q x / sumAt y q x

theorem ratio_eq (p : (∀ j, V j) → ℝ) {t y a b : ι}
    (hyt : y ≠ t) (hya : y ≠ a) (hyb : y ≠ b) (x : ∀ j, V j) :
    ratio p t y a b x =
      avg p b ∅ (cond p {t,y} {a,b}) x / avg p b ∅ (cond p {t} {a,b}) x := by
  have e := funext (sum_pair p hyt (show y ∉ ({a,b} : Finset ι) by simp [hya, hyb]))
  simp only [ratio, sumAt_avg p hyb, e]

theorem eval_shape (r : Fin 4 → ι) (hr : Function.Injective r)
    (M : Model G V) (x : ∀ j, V j) :
    (F.map r).eval M.joint x =
      avg M.joint (r 2) ∅ (ratio M.joint (r 0) (r 1) (r 2) (r 3)) x := by
  have hyb : r 1 ≠ r 3 := hr.ne (by decide)
  have chain (z : ∀ j, V j) :=
    (pair_chain M.joint (r 0) (r 1) {r 2, r 3} z (obs_pos M _ _)).symm
  simp only [F, Formula.map, image_insert, image_singleton, image_empty,
    Formula.eval_sum, Formula.eval_mul, Formula.eval_div, Formula.eval_prob, chain]
  unfold avg
  rw [← off_one]
  refine Finset.sum_congr rfl fun z _ => ?_
  let f := fun w => cond M.joint {r 3} ∅ w * cond M.joint {r 0,r 1} {r 2,r 3} w
  exact congrArg (cond M.joint {r 2} ∅ z * ·)
    (congrArg₂ (· / ·) (off_one (r 3) z f) (off_two hyb z f))

section Causal

variable (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
include dc hG

theorem observe {v i : ι} {D : Finset ι} (hvi : v ≠ i) (hv : v ∉ D) (hi : i ∉ D)
    (hs : DSep G {i} {v} D) (z : ∀ j, V j) :
    cond M.joint {v} (insert i D) z = cond M.joint {v} D z := by
  have e := dc.rule1 G hG M ∅ {v} {i} D z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hvi]) (disjoint_singleton_left.mpr hv)
    (disjoint_singleton_left.mpr hi) (by simpa using hs.symm)
  simpa only [M.doJoint_empty, Finset.singleton_union] using e

theorem exchange {i : ι} {S D : Finset ι} (hi : i ∉ S) (hd : i ∉ D)
    (hsd : Disjoint S D) (hs : DSep (under G {i}) {i} S D) (z : ∀ j, V j) :
    cond M.joint S (insert i D) z = cond (M.doJoint {i} z) S D z := by
  have e := dc.rule2 G hG M ∅ S {i} D z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (disjoint_singleton_right.mpr hi) hsd
    (disjoint_singleton_left.mpr hd) (by simpa using hs.symm)
  simpa only [M.doJoint_empty, Finset.singleton_union, empty_union] using e

theorem drop_action {i b : ι} (hib : i ≠ b)
    (hs : DSep (bar G {i}) {i} {b} ∅) (z : ∀ j, V j) :
    cond (M.doJoint {i} z) {b} ∅ z = cond M.joint {b} ∅ z := by
  have e := dc.rule3 G hG M ∅ {b} {i} ∅ z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hib.symm]) (by simp) (by simp)
    (by simpa using hs.symm)
  simpa only [M.doJoint_empty, empty_union] using e

-- The same adjustment identity applies to Y under do(T) and to (T,Y) under do(A).
theorem adjust {i b : ι} {S : Finset ι} (hib : i ≠ b) (hi : i ∉ S) (hb : b ∉ S)
    (h1 : DSep (bar G {i}) {i} {b} ∅) (h2 : DSep (under G {i}) {i} S {b})
    (x : ∀ j, V j) :
    avg M.joint b ∅ (cond M.joint S {i,b}) x = cond (M.doJoint {i} x) S ∅ x := by
  have same (u : V b) : M.doJoint {i} (update x b u) = M.doJoint {i} x := by
    apply M.doJoint_congr
    intro k hk
    obtain rfl := mem_singleton.mp hk
    exact Function.update_of_ne hib _ _
  have hp (u : V b) : 0 < marg (M.doJoint {i} x) (insert b ∅) (update x b u) := by
    rw [← same u]
    exact M.marg_doJoint_pos _ _ _
  rw [← avg_total _ hb (notMem_empty b) x hp]
  unfold avg sumAt
  refine sum_congr rfl fun u _ => ?_
  have e := exchange dc hG M hi (notMem_singleton.mpr hib) (disjoint_singleton_right.mpr hb)
    h2 (update x b u)
  simp only [LawfulSingleton.insert_empty_eq, ← same u, drop_action dc hG M hib h1, e]

theorem adjust_y {t y a : ι} (hty : t ≠ y) (hta : t ≠ a) (hya : y ≠ a)
    (h : (DSep (bar G {t}) {t} {a} ∅ ∧ DSep (under G {t}) {t} {y} {a}) ∨
         (DSep (under G {t}) {t} {y} ∅ ∧ DSep G {a} {y} {t}))
    (x : ∀ j, V j) :
    avg M.joint a ∅ (cond M.joint {y} {t,a}) x = M.effect t y x := by
  rw [M.effect_eq_cond hG]
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact adjust dc hG M hta (by simp [hty]) (by simp [hya.symm]) h1 h2 x
  · rw [← exchange dc hG M (notMem_singleton.mpr hty) (notMem_empty t) (by simp) h1]
    apply avg_const
    intro u
    rw [Finset.pair_comm t a, observe dc hG M hya (by simp [hty.symm]) (by simp [hta.symm]) h2]
    exact cond_update _ (by simp [hya.symm, hta.symm]) _ _

theorem joint_adjust_ratio {t y a b : ι} (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (h1 : DSep (bar G {a}) {a} {b} ∅) (h2 : DSep (under G {a}) {a} {t,y} {b})
    (x : ∀ j, V j) :
    ratio M.joint t y a b x = cond (M.doJoint {a} x) {y} {t} x := by
  have adj := adjust dc hG M hab (S := {t,y}) (by simp [hta.symm, hya.symm])
    (by simp [htb.symm, hyb.symm]) h1 h2
  have den : sumAt y (avg M.joint b ∅ (cond M.joint {t,y} {a,b})) x =
      cond (M.doJoint {a} x) {t} ∅ x := by
    rw [← sum_pair _ hty.symm (notMem_empty y)]
    unfold sumAt
    refine sum_congr rfl fun u _ => ?_
    rw [adj]
    have same : M.doJoint {a} (update x y u) = M.doJoint {a} x := by
      apply M.doJoint_congr
      intro k hk
      obtain rfl := mem_singleton.mp hk
      exact Function.update_of_ne hya.symm _ _
    rw [same]
  have hp : 0 < cond (M.doJoint {a} x) {t} ∅ x :=
    div_pos (M.marg_doJoint_pos _ _ _) (M.marg_doJoint_pos _ _ _)
  simp only [ratio, den, adj x, pair_chain _ t y ∅ x (M.marg_doJoint_pos _ _ _),
    LawfulSingleton.insert_empty_eq, mul_div_cancel_left₀ _ hp.ne']

theorem remove_a {t y a : ι} (hty : t ≠ y) (hta : t ≠ a) (hya : y ≠ a)
    (h3 : DSep (under (bar G {a}) {t}) {t} {y} {a})
    (h4 : DSep (bar G {t,a}) {a} {y} {t}) (x : ∀ j, V j) :
    cond (M.doJoint {a} x) {y} {t} x = M.effect t y x := by
  have cut : bar (bar G {t}) {a} = bar G {t,a} := by
    funext i
    by_cases hi : i = a <;> simp [bar, hi]
  have e2 := dc.rule2 G hG M {a} {y} {t} ∅ x x (fun _ _ => rfl)
    (by simp [hya.symm]) (by simp [hta.symm]) (by simp) (by simp [hty.symm])
    (by simp) (by simp) (by simpa using h3.symm)
  have e3 := dc.rule3 G hG M {t} {y} {a} ∅ x x (fun _ _ => rfl)
    (by simp [hty]) (by simp [hta]) (by simp) (by simp [hya])
    (by simp) (by simp) (by simpa [cut] using h4.symm)
  rw [Finset.union_empty, Finset.union_comm] at e2
  rw [e2, e3, M.effect_eq_cond hG]

theorem second_case {t y a b : ι} (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (h1 : DSep (bar G {a}) {a} {b} ∅) (h2 : DSep (under G {a}) {a} {t,y} {b})
    (h3 : DSep (under (bar G {a}) {t}) {t} {y} {a})
    (h4 : DSep (bar G {t,a}) {a} {y} {t}) (x : ∀ j, V j) :
    avg M.joint a ∅ (ratio M.joint t y a b) x = M.effect t y x := by
  apply avg_const
  intro u
  rw [joint_adjust_ratio dc hG M hty hta htb hya hyb hab h1 h2,
    remove_a dc hG M hty hta hya h3 h4]
  unfold Model.effect
  have same : M.doJoint {t} (update x a u) = M.doJoint {t} x := by
    apply M.doJoint_congr
    intro k hk
    obtain rfl := mem_singleton.mp hk
    exact Function.update_of_ne hta _ _
  rw [same]
  apply marg_congr
  intro k hk
  obtain rfl := mem_singleton.mp hk
  exact Function.update_of_ne hya _ _

end Causal

section Reductions

variable (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
include dc hG

-- If A and B are independent, replace P(b) by P(b|a).
theorem independent_weights {a b : ι} (hab : a ≠ b) (hs : DSep G {a} {b} ∅)
    {S : Finset ι} (hb : b ∉ S) (x : ∀ j, V j) :
    avg M.joint b ∅ (cond M.joint S {a,b}) x = cond M.joint S {a} x := by
  rw [← avg_total M.joint hb (notMem_singleton.mpr hab.symm) x (fun _ => obs_pos M _ _)]
  have e (z : ∀ j, V j) : cond M.joint {b} {a} z = cond M.joint {b} ∅ z :=
    observe dc hG M hab.symm (notMem_empty _) (notMem_empty _) hs z
  simp only [avg, sumAt, e, Finset.pair_comm b a]

theorem reduction_one {t y a b : ι} (hty : t ≠ y) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b) (hs : DSep G {a} {b} ∅)
    (x : ∀ j, V j) :
    ratio M.joint t y a b x = cond M.joint {y} {t,a} x := by
  rw [ratio_eq _ hty.symm hya hyb,
    independent_weights dc hG M hab hs (by simp [htb.symm, hyb.symm]),
    independent_weights dc hG M hab hs (by simp [htb.symm]),
    pair_chain _ _ _ _ _ (obs_pos M _ _), mul_div_cancel_left₀ _ (prob_pos M _ _ _).ne']

-- If Y is independent of B given T,A, pull P(y|t,a) out of the numerator.
theorem reduction_two {t y a b : ι} (hty : t ≠ y) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b) (hs : DSep G {b} {y} {t,a})
    (x : ∀ j, V j) :
    ratio M.joint t y a b x = cond M.joint {y} {t,a} x := by
  have ey (z : ∀ j, V j) : cond M.joint {y} {t,a,b} z = cond M.joint {y} {t,a} z := by
    rw [Finset.pair_comm a b, Finset.insert_comm t b]
    exact observe dc hG M hyb (by simp [hty.symm, hya])
      (by simp [htb.symm, hab.symm]) hs z
  have fixed := cond_update M.joint (S := {y}) (D := {t,a}) (i := b)
    (by simp [hyb.symm, htb.symm, hab.symm])
  have hp : 0 < avg M.joint b ∅ (cond M.joint {t} {a,b}) x := by
    exact Finset.sum_pos (fun _ _ => mul_pos (prob_pos M _ _ _) (prob_pos M _ _ _))
      ⟨x b, mem_univ _⟩
  rw [ratio_eq _ hty.symm hya hyb, div_eq_iff hp.ne', mul_comm (cond _ {y} _ x)]
  have chain (z : ∀ j, V j) := pair_chain M.joint t y {a,b} z (obs_pos M _ _)
  simp only [avg, sumAt, chain, ey, fixed, Finset.sum_mul, mul_assoc]

-- For the last reduction both the ratio and the adjustment average
-- collapse to the same B-weighted function of T,Y.
theorem reduction_three {t y a b : ι} (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hs : DSep G {t} {b} {a}) (hr : DSep G {a} {y} {t,b}) (x : ∀ j, V j) :
    avg M.joint a ∅ (ratio M.joint t y a b) x =
      avg M.joint a ∅ (cond M.joint {y} {t,a}) x := by
  have et (z : ∀ j, V j) : cond M.joint {t} {a,b} z = cond M.joint {t} {a} z := by
    rw [Finset.pair_comm a b]
    exact observe dc hG M htb (by simp [hta]) (by simp [hab.symm]) hs.symm z
  have ey (z : ∀ j, V j) : cond M.joint {y} {t,a,b} z = cond M.joint {y} {t,b} z := by
    rw [Finset.insert_comm t a]
    exact observe dc hG M hya (by simp [hty.symm, hyb]) (by simp [hta.symm, hab]) hr z
  have fixedT := cond_update M.joint (S := {t}) (D := {a}) (i := b)
    (by simp [htb.symm, hab.symm])
  have fixedY := cond_update M.joint (S := {y}) (D := {t,b}) (i := a)
    (by simp [hya.symm, hta.symm, hab])
  have rat (z : ∀ j, V j) :
      ratio M.joint t y a b z = avg M.joint b ∅ (cond M.joint {y} {t,b}) z := by
    have den : avg M.joint b ∅ (cond M.joint {t} {a,b}) z = cond M.joint {t} {a} z :=
      avg_const M b _ z _ (fun u => (et _).trans (fixedT _ u))
    rw [ratio_eq _ hty.symm hya hyb, den, div_eq_iff (prob_pos M _ _ _).ne']
    have chain (w : ∀ j, V j) := pair_chain M.joint t y {a,b} w (obs_pos M _ _)
    simp only [avg, sumAt, chain, ey, et, fixedT, Finset.sum_mul]
    refine sum_congr rfl fun u _ => ?_
    ring
  have expand (z : ∀ j, V j) :
      cond M.joint {y} {t,a} z = avg M.joint b {a} (cond M.joint {y} {t,b}) z := by
    have eb := observe dc hG M htb.symm (by simp [hab.symm]) (by simp [hta]) hs
    have ey' (w : ∀ j, V j) : cond M.joint {y} {b,t,a} w = cond M.joint {y} {t,b} w := by
      rw [Finset.insert_comm b t, Finset.pair_comm b a, ey]
    rw [← avg_total M.joint (notMem_singleton.mpr hyb.symm)
      (show b ∉ ({t,a} : Finset ι) by simp [htb.symm, hab.symm]) z (fun _ => obs_pos M _ _)]
    simp only [avg, sumAt, eb, ey']
  rw [funext rat, funext expand, avg_chain M hab _ fixedY]
  apply avg_const
  intro u
  simp only [avg, sumAt, Function.update_comm hab, fixedY,
    cond_update M.joint (S := {b}) (D := ∅) (i := a) (by simp [hab])]

end Reductions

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
  have rules := dc n card
  rw [eval_shape r hr M x]
  rcases hc with ⟨hadj, hred⟩ | ⟨h1, h2, h3, h4⟩
  · refine Eq.trans ?_ (adjust_y rules hG M hty hta hya hadj x)
    rcases hred with hs | hs | ⟨hs, hy⟩
    · rw [funext (reduction_one rules hG M hty htb hya hyb hab hs)]
    · rw [funext (reduction_two rules hG M hty htb hya hyb hab hs)]
    · exact reduction_three rules hG M hty hta htb hya hyb hab hs hy x
  · exact second_case rules hG M hty hta htb hya hyb hab h1 h2 h3 h4 x

end

end IdTheory.Discovered.Shape32

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape32.F IdTheory.Discovered.Shape32.C :=
  IdTheory.Discovered.Shape32.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape32.F IdTheory.Discovered.Shape32.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape32.sufficient

#print axioms IdTheory.Discovered.Shape32.sufficient
