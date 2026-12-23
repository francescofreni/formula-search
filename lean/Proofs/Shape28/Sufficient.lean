import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape28

open IdTheory Finset

/-- The shape: (sum_{a} P(a | t) ((sum_{b} P(b) P(t | a, b) P(y | a, b, t))) / ((sum_{b, y} P(b) P(t | a, b) P(y | a, b, t)))). -/
def F : Formula (Fin 4) := (.sum {2} (.mul (.prob 2 {0}) (.div (.sum {3} (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2, 3})))) (.sum {1, 3} (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2, 3})))))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {B} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({Y} ⊥ {B} | {A, T} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {T, Y} | {B} in G)) ∨ (({T} ⊥ {B} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({T} ⊥ {B} | {A} in G) ∧ ({Y} ⊥ {A} | {B, T} in G)) ∨ (({A} ⊥ {B} | {} in G[bar A]) ∧ ({A} ⊥ {T, Y} | {B} in G[under A]) ∧ ({T} ⊥ {Y} | {A} in G[bar A; under T]) ∧ ({A} ⊥ {Y} | {T} in G[bar A,T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [3] [])) (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [1] [3] [2, 0])) (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [0, 1] [3])) (.or (.and (.dsep ⟨[0], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.and (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])))) (.and (.dsep ⟨[2], []⟩ [2] [3] []) (.and (.dsep ⟨[], [2]⟩ [2] [0, 1] [3]) (.and (.dsep ⟨[2], [0]⟩ [0] [1] [2]) (.dsep ⟨[2, 0], []⟩ [2] [1] [0]))))))))
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

/-- Evaluate the intervention and the conditional at the same assignment. -/
private noncomputable def p (X S D : Finset ι) (z : ∀ j, V j) : ℝ :=
  cond (M.doJoint X z) S D z

private theorem p_obs (S D : Finset ι) (z : ∀ j, V j) :
    p M ∅ S D z = cond M.joint S D z := by
  rw [p, M.doJoint_empty]

private theorem p_pos (X S D : Finset ι) (z : ∀ j, V j) :
    0 < p M X S D z :=
  div_pos (M.marg_doJoint_pos _ _ _) (M.marg_doJoint_pos _ _ _)

private theorem p_update {X S D : Finset ι} {w : ι}
    (hw : w ∉ X) (hs : w ∉ S) (hd : w ∉ D) (z : ∀ j, V j) (u : V w) :
    p M X S D (Function.update z w u) = p M X S D z := by
  unfold p
  rw [M.doJoint_congr X (x0' := z) (fun i hi =>
    Function.update_of_ne (by rintro rfl; exact hw hi) _ _)]
  apply cond_congr
  intro i hi
  exact Function.update_of_ne (by rintro rfl; exact (mem_union.not.2 (not_or.mpr ⟨hs, hd⟩)) hi) _ _

private theorem p_sum {X D : Finset ι} {v : ι} (hx : v ∉ X) (hd : v ∉ D)
    (z : ∀ j, V j) :
    ∑ u : V v, p M X {v} D (Function.update z v u) = 1 := by
  have e : ∀ u, M.doJoint X (Function.update z v u) = M.doJoint X z := fun _ =>
    M.doJoint_congr X fun i hi => Function.update_of_ne (by rintro rfl; exact hx hi) _ _
  simp only [p, e]
  exact sum_cond_one _ hd z (M.marg_doJoint_pos _ _ _)

private theorem chain (X : Finset ι) (t y : ι) (D : Finset ι) (z : ∀ j, V j) :
    p M X {t} D z * p M X {y} (insert t D) z = p M X {t,y} D z := by
  unfold p
  rw [cond_mul_cond _ _ _ _ _ (M.marg_doJoint_pos _ _ _).ne']
  simp only [cond, insert_union, singleton_union, Finset.insert_comm y t]

/-- Total probability for a set of outcomes, with the intervention held fixed. -/
private theorem total {X S D : Finset ι} {w : ι}
    (hx : w ∉ X) (hs : w ∉ S) (hd : w ∉ D) (z : ∀ j, V j) :
    ∑ u : V w, p M X {w} D (Function.update z w u) *
      p M X S (insert w D) (Function.update z w u) = p M X S D z := by
  have e : ∀ u, M.doJoint X (Function.update z w u) = M.doJoint X z := fun _ =>
    M.doJoint_congr X fun i hi => Function.update_of_ne (by rintro rfl; exact hx hi) _ _
  have d : ∀ u, marg (M.doJoint X z) D (Function.update z w u) =
      marg (M.doJoint X z) D z := fun _ =>
    marg_congr _ D fun i hi => Function.update_of_ne (by rintro rfl; exact hd hi) _ _
  have h : w ∉ S ∪ D := by simp [hs, hd]
  unfold p cond
  rw [← sum_marg_insert (M.doJoint X z) h z, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hp := M.marg_doJoint_pos X (insert w D) (Function.update z w u)
  rw [e] at hp
  rw [e, d, singleton_union, union_insert, div_mul_div_comm,
    mul_comm (marg (M.doJoint X z) D z), mul_div_mul_left _ _ hp.ne']

private noncomputable def numerator (t y a b : ι) (z : ∀ j, V j) : ℝ :=
  ∑ u : V b, p M ∅ {b} ∅ (Function.update z b u) *
    p M ∅ {t,y} {a,b} (Function.update z b u)

private noncomputable def ratio (t y a b : ι) (z : ∀ j, V j) : ℝ :=
  numerator M t y a b z / ∑ u : V y, numerator M t y a b (Function.update z y u)

private noncomputable def mixture (t y a b : ι) (z : ∀ j, V j) : ℝ :=
  ∑ u : V a, p M ∅ {a} {t} (Function.update z a u) *
    ratio M t y a b (Function.update z a u)

private theorem sum_single (v : ι) (z : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ w ∈ off {v} z, f w = ∑ u : V v, f (Function.update z v u) := by
  simpa only [LawfulSingleton.insert_empty_eq, off_empty, Finset.sum_singleton] using
    sum_off_insert (notMem_empty v) z f

private theorem sum_pair {y b : ι} (h : y ≠ b) (z : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ w ∈ off {y,b} z, f w =
      ∑ v : V y, ∑ u : V b, f (Function.update (Function.update z y v) b u) := by
  rw [show ({y,b} : Finset ι) = insert b {y} by ext; simp [or_comm],
    sum_off_insert (by simp [h.symm]), sum_single]

private theorem eval_shape (r : Fin 4 → ι) (hyb : r 1 ≠ r 3) (x : ∀ j, V j) :
    (F.map r).eval M.joint x = mixture M (r 0) (r 1) (r 2) (r 3) x := by
  simp only [F, Formula.map, image_insert, image_singleton, image_empty,
    Formula.eval_sum, Formula.eval_div, Formula.eval_mul, Formula.eval_prob, ← p_obs, chain]
  unfold mixture ratio numerator
  simp only [← off.eq_def, sum_pair hyb, sum_single]

variable {t y a b : ι}

/-- Any positive multiplier independent of the outcome cancels on normalization. -/
private theorem normalize {X D : Finset ι} (hx : y ∉ X) (hd : y ∉ D)
    (k : (∀ j, V j) → ℝ) (hk : ∀ z, 0 < k z)
    (he : ∀ z u, k (Function.update z y u) = k z)
    (hn : ∀ z, numerator M t y a b z = k z * p M X {y} D z)
    (z : ∀ j, V j) :
    ratio M t y a b z = p M X {y} D z := by
  unfold ratio
  simp only [hn, he, ← Finset.mul_sum, p_sum M hx hd, mul_one]
  rw [mul_comm, mul_div_cancel_right₀ _ (hk z).ne']

private theorem normalize_joint {X D : Finset ι} (hx : y ∉ X) (hd : y ∉ D)
    (hyt : y ≠ t) (hn : ∀ z, numerator M t y a b z = p M X {t,y} D z)
    (z : ∀ j, V j) :
    ratio M t y a b z = p M X {y} (insert t D) z := by
  apply normalize M hx (by simp [hyt, hd]) (p M X {t} D) (p_pos M _ _ _)
    (p_update M hx (by simp [hyt]) hd) _ z
  intro w
  rw [chain, hn]

/-- If the ratio is already the effect for every value of A, average it over A. -/
private theorem average_constant (hat : a ≠ t) (hay : a ≠ y)
    (h : ∀ z, ratio M t y a b z = p M {t} {y} ∅ z)
    (x : ∀ j, V j) : mixture M t y a b x = p M {t} {y} ∅ x := by
  have e := p_update M (X := {t}) (S := {y}) (D := ∅) (w := a)
    (by simp [hat]) (by simp [hay]) (by simp) x
  simp only [mixture, h, e, ← Finset.sum_mul,
    p_sum M (v := a) (X := ∅) (D := {t}) (by simp) (by simp [hat]), one_mul]

private theorem average_conditional (hat : a ≠ t) (hay : a ≠ y)
    (h : ∀ z, ratio M t y a b z = p M ∅ {y} {t,a} z)
    (x : ∀ j, V j) : mixture M t y a b x = p M ∅ {y} {t} x := by
  have e : ({t,a} : Finset ι) = insert a {t} := by ext; simp [or_comm]
  simp only [mixture, h, e]
  exact total M (by simp) (by simp [hay]) (by simp [hat]) x

section Rules
variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private theorem observe {S D : Finset ι} {w : ι}
    (hS : w ∉ S) (hD : w ∉ D) (hsd : Disjoint S D) (h : DSep G S {w} D)
    (z : ∀ j, V j) :
    p M ∅ S (insert w D) z = p M ∅ S D z := by
  simpa only [p, singleton_union] using
    dc.rule1 G hG M ∅ S {w} D z z (fun _ _ => rfl) (by simp) (by simp) (by simp)
      (disjoint_singleton_right.mpr hS) hsd (disjoint_singleton_left.mpr hD) (by simpa using h)

private theorem exchange {S D : Finset ι} {w : ι}
    (hS : w ∉ S) (hD : w ∉ D) (hsd : Disjoint S D) (h : DSep (under G {w}) {w} S D)
    (z : ∀ j, V j) :
    p M ∅ S (insert w D) z = p M {w} S D z := by
  simpa only [p, singleton_union, empty_union] using
    dc.rule2 G hG M ∅ S {w} D z z (fun _ _ => rfl) (by simp) (by simp) (by simp)
      (disjoint_singleton_right.mpr hS) hsd (disjoint_singleton_left.mpr hD) (by simpa using h.symm)

private theorem drop_action {X : Finset ι} {w v : ι}
    (hw : w ∉ X) (hv : v ∉ X) (hwv : w ≠ v)
    (h : DSep (bar G (insert w X)) {w} {v} X) (z : ∀ j, V j) :
    p M (insert w X) {v} ∅ z = p M X {v} ∅ z := by
  have e : bar (bar G X) {w} = bar G (insert w X) := by
    funext i
    by_cases hi : i = w <;> simp [bar, hi]
  simpa only [p, union_singleton] using
    dc.rule3 G hG M X {v} {w} ∅ z z (fun _ _ => rfl)
      (disjoint_singleton_right.mpr hv) (disjoint_singleton_right.mpr hw) (by simp)
      (by simp [hwv.symm]) (by simp) (by simp) (by simpa [e] using h.symm)

private theorem no_confounding (hty : t ≠ y) (h : DSep (under G {t}) {t} {y} ∅)
    (z : ∀ j, V j) : p M ∅ {y} {t} z = p M {t} {y} ∅ z :=
  exchange M dc hG (by simp [hty]) (by simp) (by simp) h z

/-- With no other observations, T can also be exchanged after acting on A. -/
private theorem after_action (hty : t ≠ y) (hta : t ≠ a) (hya : y ≠ a)
    (h1 : DSep (under (bar G {a}) {t}) {t} {y} {a})
    (h2 : DSep (bar G {a,t}) {a} {y} {t})
    (z : ∀ j, V j) : p M {a} {y} {t} z = p M {t} {y} ∅ z := by
  refine Eq.trans ?_ (drop_action M dc hG (by simp [hta.symm]) (by simp [hty.symm])
    hya.symm h2 z)
  have e : ({a} : Finset ι) ∪ {t} = {a,t} := singleton_union _ _
  simpa only [p, e, union_empty] using
    dc.rule2 G hG M {a} {y} {t} ∅ z z (fun _ _ => rfl)
      (by simp [hya.symm]) (by simp [hta.symm]) (by simp) (by simp [hty.symm])
      (by simp) (by simp) (by simpa using h1.symm)

/-- Adjustment for B, also used when the outcome is the pair of T and Y. -/
private theorem adjust {w : ι} {S : Finset ι} (hwb : w ≠ b) (hw : w ∉ S) (hb : b ∉ S)
    (h1 : DSep (bar G {w}) {w} {b} ∅) (h2 : DSep (under G {w}) {w} S {b})
    (z : ∀ j, V j) :
    ∑ u : V b, p M ∅ {b} ∅ (Function.update z b u) *
      p M ∅ S {w,b} (Function.update z b u) = p M {w} S ∅ z := by
  have hB : ∀ x, p M {w} {b} ∅ x = p M ∅ {b} ∅ x :=
    drop_action M dc hG (X := ∅) (by simp) (by simp) hwb h1
  have hS := exchange M dc hG hw (by simp [hwb]) (disjoint_singleton_right.mpr hb) h2
  simpa only [hB, hS, LawfulSingleton.insert_empty_eq] using
    total M (X := {w}) (D := ∅) (by simp [hwb.symm]) hb (by simp) z

/-- Case 1. The B weights can be conditioned on A. -/
private theorem independent_ab (hty : t ≠ y) (htb : t ≠ b) (hyb : y ≠ b)
    (hya : y ≠ a) (hab : a ≠ b) (h : DSep G {a} {b} ∅)
    (z : ∀ j, V j) : ratio M t y a b z = p M ∅ {y} {t,a} z := by
  refine normalize_joint M (D := {a}) (by simp) (by simp [hya]) hty.symm ?_ z
  have e : ∀ x, p M ∅ {b} {a} x = p M ∅ {b} ∅ x :=
    observe M dc hG (w := a) (S := {b}) (D := ∅) (by simp [hab]) (by simp) (by simp) h.symm
  have eq : insert b ({a} : Finset ι) = {a,b} := by ext; simp [or_comm]
  intro x
  simpa only [e, eq, numerator] using
    total M (X := ∅) (S := {t,y}) (D := {a}) (w := b)
      (by simp) (by simp [htb.symm, hyb.symm]) (by simp [hab.symm]) x

/-- Case 2. The outcome conditional is constant across values of B. -/
private theorem independent_yb (hty : t ≠ y) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b) (h : DSep G {y} {b} {a,t})
    (z : ∀ j, V j) : ratio M t y a b z = p M ∅ {y} {t,a} z := by
  have e : ∀ x, p M ∅ {y} {t,a,b} x = p M ∅ {y} {t,a} x := by
    have e1 : insert b ({t,a} : Finset ι) = {t,a,b} := by
      ext; simp [or_left_comm, or_comm]
    have e2 : ({a,t} : Finset ι) = {t,a} := by ext; simp [or_comm]
    simpa only [e1, e2] using observe M dc hG (by simp [hyb.symm])
      (by simp [hab.symm, htb.symm]) (by simp [hya, hty.symm]) h
  let k := fun x : ∀ j, V j =>
    ∑ u : V b, p M ∅ {b} ∅ (Function.update x b u) *
      p M ∅ {t} {a,b} (Function.update x b u)
  refine normalize M (by simp) (by simp [hty.symm, hya]) k ?_ ?_ ?_ z
  · intro x
    exact Finset.sum_pos' (fun _ _ => (mul_pos (p_pos M _ _ _ _) (p_pos M _ _ _ _)).le)
      ⟨x b, mem_univ _, mul_pos (p_pos M _ _ _ _) (p_pos M _ _ _ _)⟩
  · intro x v
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Function.update_comm hyb,
      p_update M (X := ∅) (S := {b}) (D := ∅) (w := y)
        (by simp) (by simp [hyb]) (by simp),
      p_update M (X := ∅) (S := {t}) (D := {a,b}) (w := y)
        (by simp) (by simp [hty.symm]) (by simp [hya, hyb])]
  · intro x
    unfold numerator k
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← chain, e, p_update M (X := ∅) (S := {y}) (D := {t,a}) (w := b)
      (by simp) (by simp [hyb.symm]) (by simp [htb.symm, hab.symm]), mul_assoc]

/-- Case 3. Conditioning on A has no effect on the joint law given B. -/
private theorem independent_pair (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b) (h : DSep G {a} {t,y} {b})
    (z : ∀ j, V j) : ratio M t y a b z = p M ∅ {y} {t} z := by
  refine normalize_joint M (D := ∅) (by simp) (by simp) hty.symm ?_ z
  have e := observe M dc hG (by simp [hta.symm, hya.symm]) (by simp [hab])
    (disjoint_singleton_right.mpr (by simp [htb.symm, hyb.symm])) h.symm
  intro x
  simpa only [numerator, e, LawfulSingleton.insert_empty_eq] using
    total M (X := ∅) (S := {t,y}) (D := ∅) (w := b)
      (by simp) (by simp [htb.symm, hyb.symm]) (by simp) x

/-- Case 4. The numerator is the B-adjusted effect times P(t | a). -/
private theorem adjusted_effect (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (h1 : DSep (bar G {t}) {t} {b} ∅) (h2 : DSep (under G {t}) {t} {y} {b})
    (h3 : DSep G {t} {b} {a}) (h4 : DSep G {y} {a} {b,t})
    (z : ∀ j, V j) : ratio M t y a b z = p M {t} {y} ∅ z := by
  have et : ∀ x, p M ∅ {t} {a,b} x = p M ∅ {t} {a} x := by
    have e : insert b ({a} : Finset ι) = {a,b} := by ext; simp [or_comm]
    simpa only [e] using observe M dc hG (by simp [htb.symm])
      (by simp [hab.symm]) (by simp [hta]) h3
  have ey : ∀ x, p M ∅ {y} {t,a,b} x = p M ∅ {y} {t,b} x := by
    have e : ({b,t} : Finset ι) = {t,b} := by ext; simp [or_comm]
    simpa only [e, Finset.insert_comm a t] using observe M dc hG (by simp [hya.symm])
      (by simp [hab, hta.symm]) (by simp [hyb, hty.symm]) h4
  refine normalize M (by simp [hty.symm]) (by simp) (p M ∅ {t} {a}) (p_pos M _ _ _)
    (p_update M (by simp) (by simp [hty.symm]) (by simp [hya])) ?_ z
  intro x
  unfold numerator
  rw [← adjust M dc hG htb (by simp [hty]) (by simp [hyb.symm]) h1 h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← chain, et, ey, p_update M (X := ∅) (S := {t}) (D := {a}) (w := b)
    (by simp) (by simp [htb.symm]) (by simp [hab.symm]), mul_left_comm]

/-- Case 5. Adjust for B to identify the joint under intervention on A,
then normalize and exchange the observation of T for an action. -/
private theorem adjusted_pair (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (h1 : DSep (bar G {a}) {a} {b} ∅) (h2 : DSep (under G {a}) {a} {t,y} {b})
    (h3 : DSep (under (bar G {a}) {t}) {t} {y} {a})
    (h4 : DSep (bar G {a,t}) {a} {y} {t})
    (z : ∀ j, V j) : ratio M t y a b z = p M {t} {y} ∅ z := by
  have hn : ∀ x, numerator M t y a b x = p M {a} {t,y} ∅ x :=
    adjust M dc hG hab (by simp [hta.symm, hya.symm]) (by simp [htb.symm, hyb.symm]) h1 h2
  exact (normalize_joint M (by simp [hya]) (by simp) hty.symm hn z).trans
    (after_action M dc hG hty hta hya h3 h4 z)

end Rules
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
  have rules := dc n card
  rw [eval_shape M r hyb, M.effect_eq_cond hG]
  change mixture M (r 0) (r 1) (r 2) (r 3) x = p M {r 0} {r 1} ∅ x
  rcases hc with ⟨h, hi⟩ | ⟨h, hi⟩ | ⟨h, hi⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact (average_conditional M hta.symm hya.symm
      (independent_ab M rules hG hty htb hyb hya hab hi) x).trans
        (no_confounding M rules hG hty h x)
  · exact (average_conditional M hta.symm hya.symm
      (independent_yb M rules hG hty htb hya hyb hab hi) x).trans
        (no_confounding M rules hG hty h x)
  · exact average_constant M hta.symm hya.symm (fun z =>
      (independent_pair M rules hG hty hta htb hya hyb hab hi z).trans
        (no_confounding M rules hG hty h z)) x
  · exact average_constant M hta.symm hya.symm
      (adjusted_effect M rules hG hty hta htb hya hyb hab h1 h2 h3 h4) x
  · exact average_constant M hta.symm hya.symm
      (adjusted_pair M rules hG hty hta htb hya hyb hab h1 h2 h3 h4) x

end IdTheory.Discovered.Shape28

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape28.F IdTheory.Discovered.Shape28.C :=
  IdTheory.Discovered.Shape28.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape28.F IdTheory.Discovered.Shape28.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape28.sufficient

#print axioms IdTheory.Discovered.Shape28.sufficient
