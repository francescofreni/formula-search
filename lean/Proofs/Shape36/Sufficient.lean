import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape36

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a) P(y | a, b, t) (sum_{t} P(b | t) P(t | a))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 ∅) (.mul (.prob 1 {0, 2, 3}) (.sum {0} (.mul (.prob 3 {0}) (.prob 0 {2}))))))

/-- The criterion: ((({Y} ⊥ {A, B} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({Y} ⊥ {B} | {T, A} in G) ∧ ({T} ⊥ {Y} | {A} in G[under T]) ∧ ({T} ⊥ {A} | {} in G[bar T])) ∨ (({Y} ⊥ {A} | {T, B} in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({T} ⊥ {B} | {} in G[bar T])) ∨ (({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {A, B} in G[under T]) ∧ ({T} ⊥ {A, B} | {} in G[bar T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [2, 3] [0]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.or (.and (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.and (.dsep ⟨[], [0]⟩ [0] [1] [2]) (.dsep ⟨[0], []⟩ [0] [2] []))) (.or (.and (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.dsep ⟨[0], []⟩ [0] [3] []))) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.and (.dsep ⟨[], [0]⟩ [0] [1] [2, 3]) (.dsep ⟨[0], []⟩ [0] [2, 3] []))))))
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

open Function (update)

private theorem sum_single_off (t : ι) (x : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ z ∈ off {t} x, f z = ∑ u : V t, f (update x t u) := by
  simpa only [LawfulSingleton.insert_empty_eq, off_empty, sum_singleton] using
    sum_off_insert (notMem_empty t) x f

private theorem sum_marg_off (f : (∀ i, V i) → ℝ) {S D : Finset ι}
    (hd : Disjoint D S) (x : ∀ i, V i) :
    ∑ z ∈ off D x, marg f (S ∪ D) z = marg f S x := by
  induction D using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert a D ha ih =>
    obtain ⟨haS, hD⟩ := disjoint_insert_left.mp hd
    have ha' : a ∉ S ∪ D := by simp [haS, ha]
    rw [sum_off_insert ha, union_insert]
    simp only [sum_marg_insert f ha']
    exact ih hD

private theorem joint_pos (M : Model G V) (D : Finset ι) (z : ∀ i, V i) :
    0 < marg M.joint D z := by
  rw [← M.doJoint_empty z]
  exact M.marg_doJoint_pos ∅ D z

private theorem joint_sum (hG : Acyclic G) (M : Model G V) (z : ∀ i, V i) :
    ∑ w, M.joint w = 1 := by
  rw [← M.doJoint_empty z]
  exact M.sum_doJoint hG ∅ z

private theorem drop_obs (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {y : ι} {E D : Finset ι} (hyE : y ∉ E) (hyD : y ∉ D) (hed : Disjoint E D)
    (hs : DSep G {y} E D) (z : ∀ i, V i) :
    cond M.joint {y} (E ∪ D) z = cond M.joint {y} D z := by
  simpa only [M.doJoint_empty] using
    dc.rule1 G hG M ∅ {y} E D z z (fun _ _ => rfl) (by simp) (by simp) (by simp)
      (disjoint_singleton_left.mpr hyE) (disjoint_singleton_left.mpr hyD) hed
      (by simpa using hs)

/-- Adjust for a set D whose distribution is unchanged by the intervention.
For the empty set normalization supplies that equality directly. -/
private theorem adjust (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {t y : ι} {D : Finset ι} (hty : t ≠ y) (ht : t ∉ D) (hy : y ∉ D)
    (h2 : DSep (under G {t}) {t} {y} D)
    (h3 : D = ∅ ∨ DSep (bar G {t}) {t} D ∅) (x : ∀ i, V i) :
    ∑ z ∈ off D x, marg M.joint D z * cond M.joint {y} (insert t D) z =
      M.effect t y x := by
  refine Eq.trans ?_ (sum_marg_off (M.doJoint {t} x)
    (D := D) (S := {y}) (disjoint_singleton_right.mpr hy) x)
  refine sum_congr rfl fun z hz => ?_
  have he : M.doJoint {t} z = M.doJoint {t} x := by
    apply M.doJoint_congr
    intro i hi
    obtain rfl := mem_singleton.mp hi
    exact (mem_filter.mp hz).2 _ ht
  have hc : cond M.joint {y} (insert t D) z = cond (M.doJoint {t} z) {y} D z := by
    simpa only [M.doJoint_empty, empty_union, singleton_union] using
      dc.rule2 G hG M ∅ {y} {t} D z z (fun _ _ => rfl) (by simp) (by simp) (by simp)
        (disjoint_singleton.mpr hty.symm) (disjoint_singleton_left.mpr hy)
        (disjoint_singleton_left.mpr ht) (by simpa using h2.symm)
  have hm : marg (M.doJoint {t} z) D z = marg M.joint D z := by
    rcases h3 with rfl | hs
    · rw [marg_empty, marg_empty, M.sum_doJoint hG, joint_sum hG M z]
    · simpa only [empty_union, M.doJoint_empty, cond, union_empty, marg_empty,
        M.sum_doJoint hG, joint_sum hG M z, div_one] using
        dc.rule3 G hG M ∅ D {t} ∅ z z (fun _ _ => rfl) (by simp) (by simp) (by simp)
          (disjoint_singleton_right.mpr ht) (by simp) (by simp) (by simpa using hs.symm)
  rw [hc, ← hm, ← he, cond, mul_div_cancel₀ _ (M.marg_doJoint_pos {t} D z).ne']

/-- The weight assigned to a pair (a,b) after summing over the copy of t. -/
private noncomputable def weight (M : Model G V) (t a b : ι) (z : ∀ i, V i) : ℝ :=
  ∑ u : V t, marg M.joint {t, a} (update z t u) *
    cond M.joint {b} {t} (update z t u)

private theorem weight_eq (hG : Acyclic G) (M : Model G V) {t a : ι} (b : ι)
    (hta : t ≠ a) (z : ∀ i, V i) :
    cond M.joint {a} ∅ z *
      (∑ w ∈ off {t} z, cond M.joint {b} {t} w * cond M.joint {t} {a} w) =
      weight M t a b z := by
  have ha : cond M.joint {a} ∅ z = marg M.joint {a} z := by
    rw [cond, union_empty, marg_empty, joint_sum hG M z, div_one]
  rw [ha, sum_single_off, mul_sum, weight]
  refine sum_congr rfl fun u _ => ?_
  have e : marg M.joint {a} (update z t u) = marg M.joint {a} z := by
    apply marg_congr
    intro i hi
    obtain rfl := mem_singleton.mp hi
    exact Function.update_of_ne hta.symm _ _
  rw [← e, mul_comm (cond M.joint {b} {t} _), ← mul_assoc,
    cond, singleton_union, mul_div_cancel₀ _ (joint_pos M _ _).ne']

private theorem weight_swap (M : Model G V) (t a b : ι) (z : ∀ i, V i) :
    weight M t a b z = weight M t b a z := by
  unfold weight
  refine sum_congr rfl fun u _ => ?_
  simp only [cond, singleton_union, pair_comm b t, pair_comm a t, ← mul_div_assoc]
  rw [mul_comm]

private theorem weight_marg (M : Model G V) {t a b : ι}
    (hta : t ≠ a) (htb : t ≠ b) (hab : a ≠ b) (z : ∀ i, V i) :
    ∑ v : V b, weight M t a b (update z b v) = marg M.joint {a} z := by
  unfold weight
  rw [sum_comm, ← sum_marg_insert M.joint (w := t) (S := {a}) (by simp [hta]) z]
  refine sum_congr rfl fun u _ => ?_
  have e : ∀ v : V b, marg M.joint {t, a} (update (update z t u) b v) =
      marg M.joint {t, a} (update z t u) := by
    intro v
    apply marg_congr
    intro i hi
    exact Function.update_of_ne (by
      rintro rfl
      simp [htb.symm, hab.symm] at hi) _ _
  have h1 := sum_cond_one M.joint (v := b) (C := {t}) (by simp [htb.symm])
    (update z t u) (joint_pos M _ _)
  simp only [Function.update_comm htb.symm, e, ← mul_sum, h1, mul_one]

/-- Given A independent of B conditional on T, the weight is their joint margin. -/
private theorem weight_joint (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {t a b : ι} (hta : t ≠ a) (htb : t ≠ b) (hab : a ≠ b)
    (hs : DSep G {a} {b} {t}) (z : ∀ i, V i) :
    weight M t a b z = marg M.joint {a, b} z := by
  rw [weight, ← sum_marg_insert M.joint (w := t) (S := {a, b}) (by simp [hta, htb]) z]
  refine sum_congr rfl fun u _ => ?_
  have hc := drop_obs dc hG M (by simp [hab.symm]) (by simp [htb.symm])
    (by simp [hta.symm]) hs.symm (update z t u)
  rw [singleton_union, pair_comm a t] at hc
  rw [← hc, cond, singleton_union, mul_div_cancel₀ _ (joint_pos M _ _).ne',
    insert_comm b t, pair_comm b a]

/-- Sum out one variable that no longer occurs in the outcome conditional. -/
private theorem remove_one (M : Model G V) {v y : ι} {S D : Finset ι}
    {p : (∀ i, V i) → ℝ}
    (hp : ∀ z, ∑ u : V v, p (update z v u) = marg M.joint S z)
    (hS : v ∉ S) (hy : y ≠ v) (hD : v ∉ D) (x : ∀ i, V i) :
    ∑ z ∈ off (insert v S) x, p z * cond M.joint {y} D z =
      ∑ z ∈ off S x, marg M.joint S z * cond M.joint {y} D z := by
  rw [sum_off_insert hS]
  refine sum_congr rfl fun z _ => ?_
  rw [← hp z, sum_mul]
  refine sum_congr rfl fun u _ => ?_
  congr 1
  apply cond_congr
  intro i hi
  exact Function.update_of_ne (by
    rintro rfl
    simp [hy.symm, hD] at hi) _ _

private theorem no_covariates (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {t y a b : ι} (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (h1 : DSep G {y} {a, b} {t}) (h2 : DSep (under G {t}) {t} {y} ∅)
    (x : ∀ i, V i) :
    ∑ z ∈ off {a, b} x, weight M t a b z * cond M.joint {y} {t, a, b} z =
      M.effect t y x := by
  have he := drop_obs dc hG M (by simp [hya, hyb]) (by simp [hty.symm])
    (by simp [hta, htb]) h1
  rw [union_singleton] at he
  simp only [he]
  rw [pair_comm a b, remove_one M (weight_marg M hta htb hab)
    (by simp [hab.symm]) hyb (by simp [htb.symm])]
  have hp := sum_marg_insert M.joint (notMem_empty a)
  rw [LawfulSingleton.insert_empty_eq] at hp
  have er := remove_one M (D := {t}) hp (notMem_empty a) hya (by simp [hta.symm]) x
  have adj := adjust dc hG M hty (notMem_empty t) (notMem_empty y) h2 (.inl rfl) x
  rw [LawfulSingleton.insert_empty_eq] at er adj
  exact er.trans adj

private theorem one_covariate (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {t y a b : ι} (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (h1 : DSep G {y} {b} {t, a}) (h2 : DSep (under G {t}) {t} {y} {a})
    (h3 : DSep (bar G {t}) {t} {a} ∅) (x : ∀ i, V i) :
    ∑ z ∈ off {a, b} x, weight M t a b z * cond M.joint {y} {t, a, b} z =
      M.effect t y x := by
  have he := drop_obs dc hG M (by simp [hyb]) (by simp [hty.symm, hya])
    (by simp [htb.symm, hab.symm]) h1
  rw [singleton_union, insert_comm b t, pair_comm b a] at he
  simp only [he]
  rw [pair_comm a b, remove_one M (weight_marg M hta htb hab)
    (by simp [hab.symm]) hyb (by simp [htb.symm, hab.symm])]
  exact adjust dc hG M hty (by simp [hta]) (by simp [hya]) h2 (.inr h3) x

private theorem eval_weight (hG : Acyclic G) (M : Model G V)
    (r : Fin 4 → ι) (hta : r 0 ≠ r 2) (x : ∀ i, V i) :
    (F.map r).eval M.joint x =
      ∑ z ∈ off {r 2, r 3} x, weight M (r 0) (r 2) (r 3) z *
        cond M.joint {r 1} {r 0, r 2, r 3} z := by
  simp only [F, Formula.map, image_empty, image_insert, image_singleton,
    Formula.eval_sum, Formula.eval_mul, Formula.eval_prob]
  refine sum_congr rfl fun z _ => ?_
  rw [← weight_eq hG M (r 3) hta z, mul_assoc, mul_comm (cond M.joint {r 1} _ _)]
  rfl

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
  rw [eval_weight hG M r hta x]
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact no_covariates rules hG M hty hta htb hya hyb hab h1 h2 x
  · exact one_covariate rules hG M hty hta htb hya hyb hab h1 h2 h3 x
  · simp only [weight_swap M (r 0) (r 2) (r 3), pair_comm (r 2) (r 3)]
    exact one_covariate rules hG M hty htb hta hyb hya hab.symm h1 h2 h3 x
  · simp only [weight_joint rules hG M hta htb hab h1]
    exact adjust rules hG M hty (by simp [hta, htb]) (by simp [hya, hyb]) h2 (.inr h3) x

end IdTheory.Discovered.Shape36

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape36.F IdTheory.Discovered.Shape36.C :=
  IdTheory.Discovered.Shape36.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape36.F IdTheory.Discovered.Shape36.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape36.sufficient

#print axioms IdTheory.Discovered.Shape36.sufficient
