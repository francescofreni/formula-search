import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape39

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(y | a, b, t) (sum_{t} P(b | t) P(t | a))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 1 {0, 2, 3}) (.sum {0} (.mul (.prob 3 {0}) (.prob 0 {2}))))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ ({Y} ⊥ {B} | {T, A} in G)) ∨ (({T} ⊥ {B} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ (({T} ⊥ {A} | {} in G) ∨ ({T} ⊥ {B} | {} in G)) ∧ (({Y} ⊥ {A} | {T, B} in G) ∨ ({A} ⊥ {B} | {T} in G)))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [1] [3] [0, 2])) (.and (.dsep ⟨[0], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.and (.or (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [0] [3] [])) (.or (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.dsep ⟨[], []⟩ [2] [3] [0]))))))
section

open Function

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) {t y a b : ι}

private theorem sum_single (i : ι) (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off {i} x, f z = ∑ u : V i, f (update x i u) := by
  simpa only [LawfulSingleton.insert_empty_eq, off_empty, sum_singleton] using
    (sum_off_insert (notMem_empty i) x f)

private theorem ignore_update {i : ι} {S D : Finset ι} (hi : i ∉ S ∪ D)
    (x : ∀ j, V j) (u : V i) :
    cond M.joint S D (update x i u) = cond M.joint S D x := by
  exact cond_congr _ _ _ fun j hj =>
    update_of_ne (by rintro rfl; exact hi hj) _ _

private theorem obs_pos (D : Finset ι) (x : ∀ j, V j) : 0 < marg M.joint D x := by
  simpa only [M.doJoint_empty] using M.marg_doJoint_pos ∅ D x

private theorem obs_one {v : ι} {D : Finset ι} (hv : v ∉ D) (x : ∀ j, V j) :
    ∑ u : V v, cond M.joint {v} D (update x v u) = 1 :=
  sum_cond_one M.joint hv x (obs_pos M D x)

private theorem obs_total {v w : ι} {D : Finset ι} (hw : w ∉ D) (hvw : v ≠ w)
    (x : ∀ j, V j) :
    cond M.joint {v} D x = ∑ u : V w, cond M.joint {w} D (update x w u) *
      cond M.joint {v} (insert w D) (update x w u) :=
  cond_total M.joint hw hvw x fun _ => obs_pos M _ _

/-- The inner sum, with a fresh value of the treatment in both factors. -/
private noncomputable def mix (t a b : ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off {t} x, cond M.joint {b} {t} z * cond M.joint {t} {a} z

private noncomputable def value (t y a b : ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off {a, b} x, cond M.joint {a} {t} z *
    (cond M.joint {y} {t, a, b} z * mix M t a b z)

private theorem mix_one (hta : t ≠ a) (htb : t ≠ b) (hab : a ≠ b)
    (x : ∀ j, V j) :
    ∑ v : V b, mix M t a b (update x b v) = 1 := by
  simp only [mix, sum_single, update_comm htb.symm]
  rw [Finset.sum_comm, ← obs_one M (v := t) (D := {a}) (by simp [hta]) x]
  refine Finset.sum_congr rfl fun u _ => ?_
  have e := ignore_update M (i := b) (S := {t}) (D := {a})
    (by simp [htb.symm, hab.symm]) (update x t u)
  simp only [e, ← Finset.sum_mul,
    obs_one M (v := b) (D := {t}) (by simp [htb.symm]), one_mul]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private theorem drop_obs {v w : ι} {D : Finset ι}
    (hvw : v ≠ w) (hv : v ∉ D) (hw : w ∉ D) (hs : DSep G {v} {w} D)
    (x : ∀ j, V j) :
    cond M.joint {v} (insert w D) x = cond M.joint {v} D x := by
  have e := dc.rule1 G hG M ∅ {v} {w} D x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hvw])
    (disjoint_singleton_left.mpr hv) (disjoint_singleton_left.mpr hw)
    (by simpa only [bar_empty, empty_union] using hs)
  simpa only [M.doJoint_empty, ← Finset.insert_eq] using e

private theorem exchange {D : Finset ι}
    (hty : t ≠ y) (hy : y ∉ D) (ht : t ∉ D)
    (hs : DSep (under G {t}) {t} {y} D) (x : ∀ j, V j) :
    cond (M.doJoint {t} x) {y} D x = cond M.joint {y} (insert t D) x := by
  have e := dc.rule2 G hG M ∅ {y} {t} D x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hty.symm])
    (disjoint_singleton_left.mpr hy) (disjoint_singleton_left.mpr ht)
    (by simpa only [bar_empty, empty_union] using hs.symm)
  simpa only [M.doJoint_empty, empty_union, ← Finset.insert_eq] using e.symm

private theorem mix_marginal (hta : t ≠ a) (htb : t ≠ b)
    (h : DSep G {t} {a} ∅ ∨ DSep G {t} {b} ∅) (x : ∀ j, V j) :
    mix M t a b x = cond M.joint {b} ∅ x := by
  rw [mix, sum_single]
  rcases h with ha | hb
  · have e := drop_obs M dc hG hta (notMem_empty _) (notMem_empty _) ha
    rw [obs_total M (notMem_empty t) htb.symm x]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [LawfulSingleton.insert_empty_eq] at e ⊢
    rw [e, mul_comm]
  · have e := drop_obs M dc hG htb.symm (notMem_empty _) (notMem_empty _) hb.symm
    simp only [LawfulSingleton.insert_empty_eq] at e
    have eb := ignore_update M (i := t) (S := {b}) (D := ∅) (by simp [htb]) x
    simp only [e, eb, ← Finset.mul_sum, obs_one M (v := t) (D := {a}) (by simp [hta]),
      mul_one]

/-- In the first case the outcome factor is constant as B varies. -/
private theorem direct_case
    (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hs : DSep (under G {t}) {t} {y} ∅) (hi : DSep G {y} {b} {t, a})
    (x : ∀ j, V j) : value M t y a b x = M.effect t y x := by
  have drop := drop_obs M dc hG hyb (by simp [hty.symm, hya])
    (by simp [htb.symm, hab.symm]) hi
  rw [Finset.insert_comm b t, Finset.pair_comm b a] at drop
  have order : off {a, b} x = off {b, a} x := by rw [Finset.pair_comm a b]
  rw [value, order, sum_off_insert (show b ∉ ({a} : Finset ι) by simp [hab.symm]),
    sum_single, M.effect_eq_cond hG, exchange M dc hG hty (notMem_empty y)
      (notMem_empty t) hs, LawfulSingleton.insert_empty_eq,
    obs_total M (show a ∉ ({t} : Finset ι) by simp [hta.symm]) hya x,
    Finset.pair_comm a t]
  refine Finset.sum_congr rfl fun u _ => ?_
  have ea := ignore_update M (i := b) (S := {a}) (D := {t})
    (by simp [hab.symm, htb.symm]) (update x a u)
  have ey := ignore_update M (i := b) (S := {y}) (D := {t, a})
    (by simp [hyb.symm, htb.symm, hab.symm]) (update x a u)
  simp only [drop, ea, ey, ← Finset.mul_sum, mix_one M hta htb hab, mul_one]

/-- Both conditional independence alternatives give the same average over A. -/
private theorem average_outcome
    (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (h : DSep G {y} {a} {t, b} ∨ DSep G {a} {b} {t}) (x : ∀ j, V j) :
    (∑ u : V a, cond M.joint {a} {t} (update x a u) *
      cond M.joint {y} {t, a, b} (update x a u)) = cond M.joint {y} {t, b} x := by
  rcases h with hy | ha
  · have drop := drop_obs M dc hG hya (by simp [hty.symm, hyb])
      (by simp [hta.symm, hab]) hy
    rw [Finset.insert_comm a t] at drop
    have ey := ignore_update M (i := a) (S := {y}) (D := {t, b})
      (by simp [hya.symm, hta.symm, hab]) x
    simp only [drop, ey, ← Finset.sum_mul,
      obs_one M (v := a) (D := {t}) (by simp [hta.symm]), one_mul]
  · have drop := drop_obs M dc hG hab (by simp [hta.symm]) (by simp [htb.symm]) ha
    rw [Finset.pair_comm b t] at drop
    rw [obs_total M (show a ∉ ({t, b} : Finset ι) by simp [hta.symm, hab]) hya x,
      Finset.insert_comm a t]
    simp only [drop]

/-- The two mutilated-graph separations yield adjustment over B. -/
private theorem adjust
    (hty : t ≠ y) (htb : t ≠ b) (hyb : y ≠ b)
    (hb : DSep (bar G {t}) {t} {b} ∅) (hy : DSep (under G {t}) {t} {y} {b})
    (x : ∀ j, V j) :
    M.effect t y x = ∑ v : V b, cond M.joint {b} ∅ (update x b v) *
      cond M.joint {y} {t, b} (update x b v) := by
  have same (v : V b) : M.doJoint {t} (update x b v) = M.doJoint {t} x := by
    apply M.doJoint_congr
    intro i hi
    obtain rfl := mem_singleton.mp hi
    exact update_of_ne htb _ _
  rw [M.effect_eq_cond hG, cond_total (M.doJoint {t} x) (notMem_empty b) hyb x
    (fun v => by rw [← same v]; exact M.marg_doJoint_pos _ _ _)]
  refine Finset.sum_congr rfl fun v _ => ?_
  let z := update x b v
  have e := dc.rule3 G hG M ∅ {b} {t} ∅ z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [htb.symm]) (by simp) (by simp)
    (by simpa using hb.symm)
  simp only [empty_union, M.doJoint_empty] at e
  rw [← same v, LawfulSingleton.insert_empty_eq, e,
    exchange M dc hG hty (by simp [hyb]) (by simp [htb]) hy]

private theorem adjustment_case
    (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hb : DSep (bar G {t}) {t} {b} ∅) (hy : DSep (under G {t}) {t} {y} {b})
    (hm : DSep G {t} {a} ∅ ∨ DSep G {t} {b} ∅)
    (hc : DSep G {y} {a} {t, b} ∨ DSep G {a} {b} {t}) (x : ∀ j, V j) :
    value M t y a b x = M.effect t y x := by
  rw [value, sum_off_insert (show a ∉ ({b} : Finset ι) by simp [hab]),
    sum_single, adjust M dc hG hty htb hyb hb hy x]
  refine Finset.sum_congr rfl fun v _ => ?_
  have eb := ignore_update M (i := a) (S := {b}) (D := ∅) (by simp [hab]) (update x b v)
  rw [← average_outcome M dc hG hty hta htb hya hyb hab hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [mix_marginal M dc hG hta htb hm, eb, ← mul_assoc, mul_comm _ (cond M.joint {b} ∅ _)]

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
  simp only [F, Formula.map, image_insert, image_singleton,
    Formula.eval_sum, Formula.eval_mul, Formula.eval_prob]
  change value M (r 0) (r 1) (r 2) (r 3) x = M.effect (r 0) (r 1) x
  rcases hc with ⟨hs, hi⟩ | ⟨hb, hy, hm, ha⟩
  · exact direct_case M (dc n card) hG hty hta htb hya hyb hab hs hi x
  · exact adjustment_case M (dc n card) hG hty hta htb hya hyb hab hb hy hm ha x

end IdTheory.Discovered.Shape39

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape39.F IdTheory.Discovered.Shape39.C :=
  IdTheory.Discovered.Shape39.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape39.F IdTheory.Discovered.Shape39.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape39.sufficient

#print axioms IdTheory.Discovered.Shape39.sufficient
