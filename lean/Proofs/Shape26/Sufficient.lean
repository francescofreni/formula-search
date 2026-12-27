import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape26

open IdTheory Finset

/-- The shape: ((sum_{a, b} P(a) P(b) P(t | a, b) P(y | a, b, t))) / ((sum_{a, b, y} P(a) P(b) P(t | a, b) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.div (.sum {2, 3} (.mul (.prob 2 ∅) (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2, 3}))))) (.sum {1, 2, 3} (.mul (.prob 2 ∅) (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ (({A} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {A, B} | {T} in G) ∨ ({A} ⊥ {T, Y} | {B} in G) ∨ ({B} ⊥ {T, Y} | {A} in G))) ∨ (({T} ⊥ {A} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {A} in G[under T]) ∧ ({T} ⊥ {A} | {B} in G) ∧ ({Y} ⊥ {B} | {T, A} in G)) ∨ (({T} ⊥ {B} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({T} ⊥ {B} | {A} in G) ∧ ({Y} ⊥ {A} | {T, B} in G)) ∨ (({B} ⊥ {Y} | {T} in G[bar T,B]) ∧ ({T} ⊥ {Y} | {B} in G[bar B; under T]) ∧ ({B} ⊥ {A} | {} in G[bar B]) ∧ ({B} ⊥ {T, Y} | {A} in G[under B])) ∨ (({A} ⊥ {Y} | {T} in G[bar T,A]) ∧ ({T} ⊥ {Y} | {A} in G[bar A; under T]) ∧ ({A} ⊥ {B} | {} in G[bar A]) ∧ ({A} ⊥ {T, Y} | {B} in G[under A]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [2] [3] []) (.or (.dsep ⟨[], []⟩ [1] [2, 3] [0]) (.or (.dsep ⟨[], []⟩ [2] [0, 1] [3]) (.dsep ⟨[], []⟩ [3] [0, 1] [2]))))) (.or (.and (.dsep ⟨[0], []⟩ [0] [2] []) (.and (.dsep ⟨[], [0]⟩ [0] [1] [2]) (.and (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [3] [0, 2])))) (.or (.and (.dsep ⟨[0], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.and (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [2] [0, 3])))) (.or (.and (.dsep ⟨[0, 3], []⟩ [3] [1] [0]) (.and (.dsep ⟨[3], [0]⟩ [0] [1] [3]) (.and (.dsep ⟨[3], []⟩ [3] [2] []) (.dsep ⟨[], [3]⟩ [3] [0, 1] [2])))) (.and (.dsep ⟨[0, 2], []⟩ [2] [1] [0]) (.and (.dsep ⟨[2], [0]⟩ [0] [1] [2]) (.and (.dsep ⟨[2], []⟩ [2] [3] []) (.dsep ⟨[], [2]⟩ [2] [0, 1] [3]))))))))
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {t y a b : ι}

open Function

private theorem obs_pos (S : Finset ι) (z : ∀ i, V i) :
    0 < marg M.joint S z := by
  simpa only [M.doJoint_empty] using M.marg_doJoint_pos ∅ S z

private theorem chain (f : (∀ i, V i) → ℝ) (t y : ι) (D : Finset ι) (z : ∀ i, V i)
    (h : 0 < marg f (insert t D) z) :
    cond f {t, y} D z = cond f {t} D z * cond f {y} (insert t D) z := by
  rw [cond_mul_cond f t y D z h.ne', cond, insert_union, singleton_union, insert_comm t y]

-- Total probability, allowing the target to be a joint event.
private theorem total (f : (∀ i, V i) → ℝ) (S D : Finset ι) (ha : a ∉ S ∪ D)
    (x : ∀ i, V i) (hp : ∀ u, 0 < marg f (insert a D) (update x a u)) :
    (∑ u : V a, cond f {a} D (update x a u) *
        cond f S (insert a D) (update x a u)) = cond f S D x := by
  have hd : a ∉ D := fun h => ha (mem_union_right _ h)
  have eqD : ∀ u, marg f D (update x a u) = marg f D x := fun u =>
    marg_congr _ _ fun i hi => update_of_ne (by rintro rfl; exact hd hi) _ _
  unfold cond
  rw [← sum_marg_insert f ha x, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [singleton_union, union_insert, eqD, div_mul_div_comm,
    mul_comm (marg f D x), mul_div_mul_left _ _ (hp u).ne']

-- Average a function of the assignment using the observational marginal of a.
private def avg (a : ι) (k : (∀ i, V i) → ℝ) (x : ∀ i, V i) : ℝ :=
  ∑ u : V a, cond M.joint {a} ∅ (update x a u) * k (update x a u)

private theorem avg_total (S : Finset ι) (ha : a ∉ S) (x : ∀ i, V i) :
    avg M a (cond M.joint S {a}) x = cond M.joint S ∅ x := by
  simpa only [LawfulSingleton.insert_empty_eq, avg] using
    total M.joint S ∅ (a := a) (by simpa) x (fun _ => obs_pos M _ _)

private theorem avg_const {k : (∀ i, V i) → ℝ} {x : ∀ i, V i} {c : ℝ}
    (h : ∀ u, k (update x a u) = c) :
    avg M a k x = c := by
  unfold avg
  simp only [h, ← Finset.sum_mul, sum_cond_one M.joint (notMem_empty a) x
    (obs_pos M ∅ x), one_mul]

private theorem avg_scale {f g : (∀ i, V i) → ℝ} {x z : ∀ i, V i} {c : ℝ}
    (h : ∀ u, f (update z a u) = g (update x a u) * c) :
    avg M a f z = avg M a g x * c := by
  unfold avg
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [h, mul_assoc]
  have hw : cond M.joint {a} ∅ (update z a u) = cond M.joint {a} ∅ (update x a u) :=
    cond_congr _ _ _ (by simp)
  rw [hw]

-- The numerator, after combining the last two factors by the chain rule.
private def q (t y a b : ι) (x : ∀ i, V i) : ℝ :=
  avg M b (avg M a (cond M.joint {t, y} {a, b})) x

private def integrand (t y a b : ι) (z : ∀ i, V i) : ℝ :=
  cond M.joint {a} ∅ z * (cond M.joint {b} ∅ z *
    (cond M.joint {t} {a, b} z * cond M.joint {y} {t, a, b} z))

private theorem off_pair (hab : a ≠ b) (f : (∀ i, V i) → ℝ) (x : ∀ i, V i) :
    ∑ z ∈ off {a, b} x, f z = ∑ v : V b, ∑ u : V a, f (update (update x b v) a u) := by
  rw [sum_off_insert (by simpa using hab : a ∉ ({b} : Finset ι))]
  rw [← LawfulSingleton.insert_empty_eq b, sum_off_insert (notMem_empty b), off_empty,
    Finset.sum_singleton]

private theorem off_q (hab : a ≠ b) (t y : ι) (x : ∀ i, V i) :
    ∑ z ∈ off {a, b} x, integrand M t y a b z = q M t y a b x := by
  rw [off_pair hab]
  unfold q avg integrand
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hb : cond M.joint {b} ∅ (update (update x b v) a u) =
      cond M.joint {b} ∅ (update x b v) :=
    cond_congr _ _ _ (by simp [hab.symm])
  rw [hb, chain M.joint t y _ _ (obs_pos M _ _), mul_left_comm]

private theorem q_swap (hab : a ≠ b) (t y : ι) (x : ∀ i, V i) :
    q M t y a b x = q M t y b a x := by
  rw [← off_q M hab, ← off_q M hab.symm]
  unfold integrand
  rw [pair_comm a b]
  exact Finset.sum_congr rfl fun z _ => mul_left_comm _ _ _

private theorem off_denom (hab : a ≠ b) (hya : y ≠ a) (hyb : y ≠ b)
    (t : ι) (x : ∀ i, V i) :
    ∑ z ∈ off {y, a, b} x, integrand M t y a b z =
      ∑ u : V y, q M t y a b (update x y u) := by
  rw [insert_comm y a, pair_comm y b,
    sum_off_insert (show a ∉ ({b, y} : Finset ι) by simp [hab, hya.symm]), off_pair hyb.symm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← off_q M hab, off_pair hab]

-- Only proportionality for fixed treatment is needed in each case.
private def Scaled (t y a b : ι) : Prop :=
  ∀ x : ∀ i, V i, ∃ c : ℝ, ∀ z : ∀ i, V i, z t = x t →
    q M t y a b z = c * M.effect t y z

private theorem swap_scaled (hab : a ≠ b) (h : Scaled M t y b a) :
    Scaled M t y a b := by
  intro x
  obtain ⟨c, hc⟩ := h x
  exact ⟨c, fun z hz => (q_swap M hab t y z).trans (hc z hz)⟩

private theorem normalize (hG : Acyclic G) (hty : t ≠ y) (hab : a ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (h : Scaled M t y a b) (x : ∀ i, V i) :
    (∑ z ∈ off {a, b} x, integrand M t y a b z) /
      (∑ z ∈ off {y, a, b} x, integrand M t y a b z) = M.effect t y x := by
  have hp : ∀ z, 0 < integrand M t y a b z := by
    have cp (S D : Finset ι) (z : ∀ i, V i) : 0 < cond M.joint S D z :=
      div_pos (obs_pos M _ _) (obs_pos M _ _)
    intro z
    exact mul_pos (cp _ _ _) (mul_pos (cp _ _ _) (mul_pos (cp _ _ _) (cp _ _ _)))
  have den : 0 < ∑ z ∈ off {y, a, b} x, integrand M t y a b z :=
    Finset.sum_pos' (fun z _ => (hp z).le) ⟨x, by simp [off], hp x⟩
  obtain ⟨c, hc⟩ := h x
  have sumY : (∑ u : V y, M.effect t y (update x y u)) = 1 := by
    have he (u : V y) : M.doJoint {t} (update x y u) = M.doJoint {t} x :=
      M.doJoint_congr _ (by simp [hty])
    simp only [Model.effect, he]
    rw [← LawfulSingleton.insert_empty_eq y, sum_marg_insert _ (notMem_empty y),
      marg_empty, M.sum_doJoint hG]
  have eqden : ∑ z ∈ off {y, a, b} x, integrand M t y a b z = c := by
    rw [off_denom M hab hya hyb]
    simp only [fun u => hc (update x y u) (update_of_ne hty _ _), ← Finset.mul_sum,
      sumY, mul_one]
  rw [eqden] at den
  rw [off_q M hab, hc x rfl, eqden, mul_div_cancel_left₀ _ den.ne']

private theorem obs_empty (hG : Acyclic G) (S : Finset ι) (x : ∀ i, V i) :
    cond M.joint S ∅ x = marg M.joint S x := by
  have ho := M.sum_doJoint hG ∅ x
  rw [M.doJoint_empty] at ho
  rw [cond, union_empty, marg_empty, ho, div_one]

private theorem joint_split (f : (∀ i, V i) → ℝ) (t y : ι) (x : ∀ i, V i)
    (hp : 0 < marg f {t} x) :
    marg f {t, y} x = marg f {t} x * cond f {y} {t} x := by
  rw [cond, singleton_union, pair_comm y t, mul_div_cancel₀ _ hp.ne']

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private theorem drop_obs {S U W : Finset ι} (h : DSep G S U W)
    (hsu : Disjoint S U) (hsw : Disjoint S W) (huw : Disjoint U W) (x : ∀ i, V i) :
    cond M.joint S (U ∪ W) x = cond M.joint S W x := by
  have e := dc.rule1 G hG M ∅ S U W x x (by simp) (by simp) (by simp) (by simp)
    hsu hsw huw (by simpa using h)
  simpa only [M.doJoint_empty] using e

private theorem exchange {S W : Finset ι} (h : DSep (under G {t}) {t} S W)
    (hts : t ∉ S) (hsw : Disjoint S W) (htw : t ∉ W) (x : ∀ i, V i) :
    cond M.joint S (insert t W) x = cond (M.doJoint {t} x) S W x := by
  have e := dc.rule2 G hG M ∅ S {t} W x x (by simp) (by simp) (by simp) (by simp)
    (by simpa using hts) hsw (by simpa using htw) (by simpa using h.symm)
  simpa only [M.doJoint_empty, empty_union, singleton_union] using e

-- Rule 3 with no observed conditions, possibly retaining other interventions.
private theorem remove_do {S X : Finset ι} (h : DSep (bar G (X ∪ {b})) {b} S X)
    (hxs : Disjoint X S) (hbx : b ∉ X) (hbs : b ∉ S) (x : ∀ i, V i) :
    cond (M.doJoint (X ∪ {b}) x) S ∅ x = cond (M.doJoint X x) S ∅ x := by
  have cut : bar (bar G X) {b} = bar G (X ∪ {b}) := by
    funext i
    by_cases hi : i = b <;> simp [bar, hi]
  exact dc.rule3 G hG M X S {b} ∅ x x (fun _ _ => rfl)
    hxs (by simpa using hbx) (by simp) (by simpa using hbs) (by simp) (by simp)
    (by simpa only [ancestors_empty, sdiff_empty, cut, union_empty] using h.symm)

-- Adjustment with a single covariate for an arbitrary target set S.
private theorem adjust {S : Finset ι} (hta : t ≠ a) (hts : t ∉ S) (has : a ∉ S)
    (h₁ : DSep (bar G {t}) {t} {a} ∅) (h₂ : DSep (under G {t}) {t} S {a})
    (x : ∀ i, V i) :
    avg M a (cond M.joint S {t, a}) x = marg (M.doJoint {t} x) S x := by
  have inv (u : V a) : M.doJoint {t} (update x a u) = M.doJoint {t} x :=
    M.doJoint_congr _ (by simp [hta])
  have hm (z : ∀ i, V i) :
      cond (M.doJoint {t} z) {a} ∅ z = cond M.joint {a} ∅ z := by
    simpa only [empty_union, M.doJoint_empty] using
      remove_do M dc hG (X := ∅) (S := {a}) (b := t) (by simpa using h₁)
        (by simp) (by simp) (by simpa using hta) z
  have hp (u : V a) : 0 < marg (M.doJoint {t} x) (insert a ∅) (update x a u) := by
    rw [← inv u]
    exact M.marg_doJoint_pos _ _ _
  have e := total (M.doJoint {t} x) S ∅ (a := a) (by simpa) x hp
  conv_rhs at e => rw [cond, union_empty, marg_empty, M.sum_doJoint hG, div_one]
  rw [← e]
  unfold avg
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [LawfulSingleton.insert_empty_eq, ← inv u, hm,
    exchange M dc hG h₂ hts (by simpa using has) (by simpa using hta)]

private theorem unconfounded (hty : t ≠ y) (h : DSep (under G {t}) {t} {y} ∅)
    (x : ∀ i, V i) : cond M.joint {y} {t} x = M.effect t y x := by
  rw [M.effect_eq_cond hG]
  exact exchange M dc hG h (by simpa using hty) (by simp) (by simp) x

-- If A is independent of B, use P(a | b) as the averaging law.
-- If A is irrelevant to S given B, the integrand is constant in A.
private theorem reduce_avg {S : Finset ι} (hab : a ≠ b) (has : a ∉ S) (hbs : b ∉ S)
    (h : DSep G {a} {b} ∅ ∨ DSep G {a} S {b}) (x : ∀ i, V i) :
    avg M a (cond M.joint S {a, b}) x = cond M.joint S {b} x := by
  rcases h with hi | hi
  · have e (z : ∀ i, V i) : cond M.joint {a} {b} z = cond M.joint {a} ∅ z := by
      simpa only [union_empty] using
        drop_obs M dc hG hi (by simp [hab]) (by simp) (by simp) z
    have ht := total M.joint S {b} (a := a) (by simp [has, hab]) x
      (fun _ => obs_pos M _ _)
    simpa only [e, avg] using ht
  · apply avg_const M
    intro u
    have hd := drop_obs M dc hG hi.symm (by simpa using has) (by simpa using hbs)
      (by simp [hab]) (update x a u)
    rw [singleton_union] at hd
    rw [hd]
    apply cond_congr
    have haa : a ∉ S ∪ {b} := by simp [has, hab]
    intro i hiMem
    exact update_of_ne (by rintro rfl; exact haa hiMem) _ _

-- Cases 1a, 1c and (by symmetry) 1d.
private theorem scaled_joint (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (h₀ : DSep (under G {t}) {t} {y} ∅)
    (h : DSep G {a} {b} ∅ ∨ DSep G {a} {t, y} {b}) :
    Scaled M t y a b := by
  have ea := reduce_avg M dc hG hab (by simp [hta.symm, hya.symm] : a ∉ ({t, y} : Finset ι))
    (by simp [htb.symm, hyb.symm]) h
  intro x
  refine ⟨marg M.joint {t} x, fun z hz => ?_⟩
  have em : marg M.joint {t} z = marg M.joint {t} x := marg_congr _ _ (by simp [hz])
  unfold q
  rw [funext ea, avg_total M _ (by simp [htb.symm, hyb.symm]), obs_empty M hG,
    joint_split M.joint t y z (obs_pos M _ _), em, unconfounded M dc hG hty h₀]

-- Case 1b. The entire average of the treatment factor cancels.
private theorem scaled_outcome (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (h₀ : DSep (under G {t}) {t} {y} ∅) (h : DSep G {y} {a, b} {t}) :
    Scaled M t y a b := by
  have ed (w : ∀ i, V i) : cond M.joint {y} {t, a, b} w = cond M.joint {y} {t} w := by
    simpa only [union_singleton] using drop_obs M dc hG h (by simp [hya, hyb])
      (by simp [hty.symm]) (by simp [hta, htb]) w
  intro x
  refine ⟨avg M b (avg M a (cond M.joint {t} {a, b})) x, fun z hz => ?_⟩
  unfold q
  apply avg_scale M
  intro v
  apply avg_scale M
  intro u
  rw [chain M.joint _ _ _ _ (obs_pos M _ _), ed, ← unconfounded M dc hG hty h₀]
  congr 1
  · apply cond_congr
    simp [hta, htb, hab.symm, hz]
  · apply cond_congr
    simp [hta, htb, hya, hyb]

omit dc hG in
private theorem effect_update (htb : t ≠ b) (hyb : y ≠ b) (z : ∀ i, V i) (v : V b) :
    M.effect t y (update z b v) = M.effect t y z := by
  have et : M.doJoint {t} (update z b v) = M.doJoint {t} z :=
    M.doJoint_congr _ (by simp [htb])
  unfold Model.effect
  rw [et]
  exact marg_congr _ _ (by simp [hyb])

-- Cases 2 and 3. At fixed B, the treatment factor is constant in A.
private theorem scaled_adjust (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (h₁ : DSep (bar G {t}) {t} {a} ∅) (h₂ : DSep (under G {t}) {t} {y} {a})
    (h₃ : DSep G {t} {a} {b}) (h₄ : DSep G {y} {b} {t, a}) :
    Scaled M t y a b := by
  have et (w : ∀ i, V i) : cond M.joint {t} {a, b} w = cond M.joint {t} {b} w := by
    simpa only [singleton_union] using drop_obs M dc hG h₃ (by simp [hta])
      (by simp [htb]) (by simp [hab]) w
  have ey (w : ∀ i, V i) : cond M.joint {y} {t, a, b} w = cond M.joint {y} {t, a} w := by
    simpa only [singleton_union, insert_comm b t, pair_comm b a] using
      drop_obs M dc hG h₄ (by simp [hyb]) (by simp [hty.symm, hya])
        (by simp [htb.symm, hab.symm]) w
  have inner (w : ∀ i, V i) :
      avg M a (cond M.joint {t, y} {a, b}) w = cond M.joint {t} {b} w * M.effect t y w := by
    rw [Model.effect, ← adjust M dc hG hta (by simp [hty]) (by simp [hya.symm]) h₁ h₂,
      mul_comm]
    apply avg_scale M
    intro u
    have e : cond M.joint {t} {b} (update w a u) = cond M.joint {t} {b} w :=
      cond_congr _ _ _ (by simp [hta, hab.symm])
    rw [chain M.joint _ _ _ _ (obs_pos M _ _), et, ey, e, mul_comm]
  intro x
  refine ⟨avg M b (cond M.joint {t} {b}) x, fun z hz => ?_⟩
  unfold q
  apply avg_scale M
  intro v
  rw [inner, effect_update M htb hyb]
  have e : cond M.joint {t} {b} (update z b v) = cond M.joint {t} {b} (update x b v) :=
    cond_congr _ _ _ (by simp [htb, hz])
  rw [e]

-- With B intervened upon, exchanging observation and action on T
-- and then removing the action on B recovers the target.
private theorem do_cond (hty : t ≠ y) (htb : t ≠ b) (hyb : y ≠ b)
    (h₁ : DSep (bar G {t, b}) {b} {y} {t})
    (h₂ : DSep (under (bar G {b}) {t}) {t} {y} {b}) (z : ∀ i, V i) :
    cond (M.doJoint {b} z) {y} {t} z = M.effect t y z := by
  have e := dc.rule2 G hG M {b} {y} {t} ∅ z z (fun _ _ => rfl)
    (by simp [hyb.symm]) (by simp [htb.symm]) (by simp) (by simp [hty.symm])
    (by simp) (by simp) (by simpa using h₂.symm)
  have d := remove_do M dc hG (S := {y}) (X := {t}) (b := b)
    (by simpa only [singleton_union] using h₁)
    (by simp [hty]) (by simp [htb.symm]) (by simp [hyb.symm]) z
  rw [M.effect_eq_cond hG, ← d, union_comm ({t} : Finset ι) {b}]
  simpa only [union_empty] using e

-- Cases 4 and 5. Adjust the joint event (T,Y) under intervention on B.
private theorem scaled_do (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (h₁ : DSep (bar G {t, b}) {b} {y} {t})
    (h₂ : DSep (under (bar G {b}) {t}) {t} {y} {b})
    (h₃ : DSep (bar G {b}) {b} {a} ∅) (h₄ : DSep (under G {b}) {b} {t, y} {a}) :
    Scaled M t y a b := by
  have inner (w : ∀ i, V i) :
      avg M a (cond M.joint {t, y} {a, b}) w =
        marg (M.doJoint {b} w) {t} w * M.effect t y w := by
    rw [pair_comm a b, adjust M dc hG hab.symm (by simp [htb.symm, hyb.symm])
      (by simp [hta.symm, hya.symm]) h₃ h₄,
      joint_split _ t y w (M.marg_doJoint_pos _ _ _), do_cond M dc hG hty htb hyb h₁ h₂]
  intro x
  refine ⟨avg M b (fun w => marg (M.doJoint {b} w) {t} w) x, fun z hz => ?_⟩
  unfold q
  apply avg_scale M
  intro v
  have eb : M.doJoint {b} (update z b v) = M.doJoint {b} (update x b v) :=
    M.doJoint_congr _ (by simp)
  rw [inner, effect_update M htb hyb, eb]
  congr 1
  exact marg_congr _ _ (by simp [htb, hz])

end

theorem sufficient : Formula.Sufficient F C := by
  intro dc n G hG r hr hc card M x
  have hty : r 0 ≠ r 1 := hr.ne (by decide)
  have hta : r 0 ≠ r 2 := hr.ne (by decide)
  have htb : r 0 ≠ r 3 := hr.ne (by decide)
  have hya : r 1 ≠ r 2 := hr.ne (by decide)
  have hyb : r 1 ≠ r 3 := hr.ne (by decide)
  have hab : r 2 ≠ r 3 := hr.ne (by decide)
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  simp only [F, Formula.map, image_empty, image_insert, image_singleton,
    Formula.eval_div, Formula.eval_sum, Formula.eval_mul, Formula.eval_prob]
  apply normalize M hG hty hab hya hyb _ x
  have d := dc n card
  rcases hc with ⟨h₀, h⟩ | ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩ |
    ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩
  · rcases h with h | h | h | h
    · exact scaled_joint M d hG hty hta htb hya hyb hab h₀ (.inl h)
    · exact scaled_outcome M d hG hty hta htb hya hyb hab h₀ h
    · exact scaled_joint M d hG hty hta htb hya hyb hab h₀ (.inr h)
    · exact swap_scaled M hab (scaled_joint M d hG hty htb hta hyb hya hab.symm h₀ (.inr h))
  · exact scaled_adjust M d hG hty hta htb hya hyb hab h₁ h₂ h₃ h₄
  · exact swap_scaled M hab (scaled_adjust M d hG hty htb hta hyb hya hab.symm h₁ h₂ h₃ h₄)
  · exact scaled_do M d hG hty hta htb hya hyb hab h₁ h₂ h₃ h₄
  · exact swap_scaled M hab (scaled_do M d hG hty htb hta hyb hya hab.symm h₁ h₂ h₃ h₄)

end IdTheory.Discovered.Shape26

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape26.F IdTheory.Discovered.Shape26.C :=
  IdTheory.Discovered.Shape26.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape26.F IdTheory.Discovered.Shape26.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape26.sufficient

#print axioms IdTheory.Discovered.Shape26.sufficient
