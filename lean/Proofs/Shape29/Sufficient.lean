import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape29

open IdTheory Finset

/-- The shape: (sum_{a} P(a | t) ((sum_{b} P(b) P(t | a, b) P(y | b, t))) / ((sum_{b, y} P(b) P(t | a, b) P(y | b, t)))). -/
def F : Formula (Fin 4) := (.sum {2} (.mul (.prob 2 {0}) (.div (.sum {3} (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 3})))) (.sum {1, 3} (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 3})))))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ (({Y} ⊥ {B} | {T} in G) ∨ ({A} ⊥ {B} | {} in G) ∨ ({T} ⊥ {A} | {B} in G))) ∨ (({T} ⊥ {B} | {A} in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ¬(T ∈ An(B) in G))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [1] [3] [0]) (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [0] [2] [3])))) (.and (.dsep ⟨[], []⟩ [0] [3] [2]) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.not (.anc ⟨[], []⟩ 0 3)))))

open Function

section Graph

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- The bounded ancestor computation has reached a fixed point. Until it
-- stabilizes, the set grows strictly at each step from the singleton.
private theorem ancestors_closed (G : Graph ι) (b : ι) :
    b ∈ ancestors G {b} ∧ ∀ i ∈ ancestors G {b}, G i ⊆ ancestors G {b} := by
  let S := fun k : ℕ => (addParents G)^[k] {b}
  have step (k : ℕ) : S (k + 1) = addParents G (S k) :=
    iterate_succ_apply' _ _ _
  have grow (k : ℕ) : S k ⊆ S (k + 1) := by
    rw [step]
    exact subset_union_left
  have size (k : ℕ) : S (k + 1) = S k ∨ k < (S k).card := by
    induction k with
    | zero => right; simp [S]
    | succ k ih =>
      by_cases he : S (k + 1) = S k
      · exact Or.inl ((step (k + 1)).trans ((congrArg (addParents G) he).trans (step k).symm))
      · have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨grow k, Ne.symm he⟩)
        exact Or.inr (lt_of_le_of_lt (ih.resolve_left he) hlt)
  have fixed : addParents G (ancestors G {b}) = ancestors G {b} := by
    exact (step _).symm.trans ((size (Fintype.card ι)).resolve_right
      (not_lt_of_ge (card_le_univ _)))
  constructor
  · have seed (k : ℕ) : b ∈ S k := by
      induction k with
      | zero => exact mem_singleton_self _
      | succ k ih => exact grow k ih
    exact seed _
  · intro i hi j hj
    rw [← fixed]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

private theorem sep_of_nonancestor {G : Graph ι} {t b : ι}
    (ht : t ∉ ancestors G {b}) : DSep (bar G {t}) {t} {b} ∅ := by
  let A := ancestors G {b}
  let H := bar G {t}
  let R := ancestors H {t, b}
  obtain ⟨hb, closed⟩ := ancestors_closed G b
  have htb : t ≠ b := fun e => ht (e.symm ▸ hb : t ∈ A)
  have cut : H t = ∅ := by simp [H, bar]
  have parents (i : ι) (hi : i ∈ insert t A) : H i ⊆ A := by
    rcases mem_insert.mp hi with rfl | hi
    · rw [cut]
      exact empty_subset _
    · have hne : i ≠ t := fun e => ht (e ▸ hi : t ∈ A)
      simpa [H, bar, hne] using closed i hi
  have sub : R ⊆ insert t A := by
    unfold R ancestors
    induction Fintype.card ι with
    | zero =>
      exact insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem hb))
    | succ k ih =>
      rw [iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with hj | hj
      · exact ih hj
      · obtain ⟨_, i, hi, hji⟩ := mem_filter.mp hj
        exact mem_insert_of_mem (parents i (ih hi) hji)
  -- There is no moral edge incident to t in the relevant ancestral set.
  have isolated (i j : ι) (h : moralAdj H R i j) : i ≠ t ∧ j ≠ t := by
    have np : ∀ c ∈ R, t ∉ H c := fun c hc htc => ht (parents c (sub hc) htc)
    obtain ⟨hi, hj, adj⟩ := h
    rcases adj with h | h | ⟨c, hc, hic, hjc⟩
    · exact ⟨by rintro rfl; simp [cut] at h, fun e => np i hi (e ▸ h)⟩
    · exact ⟨fun e => np j hj (e ▸ h), by rintro rfl; simp [cut] at h⟩
    · exact ⟨fun e => np c hc (e ▸ hic), fun e => np c hc (e ▸ hjc)⟩
  have reach (u : ι) (k : ℕ) :
      ∀ i ∈ (addNeighbours H R ∅)^[k] {u}, i = t ↔ u = t := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with hj | hj
      · exact ih j hj
      · obtain ⟨_, _, i, hi, hij⟩ := mem_filter.mp hj
        exact iff_of_false (isolated i j hij).2
          (fun e => (isolated i j hij).1 ((ih i hi).mpr e))
  constructor
  · unfold DSepDir
    simp only [sdiff_empty, union_empty, ← Finset.insert_eq]
    rw [disjoint_singleton_right]
    exact fun h => htb.symm ((reach t _ b h).mpr rfl)
  · unfold DSepDir
    rw [union_comm ({b} : Finset ι) {t}]
    simp only [sdiff_empty, union_empty, ← Finset.insert_eq]
    rw [disjoint_singleton_right]
    exact fun h => htb.symm ((reach b _ t h).mp rfl)

end Graph

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

private theorem obs_pos (D : Finset ι) (x : ∀ j, V j) :
    0 < marg M.joint D x := by
  rw [← M.doJoint_empty x]
  exact M.marg_doJoint_pos ∅ D x

private theorem prob_pos (v : ι) (D : Finset ι) (x : ∀ j, V j) :
    0 < cond M.joint {v} D x :=
  div_pos (obs_pos M _ x) (obs_pos M _ x)

private theorem unchanged {w v : ι} {D : Finset ι} (hw : w ∉ insert v D)
    (x : ∀ j, V j) (u : V w) :
    cond M.joint {v} D (update x w u) = cond M.joint {v} D x := by
  apply cond_congr
  intro i hi
  rw [singleton_union] at hi
  exact update_of_ne (by rintro rfl; exact hw hi) u x

private theorem chain_swap (v w : ι) (D : Finset ι) (x : ∀ j, V j) :
    cond M.joint {v} D x * cond M.joint {w} (insert v D) x =
    cond M.joint {w} D x * cond M.joint {v} (insert w D) x := by
  rw [cond_mul_cond _ _ _ _ _ (obs_pos M _ x).ne',
      cond_mul_cond _ _ _ _ _ (obs_pos M _ x).ne', Finset.insert_comm]

-- Average over v using its conditional distribution given D.
private def mix (v : ι) (D : Finset ι) (f : (∀ j, V j) → ℝ) (x : ∀ j, V j) : ℝ :=
  ∑ u : V v, cond M.joint {v} D (update x v u) * f (update x v u)

private def weight (t a b : ι) (x : ∀ j, V j) : ℝ :=
  cond M.joint {b} ∅ x * cond M.joint {t} {a, b} x

private def reweight (t a b : ι) (f : (∀ j, V j) → ℝ) (x : ∀ j, V j) : ℝ :=
  (∑ u : V b, weight M t a b (update x b u) * f (update x b u)) /
  (∑ u : V b, weight M t a b (update x b u))

private theorem eval_single (v : ι) (p : Formula ι) (x : ∀ j, V j) :
    (Formula.sum {v} p).eval M.joint x =
      ∑ u : V v, p.eval M.joint (update x v u) := by
  have e := sum_off_insert (notMem_empty v) x (p.eval M.joint)
  rw [off_empty, Finset.sum_singleton] at e
  exact e

private theorem eval_pair {y b : ι} (hyb : y ≠ b) (p : Formula ι) (x : ∀ j, V j) :
    (Formula.sum {y, b} p).eval M.joint x =
      ∑ u : V b, ∑ v : V y, p.eval M.joint (update (update x b u) y v) := by
  have e := sum_off_insert (show y ∉ ({b} : Finset ι) by simp [hyb]) x (p.eval M.joint)
  have e' := sum_off_insert (notMem_empty b) x
    (fun z => ∑ v : V y, p.eval M.joint (update z y v))
  rw [off_empty, Finset.sum_singleton] at e'
  exact e.trans e'

-- Summing over the outcome in the denominator removes its conditional.
private theorem sum_outcome {t y a b : ι} (hyt : y ≠ t) (hya : y ≠ a) (hyb : y ≠ b)
    (x : ∀ j, V j) :
    (∑ v : V y, weight M t a b (update x y v) *
      cond M.joint {y} {t, b} (update x y v)) = weight M t a b x := by
  have hw (v : V y) : weight M t a b (update x y v) = weight M t a b x := by
    unfold weight
    rw [unchanged M (by simp [hyb]), unchanged M (by simp [hyt, hya, hyb])]
  simp only [hw, ← Finset.mul_sum]
  rw [sum_cond_one _ (by simp [hyt, hyb]) x (obs_pos M _ x), mul_one]

private theorem eval_shape (r : Fin 4 → ι) (hr : Injective r) (x : ∀ j, V j) :
    (F.map r).eval M.joint x =
      mix M (r 2) {r 0} (reweight M (r 0) (r 2) (r 3)
        (cond M.joint {r 1} {r 0, r 3})) x := by
  have hyt : r 1 ≠ r 0 := hr.ne (by decide)
  have hya : r 1 ≠ r 2 := hr.ne (by decide)
  have hyb : r 1 ≠ r 3 := hr.ne (by decide)
  simp only [F, Formula.map, image_insert, image_singleton, image_empty,
    eval_pair M hyb, eval_single, Formula.eval_mul, Formula.eval_div, Formula.eval_prob,
    ← mul_assoc]
  unfold mix reweight
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1
  congr 1
  exact Finset.sum_congr rfl fun w _ => sum_outcome M hyt hya hyb _

variable {t y a b : ι}

private theorem mix_const {D : Finset ι} (ha : a ∉ D)
    {f : (∀ j, V j) → ℝ} (x : ∀ j, V j) {c : ℝ}
    (h : ∀ u : V a, f (update x a u) = c) :
    mix M a D f x = c := by
  simp only [mix, h, ← Finset.sum_mul, sum_cond_one _ ha x (obs_pos M _ _), one_mul]

private theorem reweight_const {f : (∀ j, V j) → ℝ} (x : ∀ j, V j) {c : ℝ}
    (h : ∀ u : V b, f (update x b u) = c) :
    reweight M t a b f x = c := by
  have pos (u : V b) : 0 < weight M t a b (update x b u) :=
    mul_pos (prob_pos M _ _ _) (prob_pos M _ _ _)
  have hs : 0 < ∑ u : V b, weight M t a b (update x b u) :=
    Finset.sum_pos' (fun u _ => (pos u).le) ⟨x b, mem_univ _, pos _⟩
  simp only [reweight, h, ← Finset.sum_mul, mul_div_cancel_left₀ _ hs.ne']

-- A factor P(t | S) independent of the summation variable b cancels.
private theorem reweight_eq_mix {S D : Finset ι} (hbs : b ∉ insert t S) (hbd : b ∉ D)
    (hw : ∀ z, weight M t a b z = cond M.joint {t} S z * cond M.joint {b} D z)
    (f : (∀ j, V j) → ℝ) (x : ∀ j, V j) :
    reweight M t a b f x = mix M b D f x := by
  simp only [reweight, hw, unchanged M hbs, mul_assoc, ← Finset.mul_sum,
    sum_cond_one _ hbd x (obs_pos M _ _), mul_one]
  exact mul_div_cancel_left₀ _ (prob_pos M _ _ _).ne'

private theorem mix_total (hbt : b ≠ t) (hyb : y ≠ b) (x : ∀ j, V j) :
    mix M b {t} (cond M.joint {y} {t, b}) x = cond M.joint {y} {t} x := by
  rw [Finset.pair_comm t b]
  exact (cond_total M.joint (by simp [hbt]) hyb x (fun _ => obs_pos M _ _)).symm

-- Marginalize a inside the b sum, holding P(y | t, b) fixed.
private theorem mix_tower (hbt : b ≠ t) (hat : a ≠ t) (hab : a ≠ b) (hay : a ≠ y)
    (x : ∀ j, V j) :
    mix M a {t} (mix M b {a, t} (cond M.joint {y} {t, b})) x =
      mix M b {t} (cond M.joint {y} {t, b}) x := by
  simp only [mix, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [cond_total M.joint (D := {t}) (by simp [hat]) hab.symm
    (update x b v) (fun _ => obs_pos M _ _), Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hprob := unchanged M (show a ∉ insert y ({t, b} : Finset ι) by simp [hat, hab, hay])
  have hprior := unchanged M (show b ∉ insert a ({t} : Finset ι) by simp [hab.symm, hbt])
  rw [update_comm hab, hprob, ← mul_assoc, update_comm hab.symm, hprior]

-- Do-calculus with no prior interventions.
private theorem drop_obs (dc : DoCalculus ι V) (hG : Acyclic G) {v w : ι}
    {D : Finset ι} (hvw : v ≠ w) (hv : v ∉ D) (hw : w ∉ D)
    (h : DSep G {v} {w} D) (x : ∀ j, V j) :
    cond M.joint {v} (insert w D) x = cond M.joint {v} D x := by
  have e := dc.rule1 G hG M ∅ {v} {w} D x x (by simp)
    (by simp) (by simp) (by simp) (by simp [hvw])
    (disjoint_singleton_left.mpr hv) (disjoint_singleton_left.mpr hw) (by simpa using h)
  simpa only [M.doJoint_empty, singleton_union] using e

private theorem exchange (dc : DoCalculus ι V) (hG : Acyclic G)
    {D : Finset ι} (hyt : y ≠ t) (hy : y ∉ D) (ht : t ∉ D)
    (h : DSep (under G {t}) {t} {y} D) (x : ∀ j, V j) :
    cond M.joint {y} (insert t D) x = cond (M.doJoint {t} x) {y} D x := by
  have e := dc.rule2 G hG M ∅ {y} {t} D x x (by simp)
    (by simp) (by simp) (by simp) (by simp [hyt])
    (disjoint_singleton_left.mpr hy) (disjoint_singleton_left.mpr ht) (by simpa using h.symm)
  simpa only [M.doJoint_empty, singleton_union, empty_union] using e

private theorem backdoor (dc : DoCalculus ι V) (hG : Acyclic G)
    (hyt : y ≠ t) (hyb : y ≠ b) (htb : t ≠ b)
    (hs : DSep (under G {t}) {t} {y} {b}) (hna : t ∉ ancestors G {b})
    (x : ∀ j, V j) :
    mix M b ∅ (cond M.joint {y} {t, b}) x = M.effect t y x := by
  have drop (z : ∀ j, V j) :
      cond (M.doJoint {t} z) {b} ∅ z = cond M.joint {b} ∅ z := by
    have e := dc.rule3 G hG M ∅ {b} {t} ∅ z z (by simp)
      (by simp) (by simp) (by simp) (by simp [htb.symm]) (by simp) (by simp)
      (by simpa using (sep_of_nonancestor hna).symm)
    simpa only [empty_union, M.doJoint_empty] using e
  have stable (u : V b) : M.doJoint {t} (update x b u) = M.doJoint {t} x :=
    M.doJoint_congr _ (by simpa using update_of_ne htb u x)
  rw [M.effect_eq_cond hG, cond_total _ (notMem_empty b) hyb x (fun u => by
    rw [← stable u]
    exact M.marg_doJoint_pos _ _ _)]
  unfold mix
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← stable u, drop, exchange M dc hG hyt (by simp [hyb]) (by simp [htb]) hs,
    LawfulSingleton.insert_empty_eq]

-- When A and B are independent, normalizing gives P(b | a, t).
private theorem independent_AB (dc : DoCalculus ι V) (hG : Acyclic G)
    (hab : a ≠ b) (hbt : b ≠ t) (h : DSep G {a} {b} ∅) (f : (∀ j, V j) → ℝ) :
    reweight M t a b f = mix M b {a, t} f := by
  have hw (z : ∀ j, V j) : weight M t a b z =
      cond M.joint {t} {a} z * cond M.joint {b} {a, t} z := by
    have e := drop_obs M dc hG hab.symm (notMem_empty _) (notMem_empty _) h.symm z
    rw [LawfulSingleton.insert_empty_eq] at e
    unfold weight
    rw [← e, pair_comm a b, pair_comm a t]
    exact chain_swap M b t {a} z
  funext x
  exact reweight_eq_mix M (by simp [hbt, hab.symm]) (by simp [hbt, hab.symm]) hw f x

-- When T is independent of A given B, normalizing gives P(b | t).
private theorem independent_TA (dc : DoCalculus ι V) (hG : Acyclic G)
    (hta : t ≠ a) (htb : t ≠ b) (hab : a ≠ b)
    (h : DSep G {t} {a} {b}) (f : (∀ j, V j) → ℝ) :
    reweight M t a b f = mix M b {t} f := by
  have hw (z : ∀ j, V j) : weight M t a b z =
      cond M.joint {t} ∅ z * cond M.joint {b} {t} z := by
    unfold weight
    rw [drop_obs M dc hG hta (by simp [htb]) (by simp [hab]) h z]
    simpa only [LawfulSingleton.insert_empty_eq] using chain_swap M b t ∅ z
  funext x
  exact reweight_eq_mix M (by simp [htb.symm]) (by simp [htb.symm]) hw f x

-- When T is independent of B given A, normalizing leaves P(b).
private theorem independent_TB (dc : DoCalculus ι V) (hG : Acyclic G)
    (hta : t ≠ a) (htb : t ≠ b) (hab : a ≠ b)
    (h : DSep G {t} {b} {a}) (f : (∀ j, V j) → ℝ) :
    reweight M t a b f = mix M b ∅ f := by
  have hw (z : ∀ j, V j) : weight M t a b z =
      cond M.joint {t} {a} z * cond M.joint {b} ∅ z := by
    unfold weight
    rw [pair_comm a b, drop_obs M dc hG htb (by simp [hta]) (by simp [hab.symm]) h z,
      mul_comm]
  funext x
  exact reweight_eq_mix M (by simp [htb.symm, hab.symm]) (notMem_empty _) hw f x

private theorem mix_ignore_A (hat : a ≠ t) (hay : a ≠ y) (hab : a ≠ b)
    (x : ∀ j, V j) (u : V a) :
    mix M b ∅ (cond M.joint {y} {t, b}) (update x a u) =
      mix M b ∅ (cond M.joint {y} {t, b}) x := by
  unfold mix
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [update_comm hab, unchanged M (by simp [hab]),
    unchanged M (w := a) (by simp [hat, hay, hab])]

end

theorem sufficient : Formula.Sufficient F C := by
  intro dc n G hG r hr hc card M x
  specialize dc n card
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  have hyt : r 1 ≠ r 0 := hr.ne (by decide)
  have hta : r 0 ≠ r 2 := hr.ne (by decide)
  have htb : r 0 ≠ r 3 := hr.ne (by decide)
  have hay : r 2 ≠ r 1 := hr.ne (by decide)
  have hyb : r 1 ≠ r 3 := hr.ne (by decide)
  have hab : r 2 ≠ r 3 := hr.ne (by decide)
  rw [eval_shape M r hr]
  rcases hc with ⟨hs, cases⟩ | ⟨ht, hs, hna⟩
  · have eff : M.effect (r 0) (r 1) x = cond M.joint {r 1} {r 0} x := by
      rw [M.effect_eq_cond hG]
      simpa only [LawfulSingleton.insert_empty_eq] using
        (exchange M dc hG hyt (notMem_empty _) (notMem_empty _) hs x).symm
    rw [eff]
    rcases cases with h | h | h
    · -- The outcome conditional is constant in b.
      apply mix_const M (by simp [hta.symm])
      intro u
      apply reweight_const M
      intro v
      rw [pair_comm (r 0) (r 3),
        drop_obs M dc hG hyb (by simp [hyt]) (by simp [htb.symm]) h,
        unchanged M (by simp [hyb.symm, htb.symm]),
        unchanged M (by simp [hay, hta.symm])]
    · rw [independent_AB M dc hG hab htb.symm h,
        mix_tower M htb.symm hta.symm hab hay, mix_total M htb.symm hyb]
    · rw [independent_TA M dc hG hta htb hab h]
      apply mix_const M (by simp [hta.symm])
      intro u
      rw [mix_total M htb.symm hyb, unchanged M (by simp [hay, hta.symm])]
  · rw [independent_TB M dc hG hta htb hab ht,
      ← backdoor M dc hG hyt hyb htb hs hna]
    exact mix_const M (by simp [hta.symm]) x (mix_ignore_A M hta.symm hay hab x)

end IdTheory.Discovered.Shape29

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape29.F IdTheory.Discovered.Shape29.C :=
  IdTheory.Discovered.Shape29.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape29.F IdTheory.Discovered.Shape29.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape29.sufficient

#print axioms IdTheory.Discovered.Shape29.sufficient
