import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape35

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a) P(y | a, b, t) (sum_{t} P(b | a, t) P(t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 ∅) (.mul (.prob 1 {0, 2, 3}) (.sum {0} (.mul (.prob 3 {0, 2}) (.prob 0 ∅))))))

/-- The criterion: ((((({T} ⊥ {Y} | {} in G[under T]) ∧ ({Y} ⊥ {A} | {T} in G)) ∨ (({T} ⊥ {A} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {A} in G[under T]))) ∧ (({B} ⊥ {T} | {A} in G) ∨ ({Y} ⊥ {B} | {A, T} in G))) ∨ (({T} ⊥ {B} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({A} ⊥ {B, Y} | {T} in G)) ∨ (({T} ⊥ {A} | {} in G) ∧ ({T} ⊥ {A, B} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {A, B} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [1] [2] [0])) (.and (.dsep ⟨[0], []⟩ [0] [2] []) (.dsep ⟨[], [0]⟩ [0] [1] [2]))) (.or (.dsep ⟨[], []⟩ [3] [0] [2]) (.dsep ⟨[], []⟩ [1] [3] [2, 0]))) (.or (.and (.dsep ⟨[0], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.dsep ⟨[], []⟩ [2] [3, 1] [0]))) (.and (.dsep ⟨[], []⟩ [0] [2] []) (.and (.dsep ⟨[0], []⟩ [0] [2, 3] []) (.dsep ⟨[], [0]⟩ [0] [1] [2, 3])))))
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

open Function

private theorem obs_pos (M : Model G V) (D : Finset ι) (x : ∀ i, V i) :
    0 < marg M.joint D x := by
  rw [← M.doJoint_empty x]
  exact M.marg_doJoint_pos ∅ D x

-- Shrinking either side and moving some of its nodes to the conditioning
-- set can only shrink the ancestral graph and the set of reachable nodes.
private theorem restrictDir {X Y Z X' Y' Z' : Finset ι} (h : DSepDir G X Y Z)
    (hx : X' ⊆ X) (hy : Y' ⊆ Y) (hz : Z ⊆ Z')
    (hs : X' ∪ Y' ∪ Z' ⊆ X ∪ Y ∪ Z) : DSepDir G X' Y' Z' := by
  have ha : ancestors G (X' ∪ Y' ∪ Z') ⊆ ancestors G (X ∪ Y ∪ Z) := by
    unfold ancestors
    induction Fintype.card ι with
    | zero => exact hs
    | succ k ih =>
      rw [iterate_succ_apply', iterate_succ_apply']
      refine union_subset_union ih ?_
      intro j hj
      obtain ⟨hu, i, hi, e⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hu, i, ih hi, e⟩
  unfold DSepDir at h ⊢
  dsimp only at h ⊢
  refine Finset.disjoint_of_subset_right (sdiff_subset_sdiff hy hz)
    (Finset.disjoint_of_subset_left ?_ h)
  induction Fintype.card ι with
  | zero => exact sdiff_subset_sdiff hx hz
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    refine union_subset_union ih ?_
    intro j hj
    obtain ⟨hu, hjz, i, hi, hiA, hjA, he⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨hu, fun h' => hjz (hz h'), i, ih hi, ha hiA, ha hjA, ?_⟩
    rcases he with e | e | ⟨c, hc, e⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr ⟨c, ha hc, e⟩)

private theorem restrictSep {X Y Z Y' Z' : Finset ι} (h : DSep G X Y Z)
    (hy : Y' ⊆ Y) (hz : Z ⊆ Z') (hs : Z' ⊆ Y ∪ Z) : DSep G X Y' Z' := by
  have sub : X ∪ Y' ∪ Z' ⊆ X ∪ Y ∪ Z := by
    rw [union_assoc, union_assoc]
    exact union_subset_union Subset.rfl (union_subset (hy.trans subset_union_left) hs)
  refine ⟨restrictDir h.1 Subset.rfl hy hz sub, restrictDir h.2 hy Subset.rfl hz ?_⟩
  rwa [union_comm Y' X, union_comm Y X]

private theorem unchanged (f : (∀ i, V i) → ℝ) {v w : ι} {D : Finset ι}
    (hvw : v ≠ w) (hw : w ∉ D) (x : ∀ i, V i) (u : V w) :
    cond f {v} D (update x w u) = cond f {v} D x := by
  refine cond_congr _ _ _ fun i hi => update_of_ne ?_ _ _
  rintro rfl
  simp [hvw.symm, hw] at hi

private theorem obs_sum (M : Model G V) {v : ι} {D : Finset ι}
    (hv : v ∉ D) (x : ∀ i, V i) :
    ∑ u : V v, cond M.joint {v} D (update x v u) = 1 :=
  sum_cond_one M.joint hv x (obs_pos M D x)

private theorem obs_total (M : Model G V) {v w : ι} {D : Finset ι}
    (hvw : v ≠ w) (hw : w ∉ D) (x : ∀ i, V i) :
    cond M.joint {v} D x =
      ∑ u : V w, cond M.joint {w} D (update x w u) *
        cond M.joint {v} (insert w D) (update x w u) :=
  cond_total M.joint hw hvw x (fun _ => obs_pos M _ _)

private theorem do_total (M : Model G V) {t v w : ι} {D : Finset ι}
    (htw : t ≠ w) (hvw : v ≠ w) (hw : w ∉ D) (x : ∀ i, V i) :
    cond (M.doJoint {t} x) {v} D x =
      ∑ u : V w, cond (M.doJoint {t} (update x w u)) {w} D (update x w u) *
        cond (M.doJoint {t} (update x w u)) {v} (insert w D) (update x w u) := by
  have he (u : V w) : M.doJoint {t} (update x w u) = M.doJoint {t} x :=
    M.doJoint_congr _ (by simp [htw])
  simp only [he]
  apply cond_total _ hw hvw
  intro u
  rw [← he u]
  exact M.marg_doJoint_pos _ _ _

variable (dc : DoCalculus ι V) (hg : Acyclic G) (M : Model G V)
include dc hg

private theorem dropObs {v w : ι} {D : Finset ι}
    (hvw : v ≠ w) (hv : v ∉ D) (hw : w ∉ D) (hs : DSep G {v} {w} D)
    (x : ∀ i, V i) :
    cond M.joint {v} (insert w D) x = cond M.joint {v} D x := by
  have e := dc.rule1 G hg M ∅ {v} {w} D x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hvw]) (by simp [hv]) (by simp [hw])
    (by simpa using hs)
  simpa only [M.doJoint_empty, singleton_union] using e

private theorem exchange {t y : ι} {D : Finset ι}
    (hty : t ≠ y) (ht : t ∉ D) (hy : y ∉ D) (hs : DSep (under G {t}) {t} {y} D)
    (x : ∀ i, V i) :
    cond (M.doJoint {t} x) {y} D x = cond M.joint {y} (insert t D) x := by
  have e := dc.rule2 G hg M ∅ {y} {t} D x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hty.symm]) (by simp [hy]) (by simp [ht])
    (by simpa using hs.symm)
  simpa only [M.doJoint_empty, singleton_union, empty_union] using e.symm

private theorem dropDo {t : ι} {S : Finset ι}
    (ht : t ∉ S) (hs : DSep (bar G {t}) {t} S ∅) (x : ∀ i, V i) :
    cond (M.doJoint {t} x) S ∅ x = cond M.joint S ∅ x := by
  have e := dc.rule3 G hg M ∅ S {t} ∅ x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [ht]) (by simp) (by simp)
    (by simpa using hs.symm)
  simpa only [M.doJoint_empty, empty_union] using e

private theorem adjust {t y w : ι} (hty : t ≠ y) (htw : t ≠ w) (hyw : y ≠ w)
    (hd : DSep (bar G {t}) {t} {w} ∅) (he : DSep (under G {t}) {t} {y} {w})
    (x : ∀ i, V i) :
    (∑ u : V w, cond M.joint {w} ∅ (update x w u) *
      cond M.joint {y} {t,w} (update x w u)) = M.effect t y x := by
  rw [M.effect_eq_cond hg, do_total M htw hyw (notMem_empty w)]
  refine sum_congr rfl fun u _ => ?_
  rw [LawfulSingleton.insert_empty_eq, dropDo dc hg M (by simp [htw]) hd,
      exchange dc hg M hty (by simp [htw]) (by simp [hyw]) he]

omit dc hg

-- The three sums in the formula, written with one update per bound value.
private noncomputable def weight (t a b : ι) (x : ∀ i, V i) : ℝ :=
  ∑ s : V t, cond M.joint {t} ∅ (update x t s) *
    cond M.joint {b} {t,a} (update x t s)

private noncomputable def innerSum (t y a b : ι) (x : ∀ i, V i) : ℝ :=
  ∑ u : V b, weight M t a b (update x b u) *
    cond M.joint {y} {t,a,b} (update x b u)

private noncomputable def average (a : ι) (f : (∀ i, V i) → ℝ) (x : ∀ i, V i) : ℝ :=
  ∑ v : V a, cond M.joint {a} ∅ (update x a v) * f (update x a v)

private theorem off_one (v : ι) (x : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ z ∈ off {v} x, f z = ∑ u : V v, f (update x v u) := by
  simpa only [LawfulSingleton.insert_empty_eq, off_empty, sum_singleton] using
    sum_off_insert (notMem_empty v) x f

private theorem eval_shape (r : Fin 4 → ι) (hab : r 2 ≠ r 3) (x : ∀ i, V i) :
    (F.map r).eval M.joint x =
      average M (r 2) (innerSum M (r 0) (r 1) (r 2) (r 3)) x := by
  simp only [F, Formula.map, image_insert, image_singleton, image_empty,
    Formula.eval_sum, Formula.eval_prob, Formula.eval_mul, ← off.eq_def, off_one]
  rw [show off {r 2,r 3} x = off {r 3,r 2} x by rw [pair_comm],
    sum_off_insert (show r 3 ∉ ({r 2} : Finset ι) by
    simp [hab.symm]), off_one]
  unfold average innerSum weight
  refine sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [unchanged _ hab (notMem_empty _), mul_comm (cond M.joint {r 1} _ _)]
  congr 2
  exact sum_congr rfl fun s _ => mul_comm _ _

private theorem average_const {a : ι} {f : (∀ i, V i) → ℝ} {c : ℝ} (x : ∀ i, V i)
    (he : ∀ u : V a, f (update x a u) = c) : average M a f x = c := by
  simp only [average, he, ← Finset.sum_mul, obs_sum M (notMem_empty a), one_mul]

private theorem weight_sum {t a b : ι} (htb : t ≠ b) (hab : a ≠ b) (x : ∀ i, V i) :
    ∑ v : V b, weight M t a b (update x b v) = 1 := by
  unfold weight
  rw [Finset.sum_comm]
  have hb : b ∉ ({t,a} : Finset ι) := by simp [htb.symm, hab.symm]
  simp only [update_comm htb.symm, unchanged _ htb (notMem_empty b),
    ← Finset.mul_sum, obs_sum M hb, mul_one, obs_sum M (notMem_empty t)]

include dc hg

-- If B is independent of T given A, the mixture equals P(b | t,a).
private theorem weight_stable {t a b : ι} (hta : t ≠ a) (htb : t ≠ b) (hab : a ≠ b)
    (hs : DSep G {b} {t} {a}) (x : ∀ i, V i) :
    weight M t a b x = cond M.joint {b} {t,a} x := by
  have e := dropObs dc hg M htb.symm (by simp [hab.symm]) (by simp [hta]) hs
  simp only [weight, e, unchanged _ htb.symm (show t ∉ ({a} : Finset ι) by simp [hta]),
    ← Finset.sum_mul, obs_sum M (notMem_empty t), one_mul]

-- Either independence in the first branch lets us sum out B.
private theorem inner_given_A {t y a b : ι} (hta : t ≠ a) (htb : t ≠ b)
    (hty : t ≠ y) (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hs : DSep G {b} {t} {a} ∨ DSep G {y} {b} {a,t}) (x : ∀ i, V i) :
    innerSum M t y a b x = cond M.joint {y} {t,a} x := by
  have hb : b ∉ ({t,a} : Finset ι) := by simp [htb.symm, hab.symm]
  have eqD : ({t,a,b} : Finset ι) = {b,t,a} := by
    rw [pair_comm a b, insert_comm t b]
  unfold innerSum
  rw [eqD]
  rcases hs with hs | hs
  · simp only [weight_stable dc hg M hta htb hab hs]
    exact (obs_total M hyb hb x).symm
  · rw [pair_comm a t] at hs
    have e := dropObs dc hg M hyb (by simp [hty.symm, hya]) hb hs
    simp only [e, unchanged _ hyb hb, ← Finset.sum_mul, weight_sum M htb hab, one_mul]

private theorem via_A {t y a : ι} (hty : t ≠ y) (hta : t ≠ a) (hya : y ≠ a)
    (hs : (DSep (under G {t}) {t} {y} ∅ ∧ DSep G {y} {a} {t}) ∨
          (DSep (bar G {t}) {t} {a} ∅ ∧ DSep (under G {t}) {t} {y} {a}))
    (x : ∀ i, V i) :
    average M a (cond M.joint {y} {t,a}) x = M.effect t y x := by
  rcases hs with ⟨he, hi⟩ | ⟨hd, he⟩
  · rw [M.effect_eq_cond hg, exchange dc hg M hty (notMem_empty t) (notMem_empty y) he,
      LawfulSingleton.insert_empty_eq]
    apply average_const
    intro u
    rw [pair_comm t a, dropObs dc hg M hya (by simp [hty.symm]) (by simp [hta.symm]) hi]
    exact unchanged _ hya (by simp [hta.symm]) x u
  · exact adjust dc hg M hty hta hya hd he x

-- A is separated from both B and Y given T. Drop A from the B factor
-- by decomposition and from the outcome factor by weak union.
private theorem via_B {t y a b : ι} (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hd : DSep (bar G {t}) {t} {b} ∅) (he : DSep (under G {t}) {t} {y} {b})
    (hi : DSep G {a} {b,y} {t}) (x : ∀ i, V i) :
    average M a (innerSum M t y a b) x = M.effect t y x := by
  have hb : DSep G {a} {b} {t} :=
    restrictSep hi (by simp) Subset.rfl subset_union_right
  have hy : DSep G {a} {y} {b,t} := by
    apply restrictSep hi (by simp) (by simp)
    intro i h
    simp only [mem_insert, mem_singleton, mem_union] at h ⊢
    tauto
  have eb := dropObs dc hg M hab.symm (by simp [htb.symm]) (by simp [hta.symm]) hb.symm
  have ey := dropObs dc hg M hya (by simp [hyb, hty.symm]) (by simp [hab, hta.symm]) hy.symm
  have ew (z : ∀ i, V i) : weight M t a b z = cond M.joint {b} ∅ z := by
    unfold weight
    rw [obs_total M htb.symm (notMem_empty t) z]
    simp only [pair_comm t a, eb, LawfulSingleton.insert_empty_eq]
  have ei (z : ∀ i, V i) : innerSum M t y a b z = M.effect t y z := by
    unfold innerSum
    rw [← adjust dc hg M hty htb hyb hd he z]
    have eD : ({t,a,b} : Finset ι) = {a,b,t} := by rw [insert_comm t a, pair_comm t b]
    simp only [ew, eD, ey]
    rw [pair_comm b t]
  apply average_const
  intro u
  rw [ei]
  unfold Model.effect
  rw [M.doJoint_congr {t} (x0 := update x a u) (x0' := x) (by simp [hta])]
  exact marg_congr _ _ (by simp [hya])

-- Under T independent of A the mixing law P(t') is P(t' | a).
private theorem weight_given_A {t a b : ι} (hta : t ≠ a) (htb : t ≠ b)
    (hi : DSep G {t} {a} ∅) (x : ∀ i, V i) :
    weight M t a b x = cond M.joint {b} {a} x := by
  have e := dropObs dc hg M hta (notMem_empty t) (notMem_empty a) hi
  simp only [LawfulSingleton.insert_empty_eq] at e
  rw [obs_total M htb.symm (show t ∉ ({a} : Finset ι) by simp [hta]) x]
  simp only [weight, e]

omit dc hg in
private theorem chain_pair (f : (∀ i, V i) → ℝ) (a b : ι) (x : ∀ i, V i)
    (hp : 0 < marg f {a} x) :
    cond f {a} ∅ x * cond f {b} {a} x = cond f {a,b} ∅ x := by
  have e := cond_mul_cond f a b ∅ x (by simpa using hp.ne')
  rw [LawfulSingleton.insert_empty_eq, pair_comm b a] at e
  exact e.trans (by rw [cond, union_empty])

-- For joint adjustment, expand the intervention over A and then B.
-- The chain rule lets rule 3 remove the intervention from the pair together.
private theorem via_AB {t y a b : ι} (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hi : DSep G {t} {a} ∅) (hd : DSep (bar G {t}) {t} {a,b} ∅)
    (he : DSep (under G {t}) {t} {y} {a,b}) (x : ∀ i, V i) :
    average M a (innerSum M t y a b) x = M.effect t y x := by
  have point (z : ∀ i, V i) :
      cond M.joint {a} ∅ z * (weight M t a b z * cond M.joint {y} {t,a,b} z) =
      cond (M.doJoint {t} z) {a} ∅ z * (cond (M.doJoint {t} z) {b} {a} z *
        cond (M.doJoint {t} z) {y} {b,a} z) := by
    rw [weight_given_A dc hg M hta htb hi, ← mul_assoc, ← mul_assoc,
      chain_pair _ a b z (obs_pos M _ _), chain_pair _ a b z (M.marg_doJoint_pos _ _ _),
      dropDo dc hg M (by simp [hta, htb]) hd, pair_comm b a,
      exchange dc hg M hty (by simp [hta, htb]) (by simp [hya, hyb]) he]
  rw [M.effect_eq_cond hg, do_total M hta hya (notMem_empty a)]
  unfold average innerSum
  refine sum_congr rfl fun v _ => ?_
  rw [LawfulSingleton.insert_empty_eq,
    do_total M htb hyb (show b ∉ ({a} : Finset ι) by simp [hab.symm]),
    Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  have edo (z : ∀ i, V i) : M.doJoint {t} (update z b u) = M.doJoint {t} z :=
    M.doJoint_congr _ (by simp [htb])
  have h := point (update (update x a v) b u)
  rw [edo]
  rw [edo, unchanged M.joint hab (notMem_empty b),
    unchanged (M.doJoint {t} (update x a v)) hab (notMem_empty b)] at h
  exact h

end

theorem sufficient : Formula.Sufficient F C := by
  intro dc n G hg r hr hc card M x
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  have hty : r 0 ≠ r 1 := hr.ne (by decide)
  have hta : r 0 ≠ r 2 := hr.ne (by decide)
  have htb : r 0 ≠ r 3 := hr.ne (by decide)
  have hya : r 1 ≠ r 2 := hr.ne (by decide)
  have hyb : r 1 ≠ r 3 := hr.ne (by decide)
  have hab : r 2 ≠ r 3 := hr.ne (by decide)
  specialize dc n card
  rw [eval_shape M r hab x]
  rcases hc with ⟨hs, hi⟩ | ⟨hd, he, hi⟩ | ⟨hi, hd, he⟩
  · rw [funext (inner_given_A dc hg M hta htb hty hya hyb hab hi)]
    exact via_A dc hg M hty hta hya hs x
  · exact via_B dc hg M hty hta htb hya hyb hab hd he hi x
  · exact via_AB dc hg M hty hta htb hya hyb hab hi hd he x

end IdTheory.Discovered.Shape35

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape35.F IdTheory.Discovered.Shape35.C :=
  IdTheory.Discovered.Shape35.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape35.F IdTheory.Discovered.Shape35.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape35.sufficient

#print axioms IdTheory.Discovered.Shape35.sufficient
