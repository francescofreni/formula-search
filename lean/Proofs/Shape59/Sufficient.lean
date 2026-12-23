import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape59

open IdTheory Finset

/-- The shape: (sum_{a} P(a) ((sum_{b} P(b | y) P(t | a, b, y) P(y | a))) / ((sum_{b, y} P(b | y) P(t | a, b, y) P(y | a)))). -/
def F : Formula (Fin 4) := (.sum {2} (.mul (.prob 2 ∅) (.div (.sum {3} (.mul (.prob 3 {1}) (.mul (.prob 0 {1, 2, 3}) (.prob 1 {2})))) (.sum {1, 3} (.mul (.prob 3 {1}) (.mul (.prob 0 {1, 2, 3}) (.prob 1 {2})))))))

/-- The criterion: (((({A} ⊥ {B} | {Y} in G) ∨ ({T} ⊥ {B} | {A, Y} in G)) ∧ ((({T} ⊥ {Y} | {A} in G[under T]) ∧ ({T} ⊥ {A} | {} in G[bar T])) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G)))) ∨ ({Y} ⊥ {T, A, B} | {} in G) ∨ (({A} ⊥ {B, Y} | {} in G[bar A]) ∧ ({A} ⊥ {T} | {B, Y} in G[under A]) ∧ ({T} ⊥ {Y} | {A} in G[bar A]))). -/
def C : Crit 4 := (.or (.and (.or (.dsep ⟨[], []⟩ [2] [3] [1]) (.dsep ⟨[], []⟩ [0] [3] [2, 1])) (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] [2]) (.dsep ⟨[0], []⟩ [0] [2] [])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [0])))) (.or (.dsep ⟨[], []⟩ [1] [0, 2, 3] []) (.and (.dsep ⟨[2], []⟩ [2] [3, 1] []) (.and (.dsep ⟨[], [2]⟩ [2] [0] [3, 1]) (.dsep ⟨[2], []⟩ [0] [1] [2])))))
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G H : Graph ι}
variable {X Y Z U W D : Finset ι}

/- In a subgraph, we may shrink the endpoints, move endpoint variables
   into the conditioning set, and condition on roots of the subgraph.
   A root added to the ancestor set cannot introduce a marriage edge. -/
private theorem restrictDir (h : DSepDir G X Y Z) (sub : H.Sub G)
    (hx : U ⊆ X) (hy : W ⊆ Y) (hz : Z ⊆ D)
    (hd : ∀ i ∈ D, i ∈ X ∪ Y ∪ Z ∨ H i = ∅) :
    DSepDir H U W D := by
  have anc (k : ℕ) : ∀ i ∈ (addParents H)^[k] (U ∪ W ∪ D),
      i ∈ (addParents G)^[k] (X ∪ Y ∪ Z) ∨ (i ∈ D ∧ H i = ∅) := by
    induction k with
    | zero =>
      intro i hi
      simp only [Function.iterate_zero_apply, mem_union] at hi ⊢
      rcases hi with (hi | hi) | hi
      · exact Or.inl (Or.inl (Or.inl (hx hi)))
      · exact Or.inl (Or.inl (Or.inr (hy hi)))
      · rcases hd i hi with hi' | hi'
        · exact Or.inl (by simpa only [mem_union] using hi')
        · exact Or.inr ⟨hi, hi'⟩
    | succ k ih =>
      intro i hi
      rw [Function.iterate_succ_apply'] at hi ⊢
      rcases mem_union.mp hi with hi | hi
      · exact (ih i hi).imp_left (mem_union_left _)
      · obtain ⟨j, hj, hij⟩ := (mem_filter.mp hi).2
        rcases ih j hj with hj' | hj'
        · exact Or.inl (mem_union_right _ (mem_filter.mpr
            ⟨mem_univ _, j, hj', sub j hij⟩))
        · rw [hj'.2] at hij
          exact (notMem_empty _ hij).elim
  let A := ancestors H (U ∪ W ∪ D)
  let B := ancestors G (X ∪ Y ∪ Z)
  have incl : ∀ i ∈ A, i ∉ D → i ∈ B := fun i hi ni =>
    (anc _ i hi).resolve_right fun h' => ni h'.1
  have adj (i j : ι) (ni : i ∉ D) (nj : j ∉ D)
      (e : moralAdj H A i j) : moralAdj G B i j := by
    refine ⟨incl i e.1 ni, incl j e.2.1 nj, ?_⟩
    rcases e.2.2 with p | p | ⟨c, hc, pic, pjc⟩
    · exact Or.inl (sub i p)
    · exact Or.inr (Or.inl (sub j p))
    · have hc' : c ∈ B := (anc _ c hc).resolve_right fun he =>
        notMem_empty i (he.2 ▸ pic)
      exact Or.inr (Or.inr ⟨c, hc', sub c pic, sub c pjc⟩)
  have reach (k : ℕ) : ∀ i ∈ (addNeighbours H A D)^[k] (U \ D),
      i ∉ D ∧ i ∈ (addNeighbours G B Z)^[k] (X \ Z) := by
    induction k with
    | zero =>
      intro i hi
      obtain ⟨iu, ni⟩ := mem_sdiff.mp hi
      exact ⟨ni, mem_sdiff.mpr ⟨hx iu, fun iz => ni (hz iz)⟩⟩
    | succ k ih =>
      intro i hi
      rw [Function.iterate_succ_apply'] at hi ⊢
      rcases mem_union.mp hi with hi | hi
      · exact ⟨(ih i hi).1, mem_union_left _ (ih i hi).2⟩
      · obtain ⟨ni, j, hj, e⟩ := (mem_filter.mp hi).2
        obtain ⟨nj, hj'⟩ := ih j hj
        exact ⟨ni, mem_union_right _ (mem_filter.mpr
          ⟨mem_univ _, fun iz => ni (hz iz), j, hj', adj j i nj ni e⟩)⟩
  apply Finset.disjoint_left.mpr
  intro i hi hi'
  obtain ⟨iw, ni⟩ := mem_sdiff.mp hi'
  exact Finset.disjoint_left.mp h (reach _ i hi).2
    (mem_sdiff.mpr ⟨hy iw, fun iz => ni (hz iz)⟩)

private theorem restrictSep (h : DSep G X Y Z) (sub : H.Sub G)
    (hx : U ⊆ X) (hy : W ⊆ Y) (hz : Z ⊆ D)
    (hd : ∀ i ∈ D, i ∈ X ∪ Y ∪ Z ∨ H i = ∅) :
    DSep H U W D :=
  ⟨restrictDir h.1 sub hx hy hz hd, restrictDir h.2 sub hy hx hz
    (by rw [union_comm Y X]; exact hd)⟩

omit [Fintype ι] in
private theorem cutSub (G : Graph ι) (S : Finset ι) : (bar G S).Sub G := by
  intro i
  by_cases hi : i ∈ S <;> simp [bar, hi]

variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
variable {t y a b : ι}

private theorem obsPos (S : Finset ι) (z : ∀ j, V j) : 0 < marg M.joint S z := by
  simpa only [Model.doJoint_empty] using M.marg_doJoint_pos ∅ S z

private theorem probPos (S D : Finset ι) (z : ∀ j, V j) :
    0 < cond M.joint S D z :=
  div_pos (obsPos M _ _) (obsPos M _ _)

include dc hG in
private theorem observe (h : DSep G Y Z W)
    (hyz : Disjoint Y Z) (hyw : Disjoint Y W) (hzw : Disjoint Z W)
    (z : ∀ j, V j) :
    cond M.joint Y (Z ∪ W) z = cond M.joint Y W z := by
  simpa only [Model.doJoint_empty] using dc.rule1 G hG M ∅ Y Z W z z
    (fun _ _ => rfl) (by simp) (by simp) (by simp) hyz hyw hzw (by simpa using h)

include dc hG in
private theorem exchange (h : DSep (under G Z) Y Z W)
    (hyz : Disjoint Y Z) (hyw : Disjoint Y W) (hzw : Disjoint Z W)
    (z : ∀ j, V j) :
    cond M.joint Y (Z ∪ W) z = cond (M.doJoint Z z) Y W z := by
  simpa only [Model.doJoint_empty, empty_union] using dc.rule2 G hG M ∅ Y Z W z z
    (fun _ _ => rfl) (by simp) (by simp) (by simp) hyz hyw hzw (by simpa using h)

include dc hG in
private theorem removeAction (h : DSep (bar (bar G X) Z) Y Z X)
    (hxy : Disjoint X Y) (hxz : Disjoint X Z) (hyz : Disjoint Y Z)
    (z : ∀ j, V j) :
    cond (M.doJoint (X ∪ Z) z) Y ∅ z = cond (M.doJoint X z) Y ∅ z :=
  dc.rule3 G hG M X Y Z ∅ z z (fun _ _ => rfl)
    hxy hxz (by simp) hyz (by simp) (by simp) (by simpa using h)

include dc hG in
private theorem removeOnly (h : DSep (bar G Z) Y Z ∅)
    (hyz : Disjoint Y Z) (z : ∀ j, V j) :
    cond (M.doJoint Z z) Y ∅ z = cond M.joint Y ∅ z := by
  simpa only [empty_union, Model.doJoint_empty] using
    removeAction dc hG M (X := ∅) (Z := Z) (Y := Y)
      (by simpa using h) (by simp) (by simp) hyz z

include dc hG in
private theorem margSame (h : DSep (bar G Z) Y Z ∅)
    (hyz : Disjoint Y Z) (z : ∀ j, V j) :
    marg (M.doJoint Z z) Y z = marg M.joint Y z := by
  have obs : ∑ u, M.joint u = 1 := by
    simpa only [Model.doJoint_empty] using M.sum_doJoint hG ∅ z
  simpa only [cond, union_empty, marg_empty, M.sum_doJoint hG, obs, div_one] using
    removeOnly dc hG M h hyz z

private structure Distinct (t y a b : ι) : Prop where
  ty : t ≠ y
  ta : t ≠ a
  tb : t ≠ b
  ya : y ≠ a
  yb : y ≠ b
  ab : a ≠ b

variable (d : Distinct t y a b)

include dc hG d in
private theorem effectViaA (ha : DSep (bar G {a}) {a} {b, y} ∅)
    (ht : DSep (bar G {a}) {t} {y} {a}) (z : ∀ j, V j) :
    M.effect t y z = cond M.joint {y} ∅ z := by
  have ha' : DSep (bar G {a}) {y} {a} ∅ :=
    restrictSep ha.symm (fun _ => Subset.rfl) (by simp) Subset.rfl Subset.rfl (by simp)
  have hat : DSep (bar (bar G {t}) {a}) {y} {a} {t} := by
    have sub : (bar (bar G {t}) {a}).Sub (bar G {a}) := by
      intro i
      by_cases hi : i ∈ ({a} : Finset ι)
      · simp [bar, hi]
      · simpa only [bar, ite_eq_right hi] using cutSub G {t} i
    exact restrictSep ha' sub Subset.rfl Subset.rfl (empty_subset _)
      (by simp [bar, d.ta])
  have hta : DSep (bar (bar G {a}) {t}) {y} {t} {a} :=
    restrictSep ht.symm (cutSub _ _) Subset.rfl Subset.rfl Subset.rfl (by simp)
  rw [M.effect_eq_cond hG,
      ← removeAction dc hG M hat (by simp [d.ty]) (by simp [d.ta]) (by simp [d.ya]),
      union_comm, removeAction dc hG M hta (by simp [d.ya.symm]) (by simp [d.ta.symm])
        (by simp [d.ty.symm]), removeOnly dc hG M ha' (by simp [d.ya])]

open Function

/- The inner average and the unnormalized weight for each outcome. -/
private def innerAvg (t y a b : ι) (z : ∀ j, V j) : ℝ :=
  ∑ v : V b, cond M.joint {b} {y} (update z b v) *
    cond M.joint {t} {b, a, y} (update z b v)

private def weight (t y a b : ι) (z : ∀ j, V j) : ℝ :=
  innerAvg M t y a b z * cond M.joint {y} {a} z

private def normalized (t y a b : ι) (z : ∀ j, V j) : ℝ :=
  weight M t y a b z / ∑ u : V y, weight M t y a b (update z y u)

private theorem skipUpdate (f : (∀ j, V j) → ℝ) {i : ι} {S D : Finset ι}
    (hi : i ∉ S ∪ D) (z : ∀ j, V j) (u : V i) :
    cond f S D (update z i u) = cond f S D z :=
  cond_congr f S D fun j hj =>
    update_of_ne (by rintro rfl; exact hi hj) _ _

private theorem innerPos (t y a b : ι) (z : ∀ j, V j) :
    0 < innerAvg M t y a b z :=
  sum_pos (fun _ _ => mul_pos (probPos M _ _ _) (probPos M _ _ _))
    ⟨z b, mem_univ _⟩

private theorem sumOne (P : (∀ j, V j) → ℝ) (o : ι) (f : Formula ι)
    (z : ∀ j, V j) :
    (Formula.sum {o} f).eval P z = ∑ v : V o, f.eval P (update z o v) := by
  change ∑ w ∈ off {o} z, f.eval P w = _
  simpa only [off_empty, sum_singleton, LawfulSingleton.insert_empty_eq] using
    sum_off_insert (notMem_empty o) z (f.eval P)

private theorem sumTwo (P : (∀ j, V j) → ℝ) (h : y ≠ b) (f : Formula ι)
    (z : ∀ j, V j) :
    (Formula.sum {y, b} f).eval P z =
      ∑ u : V y, (Formula.sum {b} f).eval P (update z y u) := by
  change ∑ w ∈ off {y, b} z, f.eval P w = _
  rw [Finset.pair_comm, sum_off_insert (by simpa using h.symm : b ∉ ({y} : Finset ι))]
  simp only [sumOne]
  simpa only [off_empty, sum_singleton, LawfulSingleton.insert_empty_eq] using
    sum_off_insert (notMem_empty y) z (fun w => ∑ v : V b, f.eval P (update w b v))

include d in
private theorem evalWeight (z : ∀ j, V j) :
    (Formula.sum {b} (.mul (.prob b {y}) (.mul (.prob t {y, a, b})
      (.prob y {a})))).eval M.joint z = weight M t y a b z := by
  have perm : ({y, a, b} : Finset ι) = {b, a, y} := by
    ext i
    simp only [mem_insert, mem_singleton]
    tauto
  simp only [sumOne, Formula.eval_mul, Formula.eval_prob, perm, weight, innerAvg, sum_mul]
  refine sum_congr rfl fun v _ => ?_
  rw [skipUpdate M.joint (S := {y}) (D := {a}) (i := b)
    (by simp [d.yb.symm, d.ab.symm]), mul_assoc]

private theorem evalShape (r : Fin 4 → ι)
    (dr : Distinct (r 0) (r 1) (r 2) (r 3)) (x : ∀ j, V j) :
    (F.map r).eval M.joint x =
      ∑ u : V (r 2), cond M.joint {r 2} ∅ (update x (r 2) u) *
        normalized M (r 0) (r 1) (r 2) (r 3) (update x (r 2) u) := by
  simp only [F, Formula.map, image_empty, image_insert, image_singleton]
  rw [sumOne]
  refine sum_congr rfl fun u _ => ?_
  rw [Formula.eval_mul, Formula.eval_prob, Formula.eval_div, sumTwo _ dr.yb]
  simp only [evalWeight M dr, normalized]

/- Normalizing cancels a positive factor constant across values of y. -/
private theorem normalizeAs (hy : y ∉ D) (k : (∀ j, V j) → ℝ)
    (hk : ∀ z, 0 < k z)
    (stable : ∀ z u, k (update z y u) = k z)
    (factor : ∀ z, weight M t y a b z = k z * cond M.joint {y} D z)
    (z : ∀ j, V j) :
    normalized M t y a b z = cond M.joint {y} D z := by
  simp only [normalized, factor, stable, ← mul_sum,
    sum_cond_one M.joint hy z (obsPos M D z), mul_one]
  exact mul_div_cancel_left₀ _ (hk z).ne'

include d in
private theorem normalizeStable
    (stable : ∀ (z : ∀ j, V j) u,
      innerAvg M t y a b (update z y u) = innerAvg M t y a b z)
    (z : ∀ j, V j) :
    normalized M t y a b z = cond M.joint {y} {a} z :=
  normalizeAs M (by simp [d.ya]) _ (innerPos M t y a b) stable (fun _ => rfl) z

include d in
private theorem normalizeBayes
    (he : ∀ z, innerAvg M t y a b z = cond M.joint {t} {a, y} z)
    (z : ∀ j, V j) :
    normalized M t y a b z = cond M.joint {y} {t, a} z := by
  refine normalizeAs M (by simp [d.ty.symm, d.ya]) (cond M.joint {t} {a})
    (probPos M _ _) (skipUpdate M.joint (by simp [d.ty.symm, d.ya])) ?_ z
  intro w
  rw [weight, he, Finset.pair_comm a y, mul_comm,
      cond_mul_cond M.joint y t {a} w (obsPos M _ _).ne',
      cond_mul_cond M.joint t y {a} w (obsPos M _ _).ne', insert_comm t y]

/- Total probability under a fixed intervention. Updating the summed
   coordinate does not change the intervention assignment. -/
private theorem doTotal {i v w : ι} (hi : i ≠ w) (hv : v ≠ w)
    (hw : w ∉ D) (z : ∀ j, V j) :
    cond (M.doJoint {i} z) {v} D z =
      ∑ u : V w, cond (M.doJoint {i} (update z w u)) {w} D (update z w u) *
        cond (M.doJoint {i} (update z w u)) {v} (insert w D) (update z w u) := by
  have eq (u : V w) : M.doJoint {i} (update z w u) = M.doJoint {i} z :=
    M.doJoint_congr _ (by simp [update_of_ne hi])
  simp only [eq]
  apply cond_total _ hw hv
  intro u
  rw [← eq u]
  exact M.marg_doJoint_pos _ _ _

include dc hG d in
private theorem innerObs
    (h : DSep G {a} {b} {y} ∨ DSep G {t} {b} {a, y}) (z : ∀ j, V j) :
    innerAvg M t y a b z = cond M.joint {t} {a, y} z := by
  unfold innerAvg
  rcases h with h | h
  · have e := observe dc hG M h.symm (by simp [d.ab.symm]) (by simp [d.yb.symm])
      (by simp [d.ya.symm])
    rw [cond_total M.joint (w := b) (by simp [d.ab.symm, d.yb.symm]) d.tb z
      (fun _ => obsPos M _ _)]
    refine sum_congr rfl fun v _ => ?_
    rw [← e (update z b v)]
    rfl
  · have e := observe dc hG M h (by simp [d.tb]) (by simp [d.ta, d.ty])
      (by simp [d.ab.symm, d.yb.symm])
    have f (v : V b) : cond M.joint {t} {b, a, y} (update z b v) =
        cond M.joint {t} {a, y} z :=
      (e _).trans (skipUpdate M.joint (by simp [d.tb.symm, d.ab.symm, d.yb.symm]) z v)
    simp only [f, ← sum_mul, sum_cond_one M.joint (v := b) (C := {y})
      (by simp [d.yb.symm]) z (obsPos M _ _), one_mul]

include dc hG d in
private theorem innerIndependent (h : DSep G {y} {t, a, b} ∅)
    (z : ∀ j, V j) (u : V y) :
    innerAvg M t y a b (update z y u) = innerAvg M t y a b z := by
  have hb : DSep G {b} {y} ∅ :=
    restrictSep h.symm (fun _ => Subset.rfl) (by simp) Subset.rfl Subset.rfl (by simp)
  have ht : DSep G {t} {y} {b, a} :=
    restrictSep h.symm (fun _ => Subset.rfl) (by simp) Subset.rfl (empty_subset _) (by simp)
  have eb (x : ∀ j, V j) : cond M.joint {b} {y} x = cond M.joint {b} ∅ x := by
    simpa only [union_empty] using observe dc hG M hb (by simp [d.yb.symm])
      (by simp) (by simp) x
  have et (x : ∀ j, V j) : cond M.joint {t} {b, a, y} x =
      cond M.joint {t} {b, a} x := by
    have ep : ({b, a, y} : Finset ι) = {y} ∪ {b, a} := by
      ext i
      simp only [mem_insert, mem_union, mem_singleton]
      tauto
    rw [ep]
    exact observe dc hG M ht (by simp [d.ty]) (by simp [d.tb, d.ta])
      (by simp [d.yb, d.ya]) x
  simp only [innerAvg, eb, et]
  refine sum_congr rfl fun v _ => ?_
  rw [update_comm d.yb,
      skipUpdate M.joint (S := {b}) (D := ∅) (i := y) (by simp [d.yb]),
      skipUpdate M.joint (S := {t}) (D := {b, a}) (i := y)
        (by simp [d.ty.symm, d.yb, d.ya])]

include dc hG d in
private theorem innerIntervention
    (ha : DSep (bar G {a}) {a} {b, y} ∅)
    (he : DSep (under G {a}) {a} {t} {b, y})
    (ht : DSep (bar G {a}) {t} {y} {a}) (z : ∀ j, V j) :
    innerAvg M t y a b z = cond (M.doJoint {a} z) {t} ∅ z := by
  have hy : DSep (bar G {a}) {y} {a} ∅ :=
    restrictSep ha.symm (fun _ => Subset.rfl) (by simp) Subset.rfl Subset.rfl (by simp)
  have eb (x : ∀ j, V j) :
      cond (M.doJoint {a} x) {b} {y} x = cond M.joint {b} {y} x := by
    simp only [cond, ← Finset.insert_eq]
    rw [margSame dc hG M ha.symm (by simp [d.ab, d.ya.symm]) x,
        margSame dc hG M hy (by simp [d.ya]) x]
  have et (x : ∀ j, V j) :
      cond M.joint {t} {b, a, y} x = cond (M.doJoint {a} x) {t} {b, y} x := by
    rw [insert_comm b a]
    exact exchange dc hG M he.symm (by simp [d.ta]) (by simp [d.tb, d.ty])
      (by simp [d.ab, d.ya.symm]) x
  have dropY : cond (M.doJoint {a} z) {t} {y} z = cond (M.doJoint {a} z) {t} ∅ z := by
    simpa only [union_empty] using dc.rule1 G hG M {a} {t} {y} ∅ z z
      (fun _ _ => rfl) (by simp [d.ta.symm]) (by simp [d.ya.symm]) (by simp)
      (by simp [d.ty]) (by simp) (by simp) (by simpa using ht)
  rw [← dropY, doTotal M d.ab d.tb (by simp [d.yb.symm])]
  simp only [innerAvg, eb, et]

include dc hG d in
private theorem innerStableViaA
    (ha : DSep (bar G {a}) {a} {b, y} ∅)
    (he : DSep (under G {a}) {a} {t} {b, y})
    (ht : DSep (bar G {a}) {t} {y} {a}) (z : ∀ j, V j) (u : V y) :
    innerAvg M t y a b (update z y u) = innerAvg M t y a b z := by
  have eq : M.doJoint {a} (update z y u) = M.doJoint {a} z :=
    M.doJoint_congr _ (by simp [update_of_ne d.ya.symm])
  rw [innerIntervention dc hG M d ha he ht, innerIntervention dc hG M d ha he ht, eq]
  exact skipUpdate _ (by simp [d.ty.symm]) _ _

/- Evaluate the outer sum for the two adjustment criteria. -/
include dc hG d in
private theorem adjusted
    (h : (DSep (under G {t}) {t} {y} {a} ∧ DSep (bar G {t}) {t} {a} ∅) ∨
      (DSep (under G {t}) {t} {y} ∅ ∧ DSep G {a} {y} {t}))
    (x : ∀ j, V j) :
    (∑ u : V a, cond M.joint {a} ∅ (update x a u) *
      cond M.joint {y} {t, a} (update x a u)) = M.effect t y x := by
  rw [M.effect_eq_cond hG]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [doTotal M d.ta d.ya (notMem_empty a)]
    refine sum_congr rfl fun u _ => ?_
    rw [removeOnly dc hG M h2.symm (by simp [d.ta.symm])]
    exact congrArg (_ * ·) (exchange dc hG M h1.symm (by simp [d.ty.symm])
      (by simp [d.ya]) (by simp [d.ta]) _)
  · have e (u : V a) : cond M.joint {y} {t, a} (update x a u) =
        cond M.joint {y} {t} x := by
      rw [Finset.pair_comm t a]
      exact (observe dc hG M h2.symm (by simp [d.ya]) (by simp [d.ty.symm])
        (by simp [d.ta.symm]) _).trans
        (skipUpdate M.joint (by simp [d.ya.symm, d.ta.symm]) x u)
    simp only [e, ← sum_mul, sum_cond_one M.joint (notMem_empty a) x (obsPos M _ _),
      one_mul]
    simpa only [union_empty] using exchange dc hG M h1.symm (by simp [d.ty.symm])
      (by simp) (by simp) x

include d in
private theorem stableSum
    (stable : ∀ (z : ∀ j, V j) u,
      innerAvg M t y a b (update z y u) = innerAvg M t y a b z)
    (x : ∀ j, V j) :
    (∑ u : V a, cond M.joint {a} ∅ (update x a u) *
      normalized M t y a b (update x a u)) = cond M.joint {y} ∅ x := by
  simp only [normalizeStable M d stable]
  exact (cond_total M.joint (notMem_empty a) d.ya x (fun _ => obsPos M _ _)).symm

include dc hG d in
private theorem effectIndependent (h : DSep G {y} {t, a, b} ∅)
    (x : ∀ j, V j) :
    M.effect t y x = cond M.joint {y} ∅ x := by
  have ht : DSep (bar G {t}) {y} {t} ∅ :=
    restrictSep h (cutSub _ _) Subset.rfl (by simp) Subset.rfl (by simp)
  rw [M.effect_eq_cond hG, removeOnly dc hG M ht (by simp [d.ty.symm])]

end

theorem sufficient : Formula.Sufficient F C := by
  intro dc n G hG r hr hc card M x
  have d : Distinct (r 0) (r 1) (r 2) (r 3) :=
    ⟨hr.ne (by decide), hr.ne (by decide), hr.ne (by decide),
     hr.ne (by decide), hr.ne (by decide), hr.ne (by decide)⟩
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  rw [evalShape M r d]
  rcases hc with ⟨h, hadj⟩ | hi | ⟨ha, he, ht⟩
  · have e := innerObs (dc n card) hG M d h
    simp only [normalizeBayes M d e]
    exact adjusted (dc n card) hG M d hadj x
  · exact (stableSum M d (innerIndependent (dc n card) hG M d hi) x).trans
      (effectIndependent (dc n card) hG M d hi x).symm
  · exact (stableSum M d (innerStableViaA (dc n card) hG M d ha he ht) x).trans
      (effectViaA (dc n card) hG M d ha ht x).symm

end IdTheory.Discovered.Shape59

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape59.F IdTheory.Discovered.Shape59.C :=
  IdTheory.Discovered.Shape59.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape59.F IdTheory.Discovered.Shape59.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape59.sufficient

#print axioms IdTheory.Discovered.Shape59.sufficient
