import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape49

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b) (sum_{t} P(t | a, b) P(y | a, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.sum {0} (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2}))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A, T} | {} in G) ∨ (({Y} ⊥ {A} | {} in G) ∧ ({T} ⊥ {B} | {A} in G)))) ∨ (({Y} ⊥ {T} | {A} in G) ∧ ((¬(T ∈ An(B) in G) ∧ ({A} ⊥ {T} | {B} in G[under T])) ∨ (({A} ⊥ {B} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]))))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.or (.dsep ⟨[], []⟩ [1] [2, 0] []) (.and (.dsep ⟨[], []⟩ [1] [2] []) (.dsep ⟨[], []⟩ [0] [3] [2]))))) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [2] [0] [3])) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[], [0]⟩ [2] [0] [])))))
section GraphFacts

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G H : Graph ι}

omit [Fintype ι] [DecidableEq ι] in
private theorem iter_subset {f g : Finset ι → Finset ι}
    (h : ∀ S R, S ⊆ R → f S ⊆ g R) (X : Finset ι) (k : ℕ) :
    f^[k] X ⊆ g^[k] X := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact h _ _ ih

private theorem dir_sub (h : H.Sub G) {X Y Z : Finset ι} (hs : DSepDir G X Y Z) :
    DSepDir H X Y Z := by
  have ha : ancestors H (X ∪ Y ∪ Z) ⊆ ancestors G (X ∪ Y ∪ Z) := by
    apply iter_subset
    intro S R sr j hj
    rcases mem_union.mp hj with hj | hj
    · exact mem_union_left _ (sr hj)
    obtain ⟨i, hi, hp⟩ := (mem_filter.mp hj).2
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, sr hi, h i hp⟩)
  unfold DSepDir at hs ⊢
  refine Finset.disjoint_of_subset_left (iter_subset ?_ _ _) hs
  intro S R sr j hj
  rcases mem_union.mp hj with hj | hj
  · exact mem_union_left _ (sr hj)
  obtain ⟨hz, i, hi, hiA, hjA, he⟩ := (mem_filter.mp hj).2
  refine mem_union_right _ (mem_filter.mpr
    ⟨mem_univ _, hz, i, sr hi, ha hiA, ha hjA, ?_⟩)
  rcases he with he | he | ⟨c, hc, hi, hj⟩
  · exact Or.inl (h i he)
  · exact Or.inr (Or.inl (h j he))
  · exact Or.inr (Or.inr ⟨c, ha hc, h c hi, h c hj⟩)

private theorem sep_under {X Y Z : Finset ι} (hs : DSep G X Y Z) :
    DSep (under G Y) X Y Z := by
  have h : (under G Y).Sub G := fun _ => sdiff_subset
  exact ⟨dir_sub h hs.1, dir_sub h hs.2⟩

-- Until the parent closure stabilizes, the set grows strictly at every step.
private theorem parents_closed (G : Graph ι) (y : ι) :
    addParents G (ancestors G {y}) = ancestors G {y} := by
  let f := addParents G
  have grow (k : ℕ) : f (f^[k] {y}) = f^[k] {y} ∨ k < (f^[k] {y}).card := by
    induction k with
    | zero => right; simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      by_cases he : f (f^[k] {y}) = f^[k] {y}
      · left; rw [he, he]
      right
      have ht : f^[k] {y} ⊂ f (f^[k] {y}) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨fun _ hj => mem_union_left _ hj, Ne.symm he⟩
      exact lt_of_le_of_lt (Nat.succ_le_of_lt (ih.resolve_left he)) (card_lt_card ht)
  exact (grow (Fintype.card ι)).resolve_right (not_lt.mpr (card_le_univ _))

omit [Fintype ι] [DecidableEq ι] in
private theorem iter_preserve (f : Finset ι → Finset ι) (P : ι → Prop)
    (step : ∀ S, (∀ i ∈ S, P i) → ∀ j ∈ f S, P j)
    (X : Finset ι) (init : ∀ i ∈ X, P i) (k : ℕ) :
    ∀ j ∈ f^[k] X, P j := by
  induction k with
  | zero => exact init
  | succ k ih => rw [Function.iterate_succ_apply']; exact step _ ih

private theorem sep_by_invariant {X Y A : Finset ι} (P : ι → Prop)
    (init : ∀ i ∈ X, P i) (avoid : ∀ i ∈ Y, ¬ P i)
    (edge : ∀ i j, moralAdj G A i j → P i → P j) :
    Disjoint ((addNeighbours G A ∅)^[Fintype.card ι] X) Y := by
  refine disjoint_left.mpr fun j hj hY => avoid j hY
    (iter_preserve _ P ?_ X init _ j hj)
  intro S hS v hv
  rcases mem_union.mp hv with hv | hv
  · exact hS v hv
  obtain ⟨_, i, hi, he⟩ := (mem_filter.mp hv).2
  exact edge i v he (hS i hi)

-- In the ancestral moral graph after the intervention, t is isolated.
private theorem sep_bar {t y : ι} (hty : t ≠ y) (hn : t ∉ ancestors G {y}) :
    DSep (bar G {t}) {y} {t} ∅ := by
  let H := bar G {t}
  let A := ancestors H ({y} ∪ {t})
  have ymem : y ∈ ancestors G {y} := by
    unfold ancestors
    generalize Fintype.card ι = k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply']; exact mem_union_left _ ih
  have closed (c : ι) (hc : c = t ∨ c ∈ ancestors G {y}) (j : ι) (hj : j ∈ H c) :
      j ∈ ancestors G {y} := by
    rcases hc with rfl | hc
    · simp [H, bar] at hj
    have hct : c ≠ t := fun e => hn (e ▸ hc)
    have hp : j ∈ G c := by simpa [H, bar, hct] using hj
    rw [← parents_closed G y]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, c, hc, hp⟩)
  have cover : ∀ i ∈ A, i = t ∨ i ∈ ancestors G {y} := by
    refine iter_preserve (addParents H) _ ?_ _ ?_ _
    · intro S hS j hj
      rcases mem_union.mp hj with hj | hj
      · exact hS j hj
      obtain ⟨i, hi, hp⟩ := (mem_filter.mp hj).2
      exact Or.inr (closed i (hS i hi) j hp)
    · intro i hi
      rcases mem_union.mp hi with hi | hi
      · rw [mem_singleton.mp hi]; exact Or.inr ymem
      · exact Or.inl (mem_singleton.mp hi)
  have ne (i j : ι) (hi : i ∈ A) (hj : j ∈ H i) : i ≠ t ∧ j ≠ t := by
    constructor
    · rintro rfl
      simp [H, bar] at hj
    · rintro rfl
      exact hn (closed i (cover i hi) j hj)
  have isolated (i j : ι) (e : moralAdj H A i j) : i ≠ t ∧ j ≠ t := by
    obtain ⟨hi, hj, he⟩ := e
    rcases he with he | he | ⟨c, hc, h1, h2⟩
    · exact ne i j hi he
    · exact (ne j i hj he).symm
    · exact ⟨(ne c i hc h1).2, (ne c j hc h2).2⟩
  simp only [DSep, DSepDir, Finset.union_empty, sdiff_empty]
  constructor
  · exact sep_by_invariant (A := A) (fun i => i ≠ t) (by simp [hty.symm]) (by simp)
      fun i j he _ => (isolated i j he).2
  · rw [Finset.union_comm {t} {y}]
    exact sep_by_invariant (A := A) (fun i => i = t) (by simp) (by simp [hty.symm])
      fun i j he hi => False.elim ((isolated i j he).1 hi)

end GraphFacts

noncomputable section

open Function (update)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

-- Summation over one coordinate, leaving the other coordinates unchanged.
private def sumAt (i : ι) (f : (∀ j, V j) → ℝ) (x : ∀ j, V j) : ℝ :=
  ∑ u : V i, f (update x i u)

private def Ignores (i : ι) (f : (∀ j, V j) → ℝ) : Prop :=
  ∀ x u, f (update x i u) = f x

omit [Fintype ι] [∀ i, DecidableEq (V i)] in
private theorem sumAt_congr {i : ι} {f g : (∀ j, V j) → ℝ}
    (x : ∀ j, V j) (he : ∀ z, f z = g z) : sumAt i f x = sumAt i g x := by
  rw [funext he]

private theorem sumAt_off (i : ι) (f : (∀ j, V j) → ℝ) (x : ∀ j, V j) :
    ∑ z ∈ off {i} x, f z = sumAt i f x := by
  simpa only [LawfulSingleton.insert_empty_eq, off_empty, sum_singleton, sumAt]
    using sum_off_insert (notMem_empty i) x f

private theorem sumAt_pair {a b : ι} (hab : a ≠ b) (f : (∀ j, V j) → ℝ)
    (x : ∀ j, V j) :
    ∑ z ∈ off {a, b} x, f z = sumAt b (sumAt a f) x := by
  rw [sum_off_insert (show a ∉ ({b} : Finset ι) by simp [hab]), sumAt_off]
  rfl

omit [Fintype ι] [∀ i, DecidableEq (V i)] in
private theorem sumAt_comm {i j : ι} (hij : i ≠ j) (f : (∀ k, V k) → ℝ)
    (x : ∀ k, V k) :
    sumAt i (sumAt j f) x = sumAt j (sumAt i f) x := by
  unfold sumAt
  rw [Finset.sum_comm]
  simp only [Function.update_comm hij]

omit [Fintype ι] [∀ i, DecidableEq (V i)] in
private theorem pull_left {i : ι} {f : (∀ k, V k) → ℝ}
    (hf : Ignores i f) (g : (∀ k, V k) → ℝ) (x : ∀ k, V k) :
    sumAt i (fun z => f z * g z) x = f x * sumAt i g x := by
  simp only [sumAt, show ∀ z u, f (update z i u) = f z from hf, Finset.mul_sum]

omit [Fintype ι] [∀ i, DecidableEq (V i)] in
private theorem pull_right {i : ι} {g : (∀ k, V k) → ℝ}
    (hg : Ignores i g) (f : (∀ k, V k) → ℝ) (x : ∀ k, V k) :
    sumAt i (fun z => f z * g z) x = sumAt i f x * g x := by
  simp only [sumAt, show ∀ z u, g (update z i u) = g z from hg, Finset.sum_mul]

variable (M : Model G V)

private def obs (v : ι) (D : Finset ι) (x : ∀ j, V j) :=
  cond M.joint {v} D x

private def act (t v : ι) (D : Finset ι) (x : ∀ j, V j) :=
  cond (M.doJoint {t} x) {v} D x

private theorem obs_ignores {v w : ι} {D : Finset ι} (hvw : v ≠ w) (hw : w ∉ D) :
    Ignores w (obs M v D) := by
  intro x u
  apply cond_congr
  intro i hi
  apply Function.update_of_ne
  rintro rfl
  rcases mem_union.mp hi with h | h
  · exact hvw (mem_singleton.mp h).symm
  · exact hw h

private theorem obs_pos (D : Finset ι) (x : ∀ j, V j) : 0 < marg M.joint D x := by
  rw [← M.doJoint_empty x]
  exact M.marg_doJoint_pos ∅ D x

private theorem obs_total {v w : ι} {D : Finset ι} (hvw : v ≠ w) (hw : w ∉ D)
    (x : ∀ j, V j) :
    sumAt w (fun z => obs M w D z * obs M v (insert w D) z) x = obs M v D x :=
  (cond_total M.joint hw hvw x fun _ => obs_pos M _ _).symm

private theorem obs_const {w : ι} {D : Finset ι} (hw : w ∉ D)
    {f : (∀ j, V j) → ℝ} (hf : Ignores w f) (x : ∀ j, V j) :
    sumAt w (fun z => obs M w D z * f z) x = f x := by
  rw [pull_right hf]
  have h : sumAt w (obs M w D) x = 1 :=
    sum_cond_one M.joint hw x (obs_pos M D x)
  rw [h, one_mul]

private theorem act_total {t v w : ι} (htw : t ≠ w) (hvw : v ≠ w) (x : ∀ j, V j) :
    sumAt w (fun z => act M t w ∅ z * act M t v {w} z) x = act M t v ∅ x := by
  have e (u : V w) : M.doJoint {t} (update x w u) = M.doJoint {t} x :=
    M.doJoint_congr _ fun i hi => Function.update_of_ne
      (by rw [mem_singleton.mp hi]; exact htw) _ _
  simp only [sumAt, act, e]
  symm
  apply cond_total _ (notMem_empty w) hvw x
  intro u
  rw [← e u]
  exact M.marg_doJoint_pos _ _ _

section Rules

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private theorem observe_drop {v : ι} {Z D : Finset ι}
    (hvz : v ∉ Z) (hvd : v ∉ D) (hzd : Disjoint Z D)
    (hs : DSep G {v} Z D) (x : ∀ j, V j) :
    obs M v (Z ∪ D) x = obs M v D x := by
  have e := dc.rule1 G hG M ∅ {v} Z D x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (disjoint_singleton_left.mpr hvz)
    (disjoint_singleton_left.mpr hvd) hzd (by simpa using hs)
  simpa only [obs, M.doJoint_empty] using e

private theorem exchange {v t : ι} {D : Finset ι} (hvt : v ≠ t) (hvd : v ∉ D)
    (htd : t ∉ D) (hs : DSep (under G {t}) {v} {t} D) (x : ∀ j, V j) :
    act M t v D x = obs M v (insert t D) x := by
  have e := dc.rule2 G hG M ∅ {v} {t} D x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (disjoint_singleton.mpr hvt)
    (disjoint_singleton_left.mpr hvd) (disjoint_singleton_left.mpr htd)
    (by simpa using hs)
  simpa only [obs, act, M.doJoint_empty, empty_union, Finset.singleton_union] using e.symm

private theorem nonanc {v t : ι} (htv : t ≠ v) (hn : t ∉ ancestors G {v})
    (x : ∀ j, V j) : act M t v ∅ x = obs M v ∅ x := by
  have e := dc.rule3 G hG M ∅ {v} {t} ∅ x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (disjoint_singleton.mpr htv.symm)
    (by simp) (by simp) (by simpa using sep_bar htv hn)
  simpa only [obs, act, M.doJoint_empty, empty_union] using e

end Rules

variable {t y a b : ι}

private def inner (t y a b : ι) : (∀ j, V j) → ℝ :=
  sumAt t (fun z => obs M t {a, b} z * obs M y {t, a} z)

private def outer (t y a b : ι) : (∀ j, V j) → ℝ :=
  sumAt b (sumAt a (fun z =>
    obs M a {t, b} z * (obs M b ∅ z * inner M t y a b z)))

-- Marginalize B inside the average over the copy of T.
private theorem marginalize_b (hab : a ≠ b) (htb : t ≠ b) (hta : t ≠ a)
    {f : (∀ j, V j) → ℝ} (hf : Ignores b f) (x : ∀ j, V j) :
    sumAt b (fun z => obs M b {a} z *
      sumAt t (fun w => obs M t {a, b} w * f w) z) x =
    sumAt t (fun w => obs M t {a} w * f w) x := by
  have hi : Ignores t (obs M b {a}) :=
    obs_ignores M htb.symm (by simp [hta])
  have move (z : ∀ j, V j) :
      obs M b {a} z * sumAt t (fun w => obs M t {a, b} w * f w) z =
      sumAt t (fun w => (obs M b {a} w * obs M t {a, b} w) * f w) z := by
    simp only [mul_assoc, pull_left hi]
  have marginal (z : ∀ j, V j) :
      sumAt b (fun w => obs M b {a} w * obs M t {a, b} w) z = obs M t {a} z := by
    rw [show ({a, b} : Finset ι) = {b, a} from Finset.insert_comm a b ∅]
    exact obs_total M htb (by simp [hab.symm]) z
  simp only [move]
  rw [sumAt_comm htb.symm]
  refine sumAt_congr x fun z => ?_
  rw [pull_right hf, marginal]

-- Case 1. Swap the two outside factors before marginalizing B.
private theorem outer_indep (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (h : ∀ z, obs M a {t, b} z = obs M a {b} z) (x : ∀ j, V j) :
    outer M t y a b x = obs M y ∅ x := by
  have swap (z : ∀ j, V j) :
      obs M a {b} z * obs M b ∅ z = obs M a ∅ z * obs M b {a} z := by
    rw [mul_comm]
    have e := cond_mul_cond M.joint b a ∅ z (obs_pos M _ _).ne'
    have e' := cond_mul_cond M.joint a b ∅ z (obs_pos M _ _).ne'
    rw [Finset.insert_comm a b] at e
    exact e.trans e'.symm
  have reorg (z : ∀ j, V j) :
      obs M a {t, b} z * (obs M b ∅ z * inner M t y a b z) =
      obs M a ∅ z * (obs M b {a} z * inner M t y a b z) := by
    rw [h, ← mul_assoc, swap, mul_assoc]
  have ignore : Ignores b (obs M y {t, a}) :=
    obs_ignores M hyb (by simp [htb.symm, hab.symm])
  have mid (z : ∀ j, V j) :
      sumAt b (fun w => obs M b {a} w * inner M t y a b w) z = obs M y {a} z :=
    (marginalize_b M hab htb hta ignore z).trans
      (obs_total M hty.symm (by simp [hta]) z)
  unfold outer
  rw [sumAt_comm hab.symm]
  refine Eq.trans ?_ (obs_total M hya (notMem_empty a) x)
  refine sumAt_congr x fun z => ?_
  simp only [reorg, pull_left (obs_ignores M hab (notMem_empty b)), mid]
  rfl

-- Cases 2 and 3. The outside weights sum to one.
private theorem outer_const (hta : t ≠ a) (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (h : ∀ z, inner M t y a b z = obs M y ∅ z) (x : ∀ j, V j) :
    outer M t y a b x = obs M y ∅ x := by
  have hi : Ignores a (fun z => obs M b ∅ z * obs M y ∅ z) := by
    intro z u
    dsimp only
    rw [obs_ignores M hab.symm (notMem_empty a) z u,
      obs_ignores M hya (notMem_empty a) z u]
  have ha : a ∉ ({t, b} : Finset ι) := by simp [hta.symm, hab]
  refine Eq.trans ?_ (obs_const M (notMem_empty b) (obs_ignores M hyb (notMem_empty b)) x)
  unfold outer
  refine sumAt_congr x fun z => ?_
  simp only [h, obs_const M ha hi]

-- Cases 4 and 5. Sum over B first, then use total probability under do(t).
private theorem outer_adjust (hta : t ≠ a) (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hin : ∀ z, inner M t y a b z = obs M y {a} z)
    (hy : ∀ z, act M t y {a} z = obs M y {a} z)
    (ha : ∀ z, sumAt b (fun w => obs M b ∅ w * obs M a {t, b} w) z =
      act M t a ∅ z) (x : ∀ j, V j) :
    outer M t y a b x = act M t y ∅ x := by
  have hi : Ignores b (obs M y {a}) :=
    obs_ignores M hyb (by simp [hab.symm])
  have regroup (z : ∀ j, V j) :
      obs M a {t, b} z * (obs M b ∅ z * inner M t y a b z) =
      (obs M b ∅ z * obs M a {t, b} z) * obs M y {a} z := by
    rw [hin, ← mul_assoc, mul_comm (obs M a {t, b} z)]
  unfold outer
  rw [sumAt_comm hab.symm]
  refine Eq.trans ?_ (act_total M hta hya x)
  refine sumAt_congr x fun z => ?_
  simp only [regroup, pull_right hi, ha, hy]

private theorem inner_drop (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    {D : Finset ι} (htd : t ∉ D)
    (h : ∀ z, obs M y {t, a} z = obs M y D z) (x : ∀ j, V j) :
    inner M t y a b x = obs M y D x := by
  simp only [inner, h]
  exact obs_const M (by simp [hta, htb]) (obs_ignores M hty.symm htd) x

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private theorem no_effect (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hn : t ∉ ancestors G {y})
    (hs : DSep G {t} {a} {b} ∨ DSep G {y} {a, t} ∅ ∨
      (DSep G {y} {a} ∅ ∧ DSep G {t} {b} {a})) (x : ∀ j, V j) :
    outer M t y a b x = act M t y ∅ x := by
  rw [nonanc M dc hG hty hn]
  rcases hs with h | h | ⟨hy, ht⟩
  · refine outer_indep M hty hta htb hya hyb hab ?_ x
    intro z
    exact observe_drop M dc hG (by simp [hta.symm]) (by simp [hab])
      (disjoint_singleton.mpr htb) h.symm z
  · refine outer_const M hta hya hyb hab ?_ x
    refine inner_drop M hty hta htb (notMem_empty t) ?_
    intro z
    rw [show ({t, a} : Finset ι) = {a, t} from Finset.insert_comm t a ∅]
    simpa only [Finset.union_empty] using observe_drop M dc hG
      (by simp [hya, hty.symm]) (notMem_empty y) (by simp) h z
  · refine outer_const M hta hya hyb hab ?_ x
    have dropB (w : ∀ j, V j) : obs M t {a, b} w = obs M t {a} w := by
      rw [show ({a, b} : Finset ι) = {b, a} from Finset.insert_comm a b ∅]
      exact observe_drop M dc hG (by simp [htb]) (by simp [hta])
        (disjoint_singleton.mpr hab.symm) ht w
    intro z
    simp only [inner, dropB]
    rw [obs_total M hty.symm (show t ∉ ({a} : Finset ι) by simp [hta])]
    simpa only [Finset.union_empty] using observe_drop M dc hG
      (by simp [hya]) (notMem_empty y) (by simp) hy z

private theorem adjustment (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hy : DSep G {y} {t} {a})
    (hs : (t ∉ ancestors G {b} ∧ DSep (under G {t}) {a} {t} {b}) ∨
      (DSep G {a} {b} {t} ∧ DSep (under G {t}) {a} {t} ∅)) (x : ∀ j, V j) :
    outer M t y a b x = act M t y ∅ x := by
  have dropT (z : ∀ j, V j) : obs M y {t, a} z = obs M y {a} z :=
    observe_drop M dc hG (by simp [hty.symm]) (by simp [hya])
      (disjoint_singleton.mpr hta) hy z
  refine outer_adjust M hta hya hyb hab
    (inner_drop M hty hta htb (by simp [hta]) dropT) ?_ ?_ x
  · intro z
    exact (exchange M dc hG hty.symm (by simp [hya]) (by simp [hta])
      (sep_under hy) z).trans (dropT z)
  intro z
  rcases hs with ⟨hn, ha⟩ | ⟨hba, ha⟩
  · have ea (w : ∀ j, V j) : act M t a {b} w = obs M a {t, b} w :=
      exchange M dc hG hta.symm (by simp [hab]) (by simp [htb]) ha w
    simpa only [ea, nonanc M dc hG htb hn] using act_total M htb hab z
  · have dropB (w : ∀ j, V j) : obs M a {t, b} w = obs M a {t} w := by
      rw [show ({t, b} : Finset ι) = {b, t} from Finset.insert_comm t b ∅]
      exact observe_drop M dc hG (by simp [hab]) (by simp [hta.symm])
        (disjoint_singleton.mpr htb.symm) hba w
    simp only [dropB]
    refine Eq.trans (obs_const M (notMem_empty b)
      (obs_ignores M hab (show b ∉ ({t} : Finset ι) by simp [htb.symm])) z) ?_
    exact (exchange M dc hG hta.symm (notMem_empty a) (notMem_empty t) ha z).symm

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
  rw [M.effect_eq_cond hG]
  refine Eq.trans (b := outer M (r 0) (r 1) (r 2) (r 3) x) ?_ ?_
  · simp only [F, Formula.map, image_insert, image_singleton, image_empty,
      Formula.eval_sum, Formula.eval_mul, Formula.eval_prob, ← off.eq_def, sumAt_off,
      sumAt_pair hab]
    rfl
  · rcases hc with ⟨hn, hs⟩ | ⟨hy, hs⟩
    · exact no_effect M (dc n card) hG hty hta htb hya hyb hab hn hs x
    · exact adjustment M (dc n card) hG hty hta htb hya hyb hab hy hs x

end IdTheory.Discovered.Shape49

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape49.F IdTheory.Discovered.Shape49.C :=
  IdTheory.Discovered.Shape49.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape49.F IdTheory.Discovered.Shape49.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape49.sufficient

#print axioms IdTheory.Discovered.Shape49.sufficient
