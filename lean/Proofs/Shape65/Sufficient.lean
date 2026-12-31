import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape65

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b) P(b | t) (P(t | a, y) P(y | a, b)) / ((sum_{y} P(t | a, y) P(y | a, b)))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {3}) (.mul (.prob 3 {0}) (.div (.mul (.prob 0 {1, 2}) (.prob 1 {2, 3})) (.sum {1} (.mul (.prob 0 {1, 2}) (.prob 1 {2, 3})))))))

/-- The criterion: ((({T} ⊥ {Y} | {A} in G) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {B} | {} in G)) ∧ ¬(T ∈ An(Y) in G)) ∨ (({T} ⊥ {Y} | {A} in G) ∧ ({T} ⊥ {Y} | {B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({T} ⊥ {B} | {A, Y} in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {T, B} in G)) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({B} ⊥ {Y} | {A} in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({T} ⊥ {Y} | {A} in G[under T]) ∧ ¬(T ∈ An(A) in G))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [1] [2]) (.and (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [1] [3] [])) (.not (.anc ⟨[], []⟩ 0 1)))) (.or (.and (.dsep ⟨[], []⟩ [0] [1] [2]) (.and (.dsep ⟨[], []⟩ [0] [1] [3]) (.dsep ⟨[], [0]⟩ [0] [1] []))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] [2, 1]) (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [0, 3])) (.dsep ⟨[], [0]⟩ [0] [1] []))) (.and (.dsep ⟨[], []⟩ [3] [1] [2]) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [0] [1] [2]) (.not (.anc ⟨[], []⟩ 0 2))))))))
section GraphFacts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- An expanding operation on finite sets has stabilized after |ι| iterations.
private theorem parents_fixed (G : Graph ι) (S : Finset ι) :
    addParents G (ancestors G S) = ancestors G S := by
  let R := fun k : ℕ => (addParents G)^[k] S
  have step (k : ℕ) : R (k+1) = addParents G (R k) :=
    Function.iterate_succ_apply' _ _ _
  have strict (k : ℕ) (h : R (k+1) ≠ R k) : (R k).card < (R (k+1)).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, Ne.symm h⟩
    rw [step]
    exact subset_union_left
  have growth (k : ℕ) (h : R (k+1) ≠ R k) : k < (R (k+1)).card := by
    induction k with
    | zero => exact lt_of_le_of_lt (Nat.zero_le _) (strict _ h)
    | succ k ih =>
      have ne : R (k+1) ≠ R k := by
        intro e
        apply h
        exact (step (k+1)).trans ((congrArg (addParents G) e).trans (step k).symm)
      exact lt_of_le_of_lt (Nat.succ_le_of_lt (ih ne)) (strict _ h)
  change addParents G (R (Fintype.card ι)) = R (Fintype.card ι)
  rw [← step]
  by_contra h
  exact (not_lt_of_ge (Finset.card_le_univ _)) (growth _ h)

private theorem sep_of_invariant (H : Graph ι) (u v : ι) (P : ι → Prop)
    (hu : P u) (hv : ¬ P v)
    (h : ∀ i j, moralAdj H (ancestors H {u,v}) i j → P i → P j) :
    DSepDir H {u} {v} ∅ := by
  let f := addNeighbours H (ancestors H {u,v}) ∅
  have inv (k : ℕ) : ∀ j ∈ f^[k] {u}, P j := by
    induction k with
    | zero => simpa using hu
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with hj | hj
      · exact ih j hj
      obtain ⟨i, hi, hij⟩ := (mem_filter.mp hj).2.2
      exact h i j hij (ih i hi)
  simp only [DSepDir, union_empty, singleton_union, sdiff_empty, disjoint_singleton_right]
  exact fun hj => hv (inv _ v hj)

-- In the ancestral moral graph after cutting the parents of t, no edge
-- touches t if t was outside the ancestors of v.
private theorem sep_bar {G : Graph ι} {t v : ι} (htv : t ≠ v)
    (hn : t ∉ ancestors G {v}) : DSep (bar G {t}) {v} {t} ∅ := by
  let H := bar G {t}
  let A := ancestors G {v}
  have hv : v ∈ A := by
    have mem (k : ℕ) : v ∈ (addParents G)^[k] {v} := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact mem_union_left _ ih
    exact mem _
  have parents (i : ι) (hi : i ∈ insert t A) : H i ⊆ A := by
    by_cases e : i = t
    · simp [H, bar, e]
    have hi' := (mem_insert.mp hi).resolve_left e
    intro j hj
    have hj' : j ∈ G i := by simpa [H, bar, e] using hj
    change j ∈ ancestors G {v}
    rw [← parents_fixed G {v}]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi', hj'⟩)
  have sub (k : ℕ) : (addParents H)^[k] {v,t} ⊆ insert t A := by
    induction k with
    | zero => simp [Finset.subset_iff, hv]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with hj | hj
      · exact ih hj
      obtain ⟨i, hi, hji⟩ := (mem_filter.mp hj).2
      exact mem_insert_of_mem (parents i (ih hi) hji)
  have hp (i : ι) (hi : i ∈ ancestors H {v,t}) : t ∉ H i :=
    fun ht => hn (parents i (sub _ hi) ht)
  have iso (i j : ι) (h : moralAdj H (ancestors H {v,t}) i j) : i ≠ t ∧ j ≠ t := by
    obtain ⟨hi, hj, h⟩ := h
    have ht : H t = ∅ := by simp [H, bar]
    rcases h with h | h | ⟨c, hc, h1, h2⟩
    · exact ⟨by rintro rfl; simp [ht] at h, fun e => hp i hi (e ▸ h)⟩
    · exact ⟨fun e => hp j hj (e ▸ h), by rintro rfl; simp [ht] at h⟩
    · exact ⟨fun e => hp c hc (e ▸ h1), fun e => hp c hc (e ▸ h2)⟩
  constructor
  · exact sep_of_invariant H v t (· ≠ t) htv.symm (fun h => h rfl)
      (fun i j h _ => (iso i j h).2)
  · apply sep_of_invariant H t v (· = t) rfl htv.symm
    intro i j h e
    rw [Finset.pair_comm t v] at h
    exact False.elim ((iso i j h).1 e)

end GraphFacts

section Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {t y a b v w : ι} {D E : Finset ι}

private noncomputable def p (v : ι) (D : Finset ι) : (∀ j, V j) → ℝ :=
  cond M.joint {v} D

private theorem positive (D : Finset ι) (z : ∀ j, V j) : 0 < marg M.joint D z := by
  simpa only [M.doJoint_empty] using M.marg_doJoint_pos ∅ D z

private theorem p_const (hvw : v ≠ w) (hw : w ∉ D) {x z : ∀ j, V j}
    (hz : z ∈ off {w} x) : p M v D z = p M v D x := by
  apply cond_congr
  intro i hi
  apply (mem_filter.mp hz).2
  rw [mem_singleton]
  rintro rfl
  exact (mem_union.mp hi).elim (fun h => hvw (mem_singleton.mp h).symm) hw

private theorem single_sum (w : ι) (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off {w} x, f z = ∑ u : V w, f (Function.update x w u) := by
  simpa only [LawfulSingleton.insert_empty_eq, off_empty, sum_singleton] using
    sum_off_insert (notMem_empty w) x f

private theorem total (hvw : v ≠ w) (hw : w ∉ D) (x : ∀ j, V j) :
    ∑ z ∈ off {w} x, p M w D z * p M v (insert w D) z = p M v D x := by
  rw [single_sum]
  exact (cond_total M.joint hw hvw x fun _ => positive M _ _).symm

private theorem unit_sum (hw : w ∉ D) (x : ∀ j, V j) :
    ∑ z ∈ off {w} x, p M w D z = 1 := by
  rw [single_sum]
  exact sum_cond_one M.joint hw x (positive M _ _)

-- Either the mixing weights are unchanged, or the second conditional
-- does not depend on the value being summed out.
private theorem mix (hvw : v ≠ w) (hw : w ∉ D) (hw' : w ∉ E)
    (h : (∀ z, p M w E z = p M w D z) ∨
      (∀ z, p M v (insert w D) z = p M v D z)) (x : ∀ j, V j) :
    ∑ z ∈ off {w} x, p M w E z * p M v (insert w D) z = p M v D x := by
  rcases h with h | h
  · simp only [h, total M hvw hw]
  · calc
      _ = ∑ z ∈ off {w} x, p M w E z * p M v D x := by
        refine sum_congr rfl fun z hz => ?_
        rw [h, p_const M hvw hw hz]
      _ = _ := by rw [← sum_mul, unit_sum M hw', one_mul]

private noncomputable def numerator (t y a b : ι) (x : ∀ j, V j) : ℝ :=
  p M t {y,a} x * p M y {a,b} x

private noncomputable def ratio (t y a b : ι) (x : ∀ j, V j) : ℝ :=
  numerator M t y a b x / ∑ z ∈ off {y} x, numerator M t y a b z

-- Cancel the positive factor that is constant across the outcome values.
private theorem normalize (hty : t ≠ y) (hyD : y ∉ D) (hyE : y ∉ E)
    (h : ∀ z, numerator M t y a b z = p M t D z * p M y E z)
    (x : ∀ j, V j) : ratio M t y a b x = p M y E x := by
  have den : ∑ z ∈ off {y} x, numerator M t y a b z = p M t D x := by
    calc
      _ = ∑ z ∈ off {y} x, p M t D x * p M y E z := by
        refine sum_congr rfl fun z hz => ?_
        rw [h, p_const M hty hyD hz]
      _ = _ := by rw [← mul_sum, unit_sum M hyE, mul_one]
  have hp : 0 < p M t D x := div_pos (positive M _ _) (positive M _ _)
  rw [ratio, den, h, mul_div_cancel_left₀ _ hp.ne']

-- Factor the same joint conditional in the opposite order.
private theorem bayes (hty : t ≠ y) (hyD : y ∉ D)
    (h : ∀ z, numerator M t y a b z = p M t (insert y D) z * p M y D z)
    (x : ∀ j, V j) : ratio M t y a b x = p M y (insert t D) x := by
  apply normalize M hty hyD (by simp [hyD, hty.symm]) _ x
  intro z
  rw [h, mul_comm]
  unfold p
  rw [cond_mul_cond _ _ _ _ _ (positive M _ _).ne',
    cond_mul_cond _ _ _ _ _ (positive M _ _).ne', Finset.insert_comm]

-- Sum out w first, keeping the factor that only reads the other variables.
private theorem eliminate {u : ι} (hwu : w ≠ u) (hvw : v ≠ w) (hw : w ∉ D)
    (f g : (∀ j, V j) → ℝ) (h : ∀ x, ∑ z ∈ off {w} x, f z = g x)
    (x : ∀ j, V j) :
    ∑ z ∈ off {w,u} x, f z * p M v D z =
      ∑ z ∈ off {u} x, g z * p M v D z := by
  rw [sum_off_insert (show w ∉ ({u} : Finset ι) by simp [hwu])]
  refine sum_congr rfl fun z _ => ?_
  rw [← single_sum w z (fun q => f q * p M v D q), ← h z, sum_mul]
  refine sum_congr rfl fun q hq => ?_
  rw [p_const M hvw hw hq]

private noncomputable def value (t y a b : ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off {a,b} x, p M a {b} z * (p M b {t} z * ratio M t y a b z)

private theorem reduceA (hab : a ≠ b) (hta : t ≠ a) (g : (∀ j, V j) → ℝ)
    (h : ∀ x, ∑ z ∈ off {a} x, p M a {b} z * ratio M t y a b z = g x)
    (x : ∀ j, V j) :
    value M t y a b x = ∑ z ∈ off {b} x, p M b {t} z * g z := by
  have e := eliminate M hab hab.symm (D := {t}) (by simp [hta.symm])
    (fun z => p M a {b} z * ratio M t y a b z) g h x
  simpa only [value, mul_assoc, mul_comm, mul_left_comm] using e

private theorem reduceB (hab : a ≠ b) (htb : t ≠ b) (hyb : y ≠ b)
    (he : ∀ z, p M b {t} z = p M b ∅ z)
    (hr : ∀ z, ratio M t y a b z = p M y {t,a} z)
    (x : ∀ j, V j) :
    value M t y a b x = ∑ z ∈ off {a} x, p M a ∅ z * p M y {t,a} z := by
  have e := eliminate M hab.symm hyb (D := {t,a}) (by simp [htb.symm, hab.symm])
    (fun z => p M b ∅ z * p M a {b} z) (p M a ∅)
    (total M hab (notMem_empty b)) x
  rw [Finset.pair_comm b a] at e
  simpa only [value, he, hr, mul_assoc, mul_comm, mul_left_comm] using e

end Probability

section Calculus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
variable {t y a b : ι} {D : Finset ι}
include dc hG

private theorem observe (hyt : y ≠ t) (hy : y ∉ D) (ht : t ∉ D)
    (hs : DSep G {y} {t} D) (x : ∀ j, V j) :
    p M y (insert t D) x = p M y D x := by
  have e := dc.rule1 G hG M ∅ {y} {t} D x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hyt])
    (disjoint_singleton_left.mpr hy) (disjoint_singleton_left.mpr ht)
    (by simpa only [bar_empty, empty_union] using hs)
  simpa only [M.doJoint_empty, singleton_union, p] using e

private theorem exchange (hty : t ≠ y) (hy : y ∉ D) (ht : t ∉ D)
    (hs : DSep (under G {t}) {t} {y} D) (x : ∀ j, V j) :
    p M y (insert t D) x = cond (M.doJoint {t} x) {y} D x := by
  have e := dc.rule2 G hG M ∅ {y} {t} D x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hty.symm])
    (disjoint_singleton_left.mpr hy) (disjoint_singleton_left.mpr ht)
    (by simpa only [bar_empty, empty_union] using hs.symm)
  simpa only [M.doJoint_empty, empty_union, singleton_union, p] using e

private theorem unaffected (hty : t ≠ y) (hn : t ∉ ancestors G {y}) (x : ∀ j, V j) :
    p M y ∅ x = cond (M.doJoint {t} x) {y} ∅ x := by
  have e := dc.rule3 G hG M ∅ {y} {t} ∅ x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hty.symm]) (by simp) (by simp)
    (by simpa only [bar_empty, empty_union, ancestors_empty, sdiff_empty] using
      sep_bar hty hn)
  simpa only [M.doJoint_empty, empty_union, p] using e.symm

private theorem unadjusted (hty : t ≠ y)
    (hs : DSep (under G {t}) {t} {y} ∅) (x : ∀ j, V j) :
    p M y {t} x = M.effect t y x := by
  rw [M.effect_eq_cond hG]
  exact exchange dc hG M hty (notMem_empty _) (notMem_empty _) hs x

private theorem adjusted (hty : t ≠ y) (hta : t ≠ a) (hya : y ≠ a)
    (hs : DSep (under G {t}) {t} {y} {a}) (hn : t ∉ ancestors G {a})
    (x : ∀ j, V j) :
    ∑ z ∈ off {a} x, p M a ∅ z * p M y {t,a} z = M.effect t y x := by
  have fixT (u : V a) : M.doJoint {t} (Function.update x a u) = M.doJoint {t} x := by
    apply M.doJoint_congr
    intro i hi
    rw [mem_singleton.mp hi, Function.update_of_ne hta]
  have e := cond_total (M.doJoint {t} x) (notMem_empty a) hya x (fun u => by
    rw [← fixT u]
    exact M.marg_doJoint_pos _ _ _)
  rw [M.effect_eq_cond hG, e, single_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [← fixT u, unaffected dc hG M hta hn,
    exchange dc hG M hty (by simp [hya]) (by simp [hta]) hs, LawfulSingleton.insert_empty_eq]

-- In the first two cases the treatment factor is constant in y.
private theorem drop_treatment (hty : t ≠ y) (hta : t ≠ a) (hya : y ≠ a)
    (hyb : y ≠ b) (hab : a ≠ b) (hs : DSep G {t} {y} {a}) (x : ∀ j, V j) :
    value M t y a b x = ∑ z ∈ off {b} x, p M b {t} z * p M y {b} z := by
  have hr (z : ∀ j, V j) : ratio M t y a b z = p M y {a,b} z := by
    apply normalize M (D := {a}) hty (by simp [hya]) (by simp [hya, hyb]) _ z
    intro q
    rw [numerator, observe dc hG M hty (by simp [hta]) (by simp [hya]) hs]
  apply reduceA M hab hta
  intro z
  simp only [hr]
  exact total M hya (by simp [hab]) z

-- In the third case the numerator is the joint conditional of t,y given a,b.
private theorem condition_treatment (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hs : DSep G {t} {b} {a,y})
    (ha : DSep G {t} {a} {b} ∨ DSep G {y} {a} {t,b}) (x : ∀ j, V j) :
    value M t y a b x = p M y {t} x := by
  rw [Finset.pair_comm a y] at hs
  have hr (z : ∀ j, V j) : ratio M t y a b z = p M y (insert a {t,b}) z := by
    rw [Finset.insert_comm a t]
    apply bayes M hty (by simp [hya, hyb]) _ z
    intro q
    have e : insert y ({a,b} : Finset ι) = insert b {y,a} := by
      rw [Finset.pair_comm a b, Finset.insert_comm y b]
    rw [numerator, e, observe dc hG M htb (by simp [hty, hta])
      (by simp [hyb.symm, hab.symm]) hs]
  refine (reduceA M hab hta (p M y (insert b {t})) ?_ x).trans
    (total M hyb (by simp [htb.symm]) x)
  intro z
  rw [Finset.pair_comm b t]
  simp only [hr]
  apply mix M hya (by simp [hta.symm, hab]) (by simp [hab])
  rcases ha with h | h
  · exact Or.inl fun q => (observe dc hG M hta.symm (by simp [hab])
      (by simp [htb]) h.symm q).symm
  · exact Or.inr (observe dc hG M hya (by simp [hty.symm, hyb])
      (by simp [hta.symm, hab]) h)

-- In the last case the numerator is the joint conditional given a alone.
private theorem adjust_a (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hb : DSep G {b} {y} {a}) (hi : DSep G {t} {b} ∅)
    (hs : DSep (under G {t}) {t} {y} {a}) (hn : t ∉ ancestors G {a})
    (x : ∀ j, V j) : value M t y a b x = M.effect t y x := by
  refine (reduceB M hab htb hyb ?_ ?_ x).trans (adjusted dc hG M hty hta hya hs hn x)
  · simpa only [LawfulSingleton.insert_empty_eq] using
      observe dc hG M htb.symm (notMem_empty _) (notMem_empty _) hi.symm
  · intro z
    apply bayes M hty (by simp [hya]) _ z
    intro q
    rw [numerator, Finset.pair_comm a b, observe dc hG M hyb
      (by simp [hya]) (by simp [hab.symm]) hb.symm]

end Calculus

theorem sufficient : Formula.Sufficient F C := by
  intro dc n G hG r hr hc card M x
  specialize dc n card
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  have hty : r 0 ≠ r 1 := hr.ne (by decide)
  have hta : r 0 ≠ r 2 := hr.ne (by decide)
  have htb : r 0 ≠ r 3 := hr.ne (by decide)
  have hya : r 1 ≠ r 2 := hr.ne (by decide)
  have hyb : r 1 ≠ r 3 := hr.ne (by decide)
  have hab : r 2 ≠ r 3 := hr.ne (by decide)
  simp only [F, Formula.map, image_insert, image_singleton]
  change value M (r 0) (r 1) (r 2) (r 3) x = M.effect (r 0) (r 1) x
  generalize r 0 = t, r 1 = y, r 2 = a, r 3 = b at hc hty hta htb hya hyb hab ⊢
  rcases hc with ⟨hs, hi, hn⟩ | ⟨hs, hb, hu⟩ | ⟨hs, ha, hu⟩ | ⟨hb, hi, hs, hn⟩
  · rw [drop_treatment dc hG M hty hta hya hyb hab hs, M.effect_eq_cond hG,
      ← unaffected dc hG M hty hn]
    have h : (∀ z, p M b {t} z = p M b ∅ z) ∨
        (∀ z, p M y (insert b ∅) z = p M y ∅ z) := by
      rcases hi with h | h
      · left
        simpa only [LawfulSingleton.insert_empty_eq] using
          observe dc hG M htb.symm (notMem_empty _) (notMem_empty _) h.symm
      · exact Or.inr (observe dc hG M hyb (notMem_empty _) (notMem_empty _) h)
    simpa only [LawfulSingleton.insert_empty_eq] using
      mix M hyb (notMem_empty b) (by simp [htb.symm]) h x
  · rw [drop_treatment dc hG M hty hta hya hyb hab hs, ← unadjusted dc hG M hty hu]
    have e (z : ∀ j, Fin (card j)) : p M y (insert b {t}) z = p M y {b} z := by
      rw [Finset.pair_comm b t]
      exact observe dc hG M hty.symm (by simp [hyb]) (by simp [htb]) hb.symm z
    simpa only [e] using total M (D := {t}) hyb (by simp [htb.symm]) x
  · exact (condition_treatment dc hG M hty hta htb hya hyb hab hs ha x).trans
      (unadjusted dc hG M hty hu x)
  · exact adjust_a dc hG M hty hta htb hya hyb hab hb hi hs hn x

end IdTheory.Discovered.Shape65

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape65.F IdTheory.Discovered.Shape65.C :=
  IdTheory.Discovered.Shape65.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape65.F IdTheory.Discovered.Shape65.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape65.sufficient

#print axioms IdTheory.Discovered.Shape65.sufficient
