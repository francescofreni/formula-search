import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape37

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a) P(y | b, t) (sum_{t} P(b | a, t) P(t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 ∅) (.mul (.prob 1 {0, 3}) (.sum {0} (.mul (.prob 3 {0, 2}) (.prob 0 ∅))))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G)) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ (({A} ⊥ {T} | {} in G) ∨ ({A} ⊥ {B} | {T} in G) ∨ ({T} ⊥ {B} | {A} in G)))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [3] [1] [0])) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.or (.dsep ⟨[], []⟩ [2] [0] []) (.or (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[], []⟩ [0] [3] [2]))))))
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Graph ι}

/-- The parent closure from a singleton stabilizes within the size of the graph. -/
private theorem parents_closed (G : Graph ι) (b : ι) :
    addParents G (ancestors G {b}) = ancestors G {b} := by
  have growth (k : ℕ) :
      let R := (addParents G)^[k] {b}
      addParents G R = R ∨ k < R.card := by
    induction k with
    | zero => exact Or.inr (by simp)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      let R := (addParents G)^[k] {b}
      by_cases h : addParents G R = R
      · exact Or.inl (congrArg (addParents G) h)
      · have hlt : R.card < (addParents G R).card :=
          card_lt_card (ssubset_of_subset_of_ne
            (show R ⊆ addParents G R from subset_union_left) (Ne.symm h))
        exact Or.inr (lt_of_le_of_lt (Nat.succ_le_of_lt (ih.resolve_left h)) hlt)
  exact (growth (Fintype.card ι)).resolve_right (not_lt.mpr (card_le_univ _))

/-- A predicate preserved by moral adjacency separates the two endpoints
    if it holds only at the first endpoint. -/
private theorem moral_cut {H : Graph ι} {s d : ι} (P : ι → Prop)
    (hs : P s) (hd : ¬ P d)
    (step : ∀ i j, P i → moralAdj H (ancestors H {s,d}) i j → P j) :
    DSepDir H {s} {d} ∅ := by
  let A := ancestors H {s,d}
  have inv (k : ℕ) : ∀ j ∈ (addNeighbours H A ∅)^[k] {s}, P j := by
    induction k with
    | zero => simpa using hs
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with old | new
      · exact ih j old
      · obtain ⟨_, _, i, hi, hij⟩ := mem_filter.mp new
        exact step i j (ih i hi) hij
  simp only [DSepDir, union_empty, singleton_union, sdiff_empty, disjoint_singleton_right]
  exact fun h => hd (inv _ _ h)

private theorem sep_bar_of_nonanc {t b : ι} (htb : t ≠ b)
    (hna : t ∉ ancestors G {b}) : DSep (bar G {t}) {t} {b} ∅ := by
  let H := bar G {t}
  let A := ancestors H {t,b}
  have ht : H t = ∅ := by simp [H, bar]
  -- The cut prevents the search for parents from extending past t.
  have sub (k : ℕ) : ∀ i ∈ (addParents H)^[k] {t,b},
      i = t ∨ i ∈ (addParents G)^[k] {b} := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      intro i hi
      rcases mem_union.mp hi with old | new
      · exact (ih i old).imp_right fun h => mem_union_left _ h
      · obtain ⟨_, c, hc, hic⟩ := mem_filter.mp new
        by_cases hct : c = t
        · simp [hct, ht] at hic
        · have hic' : i ∈ G c := by simpa [H, bar, hct] using hic
          exact Or.inr (mem_union_right _ (mem_filter.mpr
            ⟨mem_univ _, c, (ih c hc).resolve_left hct, hic'⟩))
  have noChild (c : ι) (hc : c ∈ A) : t ∉ H c := by
    intro htc
    by_cases hct : c = t
    · simp [hct, ht] at htc
    have hc' : c ∈ ancestors G {b} := (sub _ c hc).resolve_left hct
    have htc' : t ∈ G c := by simpa [H, bar, hct] using htc
    apply hna
    rw [← parents_closed G b]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, c, hc', htc'⟩)
  constructor
  · refine moral_cut (· = t) rfl (Ne.symm htb) ?_
    rintro _ j rfl ⟨_, hj, h | h | ⟨c, hc, h, _⟩⟩
    · simp [bar] at h
    · exact (noChild j hj h).elim
    · exact (noChild c hc h).elim
  · refine moral_cut (· ≠ t) (Ne.symm htb) (fun h => h rfl) ?_
    intro i j _ h e
    rw [e, pair_comm b t] at h
    rcases h with ⟨hi, _, h | h | ⟨c, hc, _, h⟩⟩
    · exact noChild i hi h
    · simp [bar] at h
    · exact noChild c hc h

end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V)

private theorem obs_pos (D : Finset ι) (z : ∀ j, V j) :
    0 < marg M.joint D z := by
  rw [← M.doJoint_empty z]
  exact M.marg_doJoint_pos ∅ D z

private theorem cond_update {v w : ι} {D : Finset ι} (hw : w ∉ insert v D)
    (z : ∀ j, V j) (u : V w) :
    cond M.joint {v} D (Function.update z w u) = cond M.joint {v} D z := by
  apply cond_congr
  rw [singleton_union]
  exact fun i hi => Function.update_of_ne (by rintro rfl; exact hw hi) _ _

/-- Average over the marginal law of w, leaving the other arguments fixed. -/
private noncomputable def avg (w : ι) (g : (∀ j, V j) → ℝ) (z : ∀ j, V j) : ℝ :=
  ∑ u : V w, cond M.joint {w} ∅ (Function.update z w u) * g (Function.update z w u)

private theorem avg_skip {v w : ι} {D : Finset ι} (hw : w ∉ insert v D) :
    avg M w (cond M.joint {v} D) = cond M.joint {v} D := by
  funext z
  simp only [avg, cond_update M hw, ← Finset.sum_mul,
    sum_cond_one M.joint (notMem_empty w) z (obs_pos M _ _), one_mul]

private theorem avg_total {v w : ι} {D : Finset ι} (hvw : v ≠ w) (hw : w ∉ D)
    (h : cond M.joint {w} D = cond M.joint {w} ∅) :
    avg M w (cond M.joint {v} (insert w D)) = cond M.joint {v} D := by
  funext z
  have e := cond_total M.joint hw hvw z (fun _ => obs_pos M _ _)
  rw [h] at e
  exact e.symm

private theorem avg_norm {w b : ι} (hbw : b ≠ w) {g : (∀ j, V j) → ℝ}
    (hg : ∀ z, ∑ v : V b, g (Function.update z b v) = 1) (z : ∀ j, V j) :
    ∑ v : V b, avg M w g (Function.update z b v) = 1 := by
  unfold avg
  rw [Finset.sum_comm]
  have hb : b ∉ insert w (∅ : Finset ι) := by simp [hbw]
  simp only [Function.update_comm hbw, cond_update M hb, ← Finset.mul_sum, hg, mul_one]
  exact sum_cond_one M.joint (notMem_empty w) z (obs_pos M _ _)

private theorem drop_given (dc : DoCalculus ι V) (hG : Acyclic G)
    {v w : ι} {D : Finset ι} (hvw : v ≠ w) (hv : v ∉ D) (hw : w ∉ D)
    (hs : DSep G {w} {v} D) :
    cond M.joint {v} (insert w D) = cond M.joint {v} D := by
  funext z
  have e := dc.rule1 G hG M ∅ {v} {w} D z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (disjoint_singleton.mpr hvw)
    (disjoint_singleton_left.mpr hv) (disjoint_singleton_left.mpr hw)
    (by simpa using hs.symm)
  simpa only [M.doJoint_empty, singleton_union] using e

/-- Each of the three separations makes the two averages recover P(b). -/
private theorem weight_eq (dc : DoCalculus ι V) (hG : Acyclic G)
    {t a b : ι} (hta : t ≠ a) (htb : t ≠ b) (hab : a ≠ b)
    (hs : DSep G {a} {t} ∅ ∨ DSep G {a} {b} {t} ∨ DSep G {t} {b} {a}) :
    avg M a (avg M t (cond M.joint {b} {t,a})) = cond M.joint {b} ∅ := by
  have eA := avg_total M hab.symm (notMem_empty a) rfl
  have eT := avg_total M htb.symm (notMem_empty t) rfl
  rw [LawfulSingleton.insert_empty_eq] at eT
  rcases hs with ha | ha | ht
  · have et := drop_given M dc hG hta (notMem_empty t) (notMem_empty a) ha
    rw [avg_total M htb.symm (show t ∉ ({a} : Finset ι) by simp [hta]) et]
    exact eA
  · have eb := drop_given M dc hG hab.symm (by simp [htb.symm]) (by simp [hta.symm]) ha
    rw [pair_comm t a, eb, eT]
    exact avg_skip M (by simp [hab])
  · have eb := drop_given M dc hG htb.symm (by simp [hab.symm]) (by simp [hta]) ht
    rw [eb, avg_skip M (v := b) (w := t) (D := {a}) (by simp [htb, hta])]
    exact eA

private theorem sum_one_var (v : ι) (x : ∀ j, V j) (g : (∀ j, V j) → ℝ) :
    ∑ z ∈ off {v} x, g z = ∑ u : V v, g (Function.update x v u) := by
  simpa only [LawfulSingleton.insert_empty_eq, off_empty, sum_singleton] using
    sum_off_insert (notMem_empty v) x g

private theorem eval_pair {a b : ι} (hab : a ≠ b) (f : Formula ι) (x : ∀ j, V j) :
    (Formula.sum {a,b} f).eval M.joint x =
      ∑ v : V b, ∑ u : V a, f.eval M.joint (Function.update (Function.update x b v) a u) := by
  change ∑ z ∈ off {a,b} x, f.eval M.joint z = _
  rw [sum_off_insert (show a ∉ ({b} : Finset ι) by simp [hab]), sum_one_var]

private theorem eval_inner (t a b : ι) (x : ∀ j, V j) :
    (Formula.sum {t} (.mul (.prob b {t,a}) (.prob t ∅))).eval M.joint x =
      avg M t (cond M.joint {b} {t,a}) x := by
  rw [Formula.eval_sum]
  change ∑ z ∈ off {t} x, _ = _
  rw [sum_one_var, avg]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Group the outer sum by b, keeping the original treatment value in P(y | t,b). -/
private theorem eval_shape (r : Fin 4 → ι) (hr : Function.Injective r) (x : ∀ j, V j) :
    (F.map r).eval M.joint x =
      ∑ u : V (r 3), avg M (r 2) (avg M (r 0) (cond M.joint {r 3} {r 0,r 2}))
          (Function.update x (r 3) u) *
        cond M.joint {r 1} {r 0,r 3} (Function.update x (r 3) u) := by
  have hab : r 2 ≠ r 3 := hr.ne (by decide)
  have ha : r 2 ∉ insert (r 1) ({r 0, r 3} : Finset ι) := by
    simp [hr.eq_iff]
  simp only [F, Formula.map, image_insert, image_singleton, image_empty]
  rw [eval_pair M hab]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [avg, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Formula.eval_mul, Formula.eval_mul, Formula.eval_prob, Formula.eval_prob,
    eval_inner, cond_update M ha]
  ring

private theorem exchange (dc : DoCalculus ι V) (hG : Acyclic G)
    {t y : ι} {D : Finset ι} (hyt : y ≠ t) (hy : y ∉ D) (ht : t ∉ D)
    (hs : DSep (under G {t}) {t} {y} D) (z : ∀ j, V j) :
    cond M.joint {y} (insert t D) z = cond (M.doJoint {t} z) {y} D z := by
  have e := dc.rule2 G hG M ∅ {y} {t} D z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (disjoint_singleton.mpr hyt)
    (disjoint_singleton_left.mpr hy) (disjoint_singleton_left.mpr ht)
    (by simpa using hs.symm)
  simpa only [M.doJoint_empty, singleton_union, empty_union] using e

private theorem adjustment (dc : DoCalculus ι V) (hG : Acyclic G)
    {t y b : ι} (hyt : y ≠ t) (htb : t ≠ b) (hyb : y ≠ b)
    (hna : t ∉ ancestors G {b}) (hs : DSep (under G {t}) {t} {y} {b})
    (x : ∀ j, V j) :
    ∑ u : V b, cond M.joint {b} ∅ (Function.update x b u) *
      cond M.joint {y} {t,b} (Function.update x b u) = M.effect t y x := by
  have remove (z : ∀ j, V j) :
      cond (M.doJoint {t} z) {b} ∅ z = cond M.joint {b} ∅ z := by
    have e := dc.rule3 G hG M ∅ {b} {t} ∅ z z (fun _ _ => rfl)
      (by simp) (by simp) (by simp) (disjoint_singleton.mpr htb.symm)
      (by simp) (by simp) (by simpa using (sep_bar_of_nonanc htb hna).symm)
    simpa only [empty_union, M.doJoint_empty] using e
  have same (u : V b) : M.doJoint {t} (Function.update x b u) = M.doJoint {t} x := by
    apply M.doJoint_congr
    intro i hi
    rw [mem_singleton.mp hi, Function.update_of_ne htb]
  rw [M.effect_eq_cond hG, cond_total (M.doJoint {t} x) (notMem_empty b) hyb x
    (fun u => by rw [← same u]; exact M.marg_doJoint_pos _ _ _)]
  simp only [LawfulSingleton.insert_empty_eq]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← same u, remove, exchange M dc hG hyt (by simp [hyb]) (by simp [htb]) hs]

private theorem constant_response (dc : DoCalculus ι V) (hG : Acyclic G)
    {t y a b : ι} (hyt : y ≠ t) (htb : t ≠ b) (hyb : y ≠ b) (hab : a ≠ b)
    (h0 : DSep (under G {t}) {t} {y} ∅) (h1 : DSep G {b} {y} {t})
    (x : ∀ j, V j) :
    ∑ u : V b, avg M a (avg M t (cond M.joint {b} {t,a})) (Function.update x b u) *
      cond M.joint {y} {t,b} (Function.update x b u) = M.effect t y x := by
  have response (u : V b) :
      cond M.joint {y} {t,b} (Function.update x b u) = cond M.joint {y} {t} x := by
    rw [pair_comm t b, drop_given M dc hG hyb (by simp [hyt]) (by simp [htb.symm]) h1]
    exact cond_update M (by simp [hyb.symm, htb.symm]) x u
  have total : ∑ u : V b, avg M a (avg M t (cond M.joint {b} {t,a}))
      (Function.update x b u) = 1 :=
    avg_norm M hab.symm (avg_norm M htb.symm (fun z =>
      sum_cond_one M.joint (by simp [htb.symm, hab.symm]) z (obs_pos M _ _))) x
  simp only [response, ← Finset.sum_mul, total, one_mul]
  rw [M.effect_eq_cond hG]
  exact exchange M dc hG hyt (notMem_empty y) (notMem_empty t) h0 x

end

theorem sufficient : Formula.Sufficient F C := by
  intro dc n G hG r hr hc card M x
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  have hyt : r 1 ≠ r 0 := hr.ne (by decide)
  have hta : r 0 ≠ r 2 := hr.ne (by decide)
  have htb : r 0 ≠ r 3 := hr.ne (by decide)
  have hyb : r 1 ≠ r 3 := hr.ne (by decide)
  have hab : r 2 ≠ r 3 := hr.ne (by decide)
  rw [eval_shape M r hr]
  rcases hc with ⟨h0, h1⟩ | ⟨hna, hs, hw⟩
  · exact constant_response M (dc n card) hG hyt htb hyb hab h0 h1 x
  · rw [weight_eq M (dc n card) hG hta htb hab hw]
    exact adjustment M (dc n card) hG hyt htb hyb hna hs x

end IdTheory.Discovered.Shape37

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape37.F IdTheory.Discovered.Shape37.C :=
  IdTheory.Discovered.Shape37.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape37.F IdTheory.Discovered.Shape37.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape37.sufficient

#print axioms IdTheory.Discovered.Shape37.sufficient
