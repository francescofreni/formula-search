import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape57

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a) P(b) (P(t | a, b, y) P(y | a)) / ((sum_{y} P(t | a, b, y) P(y | a)))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 ∅) (.mul (.prob 3 ∅) (.div (.mul (.prob 0 {1, 2, 3}) (.prob 1 {2})) (.sum {1} (.mul (.prob 0 {1, 2, 3}) (.prob 1 {2})))))))

/-- The criterion: ((({T} ⊥ {B} | {A, Y} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G[under T])) ∨ (({T} ⊥ {B} | {A, Y} in G) ∧ ({A} ⊥ {Y} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({T} ⊥ {Y} | {A, B} in G) ∧ ¬(T ∈ An(Y) in G))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [3] [2, 1]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [0] [1] [2]))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] [2, 1]) (.and (.dsep ⟨[], []⟩ [2] [1] [0]) (.dsep ⟨[], [0]⟩ [0] [1] []))) (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.not (.anc ⟨[], []⟩ 0 1)))))
section GraphLemmas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- Starting at a singleton, each step before stabilization adds at least one node.
private theorem parents_closed (G : Graph ι) (y : ι) :
    addParents G (ancestors G {y}) = ancestors G {y} := by
  let f := addParents G
  have grow (k : ℕ) : f (f^[k] {y}) = f^[k] {y} ∨ k < (f^[k] {y}).card := by
    induction k with
    | zero => right; simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      by_cases he : f (f^[k] {y}) = f^[k] {y}
      · exact Or.inl (congrArg f he)
      · have hsub : f^[k] {y} ⊆ f (f^[k] {y}) := Finset.subset_union_left
        have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm he⟩)
        exact Or.inr (lt_of_le_of_lt (Nat.succ_le_of_lt (ih.resolve_left he)) hlt)
  exact (grow (Fintype.card ι)).resolve_right (not_lt_of_ge (card_le_univ _))

omit [Fintype ι] [DecidableEq ι] in
private theorem iterate_subset (f : Finset ι → Finset ι) (S R : Finset ι)
    (h : S ⊆ R) (step : ∀ U, U ⊆ R → f U ⊆ R) (k : ℕ) :
    f^[k] S ⊆ R := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact step _ ih

-- If membership in R is preserved by moral edges, reachability stays in R.
private theorem sepDir_closed (G : Graph ι) (u v : ι) (R : Finset ι)
    (hu : u ∈ R) (hv : v ∉ R)
    (step : ∀ i j, moralAdj G (ancestors G {u, v}) i j → i ∈ R → j ∈ R) :
    DSepDir G {u} {v} ∅ := by
  simp only [DSepDir, union_empty, singleton_union, sdiff_empty, disjoint_singleton_right]
  intro h
  apply hv
  refine iterate_subset _ _ R (singleton_subset_iff.mpr hu) ?_ _ h
  intro U hU j hj
  rcases mem_union.mp hj with hj | hj
  · exact hU hj
  · obtain ⟨i, hi, he⟩ := (mem_filter.mp hj).2.2
    exact step i j he (hU hi)

-- In the ancestral graph after cutting the arrows into t, t is isolated.
private theorem sep_of_nonancestor {G : Graph ι} {t y : ι} (hty : t ≠ y)
    (h : t ∉ ancestors G {y}) : DSep (bar G {t}) {y} {t} ∅ := by
  let R := ancestors G {y}
  have hy : y ∈ R := by
    have aux (k : ℕ) : y ∈ (addParents G)^[k] {y} := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact mem_union_left _ ih
    exact aux _
  have pa (c : ι) (hc : c ∈ insert t R) : bar G {t} c ⊆ R := by
    by_cases e : c = t
    · simp [bar, e]
    rw [bar, ite_eq_right (by simpa using e)]
    intro p hp
    change p ∈ ancestors G {y}
    rw [← parents_closed G y]
    exact mem_union_right _ (mem_filter.mpr
      ⟨mem_univ _, c, (mem_insert.mp hc).resolve_left e, hp⟩)
  let A := ancestors (bar G {t}) {y, t}
  have sub : A ⊆ insert t R := by
    refine iterate_subset (addParents (bar G {t})) {y, t} (insert t R)
      (by simp [Finset.insert_subset_iff, hy]) ?_ _
    intro U hU p hp
    rcases mem_union.mp hp with hp | hp
    · exact hU hp
    · obtain ⟨c, hc, hpc⟩ := (mem_filter.mp hp).2
      exact mem_insert_of_mem (pa c (hU hc) hpc)
  have edge (c : ι) (hc : c ∈ A) (p : ι) (hp : p ∈ bar G {t} c) :
      p = t ↔ c = t := by
    constructor
    · rintro rfl
      exact (h (pa c (sub hc) hp)).elim
    · rintro rfl
      simp [bar] at hp
  have same (i j : ι) (ha : moralAdj (bar G {t}) A i j) : i = t ↔ j = t := by
    obtain ⟨hi, hj, hij | hij | ⟨c, hc, hic, hjc⟩⟩ := ha
    · exact (edge i hi j hij).symm
    · exact edge j hj i hij
    · exact (edge c hc i hic).trans (edge c hc j hjc).symm
  constructor
  · refine sepDir_closed _ _ _ (univ.erase t) (by simp [Ne.symm hty]) (by simp) ?_
    intro i j ha
    simp only [mem_erase, mem_univ, and_true, ne_eq, same i j ha]
    exact id
  · refine sepDir_closed _ _ _ {t} (by simp) (by simp [Ne.symm hty]) ?_
    intro i j ha
    rw [pair_comm t y] at ha
    simpa only [mem_singleton] using (same i j ha).mp

end GraphLemmas

section Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

private theorem joint_pos (D : Finset ι) (x : ∀ j, V j) : 0 < marg M.joint D x := by
  simpa only [M.doJoint_empty] using M.marg_doJoint_pos ∅ D x

private theorem sum_single (v : ι) (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off {v} x, f z = ∑ u : V v, f (Function.update x v u) := by
  simpa only [LawfulSingleton.insert_empty_eq, off_empty, sum_singleton] using
    sum_off_insert (notMem_empty v) x f

private theorem cond_update {v w : ι} {D : Finset ι} (h : w ≠ v) (hw : w ∉ D)
    (x : ∀ j, V j) (u : V w) :
    cond M.joint {v} D (Function.update x w u) = cond M.joint {v} D x := by
  refine cond_congr _ _ _ (fun i hi => Function.update_of_ne ?_ _ _)
  rintro rfl
  simp [h, hw] at hi

-- Normalize a product in which the first factor does not depend on y.
private theorem normalize_product {t y : ι} {D W : Finset ι}
    (hyt : y ≠ t) (hyD : y ∉ D) (hyW : y ∉ W) (x : ∀ j, V j) :
    (cond M.joint {t} D x * cond M.joint {y} W x) /
      (∑ z ∈ off {y} x, cond M.joint {t} D z * cond M.joint {y} W z) =
        cond M.joint {y} W x := by
  have hpos : 0 < cond M.joint {t} D x :=
    div_pos (joint_pos M _ _) (joint_pos M _ _)
  rw [sum_single]
  simp only [cond_update M hyt hyD, ← Finset.mul_sum,
    sum_cond_one M.joint hyW x (joint_pos M W x), mul_one, mul_div_cancel_left₀ _ hpos.ne']

-- Once the numerator factors, the normalized term depends only on y and W.
-- If W excludes b, the outer average over b then contributes a factor of one.
private theorem reduce_formula (r : Fin 4 → ι) (hr : Function.Injective r)
    (D W : Finset ι) (hyD : r 1 ∉ D) (hyW : r 1 ∉ W) (hbW : r 3 ∉ W)
    (fac : ∀ z, cond M.joint {r 0} {r 1, r 2, r 3} z * cond M.joint {r 1} {r 2} z =
      cond M.joint {r 0} D z * cond M.joint {r 1} W z) (x : ∀ j, V j) :
    (F.map r).eval M.joint x =
      ∑ u : V (r 2), cond M.joint {r 2} ∅ (Function.update x (r 2) u) *
        cond M.joint {r 1} W (Function.update x (r 2) u) := by
  have h10 : r 1 ≠ r 0 := hr.ne (by decide)
  have h31 : r 3 ≠ r 1 := hr.ne (by decide)
  have h32 : r 3 ≠ r 2 := hr.ne (by decide)
  simp only [F, Formula.map, image_empty, image_insert, image_singleton, Formula.eval_sum,
    Formula.eval_mul, Formula.eval_div, Formula.eval_prob, ← off.eq_def, fac,
    normalize_product M h10 hyD hyW]
  rw [pair_comm (r 2) (r 3), sum_off_insert (by simpa using h32), sum_single]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [cond_update M h32 (notMem_empty _), cond_update M h31 hbW,
    ← Finset.mul_sum, ← Finset.sum_mul, sum_cond_one M.joint (notMem_empty (r 3)) _
      (joint_pos M _ _), one_mul]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private theorem drop_observation {v w : ι} {D : Finset ι}
    (hvw : v ≠ w) (hv : v ∉ D) (hw : w ∉ D) (hs : DSep G {v} {w} D)
    (x : ∀ j, V j) :
    cond M.joint {v} (insert w D) x = cond M.joint {v} D x := by
  simpa only [M.doJoint_empty, singleton_union] using
    dc.rule1 G hG M ∅ {v} {w} D x x (fun _ _ => rfl)
      (disjoint_empty_left _) (disjoint_empty_left _) (disjoint_empty_left _)
      (disjoint_singleton.mpr hvw) (disjoint_singleton_left.mpr hv)
      (disjoint_singleton_left.mpr hw) (by simpa only [bar_empty, empty_union] using hs)

private theorem exchange {t y : ι} {D : Finset ι}
    (hty : t ≠ y) (ht : t ∉ D) (hy : y ∉ D) (hs : DSep (under G {t}) {t} {y} D)
    (x : ∀ j, V j) :
    cond M.joint {y} (insert t D) x = cond (M.doJoint {t} x) {y} D x := by
  simpa only [M.doJoint_empty, singleton_union, empty_union] using
    dc.rule2 G hG M ∅ {y} {t} D x x (fun _ _ => rfl)
      (disjoint_empty_left _) (disjoint_empty_left _) (disjoint_empty_left _)
      (disjoint_singleton.mpr hty.symm) (disjoint_singleton_left.mpr hy)
      (disjoint_singleton_left.mpr ht) (by simpa only [bar_empty, empty_union] using hs.symm)

private theorem no_effect {t y : ι} (hty : t ≠ y) (h : t ∉ ancestors G {y})
    (x : ∀ j, V j) :
    cond (M.doJoint {t} x) {y} ∅ x = cond M.joint {y} ∅ x := by
  simpa only [M.doJoint_empty, empty_union] using
    dc.rule3 G hG M ∅ {y} {t} ∅ x x (fun _ _ => rfl)
      (disjoint_empty_left _) (disjoint_empty_left _) (disjoint_empty_left _)
      (disjoint_singleton.mpr hty.symm) (disjoint_empty_right _)
      (disjoint_empty_right _) (by
        simpa only [bar_empty, ancestors_empty, sdiff_empty, empty_union] using
          sep_of_nonancestor hty h)

-- Rule 1 removes b, then the chain rule in the two possible orders gives Bayes' rule.
private theorem factor_bayes {t y a b : ι} (htb : t ≠ b) (hta : t ≠ a) (hty : t ≠ y)
    (hba : b ≠ a) (hby : b ≠ y) (hs : DSep G {t} {b} {a, y}) (x : ∀ j, V j) :
    cond M.joint {t} {y, a, b} x * cond M.joint {y} {a} x =
      cond M.joint {t} {a} x * cond M.joint {y} {t, a} x := by
  have he := drop_observation M dc hG htb (by simp [hta, hty]) (by simp [hba, hby]) hs x
  rw [pair_comm a y, Finset.insert_comm b y, pair_comm b a] at he
  rw [he, mul_comm, cond_mul_cond M.joint y t {a} x (joint_pos M _ _).ne',
    cond_mul_cond M.joint t y {a} x (joint_pos M _ _).ne', Finset.insert_comm t y]

private theorem adjustment {t y a : ι} (hty : t ≠ y) (hta : t ≠ a) (hya : y ≠ a)
    (ha : t ∉ ancestors G {a}) (hs : DSep (under G {t}) {t} {y} {a}) (x : ∀ j, V j) :
    (∑ u : V a, cond M.joint {a} ∅ (Function.update x a u) *
      cond M.joint {y} {t, a} (Function.update x a u)) =
        cond (M.doJoint {t} x) {y} ∅ x := by
  have fixed (u : V a) : M.doJoint {t} (Function.update x a u) = M.doJoint {t} x := by
    apply M.doJoint_congr
    intro i hi
    rw [mem_singleton.mp hi, Function.update_of_ne hta]
  rw [cond_total (M.doJoint {t} x) (notMem_empty a) hya x (fun u => by
    rw [← fixed u]
    exact M.marg_doJoint_pos _ _ _)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [exchange M dc hG hty (by simpa using hta) (by simpa using hya) hs,
    ← no_effect M dc hG hta ha, fixed]
  rfl

end Probability

theorem sufficient : Formula.Sufficient F C := by
  intro dcAll n G hG r hr hc card M x
  have dc := dcAll n card
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  have h01 : r 0 ≠ r 1 := hr.ne (by decide)
  have h02 : r 0 ≠ r 2 := hr.ne (by decide)
  have h03 : r 0 ≠ r 3 := hr.ne (by decide)
  have h12 : r 1 ≠ r 2 := hr.ne (by decide)
  have h13 : r 1 ≠ r 3 := hr.ne (by decide)
  have h23 : r 2 ≠ r 3 := hr.ne (by decide)
  -- Both branches with T independent of B given A,Y yield the same average over A.
  have reduce (hb : DSep G {r 0} {r 3} {r 2, r 1}) :=
    reduce_formula M r hr {r 2} {r 0, r 2}
      (by simp [h12]) (by simp [h01.symm, h12]) (by simp [h03.symm, h23.symm])
      (factor_bayes M dc hG h03 h02 h01 h23.symm h13.symm hb) x
  rw [M.effect_eq_cond hG]
  rcases hc with ⟨hb, ha, hs⟩ | ⟨hb, hay, hs⟩ | ⟨hs, hy⟩
  -- A satisfies the back-door conditions.
  · rw [reduce hb]
    exact adjustment M dc hG h01 h02 h12 ha hs x
  -- P(y | t,a) is constant in a and equals P(y | do(t)).
  · rw [reduce hb, ← exchange M dc hG h01 (notMem_empty _) (notMem_empty _) hs]
    have he := drop_observation M dc hG h12 (by simp [h01.symm]) (by simp [h02.symm]) hay.symm
    rw [pair_comm (r 2) (r 0)] at he
    simp only [he, cond_update M h12.symm (show r 2 ∉ {r 0} by simp [h02.symm]),
      ← Finset.sum_mul, sum_cond_one M.joint (notMem_empty (r 2)) x (joint_pos M _ _),
      one_mul, LawfulSingleton.insert_empty_eq]
  -- P(t | a,b) cancels in the ratio, leaving P(y | a) to average over A.
  · have he := drop_observation M dc hG h01 (by simp [h02, h03]) (by simp [h12, h13]) hs
    rw [reduce_formula M r hr {r 2, r 3} {r 2} (by simp [h12, h13]) (by simp [h12])
      (by simp [h23.symm]) (fun z => by rw [he]) x, no_effect M dc hG h01 hy]
    exact (cond_total M.joint (notMem_empty (r 2)) h12 x (fun _ => joint_pos M _ _)).symm

end IdTheory.Discovered.Shape57

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape57.F IdTheory.Discovered.Shape57.C :=
  IdTheory.Discovered.Shape57.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape57.F IdTheory.Discovered.Shape57.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape57.sufficient

#print axioms IdTheory.Discovered.Shape57.sufficient
