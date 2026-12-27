import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula

namespace IdTheory.Discovered.Shape10

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b | t) P(y | a, b, t)). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 {0}) (.prob 1 {0, 2, 3}))))

/-- The criterion: (({Y} ⊥ {T} | {} in G[under T]) ∧ (({A} ⊥ {B} | {T} in G) ∨ ({Y} ⊥ {A} | {B, T} in G) ∨ ({Y} ⊥ {B} | {A, T} in G))). -/
def C : Crit 4 := (.and (.dsep ⟨[], [0]⟩ [1] [0] []) (.or (.dsep ⟨[], []⟩ [2] [3] [0]) (.or (.dsep ⟨[], []⟩ [1] [2] [3, 0]) (.dsep ⟨[], []⟩ [1] [3] [2, 0]))))

/-- When a variable `C` may be removed, from A: (({B} ⊥ {C} | {T, A} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); from B: (({A} ⊥ {C} | {T, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]
section Blocks

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

/-- Sum first over the variables in W, leaving the sum over S outside. -/
private theorem splitSum {W S : Finset ι} (hd : Disjoint W S)
    (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off (W ∪ S) x, f z =
      ∑ u ∈ off S x, ∑ z ∈ off W u, f z := by
  induction W using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert w W hw ih =>
    obtain ⟨hws, hd'⟩ := disjoint_insert_left.mp hd
    rw [insert_union, sum_off_insert (by simp [hw, hws]), ih hd']
    exact sum_congr rfl fun u _ => (sum_off_insert hw u f).symm

private theorem sumMargin (f : (∀ j, V j) → ℝ) {W S : Finset ι}
    (hd : Disjoint W S) (x : ∀ j, V j) :
    ∑ z ∈ off W x, marg f (W ∪ S) z = marg f S x := by
  induction W using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert w W hw ih =>
    obtain ⟨hws, hd'⟩ := disjoint_insert_left.mp hd
    rw [sum_off_insert hw, insert_union]
    exact (sum_congr rfl fun z _ =>
      sum_marg_insert f (show w ∉ W ∪ S by simp [hw, hws]) z).trans (ih hd')

private theorem offAgree {W S : Finset ι} (hd : Disjoint W S)
    {x z : ∀ j, V j} (hz : z ∈ off W x) : ∀ i ∈ S, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i (disjoint_left.mp hd.symm hi)

variable (M : Model G V)

private theorem nonzeroMarg (K : Finset ι) (z : ∀ j, V j) :
    marg M.joint K z ≠ 0 := by
  rw [← M.doJoint_empty z]
  exact (M.marg_doJoint_pos ∅ K z).ne'

private theorem emptyCond (K : Finset ι) (z : ∀ j, V j) :
    cond M.joint ∅ K z = 1 := by
  rw [cond, empty_union, div_self (nonzeroMarg M K z)]

private theorem chain (U W K : Finset ι) (z : ∀ j, V j) :
    cond M.joint U K z * cond M.joint W (U ∪ K) z =
      cond M.joint (W ∪ U) K z := by
  unfold cond
  rw [union_assoc, div_mul_div_comm, mul_comm (marg M.joint K z),
    mul_div_mul_left _ _ (nonzeroMarg M (U ∪ K) z)]

private theorem sumCond {W U K : Finset ι} (hwu : Disjoint W U)
    (hwk : Disjoint W K) (x : ∀ j, V j) :
    ∑ z ∈ off W x, cond M.joint (W ∪ U) K z = cond M.joint U K x := by
  unfold cond
  rw [union_assoc, ← sumMargin M.joint (disjoint_union_right.mpr ⟨hwu, hwk⟩) x,
    Finset.sum_div]
  refine sum_congr rfl fun z hz => ?_
  rw [marg_congr M.joint K (offAgree hwk hz)]

private theorem total {W Y K : Finset ι} (hwy : Disjoint W Y)
    (hwk : Disjoint W K) (x : ∀ j, V j) :
    ∑ z ∈ off W x, cond M.joint W K z * cond M.joint Y (W ∪ K) z =
      cond M.joint Y K x := by
  simp only [chain, union_comm Y W]
  exact sumCond M hwy hwk x

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private theorem ignoreBlock {U W K : Finset ι} (huw : Disjoint U W)
    (huk : Disjoint U K) (hwk : Disjoint W K) (hs : DSep G U W K)
    (z : ∀ j, V j) :
    cond M.joint U (W ∪ K) z = cond M.joint U K z := by
  simpa only [M.doJoint_empty] using
    dc.rule1 G hG M ∅ U W K z z (fun _ _ => rfl) (by simp) (by simp)
      (by simp) huw huk hwk (by simpa using hs)

/-- A block drawn given K can be integrated out of the outcome regression
when either the extra conditioning variables or the outcome ignore it. -/
private theorem integrateBlock {W B Y K : Finset ι}
    (hwb : Disjoint W B) (hwy : Disjoint W Y) (hwk : Disjoint W K)
    (hbk : Disjoint B K) (hyb : Disjoint Y B) (hyk : Disjoint Y K)
    (hs : DSep G B W K ∨ DSep G Y W (B ∪ K)) (x : ∀ j, V j) :
    ∑ z ∈ off W x, cond M.joint W K z * cond M.joint Y (W ∪ (B ∪ K)) z =
      cond M.joint Y (B ∪ K) x := by
  have hw := disjoint_union_right.mpr ⟨hwb, hwk⟩
  rcases hs with hs | hs
  · simp only [← ignoreBlock M dc hG hwb hwk hbk hs.symm]
    exact total M hwy hw x
  · have hone : ∑ z ∈ off W x, cond M.joint W K z = 1 := by
      simpa only [union_empty, emptyCond] using
        sumCond M (disjoint_empty_right W) hwk x
    calc
      _ = ∑ z ∈ off W x, cond M.joint W K z * cond M.joint Y (B ∪ K) x := by
        refine sum_congr rfl fun z hz => ?_
        rw [ignoreBlock M dc hG hwy.symm (disjoint_union_right.mpr ⟨hyb, hyk⟩) hw hs,
          cond_congr M.joint Y (B ∪ K) (offAgree (disjoint_union_right.mpr ⟨hwy, hw⟩) hz)]
      _ = _ := by rw [← Finset.sum_mul, hone, one_mul]

omit dc hG in
private noncomputable def value (T Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint A T z *
    (cond M.joint B T z * cond M.joint Y (B ∪ (A ∪ T)) z)

omit dc hG in
private theorem swapRoles (T Y A B : Finset ι) (x : ∀ j, V j) :
    value M T Y A B x = value M T Y B A x := by
  unfold value
  rw [union_comm A B, union_left_comm B A]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Removing W from the first role. Its conditional weight, given the
rest of that role and the treatment, is exactly the one in integrateBlock. -/
private theorem reduceLeft {T Y A B W : Finset ι}
    (hwa : Disjoint W A) (hwb : Disjoint W B) (hwy : Disjoint W Y)
    (hwt : Disjoint W T) (hab : Disjoint A B) (hbt : Disjoint B T)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hyt : Disjoint Y T)
    (hs : DSep G B W (A ∪ T) ∨ DSep G Y W (B ∪ (A ∪ T)))
    (x : ∀ j, V j) :
    value M T Y (W ∪ A) B x = value M T Y A B x := by
  unfold value
  rw [union_assoc W A B, splitSum (disjoint_union_right.mpr ⟨hwa, hwb⟩),
    union_assoc W A T, union_left_comm B W]
  refine sum_congr rfl fun u _ => ?_
  have hwaT := disjoint_union_right.mpr ⟨hwa, hwt⟩
  have hwbT := disjoint_union_right.mpr ⟨hwb, hwt⟩
  rw [← integrateBlock M dc hG hwb hwy hwaT (disjoint_union_right.mpr ⟨hab.symm, hbt⟩)
      hyb (disjoint_union_right.mpr ⟨hya, hyt⟩) hs u,
    Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [← chain M A W T z, cond_congr M.joint A T (offAgree hwaT hz),
    cond_congr M.joint B T (offAgree hwbT hz)]
  ac_rfl

/-- A whole role can be removed in the base case. -/
private theorem sumLeft {T Y A B : Finset ι}
    (hab : Disjoint A B) (hat : Disjoint A T) (hbt : Disjoint B T)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hyt : Disjoint Y T)
    (hs : DSep G B A T ∨ DSep G Y A (B ∪ T)) (x : ∀ j, V j) :
    value M T Y A B x = cond M.joint Y T x := by
  have h := reduceLeft M dc hG (disjoint_empty_right A) hab hya.symm hat
    (disjoint_empty_left B) hbt (disjoint_empty_right Y) hyb hyt
    (by simpa only [empty_union] using hs) x
  rw [union_empty] at h
  rw [h]
  simp only [value, empty_union, emptyCond, one_mul]
  exact total M hyb.symm hbt x

private theorem baseValue {T Y A B : Finset ι}
    (hab : Disjoint A B) (hat : Disjoint A T) (hbt : Disjoint B T)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hyt : Disjoint Y T)
    (hs : DSep G A B T ∨ DSep G Y A (B ∪ T) ∨ DSep G Y B (A ∪ T))
    (x : ∀ j, V j) :
    value M T Y A B x = cond M.joint Y T x := by
  rcases hs with hs | hs | hs
  · exact sumLeft M dc hG hab hat hbt hya hyb hyt (.inl hs.symm) x
  · exact sumLeft M dc hG hab hat hbt hya hyb hyt (.inr hs) x
  · rw [swapRoles]
    exact sumLeft M dc hG hab.symm hbt hat hyb hya hyt (.inr hs) x

private theorem removeOne {T Y A B : Finset ι} {v : ι} (hv : v ∈ A)
    (hab : Disjoint A B) (hat : Disjoint A T) (hbt : Disjoint B T)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hyt : Disjoint Y T)
    (hs : DSep G B {v} (T ∪ (A \ {v})) ∨ DSep G Y {v} (T ∪ ((A \ {v}) ∪ B)))
    (x : ∀ j, V j) :
    value M T Y A B x = value M T Y (A \ {v}) B x := by
  have hsub : ({v} : Finset ι) ⊆ A := singleton_subset_iff.mpr hv
  have h := reduceLeft M dc hG (show Disjoint {v} (A \ {v}) from disjoint_sdiff)
    (disjoint_of_subset_left hsub hab) (disjoint_of_subset_left hsub hya.symm)
    (disjoint_of_subset_left hsub hat) (disjoint_of_subset_left sdiff_subset hab)
    hbt (disjoint_of_subset_right sdiff_subset hya) hyb hyt
    (by simpa only [union_assoc, union_left_comm, union_comm] using hs) x
  rwa [union_sdiff_of_subset hsub] at h

end Blocks

section Bindings

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private theorem evalValue (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = value M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion, value, off]
  rw [show R 0 ∪ (R 2 ∪ R 3) = R 3 ∪ (R 2 ∪ R 0) by ac_rfl]

private theorem bindingRemove (hR : Binding R t y) (i : Fin 2) (v : Fin n) :
    Binding (remove R i v) t y := by
  have hsub (j : Fin 4) : remove R i v j ⊆ R j := by
    unfold remove
    by_cases h : j = i.succ.succ
    · subst j
      rw [Function.update_self]
      exact sdiff_subset
    · rw [Function.update_of_ne h]
  constructor
  · rw [remove, Function.update_of_ne ((by decide : ∀ j : Fin 2, (0 : Fin 4) ≠ j.succ.succ) i)]
    exact hR.treatment
  · rw [remove, Function.update_of_ne ((by decide : ∀ j : Fin 2, (1 : Fin 4) ≠ j.succ.succ) i)]
    exact hR.outcome
  · intro j k hjk
    exact disjoint_of_subset_left (hsub j)
      (disjoint_of_subset_right (hsub k) (hR.disjoint j k hjk))

private theorem pruneValue (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (M : Model G V) (x : ∀ j, V j) (hR : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  rw [evalValue, evalValue]
  have hab := hR.disjoint 2 3 (by decide)
  have hat := hR.disjoint 2 0 (by decide)
  have hbt := hR.disjoint 3 0 (by decide)
  have hya := hR.disjoint 1 2 (by decide)
  have hyb := hR.disjoint 1 3 (by decide)
  have hyt := hR.disjoint 1 0 (by decide)
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · simp only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets,
      roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, under_empty, bar_empty] at hd
    exact removeOne M dc hG hv hab hat hbt hya hyb hyt hd x
  · simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets,
      roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, under_empty, bar_empty] at hd
    rw [union_comm (isolateRole R 1 v 2) (isolateRole R 1 v 3)] at hd
    change value M (R 0) (R 1) (R 2) (R 3) x =
      value M (R 0) (R 1) (R 2) (R 3 \ {v}) x
    rw [swapRoles, swapRoles M _ _ (R 2) (R 3 \ {v})]
    exact removeOne M dc hG hv hab.symm hbt hat hyb hya hyt hd x

private theorem baseEffect (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (M : Model G V) (x : ∀ j, V j) (hR : Binding R t y) (hc : C.HoldsSets G R) :
    (F.bindSets R).eval M.joint x = M.effect t y x := by
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty] at hc
  obtain ⟨hsep, hcases⟩ := hc
  have hyt := hR.disjoint 1 0 (by decide)
  rw [evalValue, baseValue M dc hG (hR.disjoint 2 3 (by decide))
    (hR.disjoint 2 0 (by decide)) (hR.disjoint 3 0 (by decide))
    (hR.disjoint 1 2 (by decide)) (hR.disjoint 1 3 (by decide)) hyt hcases]
  have hr := dc.rule2 G hG M ∅ (R 1) (R 0) ∅ x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hyt (by simp) (by simp) (by simpa using hsep)
  rw [M.effect_eq_cond hG, ← hR.treatment, ← hR.outcome]
  simpa only [M.doJoint_empty, union_empty, empty_union] using hr

end Bindings

theorem sufficient : Formula.SetSufficient F (C.pruned D) := by
  intro dc n G hG R t y hR hc card M x
  change Crit.Pruned C D G R at hc
  induction hc with
  | base R hc => exact baseEffect (dc n card) hG M x hR hc
  | step R i v hv hd _ ih =>
    exact (pruneValue (dc n card) hG M x hR i v hv hd).trans (ih (bindingRemove hR i v))

end IdTheory.Discovered.Shape10

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape10.F (IdTheory.Crit.pruned IdTheory.Discovered.Shape10.C IdTheory.Discovered.Shape10.D) :=
  IdTheory.Discovered.Shape10.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape10.F (IdTheory.Crit.pruned IdTheory.Discovered.Shape10.C IdTheory.Discovered.Shape10.D) :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape10.sufficient

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape10.F IdTheory.Discovered.Shape10.C.sets :=
  IdTheory.Formula.SetSufficient.of_pruned IdTheory.Discovered.Shape10.sufficient

#print axioms IdTheory.Discovered.Shape10.sufficient
