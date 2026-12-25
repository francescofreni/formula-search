import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula

namespace IdTheory.Discovered.Shape08

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b) P(y | a, t)). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.prob 1 {0, 2}))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {B} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G)) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({B} ⊥ {Y} | {A, T} in G))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [3] [])) (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [3] [0])) (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [0])) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.dsep ⟨[], []⟩ [3] [1] [2, 0]))))))

/-- When a variable `C` may be removed, from A: (({Y} ⊥ {C} | {A, T} in G) ∨ ({C} ⊥ {B} | {A, T} in G)); from B: (({T} ⊥ {C} | {B} in G) ∨ ({A} ⊥ {C} | {B, T} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 0]) (.dsep ⟨[], []⟩ [4] [3] [2, 0])), (.or (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [3, 0]))]
private theorem addParents_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) : Monotone (addParents G) := by
  intro S U hSU j hj
  rcases mem_union.mp hj with hj | hj
  · exact mem_union_left _ (hSU hj)
  · obtain ⟨i, hi, hp⟩ := (mem_filter.mp hj).2
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hSU hi, hp⟩)

private theorem parents_mem_ancestors {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Graph ι} {S : Finset ι} {i j : ι}
    (hi : i ∈ ancestors G S) (hj : j ∈ G i) : j ∈ ancestors G S := by
  let A (k : ℕ) := (addParents G)^[k] S
  have step (k : ℕ) : A (k + 1) = addParents G (A k) :=
    Function.iterate_succ_apply' _ k S
  have inc (k : ℕ) : A k ⊆ A (k + 1) := by
    rw [step]
    exact subset_union_left
  have stable (k : ℕ) (h : (A k).card = (A (k + 1)).card) :
      (A (k + 1)).card = (A (k + 2)).card := by
    have e := eq_of_subset_of_card_le (inc k) h.ge
    rw [step (k + 1), ← e, ← step k]
    exact h
  -- The increasing parent closure has stabilized after at most |ι| steps.
  have eqCard : (A (Fintype.card ι + 1)).card = (A (Fintype.card ι)).card :=
    Nat.stabilises_of_monotone
      (monotone_nat_of_le_succ fun k => card_le_card (inc k))
      (fun k => card_le_univ (A k)) stable (Nat.le_succ _)
  have fixed := eq_of_subset_of_card_le (inc (Fintype.card ι)) eqCard.le
  change j ∈ A (Fintype.card ι)
  rw [fixed, step]
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

private theorem dsep_bar_of_not_ancestor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Graph ι} {t : ι} {B : Finset ι} (htb : Disjoint {t} B) (h : t ∉ ancestors G B) :
    DSep (bar G {t}) B {t} ∅ := by
  let H := bar G {t}
  let K := insert t (ancestors G B)
  have root : H t = ∅ := by simp [H, bar]
  have parent {i j : ι} (hi : i ∈ K) (hj : j ∈ H i) : j ∈ ancestors G B := by
    have hit : i ≠ t := by
      rintro rfl
      simp [root] at hj
    have hi' := (mem_insert.mp hi).resolve_left hit
    exact parents_mem_ancestors hi' (by simpa [H, bar, hit] using hj)
  have closed : addParents H K ⊆ K := by
    intro j hj
    rcases mem_union.mp hj with hj | hj
    · exact hj
    · obtain ⟨i, hi, hp⟩ := (mem_filter.mp hj).2
      exact mem_insert_of_mem (parent hi hp)
  have seed : ({t} ∪ B : Finset ι) ⊆ K := by
    have self (k : ℕ) : B ⊆ (addParents G)^[k] (B : Finset ι) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans subset_union_left
    exact union_subset (singleton_subset_iff.mpr (mem_insert_self _ _))
      ((self _).trans (subset_insert _ _))
  have contained (k : ℕ) : (addParents H)^[k] ({t} ∪ B) ⊆ K := by
    induction k with
    | zero => exact seed
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (addParents_mono H ih).trans closed
  let A := ancestors H ({t} ∪ B)
  -- Every parent of a node in A is an ancestor of a node of B in G, so t is isolated.
  have noAdj (i : ι) : ¬ moralAdj H A t i := by
    rintro ⟨_, hi, hp | hp | ⟨c, hc, hp, _⟩⟩
    · simp [root] at hp
    · exact h (parent (contained _ hi) hp)
    · exact h (parent (contained _ hc) hp)
  have fromRoot : addNeighbours H A ∅ {t} = {t} := by
    ext i
    simp [addNeighbours, noAdj]
  have avoidsRoot (k : ℕ) : t ∉ (addNeighbours H A ∅)^[k] (B : Finset ι) := by
    induction k with
    | zero => exact disjoint_singleton_left.mp htb
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro ht
      rcases mem_union.mp ht with ht | ht
      · exact ih ht
      · obtain ⟨i, _, ha⟩ := (mem_filter.mp ht).2.2
        exact noAdj i ⟨ha.2.1, ha.1, by
          rcases ha.2.2 with hp | hp | ⟨c, hc, hp, hq⟩
          · exact Or.inr (Or.inl hp)
          · exact Or.inl hp
          · exact Or.inr (Or.inr ⟨c, hc, hq, hp⟩)⟩
  simp only [DSep, DSepDir, sdiff_empty, union_empty, union_comm (B : Finset ι) {t}]
  change Disjoint ((addNeighbours H A ∅)^[Fintype.card ι] B) {t} ∧
    Disjoint ((addNeighbours H A ∅)^[Fintype.card ι] {t}) B
  rw [Function.iterate_fixed fromRoot]
  exact ⟨disjoint_singleton_right.mpr (avoidsRoot _), htb⟩

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

/- Sums over disjoint blocks of variables. -/
private theorem sum_union_off {U S : Finset ι} (h : Disjoint U S)
    (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ w ∈ off (U ∪ S) x, f w = ∑ z ∈ off S x, ∑ w ∈ off U z, f w := by
  induction U using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert i U hi ih =>
    obtain ⟨his, hus⟩ := disjoint_insert_left.mp h
    have hi' : i ∉ U ∪ S := by simp [hi, his]
    rw [insert_union, sum_off_insert hi', ih hus]
    exact sum_congr rfl fun z _ => (sum_off_insert hi z f).symm

private theorem sum_margin (p : (∀ j, V j) → ℝ)
    {U S : Finset ι} (h : Disjoint U S) (x : ∀ j, V j) :
    ∑ z ∈ off U x, marg p (U ∪ S) z = marg p S x := by
  induction U using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert i U hi ih =>
    obtain ⟨his, hus⟩ := disjoint_insert_left.mp h
    have hi' : i ∉ U ∪ S := by simp [hi, his]
    rw [insert_union, sum_off_insert hi]
    simp only [sum_marg_insert p hi']
    exact ih hus

private theorem agree_off {U S : Finset ι} {x z : ∀ j, V j}
    (hz : z ∈ off U x) (h : Disjoint U S) : ∀ i ∈ S, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i (disjoint_right.mp h hi)

private theorem cond_off (p : (∀ j, V j) → ℝ) {U S W : Finset ι}
    {x z : ∀ j, V j} (hz : z ∈ off U x) (hs : Disjoint U S) (hw : Disjoint U W) :
    cond p S W z = cond p S W x :=
  cond_congr p S W (agree_off hz (disjoint_union_right.mpr ⟨hs, hw⟩))

private theorem sum_normalized (p : (∀ j, V j) → ℝ)
    {U W : Finset ι} (h : Disjoint U W) (x : ∀ j, V j)
    (hp : 0 < marg p W x) :
    ∑ z ∈ off U x, cond p U W z = 1 := by
  unfold cond
  calc
    _ = ∑ z ∈ off U x, marg p (U ∪ W) z / marg p W x := by
      refine sum_congr rfl fun z hz => ?_
      rw [marg_congr p W (agree_off hz h)]
    _ = 1 := by rw [← Finset.sum_div, sum_margin p h, div_self hp.ne']

private theorem chain (p : (∀ j, V j) → ℝ) (U S W : Finset ι)
    (x : ∀ j, V j) (hp : 0 < marg p (S ∪ W) x) :
    cond p (U ∪ S) W x = cond p S W x * cond p U (S ∪ W) x := by
  unfold cond
  rw [Finset.union_assoc, div_mul_div_comm, mul_comm (marg p W x),
    mul_div_mul_left _ _ hp.ne']

private theorem total (p : (∀ j, V j) → ℝ) {U Y W : Finset ι}
    (hy : Disjoint U Y) (hw : Disjoint U W) (x : ∀ j, V j)
    (hp : ∀ z ∈ off U x, 0 < marg p (U ∪ W) z) :
    ∑ z ∈ off U x, cond p U W z * cond p Y (U ∪ W) z = cond p Y W x := by
  calc
    _ = ∑ z ∈ off U x, marg p (U ∪ (Y ∪ W)) z / marg p W x := by
      refine sum_congr rfl fun z hz => ?_
      rw [← chain p Y U W z (hp z hz), cond, Finset.union_assoc,
        Finset.union_left_comm Y U, marg_congr p W (agree_off hz hw)]
    _ = _ := by
      rw [← Finset.sum_div, sum_margin p (disjoint_union_right.mpr ⟨hy, hw⟩)]
      rfl

private theorem joint_pos (M : Model G V) (S : Finset ι) (x : ∀ j, V j) :
    0 < marg M.joint S x := by
  rw [← M.doJoint_empty x]
  exact M.marg_doJoint_pos _ _ _

/-- Average a conditional over U. Either the conditional ignores U, or
    the weight is the conditional distribution of U given W. -/
private theorem average (M : Model G V) {U Y H W : Finset ι}
    (hy : Disjoint U Y) (hh : Disjoint U H) (hw : Disjoint U W)
    (h : (∀ z, cond M.joint Y (U ∪ W) z = cond M.joint Y W z) ∨
         (∀ z, cond M.joint U H z = cond M.joint U W z)) (x : ∀ j, V j) :
    ∑ z ∈ off U x, cond M.joint U H z * cond M.joint Y (U ∪ W) z =
      cond M.joint Y W x := by
  rcases h with h | h
  · calc
      _ = ∑ z ∈ off U x, cond M.joint U H z * cond M.joint Y W x := by
        refine sum_congr rfl fun z hz => ?_
        rw [h z, cond_off M.joint hz hy hw]
      _ = _ := by
        rw [← Finset.sum_mul, sum_normalized _ hh x (joint_pos M _ _), one_mul]
  · simp only [h]
    exact total _ hy hw x fun _ _ => joint_pos M _ _

private theorem markov (dc : DoCalculus ι V) (hg : Acyclic G) (M : Model G V)
    {Y U W : Finset ι} (hyu : Disjoint Y U) (hyw : Disjoint Y W)
    (huw : Disjoint U W) (h : DSep G Y U W) (z : ∀ j, V j) :
    cond M.joint Y (U ∪ W) z = cond M.joint Y W z := by
  simpa only [M.doJoint_empty] using dc.rule1 G hg M ∅ Y U W z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hyu hyw huw (by simpa using h)

private structure Apart (T Y A B : Finset ι) : Prop where
  ty : Disjoint T Y
  ta : Disjoint T A
  tb : Disjoint T B
  ya : Disjoint Y A
  yb : Disjoint Y B
  ab : Disjoint A B

private noncomputable def value (p : (∀ j, V j) → ℝ) (T Y A B : Finset ι)
    (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (A ∪ B) x,
    cond p A (B ∪ T) z * (cond p B ∅ z * cond p Y (A ∪ T) z)

/-- Split U out of A and sum over it first. -/
private theorem dropA (dc : DoCalculus ι V) (hg : Acyclic G) (M : Model G V)
    {T Y A B U : Finset ι} (d : Apart T Y A B)
    (ut : Disjoint U T) (uy : Disjoint U Y) (ua : Disjoint U A) (ub : Disjoint U B)
    (h : DSep G Y U (A ∪ T) ∨ DSep G U B (A ∪ T)) (x : ∀ j, V j) :
    value M.joint T Y (U ∪ A) B x = value M.joint T Y A B x := by
  have uw := disjoint_union_right.mpr ⟨ua, ut⟩
  have uh := disjoint_union_right.mpr ⟨ua, disjoint_union_right.mpr ⟨ub, ut⟩⟩
  have hm : ∀ z, ∑ w ∈ off U z, cond M.joint U (A ∪ (B ∪ T)) w *
      cond M.joint Y (U ∪ (A ∪ T)) w = cond M.joint Y (A ∪ T) z := by
    apply average M uy uh uw
    rcases h with h | h
    · exact Or.inl (markov dc hg M uy.symm
        (disjoint_union_right.mpr ⟨d.ya, d.ty.symm⟩) uw h)
    · right
      rw [Finset.union_left_comm A B]
      exact markov dc hg M ub uw (disjoint_union_right.mpr ⟨d.ab.symm, d.tb.symm⟩) h
  unfold value
  rw [Finset.union_assoc U A B, sum_union_off (disjoint_union_right.mpr ⟨ua, ub⟩)]
  refine sum_congr rfl fun z _ => ?_
  rw [← hm z, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [chain M.joint U A _ w (joint_pos M _ _), Finset.union_assoc U A T,
    cond_off M.joint hw ua (disjoint_union_right.mpr ⟨ub, ut⟩),
    cond_off M.joint hw ub (disjoint_empty_right U)]
  ring

/-- Split U out of B and sum over it first. -/
private theorem dropB (dc : DoCalculus ι V) (hg : Acyclic G) (M : Model G V)
    {T Y A B U : Finset ι} (d : Apart T Y A B)
    (ut : Disjoint U T) (uy : Disjoint U Y) (ua : Disjoint U A) (ub : Disjoint U B)
    (h : DSep G T U B ∨ DSep G A U (B ∪ T)) (x : ∀ j, V j) :
    value M.joint T Y A (U ∪ B) x = value M.joint T Y A B x := by
  have uw := disjoint_union_right.mpr ⟨ub, ut⟩
  have hm : ∀ z, ∑ w ∈ off U z, cond M.joint U B w *
      cond M.joint A (U ∪ (B ∪ T)) w = cond M.joint A (B ∪ T) z := by
    apply average M ua ub uw
    rcases h with h | h
    · right
      rw [Finset.union_comm B T]
      exact fun z => (markov dc hg M ut ub d.tb h.symm z).symm
    · exact Or.inl (markov dc hg M ua.symm
        (disjoint_union_right.mpr ⟨d.ab, d.ta.symm⟩) uw h)
  unfold value
  rw [Finset.union_left_comm A U B, sum_union_off (disjoint_union_right.mpr ⟨ua, ub⟩)]
  refine sum_congr rfl fun z _ => ?_
  rw [← hm z, Finset.sum_mul]
  refine sum_congr rfl fun w hw => ?_
  rw [chain M.joint U B ∅ w (joint_pos M _ _), Finset.union_empty B,
    Finset.union_assoc U B T, cond_off M.joint hw ub (disjoint_empty_right U),
    cond_off M.joint hw uy (disjoint_union_right.mpr ⟨ua, ut⟩)]
  ring

private theorem cond_none (M : Model G V) (W : Finset ι) (z : ∀ j, V j) :
    cond M.joint ∅ W z = 1 := by
  rw [cond, Finset.empty_union, div_self (joint_pos M _ _).ne']

/-- In the first two cases of C, the whole block B can be removed.
    In the third case the whole block A can be removed. -/
private theorem observational (dc : DoCalculus ι V) (hg : Acyclic G) (M : Model G V)
    {T Y A B : Finset ι} (d : Apart T Y A B)
    (h : DSep G T B ∅ ∨ DSep G A B T ∨ DSep G A Y T) (x : ∀ j, V j) :
    value M.joint T Y A B x = cond M.joint Y T x := by
  rcases or_assoc.mpr h with hb | ha
  · have d' : Apart T Y A ∅ := ⟨d.ty, d.ta, by simp, d.ya, by simp, by simp⟩
    have e := dropB dc hg M d' d.tb.symm d.yb.symm d.ab.symm (disjoint_empty_right B)
      (by simpa only [Finset.empty_union] using hb) x
    rw [Finset.union_empty] at e
    rw [e]
    simp only [value, Finset.union_empty, Finset.empty_union, cond_none, one_mul]
    exact total _ d.ya.symm d.ta.symm x fun _ _ => joint_pos M _ _
  · have d' : Apart T Y ∅ B := ⟨d.ty, by simp, d.tb, by simp, d.yb, by simp⟩
    have e := dropA dc hg M d' d.ta.symm d.ya.symm (disjoint_empty_right A) d.ab
      (Or.inl (by simpa only [Finset.empty_union] using ha.symm)) x
    rw [Finset.union_empty] at e
    rw [e]
    simp only [value, Finset.empty_union, cond_none, one_mul]
    calc
      _ = ∑ z ∈ off B x, cond M.joint B ∅ z * cond M.joint Y T x := by
        refine sum_congr rfl fun z hz => ?_
        rw [cond_off M.joint hz d.yb.symm d.tb.symm]
      _ = _ := by
        rw [← Finset.sum_mul, sum_normalized _ (disjoint_empty_right B) x
          (joint_pos M _ _), one_mul]

private theorem exchange (dc : DoCalculus ι V) (hg : Acyclic G) (M : Model G V)
    {T Y W : Finset ι} (ty : Disjoint T Y) (tw : Disjoint T W) (yw : Disjoint Y W)
    (h : DSep (under G T) T Y W) (z : ∀ j, V j) :
    cond M.joint Y (W ∪ T) z = cond (M.doJoint T z) Y W z := by
  rw [Finset.union_comm W T]
  simpa only [M.doJoint_empty, Finset.empty_union] using
    dc.rule2 G hg M ∅ Y T W z z (fun _ _ => rfl)
      (by simp) (by simp) (by simp) ty.symm yw tw (by simpa using h.symm)

/-- In the last case, summing over A produces the adjustment formula
    for B. Rules 2 and 3 turn both factors into interventional ones. -/
private theorem adjusted (dc : DoCalculus ι V) (hg : Acyclic G) (M : Model G V)
    {t : ι} {Y A B : Finset ι} (d : Apart {t} Y A B) (hn : t ∉ ancestors G B)
    (h : DSep (under G {t}) {t} Y B) (hs : DSep G B Y (A ∪ {t})) (x : ∀ j, V j) :
    value M.joint {t} Y A B x = cond (M.doJoint {t} x) Y ∅ x := by
  have hb (z : ∀ j, V j) : cond (M.doJoint {t} z) B ∅ z = cond M.joint B ∅ z := by
    simpa only [Finset.empty_union, M.doJoint_empty] using
      dc.rule3 G hg M ∅ B {t} ∅ z z (fun _ _ => rfl)
        (by simp) (by simp) (by simp) d.tb.symm (by simp) (by simp)
        (by simpa using dsep_bar_of_not_ancestor d.tb hn)
  have hy (w : ∀ j, V j) :
      cond M.joint Y (A ∪ (B ∪ {t})) w = cond M.joint Y (A ∪ {t}) w := by
    rw [Finset.union_left_comm A B]
    exact markov dc hg M d.yb (disjoint_union_right.mpr ⟨d.ya, d.ty.symm⟩)
      (disjoint_union_right.mpr ⟨d.ab.symm, d.tb.symm⟩) hs.symm w
  have hdo (z : ∀ j, V j) (hz : z ∈ off B x) : M.doJoint {t} z = M.doJoint {t} x :=
    M.doJoint_congr _ (agree_off hz d.tb.symm)
  have hp (z : ∀ j, V j) (hz : z ∈ off B x) :
      0 < marg (M.doJoint {t} x) (B ∪ ∅) z := by
    rw [← hdo z hz]
    exact M.marg_doJoint_pos _ _ _
  unfold value
  rw [sum_union_off d.ab, ← total _ d.yb.symm (disjoint_empty_right B) x hp]
  refine sum_congr rfl fun z hz => ?_
  rw [← hdo z hz, hb z, Finset.union_empty,
    ← exchange dc hg M d.ty d.tb d.yb h z,
    ← total M.joint d.ya.symm (disjoint_union_right.mpr ⟨d.ab, d.ta.symm⟩)
      z (fun _ _ => joint_pos M _ _), Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [hy w, cond_off M.joint hw d.ab (disjoint_empty_right A)]
  ring

end

section
variable {n : ℕ} {G : Graph (Fin n)}
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private theorem eval_bound (R : Fin 4 → Finset (Fin n)) (p : (∀ j, V j) → ℝ)
    (x : ∀ j, V j) :
    (F.bindSets R).eval p x = value p (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion,
    biUnion_empty, SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob,
    value, off, Finset.union_comm (R 0) (R 3), Finset.union_comm (R 0) (R 2)]

private theorem apart_of_binding (hr : Binding R t y) :
    Apart (R 0) (R 1) (R 2) (R 3) :=
  ⟨hr.disjoint 0 1 (by decide), hr.disjoint 0 2 (by decide),
   hr.disjoint 0 3 (by decide), hr.disjoint 1 2 (by decide),
   hr.disjoint 1 3 (by decide), hr.disjoint 2 3 (by decide)⟩

private theorem base_case (dc : DoCalculus (Fin n) V) (hg : Acyclic G)
    (hr : Binding R t y) (hc : C.HoldsSets G R) (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = M.effect t y x := by
  have d := apart_of_binding hr
  rw [hr.treatment, hr.outcome] at d
  rw [eval_bound, hr.treatment, hr.outcome, M.effect_eq_cond hg]
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, Finset.union_empty,
    bar_empty, under_empty, hr.treatment, hr.outcome, Finset.mem_singleton,
    exists_eq_left] at hc
  have simple (h : DSep (under G {t}) {t} {y} ∅)
      (hs : DSep G {t} (R 3) ∅ ∨ DSep G (R 2) (R 3) {t} ∨ DSep G (R 2) {y} {t}) :
      value M.joint {t} {y} (R 2) (R 3) x = cond (M.doJoint {t} x) {y} ∅ x := by
    rw [observational dc hg M d hs]
    simpa only [Finset.empty_union] using
      exchange dc hg M d.ty (by simp) (by simp) h x
  rcases hc with ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨hn, h, hs⟩
  · exact simple h (.inl hs)
  · exact simple h (.inr (.inl hs))
  · exact simple h (.inr (.inr hs))
  · exact adjusted dc hg M d hn h hs x

private theorem binding_remove (hr : Binding R t y) (i : Fin 2) (v : Fin n) :
    Binding (remove R i v) t y := by
  have sub (j : Fin 4) : remove R i v j ⊆ R j := by
    by_cases h : j = i.succ.succ
    · subst j
      simpa only [remove, Function.update_self] using
        (sdiff_subset : R i.succ.succ \ {v} ⊆ R i.succ.succ)
    · simp [remove, Function.update_of_ne h]
  refine ⟨?_, ?_, fun j k h => (hr.disjoint j k h).mono (sub j) (sub k)⟩
  · rw [remove, Function.update_of_ne (Ne.symm (Fin.succ_ne_zero i.succ)), hr.treatment]
  · have h1 : (1 : Fin 4) ≠ i.succ.succ :=
      Ne.symm ((Fin.succ_injective 3).ne (Fin.succ_ne_zero i))
    rw [remove, Function.update_of_ne h1, hr.outcome]

private theorem remove_value (dc : DoCalculus (Fin n) V) (hg : Acyclic G)
    (hr : Binding R t y) (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  rw [eval_bound, eval_bound]
  have d := apart_of_binding hr
  have dr := apart_of_binding (binding_remove hr i v)
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · have sub : {v} ⊆ R 2 := singleton_subset_iff.mpr hv
    change Apart (R 0) (R 1) (R 2 \ {v}) (R 3) at dr
    simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
    have e := dropA dc hg M dr (disjoint_of_subset_left sub d.ta.symm)
      (disjoint_of_subset_left sub d.ya.symm) disjoint_sdiff
      (disjoint_of_subset_left sub d.ab) hd x
    rw [Finset.union_sdiff_of_subset sub] at e
    exact e
  · have sub : {v} ⊆ R 3 := singleton_subset_iff.mpr hv
    change Apart (R 0) (R 1) (R 2) (R 3 \ {v}) at dr
    simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
    have e := dropB dc hg M dr (disjoint_of_subset_left sub d.tb.symm)
      (disjoint_of_subset_left sub d.yb.symm) (disjoint_of_subset_left sub d.ab.symm)
      disjoint_sdiff hd x
    rw [Finset.union_sdiff_of_subset sub] at e
    exact e

end

theorem sufficient : Formula.SetSufficient F (C.pruned D) := by
  intro dc n G hg R t y hr hc card M x
  change Crit.Pruned C D G R at hc
  induction hc with
  | base R h =>
    exact base_case (dc n card) hg hr h M x
  | step R i v hv hd _ ih =>
    rw [remove_value (dc n card) hg hr i v hv hd M x]
    exact ih (binding_remove hr i v)

end IdTheory.Discovered.Shape08

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape08.F (IdTheory.Crit.pruned IdTheory.Discovered.Shape08.C IdTheory.Discovered.Shape08.D) :=
  IdTheory.Discovered.Shape08.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape08.F (IdTheory.Crit.pruned IdTheory.Discovered.Shape08.C IdTheory.Discovered.Shape08.D) :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape08.sufficient

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape08.F IdTheory.Discovered.Shape08.C.sets :=
  IdTheory.Formula.SetSufficient.of_pruned IdTheory.Discovered.Shape08.sufficient

#print axioms IdTheory.Discovered.Shape08.sufficient
