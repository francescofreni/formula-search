import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula

namespace IdTheory.Discovered.Shape12

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b) P(y | a, b, t)). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 ∅) (.prob 1 {0, 2, 3}))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ ({Y} ⊥ {B} | {A, T} in G)) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({Y} ⊥ {A} | {B, T} in G))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [1] [3] [2, 0])) (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.dsep ⟨[], []⟩ [2] [3] [0]))) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])))))

/-- When a variable `C` may be removed, from A: (({B} ⊥ {C} | {T, A} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); from B: (({T, A} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]
private theorem addParents_ancestors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) (S : Finset ι) :
    addParents G (ancestors G S) = ancestors G S := by
  let A (m : ℕ) := (addParents G)^[m] S
  have next (m : ℕ) : A (m + 1) = addParents G (A m) :=
    Function.iterate_succ_apply' _ _ _
  have strict (m : ℕ) (h : A m ≠ A (m + 1)) : A m ⊂ A (m + 1) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, h⟩
    rw [next m]
    exact Finset.subset_union_left
  have growth (m : ℕ) : A m ≠ A (m + 1) → m + 1 ≤ (A (m + 1)).card := by
    induction m with
    | zero =>
      intro h
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (card_lt_card (strict 0 h)))
    | succ m ih =>
      intro h
      have prev : A m ≠ A (m + 1) := by
        intro e
        apply h
        exact (next m).trans ((congrArg (addParents G) e).trans (next (m + 1)).symm)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih prev) (card_lt_card (strict (m + 1) h)))
  change addParents G (A (Fintype.card ι)) = A (Fintype.card ι)
  rw [← next]
  by_contra h
  exact (Nat.not_succ_le_self _) (le_trans (growth _ (Ne.symm h)) (card_le_univ _))

private theorem seed_subset_ancestors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S := by
  unfold ancestors
  generalize Fintype.card ι = m
  induction m with
  | zero => exact Subset.rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans subset_union_left

private theorem barDsep_of_not_ancestor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) {t : ι} {S : Finset ι} (ht : t ∉ ancestors G S) :
    DSep (bar G {t}) S {t} ∅ := by
  let H := bar G {t}
  let B := ancestors G S
  have hb : S ⊆ B := seed_subset_ancestors G S
  have hbt : t ∉ S := fun h => ht (hb h)
  have root : H t = ∅ := by simp [H, bar]
  have parent_closed {i j : ι} (hi : i ∈ B) (hj : j ∈ G i) : j ∈ B := by
    change j ∈ ancestors G S
    rw [← addParents_ancestors G S]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)
  have ancestry (m : ℕ) : (addParents H)^[m] (S ∪ {t}) ⊆ insert t B := by
    induction m with
    | zero =>
      change S ∪ {t} ⊆ insert t B
      exact union_subset (hb.trans (subset_insert _ _)) (singleton_subset_iff.mpr (mem_insert_self _ _))
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with hj | hj
      · exact ih hj
      · obtain ⟨i, hi, hji⟩ := (mem_filter.mp hj).2
        have hit : i ≠ t := by rintro rfl; simp [root] at hji
        have hiB := (mem_insert.mp (ih hi)).resolve_left hit
        exact mem_insert_of_mem (parent_closed hiB (by simpa [H, bar, hit] using hji))
  let U := ancestors H (S ∪ {t})
  have isolated (i : ι) : ¬ moralAdj H U t i := by
    rintro ⟨_, hiU, hi | hi | ⟨c, hcU, hc, _⟩⟩
    · simp [root] at hi
    · have hit : i ≠ t := by rintro rfl; simp [root] at hi
      exact ht (parent_closed ((mem_insert.mp (ancestry _ hiU)).resolve_left hit)
        (by simpa [H, bar, hit] using hi))
    · have hct : c ≠ t := by rintro rfl; simp [root] at hc
      exact ht (parent_closed ((mem_insert.mp (ancestry _ hcU)).resolve_left hct)
        (by simpa [H, bar, hct] using hc))
  have forward (m : ℕ) : t ∉ (addNeighbours H U ∅)^[m] S := by
    induction m with
    | zero => exact hbt
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      intro h
      rcases mem_union.mp h with h | h
      · exact ih h
      · obtain ⟨i, _, hi, htU, edge⟩ := (mem_filter.mp h).2.2
        apply isolated i
        refine ⟨htU, hi, ?_⟩
        rcases edge with edge | edge | ⟨c, hc, hic, htc⟩
        · exact Or.inr (Or.inl edge)
        · exact Or.inl edge
        · exact Or.inr (Or.inr ⟨c, hc, htc, hic⟩)
  have backward (m : ℕ) : (addNeighbours H U ∅)^[m] {t} = {t} := by
    apply Function.iterate_fixed
    ext i
    constructor
    · intro hi
      rcases mem_union.mp hi with hi | hi
      · exact hi
      · obtain ⟨j, hj, hji⟩ := (mem_filter.mp hi).2.2
        obtain rfl := mem_singleton.mp hj
        exact (isolated i hji).elim
    · exact mem_union_left _
  constructor
  · simpa [DSepDir, H, U, disjoint_singleton_right] using forward (Fintype.card ι)
  · change DSepDir H {t} S ∅
    unfold DSepDir
    rw [union_empty, union_comm ({t} : Finset ι) S, sdiff_empty, sdiff_empty]
    change Disjoint ((addNeighbours H U ∅)^[Fintype.card ι] {t}) S
    rw [backward]
    exact disjoint_singleton_left.mpr hbt

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- Split off the inner sum over S, including when S is empty. -/
private theorem split_sum {S R : Finset ι} (h : Disjoint S R)
    (x : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ z ∈ off (S ∪ R) x, f z = ∑ z ∈ off R x, ∑ w ∈ off S z, f w := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    obtain ⟨hiR, hSR⟩ := disjoint_insert_left.mp h
    rw [insert_union, sum_off_insert (by simp [hi, hiR]), ih hSR]
    exact sum_congr rfl fun z _ => (sum_off_insert hi z f).symm

private theorem sum_marg_set (f : (∀ i, V i) → ℝ) {S K : Finset ι}
    (h : Disjoint S K) (x : ∀ i, V i) :
    ∑ z ∈ off S x, marg f (S ∪ K) z = marg f K x := by
  induction S using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    obtain ⟨hiK, hSK⟩ := disjoint_insert_left.mp h
    have hn : i ∉ S ∪ K := by simp [hi, hiK]
    rw [insert_union, sum_off_insert hi]
    simp only [sum_marg_insert f hn, ih hSK]

private theorem agree_off {S K : Finset ι} {x z : ∀ i, V i}
    (hz : z ∈ off S x) (h : Disjoint S K) :
    ∀ i ∈ K, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i (fun hs => disjoint_left.mp h hs hi)

private theorem chain (f : (∀ i, V i) → ℝ) (S A U : Finset ι)
    (z : ∀ i, V i) (hp : 0 < marg f (A ∪ U) z) :
    cond f (S ∪ A) U z = cond f A U z * cond f S (A ∪ U) z := by
  unfold cond
  rw [union_assoc, div_mul_div_comm, mul_comm (marg f U z),
    mul_div_mul_left _ _ hp.ne']

private theorem total_set (f : (∀ i, V i) → ℝ) {S Y K : Finset ι}
    (hy : Disjoint S Y) (hk : Disjoint S K) (x : ∀ i, V i)
    (hp : ∀ z ∈ off S x, 0 < marg f (S ∪ K) z) :
    ∑ z ∈ off S x, cond f S K z * cond f Y (S ∪ K) z = cond f Y K x := by
  calc
    _ = ∑ z ∈ off S x, marg f (S ∪ (Y ∪ K)) z / marg f K x := by
      refine sum_congr rfl fun z hz => ?_
      rw [← chain f Y S K z (hp z hz)]
      unfold cond
      rw [union_comm Y S, union_assoc, marg_congr f K (agree_off hz hk)]
    _ = _ := by
      rw [← Finset.sum_div, sum_marg_set f (disjoint_union_right.mpr ⟨hy, hk⟩)]
      rfl

variable {G : Graph ι} (M : Model G V)

private theorem joint_pos (K : Finset ι) (x : ∀ i, V i) :
    0 < marg M.joint K x := by
  rw [← M.doJoint_empty x]
  exact M.marg_doJoint_pos _ _ _

private theorem normalized {S K : Finset ι} (h : Disjoint S K) (x : ∀ i, V i) :
    ∑ z ∈ off S x, cond M.joint S K z = 1 := by
  calc
    _ = ∑ z ∈ off S x, marg M.joint (S ∪ K) z / marg M.joint K x := by
      refine sum_congr rfl fun z hz => ?_
      unfold cond
      rw [marg_congr M.joint K (agree_off hz h)]
    _ = _ := by
      rw [← Finset.sum_div, sum_marg_set _ h, div_self (joint_pos M K x).ne']

variable (dc : DoCalculus ι V) (hG : Acyclic G)

include dc hG in
private theorem markov {Y Z K : Finset ι} (hyz : Disjoint Y Z)
    (hyk : Disjoint Y K) (hzk : Disjoint Z K) (hs : DSep G Y Z K)
    (z : ∀ i, V i) :
    cond M.joint Y (Z ∪ K) z = cond M.joint Y K z := by
  simpa only [Model.doJoint_empty] using
    dc.rule1 G hG M ∅ Y Z K z z (fun _ _ => rfl) (by simp) (by simp)
      (by simp) hyz hyk hzk (by simpa only [bar_empty, empty_union] using hs)

/- The weight of S can be conditioned on L as well as K, or the
outcome can ignore S. Both allow us to sum out S. -/
include dc hG in
private theorem collapse {S Y K L : Finset ι} (hsk : Disjoint S K)
    (hsl : Disjoint S L) (hkl : Disjoint K L) (hsy : Disjoint S Y)
    (hy : Disjoint Y (K ∪ L))
    (hs : DSep G L S K ∨ DSep G Y S (K ∪ L)) (x : ∀ i, V i) :
    ∑ z ∈ off S x, cond M.joint S K z * cond M.joint Y (S ∪ (K ∪ L)) z =
      cond M.joint Y (K ∪ L) x := by
  have hw := disjoint_union_right.mpr ⟨hsk, hsl⟩
  rcases hs with hs | hs
  · have e (z : ∀ i, V i) : cond M.joint S (K ∪ L) z = cond M.joint S K z := by
      rw [union_comm]
      exact markov M dc hG hsl hsk hkl.symm hs.symm z
    simpa only [e] using total_set M.joint hsy hw x (fun z _ => joint_pos M _ z)
  · calc
      _ = ∑ z ∈ off S x, cond M.joint S K z * cond M.joint Y (K ∪ L) x := by
        refine sum_congr rfl fun z hz => ?_
        rw [markov M dc hG hsy.symm hy hw hs z,
          cond_congr M.joint Y (K ∪ L) (agree_off hz (disjoint_union_right.mpr ⟨hsy, hw⟩))]
      _ = _ := by rw [← Finset.sum_mul, normalized M hsk, one_mul]

/-- The two weighted roles, with conditioning sets U and W respectively.
The given formula takes U to be the treatment and W to be empty. -/
private noncomputable def average (Y A U B W : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint A U z *
    (cond M.joint B W z * cond M.joint Y ((A ∪ U) ∪ (B ∪ W)) z)

private theorem average_swap (Y A U B W : Finset ι) (x : ∀ i, V i) :
    average M Y A U B W x = average M Y B W A U x := by
  unfold average
  rw [union_comm A B, union_comm (A ∪ U) (B ∪ W)]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/- Splitting S from the first role factors its weight by the chain rule.
After summing over S the two remaining weights are unchanged. -/
include dc hG in
private theorem drop_part {S Y A U B W : Finset ι}
    (hsk : Disjoint S (A ∪ U)) (hsl : Disjoint S (B ∪ W))
    (hkl : Disjoint (A ∪ U) (B ∪ W)) (hsy : Disjoint S Y)
    (hy : Disjoint Y ((A ∪ U) ∪ (B ∪ W)))
    (hs : DSep G (B ∪ W) S (A ∪ U) ∨ DSep G Y S ((A ∪ U) ∪ (B ∪ W)))
    (x : ∀ i, V i) :
    average M Y (S ∪ A) U B W x = average M Y A U B W x := by
  have hsr : Disjoint S (A ∪ B) :=
    disjoint_union_right.mpr ⟨(disjoint_union_right.mp hsk).1, (disjoint_union_right.mp hsl).1⟩
  unfold average
  rw [union_assoc S A B, split_sum hsr]
  refine sum_congr rfl fun z _ => ?_
  rw [← collapse M dc hG hsk hsl hkl hsy hy hs z, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [chain M.joint S A U w (joint_pos M _ _),
    cond_congr M.joint A U (agree_off hw hsk),
    cond_congr M.joint B W (agree_off hw hsl),
    union_assoc S A U, union_assoc S (A ∪ U)]
  ac_rfl

private theorem average_empty (Y U B W : Finset ι) (x : ∀ i, V i) :
    average M Y ∅ U B W x =
      ∑ z ∈ off B x, cond M.joint B W z * cond M.joint Y (U ∪ (B ∪ W)) z := by
  have e (z : ∀ i, V i) : cond M.joint ∅ U z = 1 := by
    rw [cond, empty_union, div_self (joint_pos M _ _).ne']
  simp only [average, empty_union, e, one_mul]

include dc hG in
private theorem observe {t y : ι} {B : Finset ι} (hyt : Disjoint ({y} : Finset ι) {t})
    (hyb : Disjoint {y} B) (htb : Disjoint {t} B)
    (hs : DSep (under G {t}) {t} {y} B) (z : ∀ i, V i) :
    cond M.joint {y} ({t} ∪ B) z = cond (M.doJoint {t} z) {y} B z := by
  simpa only [Model.doJoint_empty, empty_union] using
    dc.rule2 G hG M ∅ {y} {t} B z z (fun _ _ => rfl) (by simp) (by simp)
      (by simp) hyt hyb htb (by simpa only [bar_empty, empty_union] using hs.symm)

include dc hG in
private theorem adjust {t y : ι} {B : Finset ι} (hyt : Disjoint ({y} : Finset ι) {t})
    (hyb : Disjoint {y} B) (htb : Disjoint {t} B) (hn : t ∉ ancestors G B)
    (hs : DSep (under G {t}) {t} {y} B) (x : ∀ i, V i) :
    ∑ z ∈ off B x, cond M.joint B ∅ z * cond M.joint {y} ({t} ∪ B) z =
      M.effect t y x := by
  have hb (z : ∀ i, V i) :
      cond (M.doJoint {t} z) B ∅ z = cond M.joint B ∅ z := by
    simpa only [empty_union, Model.doJoint_empty] using
      dc.rule3 G hG M ∅ B {t} ∅ z z (fun _ _ => rfl) (by simp) (by simp)
        (by simp) htb.symm (by simp) (by simp) (by
          simpa only [bar_empty, ancestors_empty, sdiff_empty, empty_union] using
            barDsep_of_not_ancestor G hn)
  have fixed (z : ∀ i, V i) (hz : z ∈ off B x) :
      M.doJoint {t} z = M.doJoint {t} x :=
    M.doJoint_congr {t} (agree_off hz htb.symm)
  have hp : ∀ z ∈ off B x, 0 < marg (M.doJoint {t} x) (B ∪ ∅) z := by
    intro z hz
    rw [← fixed z hz]
    exact M.marg_doJoint_pos _ _ _
  rw [M.effect_eq_cond hG, ← total_set _ hyb.symm (by simp) x hp]
  refine sum_congr rfl fun z hz => ?_
  rw [union_empty, ← fixed z hz, hb, observe M dc hG hyt hyb htb hs]

end

section

variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

private theorem eval_average (R : Fin 4 → Finset (Fin n)) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = average M (R 1) (R 2) (R 0) (R 3) ∅ x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion, biUnion_empty,
    average, off, union_empty, union_comm (R 2) (R 0), union_assoc]

include dc hG in
private theorem base_case (hR : Binding (k := 2) R t y) (hc : C.HoldsSets G R)
    (x : ∀ i, V i) : (F.bindSets R).eval M.joint x = M.effect t y x := by
  rw [eval_average, hR.treatment, hR.outcome]
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty,
    hR.treatment, hR.outcome, mem_singleton, exists_eq_left] at hc
  let A := R 2
  let B := R 3
  have hyt : Disjoint ({y} : Finset (Fin n)) {t} := by
    simpa only [hR.treatment, hR.outcome] using hR.disjoint 1 0 (by decide)
  have hya : Disjoint {y} A := by
    simpa only [hR.outcome] using hR.disjoint 1 2 (by decide)
  have hyb : Disjoint {y} B := by
    simpa only [hR.outcome] using hR.disjoint 1 3 (by decide)
  have hta : Disjoint {t} A := by
    simpa only [hR.treatment] using hR.disjoint 0 2 (by decide)
  have htb : Disjoint {t} B := by
    simpa only [hR.treatment] using hR.disjoint 0 3 (by decide)
  have hab : Disjoint A B := hR.disjoint 2 3 (by decide)
  rcases hc with ⟨h1, h2⟩ | hc
  · -- Summing out B leaves the ordinary law of total probability over A.
    have hd := drop_part M dc hG (S := B) (Y := {y}) (A := ∅) (U := ∅)
      (B := A) (W := {t}) (by simp) (disjoint_union_right.mpr ⟨hab.symm, htb.symm⟩)
      (by simp) hyb.symm (by simpa only [empty_union] using disjoint_union_right.mpr ⟨hya, hyt⟩)
      (Or.inr (by simpa only [empty_union] using h2)) x
    rw [union_empty] at hd
    rw [average_swap, hd, average_empty, empty_union,
      total_set M.joint hya.symm hta.symm x (fun z _ => joint_pos M _ z),
      M.effect_eq_cond hG]
    simpa only [union_empty] using observe M dc hG hyt (by simp) (by simp) h1 x
  · -- In either remaining branch A can be summed out before adjusting for B.
    have common : t ∉ ancestors G B ∧ DSep (under G {t}) {t} {y} B ∧
        (DSep G B A {t} ∨ DSep G {y} A ({t} ∪ B)) := by
      rcases hc with ⟨hn, hs, ha⟩ | ⟨hn, hs, ha⟩
      · exact ⟨hn, hs, Or.inl ha.symm⟩
      · exact ⟨hn, hs, Or.inr (by rw [union_comm]; exact ha)⟩
    obtain ⟨hn, hs, ha⟩ := common
    have hd := drop_part M dc hG (S := A) (Y := {y}) (A := ∅) (U := {t})
      (B := B) (W := ∅) (by simpa only [empty_union] using hta.symm)
      (by simpa only [union_empty] using hab)
      (by simpa only [empty_union, union_empty] using htb) hya.symm
      (by simpa only [empty_union, union_empty] using disjoint_union_right.mpr ⟨hyt, hyb⟩)
      (by simpa only [empty_union, union_empty] using ha) x
    rw [union_empty] at hd
    rw [hd, average_empty, union_empty]
    exact adjust M dc hG hyt hyb htb hn hs x

private theorem treatment_ne : ∀ i : Fin 2, (0 : Fin 4) ≠ i.succ.succ := by decide
private theorem outcome_ne : ∀ i : Fin 2, (1 : Fin 4) ≠ i.succ.succ := by decide

private theorem binding_remove (hR : Binding (k := 2) R t y) (i : Fin 2) (v : Fin n) :
    Binding (k := 2) (remove R i v) t y := by
  have sub (j : Fin 4) : remove R i v j ⊆ R j := by
    by_cases hj : j = i.succ.succ
    · subst j
      rw [remove, Function.update_self]
      exact sdiff_subset
    · rw [remove, Function.update_of_ne hj]
  constructor
  · rw [remove, Function.update_of_ne (treatment_ne i), hR.treatment]
  · rw [remove, Function.update_of_ne (outcome_ne i), hR.outcome]
  · intro j k hjk
    exact disjoint_of_subset_left (sub j) (disjoint_of_subset_right (sub k) (hR.disjoint j k hjk))

private theorem isolated_disjoint (hR : Binding (k := 2) R t y) {i : Fin 2} {v : Fin n}
    (hv : v ∈ R i.succ.succ) (j : Fin 4) :
    Disjoint {v} (remove R i v j) := by
  by_cases hj : j = i.succ.succ
  · subst j
    rw [remove, Function.update_self]
    exact disjoint_sdiff
  · rw [remove, Function.update_of_ne hj]
    exact disjoint_of_subset_left (singleton_subset_iff.mpr hv) (hR.disjoint _ _ (Ne.symm hj))

include dc hG in
private theorem removal (hR : Binding (k := 2) R t y) (i : Fin 2) (v : Fin n)
    (hv : v ∈ R i.succ.succ) (hd : (D i).HoldsSets G (isolateRole R i v))
    (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  let P := remove R i v
  have hp : Binding (k := 2) P t y := binding_remove hR i v
  have hs : ∀ j, Disjoint {v} (P j) := isolated_disjoint hR hv
  have orig (j : Fin 4) (hj : j ≠ i.succ.succ) : R j = P j := by
    unfold P remove
    rw [Function.update_of_ne hj]
  have restore : R i.succ.succ = {v} ∪ P i.succ.succ := by
    unfold P remove
    rw [Function.update_self, union_sdiff_of_subset (singleton_subset_iff.mpr hv)]
  have hab : Disjoint (P 2 ∪ P 0) (P 3) :=
    disjoint_union_left.mpr ⟨hp.disjoint 2 3 (by decide), hp.disjoint 0 3 (by decide)⟩
  have hya : Disjoint (P 1) (P 2 ∪ P 0) :=
    disjoint_union_right.mpr ⟨hp.disjoint 1 2 (by decide), hp.disjoint 1 0 (by decide)⟩
  have hyb := hp.disjoint 1 3 (by decide)
  have hsa : Disjoint {v} (P 2 ∪ P 0) := disjoint_union_right.mpr ⟨hs 2, hs 0⟩
  rw [eval_average, eval_average, orig 1 (outcome_ne i), orig 0 (treatment_ne i)]
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · change R 2 = {v} ∪ P 2 at restore
    rw [restore, orig 3 (by decide)]
    simp only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at hd
    change DSep G (P 3) {v} (P 0 ∪ P 2) ∨ DSep G (P 1) {v} (P 0 ∪ (P 2 ∪ P 3)) at hd
    exact drop_part M dc hG hsa (by simpa only [union_empty] using hs 3)
      (by simpa only [union_empty] using hab) (hs 1)
      (by simpa only [union_empty] using disjoint_union_right.mpr ⟨hya, hyb⟩)
      (by simpa only [union_empty, empty_union, union_assoc, union_left_comm, union_comm] using hd) x
  · change R 3 = {v} ∪ P 3 at restore
    rw [restore, orig 2 (by decide)]
    simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at hd
    change DSep G (P 0 ∪ P 2) {v} (P 3) ∨ DSep G (P 1) {v} (P 0 ∪ (P 2 ∪ P 3)) at hd
    rw [average_swap, average_swap M _ (P 2) (P 0) (P 3) ∅]
    exact drop_part M dc hG (by simpa only [union_empty] using hs 3) hsa
      (by simpa only [union_empty] using hab.symm) (hs 1)
      (by simpa only [union_empty] using disjoint_union_right.mpr ⟨hyb, hya⟩)
      (by simpa only [union_empty, empty_union, union_assoc, union_left_comm, union_comm] using hd) x

end

theorem sufficient : Formula.SetSufficient F (C.pruned D) := by
  intro dc n G hG R t y hR hc card M x
  change Crit.Pruned C D G R at hc
  induction hc with
  | base R hc => exact base_case M (dc n card) hG hR hc x
  | step R i v hv hd _ ih =>
    rw [removal M (dc n card) hG hR i v hv hd x]
    exact ih (binding_remove hR i v)

end IdTheory.Discovered.Shape12

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape12.F (IdTheory.Crit.pruned IdTheory.Discovered.Shape12.C IdTheory.Discovered.Shape12.D) :=
  IdTheory.Discovered.Shape12.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape12.F (IdTheory.Crit.pruned IdTheory.Discovered.Shape12.C IdTheory.Discovered.Shape12.D) :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape12.sufficient

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape12.F IdTheory.Discovered.Shape12.C.sets :=
  IdTheory.Formula.SetSufficient.of_pruned IdTheory.Discovered.Shape12.sufficient

#print axioms IdTheory.Discovered.Shape12.sufficient
