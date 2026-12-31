import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula

namespace IdTheory.Discovered.Shape35

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a) P(y | a, b, t) (sum_{t} P(b | a, t) P(t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 ∅) (.mul (.prob 1 {0, 2, 3}) (.sum {0} (.mul (.prob 3 {0, 2}) (.prob 0 ∅))))))

/-- The criterion: ((((({T} ⊥ {Y} | {} in G[under T]) ∧ ({Y} ⊥ {A} | {T} in G)) ∨ (({T} ⊥ {A} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {A} in G[under T]))) ∧ (({B} ⊥ {T} | {A} in G) ∨ ({Y} ⊥ {B} | {A, T} in G))) ∨ (({T} ⊥ {B} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({A} ⊥ {B, Y} | {T} in G)) ∨ (({T} ⊥ {A} | {} in G) ∧ ({T} ⊥ {A, B} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {A, B} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [1] [2] [0])) (.and (.dsep ⟨[0], []⟩ [0] [2] []) (.dsep ⟨[], [0]⟩ [0] [1] [2]))) (.or (.dsep ⟨[], []⟩ [3] [0] [2]) (.dsep ⟨[], []⟩ [1] [3] [2, 0]))) (.or (.and (.dsep ⟨[0], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.dsep ⟨[], []⟩ [2] [3, 1] [0]))) (.and (.dsep ⟨[], []⟩ [0] [2] []) (.and (.dsep ⟨[0], []⟩ [0] [2, 3] []) (.dsep ⟨[], [0]⟩ [0] [1] [2, 3])))))

/-- When a variable `C` may be removed, from A: ((({B} ⊥ {C} | {T, A} in G) ∧ ({T, B} ⊥ {C} | {A} in G)) ∨ (({B} ⊥ {C} | {T, A} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({T, B} ⊥ {C} | {A} in G) ∧ ({T, Y, B} ⊥ {C} | {A} in G))); from B: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.dsep ⟨[], []⟩ [0, 3] [4] [2])) (.or (.and (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.and (.dsep ⟨[], []⟩ [0, 3] [4] [2]) (.dsep ⟨[], []⟩ [0, 1, 3] [4] [2]))))))), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
  {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (M : Model G V) {X S K W T Y A B : Finset ι}

open Function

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

-- Split an assignment sum into successive sums over two disjoint blocks.
private lemma sum_off_union (h : Disjoint A B) (x : ∀ j, V j)
    (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off (A ∪ B) x, f z = ∑ q ∈ off A x, ∑ z ∈ off B q, f z := by
  induction B using Finset.induction_on generalizing f with
  | empty => simp only [union_empty, off_empty, Finset.sum_singleton]
  | @insert i B hi ih =>
    obtain ⟨hiA, hab⟩ := disjoint_insert_right.mp h
    rw [union_insert, sum_off_insert (by simp [hi, hiA] : i ∉ A ∪ B), ih hab]
    simp only [sum_off_insert hi]

private lemma off_agree {z x : ∀ j, V j} (hz : z ∈ off W x) (h : Disjoint W K) :
    ∀ i ∈ K, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i (disjoint_left.mp h.symm hi)

private lemma sum_marg_union (f : (∀ j, V j) → ℝ) (h : Disjoint W K)
    (x : ∀ j, V j) :
    ∑ z ∈ off W x, marg f (W ∪ K) z = marg f K x := by
  induction W using Finset.induction_on with
  | empty => simp only [empty_union, off_empty, Finset.sum_singleton]
  | @insert i W hi ih =>
    obtain ⟨hiK, hw⟩ := disjoint_insert_left.mp h
    rw [insert_union, sum_off_insert hi]
    simp only [sum_marg_insert f (by simp [hi, hiK] : i ∉ W ∪ K)]
    exact ih hw

-- Intervene on X, observe K, and evaluate the event S.
private def pr (X S K : Finset ι) (z : ∀ j, V j) : ℝ :=
  cond (M.doJoint X z) S K z

private lemma pr_const (hx : Disjoint W X) (hs : Disjoint W S) (hk : Disjoint W K)
    {z x : ∀ j, V j} (hz : z ∈ off W x) :
    pr M X S K z = pr M X S K x := by
  unfold pr
  rw [M.doJoint_congr X (off_agree hz hx)]
  exact cond_congr _ _ _ (off_agree hz (disjoint_union_right.mpr ⟨hs, hk⟩))

private lemma pr_empty (X K : Finset ι) (z : ∀ j, V j) : pr M X ∅ K z = 1 := by
  rw [pr, cond, empty_union, div_self (M.marg_doJoint_pos X K z).ne']

private lemma pr_chain (X W S K : Finset ι) (z : ∀ j, V j) :
    pr M X W K z * pr M X S (W ∪ K) z = pr M X (W ∪ S) K z := by
  unfold pr cond
  rw [union_left_comm S W K, union_assoc W S K, div_mul_div_comm,
    mul_comm (marg _ K z), mul_div_mul_left _ _ (M.marg_doJoint_pos X (W ∪ K) z).ne']

private lemma pr_marg (hx : Disjoint W X) (hs : Disjoint W S) (hk : Disjoint W K)
    (x : ∀ j, V j) :
    ∑ z ∈ off W x, pr M X (W ∪ S) K z = pr M X S K x := by
  unfold pr cond
  rw [union_assoc W S K, ← sum_marg_union (M.doJoint X x)
    (disjoint_union_right.mpr ⟨hs, hk⟩) x, Finset.sum_div]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [M.doJoint_congr X (off_agree hz hx), marg_congr _ K (off_agree hz hk)]

private lemma pr_total (hx : Disjoint W X) (hs : Disjoint W S) (hk : Disjoint W K)
    (x : ∀ j, V j) :
    pr M X S K x = ∑ z ∈ off W x, pr M X W K z * pr M X S (W ∪ K) z := by
  simp only [pr_chain, pr_marg M hx hs hk]

private lemma pr_norm (hx : Disjoint W X) (hk : Disjoint W K) (x : ∀ j, V j) :
    ∑ z ∈ off W x, pr M X W K z = 1 := by
  simpa only [union_empty, pr_empty] using pr_marg M hx (disjoint_empty_right W) hk x

private def avg (T A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off T x, pr M ∅ B (T ∪ A) z * pr M ∅ T ∅ z

private def expr (T Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, pr M ∅ A ∅ z *
    (pr M ∅ Y (T ∪ (A ∪ B)) z * avg M T A B z)

-- Swap the block W and the copy of the treatment, then marginalize W.
private lemma avg_marg (hwt : Disjoint W T) (hwa : Disjoint W A)
    (hwb : Disjoint W B) (x : ∀ j, V j) :
    ∑ z ∈ off W x, avg M T A (W ∪ B) z = avg M T A B x := by
  unfold avg
  rw [← sum_off_union hwt, union_comm W T, sum_off_union hwt.symm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← pr_marg M (disjoint_empty_right W) hwb
    (disjoint_union_right.mpr ⟨hwt, hwa⟩) q, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [pr_const M (disjoint_empty_right W) hwt (disjoint_empty_right W) hz]

variable (dc : DoCalculus ι V) (hG : Acyclic G)

include dc hG in
private lemma obs_drop (hsw : Disjoint S W) (hs : Disjoint S K) (hw : Disjoint W K)
    (h : DSep G S W K) (z : ∀ j, V j) :
    pr M ∅ S (W ∪ K) z = pr M ∅ S K z := by
  exact dc.rule1 G hG M ∅ S W K z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hsw hs hw
    (by simpa only [bar_empty, empty_union] using h)

include dc hG in
private lemma obs_do (hsw : Disjoint S W) (hs : Disjoint S K) (hw : Disjoint W K)
    (h : DSep (under G W) S W K) (z : ∀ j, V j) :
    pr M ∅ S (W ∪ K) z = pr M W S K z := by
  have e := dc.rule2 G hG M ∅ S W K z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hsw hs hw
    (by simpa only [bar_empty, empty_union] using h)
  simpa only [pr, empty_union] using e

include dc hG in
private lemma do_drop (hsw : Disjoint S W) (h : DSep (bar G W) S W ∅)
    (z : ∀ j, V j) : pr M W S ∅ z = pr M ∅ S ∅ z := by
  have e := dc.rule3 G hG M ∅ S W ∅ z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hsw (by simp) (by simp)
    (by simpa only [bar_empty, ancestors_empty, sdiff_empty, empty_union] using h)
  simpa only [pr, empty_union] using e

private lemma avg_empty (T A : Finset ι) (x : ∀ j, V j) : avg M T A ∅ x = 1 := by
  simp only [avg, pr_empty, one_mul]
  exact pr_norm M (disjoint_empty_right _) (disjoint_empty_right _) _

-- Changing variables outside the blocks T,A,B leaves the average fixed.
private lemma avg_const (hwt : Disjoint W T) (hwa : Disjoint W A)
    (hwb : Disjoint W B) {z x : ∀ j, V j} (hz : z ∈ off W x) :
    avg M T A B z = avg M T A B x := by
  let put (q u : ∀ j, V j) := fun i => if i ∈ T then u i else q i
  have mem (q u : ∀ j, V j) : put q u ∈ off T q :=
    mem_filter.mpr ⟨mem_univ _, fun i hi => ite_eq_right hi⟩
  have inv (q r u : ∀ j, V j) (hu : u ∈ off T q) : put q (put r u) = u := by
    funext i
    by_cases hi : i ∈ T
    · simp [put, hi]
    simp [put, hi, (mem_filter.mp hu).2 i hi]
  unfold avg
  refine Finset.sum_nbij' (put x) (put z) (fun u _ => mem x u) (fun u _ => mem z u)
    (inv z x) (inv x z) ?_
  intro u hu
  have hu' : u ∈ off W (put x u) := by
    refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
    by_cases hit : i ∈ T
    · simp [put, hit]
    rw [(mem_filter.mp hu).2 i hit, (mem_filter.mp hz).2 i hi]
    exact (ite_eq_right hit).symm
  rw [pr_const M (disjoint_empty_right W) hwb (disjoint_union_right.mpr ⟨hwt, hwa⟩) hu',
    pr_const M (disjoint_empty_right W) hwt (disjoint_empty_right W) hu']

include dc hG in
private lemma stable (hwt : Disjoint W T) (hwk : Disjoint W K) (htk : Disjoint T K)
    (h : DSep G T W K) {z x : ∀ j, V j} (hz : z ∈ off T x) :
    pr M ∅ W (T ∪ K) z = pr M ∅ W (T ∪ K) x := by
  rw [obs_drop M dc hG hwt hwk htk h.symm, obs_drop M dc hG hwt hwk htk h.symm]
  exact pr_const M (disjoint_empty_right _) hwt.symm htk hz

-- Integrate W out of the outcome when its factor in the mixture is P(W | T,A,B).
private lemma integrate (hwt : Disjoint W T) (hwy : Disjoint W Y)
    (hwa : Disjoint W A) (hwb : Disjoint W B)
    (hw : ∀ z, avg M T A (W ∪ B) z =
      pr M ∅ W (T ∪ (A ∪ B)) z * avg M T A B z)
    (x : ∀ j, V j) : expr M T Y A (W ∪ B) x = expr M T Y A B x := by
  have hd := disjoint_union_right.mpr ⟨hwa, hwb⟩
  unfold expr
  rw [union_left_comm A W B, union_comm W (A ∪ B), sum_off_union hd.symm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [pr_total M (disjoint_empty_right W) hwy (disjoint_union_right.mpr ⟨hwt, hd⟩) q,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [union_comm (A ∪ B) W, union_left_comm T W (A ∪ B), hw,
    pr_const M (disjoint_empty_right W) hwa (disjoint_empty_right W) hz,
    avg_const M hwt hwa hwb hz]
  ring

-- If W is in B and Y ignores it, marginalize the inner mixture directly.
include dc hG in
private lemma drop_ignored (hwt : Disjoint W T) (hwy : Disjoint W Y)
    (hwa : Disjoint W A) (hwb : Disjoint W B)
    (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (h : DSep G Y W (T ∪ (A ∪ B))) (x : ∀ j, V j) :
    expr M T Y A (W ∪ B) x = expr M T Y A B x := by
  have hd := disjoint_union_right.mpr ⟨hwa, hwb⟩
  have hk := disjoint_union_right.mpr ⟨hwt, hd⟩
  have hy := disjoint_union_right.mpr ⟨hyt, disjoint_union_right.mpr ⟨hya, hyb⟩⟩
  unfold expr
  rw [union_left_comm A W B, union_comm W (A ∪ B), sum_off_union hd.symm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← avg_marg M hwt hwa hwb q, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [union_comm (A ∪ B) W, union_left_comm T W (A ∪ B),
    obs_drop M dc hG hwy.symm hy hk h, pr_const M (disjoint_empty_right W) hwy hk hz,
    pr_const M (disjoint_empty_right W) hwa (disjoint_empty_right W) hz]

include dc hG in
private lemma drop_B (hwt : Disjoint W T) (hwy : Disjoint W Y)
    (hwa : Disjoint W A) (hwb : Disjoint W B)
    (hta : Disjoint T A) (htb : Disjoint T B)
    (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (h : DSep G T W (A ∪ B) ∨ DSep G Y W (T ∪ (A ∪ B))) (x : ∀ j, V j) :
    expr M T Y A (W ∪ B) x = expr M T Y A B x := by
  rcases h with h | h
  · refine integrate M hwt hwy hwa hwb ?_ x
    intro z
    unfold avg
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [union_comm W B, ← pr_chain M ∅ B W (T ∪ A),
      union_left_comm B T A, union_comm B A,
      stable M dc hG hwt (disjoint_union_right.mpr ⟨hwa, hwb⟩)
        (disjoint_union_right.mpr ⟨hta, htb⟩) h hq]
    ring
  · exact drop_ignored M dc hG hwt hwy hwa hwb hyt hya hyb h x

-- If T and W are independent given A, the factor P(W | A)
-- can enter the inner sum as P(W | T',A).
include dc hG in
private lemma move_to_B (hwt : Disjoint W T) (hwa : Disjoint W A) (hta : Disjoint T A)
    (h : DSep G T W A) (x : ∀ j, V j) :
    expr M T Y (W ∪ A) B x = expr M T Y A (W ∪ B) x := by
  unfold expr
  rw [union_assoc W A B, union_left_comm W A B]
  refine Finset.sum_congr rfl fun z _ => ?_
  have e : avg M T A (W ∪ B) z = pr M ∅ W (T ∪ A) z * avg M T (W ∪ A) B z := by
    unfold avg
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [← pr_chain M ∅ W B (T ∪ A), union_left_comm W T A,
      stable M dc hG hwt hwa hta h hq, mul_assoc]
  rw [e, union_comm W A, ← pr_chain M ∅ A W ∅, union_empty,
    obs_drop M dc hG hwt hwa hta h.symm]
  ring

-- If neither conditional reads W, summing the marginal of W,A suffices.
include dc hG in
private lemma drop_A_ignored (hwt : Disjoint W T) (hwy : Disjoint W Y)
    (hwa : Disjoint W A) (hwb : Disjoint W B) (htb : Disjoint T B)
    (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hb : DSep G B W (T ∪ A)) (hy : DSep G Y W (T ∪ (A ∪ B))) (x : ∀ j, V j) :
    expr M T Y (W ∪ A) B x = expr M T Y A B x := by
  have hd := disjoint_union_right.mpr ⟨hwa, hwb⟩
  have hk := disjoint_union_right.mpr ⟨hwt, hd⟩
  have hyk := disjoint_union_right.mpr ⟨hyt, disjoint_union_right.mpr ⟨hya, hyb⟩⟩
  have havg (z : ∀ j, V j) : avg M T (W ∪ A) B z = avg M T A B z := by
    unfold avg
    simp only [union_left_comm T W A, obs_drop M dc hG hwb.symm
      (disjoint_union_right.mpr ⟨htb.symm, hab.symm⟩) (disjoint_union_right.mpr ⟨hwt, hwa⟩) hb]
  unfold expr
  rw [union_assoc W A B, union_comm W (A ∪ B), sum_off_union hd.symm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← pr_marg M (disjoint_empty_right W) hwa (disjoint_empty_right W) q, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [union_comm (A ∪ B) W, union_left_comm T W (A ∪ B),
    obs_drop M dc hG hwy.symm hyk hk hy, pr_const M (disjoint_empty_right W) hwy hk hz,
    havg, avg_const M hwt hwa hwb hz]

-- The joint separation of T,B from W implies both treatment separations
-- needed to move W and then sum it out.
private lemma split_sep (h : DSep G (T ∪ B) W A) :
    DSep G T W A ∧ DSep G T W (A ∪ B) := by
  refine ⟨(restrictSep h.symm subset_union_left Subset.rfl subset_union_right).symm,
    (restrictSep h.symm subset_union_left subset_union_left ?_).symm⟩
  exact union_subset subset_union_right (subset_union_right.trans subset_union_left)

include dc hG in
private lemma drop_A (hwt : Disjoint W T) (hwy : Disjoint W Y)
    (hwa : Disjoint W A) (hwb : Disjoint W B)
    (hta : Disjoint T A) (htb : Disjoint T B)
    (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (h : (DSep G B W (T ∪ A) ∧ DSep G (T ∪ B) W A) ∨
       (DSep G B W (T ∪ A) ∧ DSep G Y W (T ∪ (A ∪ B))) ∨
       (DSep G T W A ∧ DSep G T W (A ∪ B)) ∨
       (DSep G T W A ∧ DSep G Y W (T ∪ (A ∪ B))) ∨
       (DSep G T W A ∧ DSep G (T ∪ B) W A ∧ DSep G (T ∪ (Y ∪ B)) W A))
    (x : ∀ j, V j) : expr M T Y (W ∪ A) B x = expr M T Y A B x := by
  have move (ht : DSep G T W A)
      (hs : DSep G T W (A ∪ B) ∨ DSep G Y W (T ∪ (A ∪ B))) :
      expr M T Y (W ∪ A) B x = expr M T Y A B x := by
    rw [move_to_B M dc hG hwt hwa hta ht]
    exact drop_B M dc hG hwt hwy hwa hwb hta htb hyt hya hyb hs x
  rcases h with ⟨_, htbw⟩ | ⟨hb, hy⟩ | ⟨ht, ht'⟩ | ⟨ht, hy⟩ | ⟨ht, htbw, _⟩
  · exact move (split_sep htbw).1 (Or.inl (split_sep htbw).2)
  · exact drop_A_ignored M dc hG hwt hwy hwa hwb htb hyt hya hyb hab hb hy x
  · exact move ht (Or.inl ht')
  · exact move ht (Or.inr hy)
  · exact move ht (Or.inl (split_sep htbw).2)

-- Ordinary adjustment on any disjoint block S.
include dc hG in
private lemma adjust (hty : Disjoint T Y) (hts : Disjoint T S) (hys : Disjoint Y S)
    (hd : DSep (bar G T) T S ∅) (he : DSep (under G T) T Y S) (x : ∀ j, V j) :
    (∑ z ∈ off S x, pr M ∅ S ∅ z * pr M ∅ Y (T ∪ S) z) = pr M T Y ∅ x := by
  rw [pr_total M hts.symm hys.symm (disjoint_empty_right _)]
  simp only [union_empty, do_drop M dc hG hts.symm hd.symm,
    obs_do M dc hG hty.symm hys hts he.symm]

-- First branch. Remove B, then use either direct exchange or adjustment on A.
include dc hG in
private lemma via_A (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hs : (DSep (under G T) T Y ∅ ∧ DSep G Y A T) ∨
          (DSep (bar G T) T A ∅ ∧ DSep (under G T) T Y A))
    (hi : DSep G B T A ∨ DSep G Y B (A ∪ T)) (x : ∀ j, V j) :
    expr M T Y A B x = pr M T Y ∅ x := by
  have hh : DSep G T B (A ∪ ∅) ∨ DSep G Y B (T ∪ (A ∪ ∅)) := by
    rw [union_empty, union_comm T A]
    exact hi.imp DSep.symm id
  have e := drop_B M dc hG htb.symm hyb.symm hab.symm (disjoint_empty_right _)
    hta (disjoint_empty_right _) hty.symm hya (disjoint_empty_right _) hh x
  rw [union_empty] at e
  rw [e]
  simp only [expr, union_empty, avg_empty, mul_one]
  rcases hs with ⟨he, h⟩ | ⟨hd, he⟩
  · have ex := obs_do M dc hG hty.symm (disjoint_empty_right _) (disjoint_empty_right _) he.symm x
    rw [union_empty] at ex
    rw [← ex, ← one_mul (pr M ∅ Y T x),
      ← pr_norm M (disjoint_empty_right A) (disjoint_empty_right A) x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [union_comm T A, obs_drop M dc hG hya hty.symm hta.symm h,
      pr_const M (disjoint_empty_right _) hya.symm hta.symm hz]
  · exact adjust M dc hG hty hta hya hd he x

-- With no outer block, the inner mixture is just the marginal of B.
include dc hG in
private lemma adjust_B (hty : Disjoint T Y) (htb : Disjoint T B) (hyb : Disjoint Y B)
    (hd : DSep (bar G T) T B ∅) (he : DSep (under G T) T Y B) (x : ∀ j, V j) :
    expr M T Y ∅ B x = pr M T Y ∅ x := by
  have havg (z : ∀ j, V j) : avg M T ∅ B z = pr M ∅ B ∅ z := by
    rw [pr_total M (disjoint_empty_right T) htb (disjoint_empty_right T) z]
    unfold avg
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [← adjust M dc hG hty htb hyb hd he x]
  simp only [expr, empty_union, pr_empty, one_mul, havg]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

-- Second branch. Decomposition and weak union remove A from both conditionals.
include dc hG in
private lemma via_B (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hd : DSep (bar G T) T B ∅) (he : DSep (under G T) T Y B)
    (hi : DSep G A (B ∪ Y) T) (x : ∀ j, V j) :
    expr M T Y A B x = pr M T Y ∅ x := by
  have hb : DSep G B A (T ∪ ∅) := by
    rw [union_empty]
    exact (restrictSep hi subset_union_left Subset.rfl subset_union_right).symm
  have hy : DSep G Y A (T ∪ (∅ ∪ B)) := by
    rw [empty_union]
    exact (restrictSep hi subset_union_right subset_union_left
      (union_subset subset_union_right (subset_union_left.trans subset_union_left))).symm
  have e := drop_A_ignored M dc hG hta.symm hya.symm (disjoint_empty_right _) hab htb
    hty.symm (disjoint_empty_right _) hyb (disjoint_empty_left _) hb hy x
  rw [union_empty] at e
  exact e.trans (adjust_B M dc hG hty htb hyb hd he x)

-- Third branch. Move the whole of A inside the mixture and adjust on A ∪ B.
include dc hG in
private lemma via_AB (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hi : DSep G T A ∅) (hd : DSep (bar G T) T (A ∪ B) ∅)
    (he : DSep (under G T) T Y (A ∪ B)) (x : ∀ j, V j) :
    expr M T Y A B x = pr M T Y ∅ x := by
  have e := move_to_B M (Y := Y) (B := B) dc hG hta.symm
    (disjoint_empty_right _) (disjoint_empty_right _) hi x
  rw [union_empty] at e
  exact e.trans (adjust_B M dc hG hty (disjoint_union_right.mpr ⟨hta, htb⟩)
    (disjoint_union_right.mpr ⟨hya, hyb⟩) hd he x)

private lemma eval_expr (R : Fin 4 → Finset ι) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = expr M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, expr, avg, pr,
    Model.doJoint_empty, off]

end

section Bindings

variable {n : ℕ} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

private lemma remove_binding (hr : Binding R t y) (i : Fin 2) (v : Fin n) :
    Binding (remove R i v) t y := by
  have sub (j : Fin 4) : remove R i v j ⊆ R j := by
    by_cases hj : j = i.succ.succ
    · subst j
      rw [remove, Function.update_self]
      exact sdiff_subset
    rw [remove, Function.update_of_ne hj]
  constructor
  · rw [remove, Function.update_of_ne ((show ∀ j : Fin 2, (0 : Fin 4) ≠ j.succ.succ by decide) i)]
    exact hr.treatment
  · rw [remove, Function.update_of_ne ((show ∀ j : Fin 2, (1 : Fin 4) ≠ j.succ.succ by decide) i)]
    exact hr.outcome
  · intro a b hab
    exact Finset.disjoint_of_subset_left (sub a)
      (Finset.disjoint_of_subset_right (sub b) (hr.disjoint a b hab))

private lemma remove_eval {G : Graph (Fin n)} {V : Fin n → Type}
    [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) {i : Fin 2} {v : Fin n} (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  have hw (j : Fin 4) : Disjoint {v} (remove R i v j) := by
    by_cases hj : j = i.succ.succ
    · subst j
      rw [remove, Function.update_self]
      exact disjoint_sdiff
    rw [remove, Function.update_of_ne hj]
    exact Finset.disjoint_of_subset_left (singleton_subset_iff.mpr hv)
      (hr.disjoint _ _ (Ne.symm hj))
  have hs := (remove_binding hr i v).disjoint
  have hu : {v} ∪ remove R i v i.succ.succ = R i.succ.succ := by
    rw [remove, Function.update_self, union_sdiff_of_subset (singleton_subset_iff.mpr hv)]
  rw [eval_expr, eval_expr]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · simp only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at hd
    have e := drop_A M dc hG (hw 0) (hw 1) (hw 2) (hw 3)
      (hs 0 2 (by decide)) (hs 0 3 (by decide)) (hs 1 0 (by decide))
      (hs 1 2 (by decide)) (hs 1 3 (by decide)) (hs 2 3 (by decide)) hd x
    change {v} ∪ remove R 0 v 2 = R 2 at hu
    rw [hu] at e
    exact e
  · simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets,
      Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
      biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hd
    have e := drop_B M dc hG (hw 0) (hw 1) (hw 2) (hw 3)
      (hs 0 2 (by decide)) (hs 0 3 (by decide)) (hs 1 0 (by decide))
      (hs 1 2 (by decide)) (hs 1 3 (by decide)) hd x
    change {v} ∪ remove R 1 v 3 = R 3 at hu
    rw [hu] at e
    exact e

end Bindings

private theorem criterion_sufficient : Formula.SetSufficient F C.sets := by
  intro dc n G hG R t y hr hc card M x
  change C.HoldsSets G R at hc
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hc
  have hty := hr.disjoint 0 1 (by decide)
  have hta := hr.disjoint 0 2 (by decide)
  have htb := hr.disjoint 0 3 (by decide)
  have hya := hr.disjoint 1 2 (by decide)
  have hyb := hr.disjoint 1 3 (by decide)
  have hab := hr.disjoint 2 3 (by decide)
  rw [eval_expr, M.effect_eq_cond hG, ← hr.treatment, ← hr.outcome]
  specialize dc n card
  rcases hc with ⟨hs, hi⟩ | ⟨hd, he, hi⟩ | ⟨hi, hd, he⟩
  · exact via_A M dc hG hty hta htb hya hyb hab hs hi x
  · exact via_B M dc hG hty hta htb hya hyb hab hd he hi x
  · exact via_AB M dc hG hty hta htb hya hyb hi hd he x

theorem sufficient : Formula.SetSufficient F (C.pruned D) := by
  intro dc n G hG R t y hr hc card M x
  change Crit.Pruned C D G R at hc
  induction hc with
  | base R h => exact criterion_sufficient dc n G hG R t y hr h card M x
  | step R i v hv hd _ ih =>
    rw [remove_eval M (dc n card) hG hr hv hd x]
    exact ih (remove_binding hr i v)

end IdTheory.Discovered.Shape35

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape35.F (IdTheory.Crit.pruned IdTheory.Discovered.Shape35.C IdTheory.Discovered.Shape35.D) :=
  IdTheory.Discovered.Shape35.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape35.F (IdTheory.Crit.pruned IdTheory.Discovered.Shape35.C IdTheory.Discovered.Shape35.D) :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape35.sufficient

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape35.F IdTheory.Discovered.Shape35.C.sets :=
  IdTheory.Formula.SetSufficient.of_pruned IdTheory.Discovered.Shape35.sufficient

#print axioms IdTheory.Discovered.Shape35.sufficient
