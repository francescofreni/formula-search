import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetNecessity

namespace IdTheory.Discovered.Shape35

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a) P(y | a, b, t) (sum_{t} P(b | a, t) P(t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 ∅) (.mul (.prob 1 {0, 2, 3}) (.sum {0} (.mul (.prob 3 {0, 2}) (.prob 0 ∅))))))

/-- The criterion: ((((({T} ⊥ {Y} | {} in G[under T]) ∧ ({Y} ⊥ {A} | {T} in G)) ∨ (({T} ⊥ {A} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {A} in G[under T]))) ∧ (({B} ⊥ {T} | {A} in G) ∨ ({Y} ⊥ {B} | {A, T} in G))) ∨ (({T} ⊥ {B} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({A} ⊥ {B, Y} | {T} in G)) ∨ (({T} ⊥ {A} | {} in G) ∧ ({T} ⊥ {A, B} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {A, B} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [1] [2] [0])) (.and (.dsep ⟨[0], []⟩ [0] [2] []) (.dsep ⟨[], [0]⟩ [0] [1] [2]))) (.or (.dsep ⟨[], []⟩ [3] [0] [2]) (.dsep ⟨[], []⟩ [1] [3] [2, 0]))) (.or (.and (.dsep ⟨[0], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.dsep ⟨[], []⟩ [2] [3, 1] [0]))) (.and (.dsep ⟨[], []⟩ [0] [2] []) (.and (.dsep ⟨[0], []⟩ [0] [2, 3] []) (.dsep ⟨[], [0]⟩ [0] [1] [2, 3])))))

/-- When a variable `C` may be removed, from A: ((({B} ⊥ {C} | {T, A} in G) ∧ ({T, B} ⊥ {C} | {A} in G)) ∨ (({B} ⊥ {C} | {T, A} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({T, B} ⊥ {C} | {A} in G) ∧ ({T, Y, B} ⊥ {C} | {A} in G))); from B: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.dsep ⟨[], []⟩ [0, 3] [4] [2])) (.or (.and (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.and (.dsep ⟨[], []⟩ [0, 3] [4] [2]) (.dsep ⟨[], []⟩ [0, 1, 3] [4] [2]))))))), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]
/-!
## Necessity for Shape 35

The Markov property justifies each removal. Induction on the total
number of summed variables leaves a binding with no available removal.

Write S for A ∪ B. We adapt the four-state models of SetShape07 to
the nested sum. Each of four assignments witnesses a factor of one
summand. The model makes the outcome under intervention too unlikely
for that summand to be bounded by the effect.

The resulting exclusions give two colorings of ancestral moral graphs.
The outer test separates t from y given S after cutting arrows out of t.
The inner test excludes a path to y from a node connected both to t
while avoiding A and to A while avoiding t. These tests rule out a
last descendant of t in S. They also force B to be empty whenever t
and A are dependent. The remaining binding therefore satisfies C.
-/

open SetTools
set_option maxHeartbeats 1000000

-- Removal, adapted from the set sufficiency proof using the global Markov property.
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

variable (hG : Acyclic G)

include hG in
private lemma obs_drop (_hsw : Disjoint S W) (_hs : Disjoint S K) (_hw : Disjoint W K)
    (h : DSep G S W K) (z : ∀ j, V j) :
    pr M ∅ S (W ∪ K) z = pr M ∅ S K z := by
  simpa only [pr,Model.doJoint_empty] using markov hG M h z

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

include hG in
private lemma stable (hwt : Disjoint W T) (hwk : Disjoint W K) (htk : Disjoint T K)
    (h : DSep G T W K) {z x : ∀ j, V j} (hz : z ∈ off T x) :
    pr M ∅ W (T ∪ K) z = pr M ∅ W (T ∪ K) x := by
  rw [obs_drop M hG hwt hwk htk h.symm, obs_drop M hG hwt hwk htk h.symm]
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
include hG in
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
    obs_drop M hG hwy.symm hy hk h, pr_const M (disjoint_empty_right W) hwy hk hz,
    pr_const M (disjoint_empty_right W) hwa (disjoint_empty_right W) hz]

include hG in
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
      stable M hG hwt (disjoint_union_right.mpr ⟨hwa, hwb⟩)
        (disjoint_union_right.mpr ⟨hta, htb⟩) h hq]
    ring
  · exact drop_ignored M hG hwt hwy hwa hwb hyt hya hyb h x

-- If T and W are independent given A, the factor P(W | A)
-- can enter the inner sum as P(W | T',A).
include hG in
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
      stable M hG hwt hwa hta h hq, mul_assoc]
  rw [e, union_comm W A, ← pr_chain M ∅ A W ∅, union_empty,
    obs_drop M hG hwt hwa hta h.symm]
  ring

-- If neither conditional reads W, summing the marginal of W,A suffices.
include hG in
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
    simp only [union_left_comm T W A, obs_drop M hG hwb.symm
      (disjoint_union_right.mpr ⟨htb.symm, hab.symm⟩) (disjoint_union_right.mpr ⟨hwt, hwa⟩) hb]
  unfold expr
  rw [union_assoc W A B, union_comm W (A ∪ B), sum_off_union hd.symm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← pr_marg M (disjoint_empty_right W) hwa (disjoint_empty_right W) q, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [union_comm (A ∪ B) W, union_left_comm T W (A ∪ B),
    obs_drop M hG hwy.symm hyk hk hy, pr_const M (disjoint_empty_right W) hwy hk hz,
    havg, avg_const M hwt hwa hwb hz]

-- The joint separation of T,B from W implies both treatment separations
-- needed to move W and then sum it out.
private lemma split_sep (h : DSep G (T ∪ B) W A) :
    DSep G T W A ∧ DSep G T W (A ∪ B) := by
  refine ⟨(restrictSep h.symm subset_union_left Subset.rfl subset_union_right).symm,
    (restrictSep h.symm subset_union_left subset_union_left ?_).symm⟩
  exact union_subset subset_union_right (subset_union_right.trans subset_union_left)

include hG in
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
    rw [move_to_B M hG hwt hwa hta ht]
    exact drop_B M hG hwt hwy hwa hwb hta htb hyt hya hyb hs x
  rcases h with ⟨_, htbw⟩ | ⟨hb, hy⟩ | ⟨ht, ht'⟩ | ⟨ht, hy⟩ | ⟨ht, htbw, _⟩
  · exact move (split_sep htbw).1 (Or.inl (split_sep htbw).2)
  · exact drop_A_ignored M hG hwt hwy hwa hwb htb hyt hya hyb hab hb hy x
  · exact move ht (Or.inl ht')
  · exact move ht (Or.inr hy)
  · exact move ht (Or.inl (split_sep htbw).2)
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
    (M : Model G V) (hG : Acyclic G)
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
    have e := drop_A M hG (hw 0) (hw 1) (hw 2) (hw 3)
      (hs 0 2 (by decide)) (hs 0 3 (by decide)) (hs 1 0 (by decide))
      (hs 1 2 (by decide)) (hs 1 3 (by decide)) (hs 2 3 (by decide)) hd x
    change {v} ∪ remove R 0 v 2 = R 2 at hu
    rw [hu] at e
    exact e
  · simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets,
      Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
      biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hd
    have e := drop_B M hG (hw 0) (hw 1) (hw 2) (hw 3)
      (hs 0 2 (by decide)) (hs 0 3 (by decide)) (hs 1 0 (by decide))
      (hs 1 2 (by decide)) (hs 1 3 (by decide)) hd x
    change {v} ∪ remove R 1 v 3 = R 3 at hu
    rw [hu] at e
    exact e

end Bindings

private theorem mem_ancestors_singleton_iff {n : ℕ} (G : Graph (Fin n)) (i j : Fin n) :
    i ∈ ancestors G {j} ↔ Reaches G i j := by
  rw [anc_iff_reaches]
  simp

private theorem reach_under_or_through {n : ℕ} {G : Graph (Fin n)} (S : Finset (Fin n))
    {s v : Fin n} (p : Reaches G s v) :
    Reaches (under G S) s v ∨ ∃ u ∈ S, Reaches G s u ∧ Reaches G u v := by
  induction p with
  | refl => exact Or.inl .refl
  | @tail i j p he ih =>
    rcases ih with ph | ⟨u, hu, hp, hq⟩
    · by_cases hi : i ∈ S
      · exact Or.inr ⟨i, hi, p, .single he⟩
      · exact Or.inl (ph.tail (mem_sdiff.mpr ⟨he, hi⟩))
    · exact Or.inr ⟨u, hu, hp, hq.tail he⟩

section Sets

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)}

private theorem joint_pos (M : Model G (fun i => Fin (card i)))
    (x : ∀ j, Fin (card j)) : 0 < M.joint x :=
  prod_pos (fun i _ => M.pos i x (x i))

private theorem positive_margin (M : Model G (fun i => Fin (card i)))
    (S : Finset (Fin n)) (x : ∀ j, Fin (card j)) : 0 < marg M.joint S x :=
  marg_pos (fun w => (joint_pos M w).le) S (joint_pos M x)

variable {R : Fin 4 → Finset (Fin n)}

private theorem apart (hr : Binding R t y) :
    t ≠ y ∧ t ∉ R 2 ∧ t ∉ R 3 ∧ y ∉ R 2 ∧ y ∉ R 3 ∧ Disjoint (R 2) (R 3) := by
  have hh (i j : Fin 4) (h : i ≠ j) := hr.disjoint i j h
  refine ⟨?_,?_,?_,?_,?_,hh 2 3 (by decide)⟩
  · simpa [hr.treatment,hr.outcome] using hh 0 1 (by decide)
  · simpa [hr.treatment] using hh 0 2 (by decide)
  · simpa [hr.treatment] using hh 0 3 (by decide)
  · simpa [hr.outcome] using hh 1 2 (by decide)
  · simpa [hr.outcome] using hh 1 3 (by decide)

private theorem dropA_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 0).HoldsSets G (isolateRole R 0 v) ↔
    (DSep G (R 3) {v} (insert t (R 2 \ {v})) ∧ DSep G (insert t (R 3)) {v} (R 2 \ {v})) ∨
    (DSep G (R 3) {v} (insert t (R 2 \ {v})) ∧ DSep G {y} {v} (insert t ((R 2 \ {v}) ∪ R 3))) ∨
    (DSep G {t} {v} (R 2 \ {v}) ∧ DSep G {t} {v} ((R 2 \ {v}) ∪ R 3)) ∨
    (DSep G {t} {v} (R 2 \ {v}) ∧ DSep G {y} {v} (insert t ((R 2 \ {v}) ∪ R 3))) ∨
    (DSep G {t} {v} (R 2 \ {v}) ∧ DSep G (insert t (R 3)) {v} (R 2 \ {v}) ∧
      DSep G (insert y (insert t (R 3))) {v} (R 2 \ {v})) := by
  have h0 : isolateRole R 0 v 0 = {t} := by
    change remove R 0 v 0 = _
    exact (remove_binding hr 0 v).treatment
  have h1 : isolateRole R 0 v 1 = {y} := (remove_binding hr 0 v).outcome
  have h2 : isolateRole R 0 v 2 = R 2 \ {v} := by
    change Function.update R 2 (R 2 \ {v}) 2 = _
    rw [Function.update_self]
  have h3 : isolateRole R 0 v 3 = R 3 := by
    change Function.update R 2 (R 2 \ {v}) 3 = _
    rw [Function.update_of_ne (by decide)]
  have h4 : isolateRole R 0 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4]

private theorem dropB_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 1).HoldsSets G (isolateRole R 1 v) ↔
    DSep G {t} {v} (R 2 ∪ (R 3 \ {v})) ∨ DSep G {y} {v} (insert t (R 2 ∪ (R 3 \ {v}))) := by
  have h1 : isolateRole R 1 v 1 = {y} := (remove_binding hr 1 v).outcome
  have h0 : isolateRole R 1 v 0 = {t} := (remove_binding hr 1 v).treatment
  have h2 : isolateRole R 1 v 2 = R 2 := by
    change Function.update R 3 (R 3 \ {v}) 2 = _
    rw [Function.update_of_ne (by decide)]
  have h3 : isolateRole R 1 v 3 = R 3 \ {v} := by
    change Function.update R 3 (R 3 \ {v}) 3 = _
    rw [Function.update_self]
  have h4 : isolateRole R 1 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D,h1, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h2,h3,h4]

private theorem eraseA {a : Fin n} (ab : Disjoint A B) (ha : a ∈ A) :
    (A \ {a}) ∪ B = (A ∪ B) \ {a} := by
  have h := disjoint_left.mp ab ha
  ext i
  by_cases e : i = a <;> simp [e,h]

private theorem eraseB {b : Fin n} (ab : Disjoint A B) (hb : b ∈ B) :
    A ∪ (B \ {b}) = (A ∪ B) \ {b} := by
  rw [union_comm, eraseA ab.symm hb, union_comm B A]

private theorem anc_trans {i j : Fin n} (p : Reaches G i j) (h : j ∈ ancestors G A) :
    i ∈ ancestors G A := by
  obtain ⟨k,hk,q⟩ := anc_iff_reaches.mp h
  exact anc_iff_reaches.mpr ⟨k,hk,p.trans q⟩

private theorem anc_sub {i : Fin n} (h : i ∈ ancestors G A) (ab : A ⊆ B) :
    i ∈ ancestors G B := by
  obtain ⟨j,hj,q⟩ := anc_iff_reaches.mp h
  exact anc_iff_reaches.mpr ⟨j,ab hj,q⟩

private def Both (G : Graph (Fin n)) (t y : Fin n) (S : Finset (Fin n)) (v : Fin n) :=
  ¬ DSep G {t} {v} (S \ {v}) ∧ ¬ DSep G {y} {v} (insert t (S \ {v}))

private def Reduced (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) :=
  (∀ v ∈ B, Both G t y (A ∪ B) v) ∧
  (∀ v ∈ A, DSep G {t} {v} (A \ {v}) → Both G t y (A ∪ B) v) ∧
  (∀ v ∈ A, DSep G B {v} (insert t (A \ {v})) →
    ¬ DSep G {y} {v} (insert t ((A ∪ B) \ {v})))

private theorem size_remove (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ) :
    (remove R i v 2).card + (remove R i v 3).card < (R 2).card + (R 3).card := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change v ∈ R 2 at hv
    change (Function.update R 2 (R 2 \ {v}) 2).card +
      (Function.update R 2 (R 2 \ {v}) 3).card < _
    rw [Function.update_self, Function.update_of_ne (by decide), ← erase_eq]
    exact Nat.add_lt_add_right (card_erase_lt_of_mem hv) _
  · change v ∈ R 3 at hv
    change (Function.update R 3 (R 3 \ {v}) 2).card +
      (Function.update R 3 (R 3 \ {v}) 3).card < _
    rw [Function.update_self, Function.update_of_ne (by decide), ← erase_eq]
    exact Nat.add_lt_add_left (card_erase_lt_of_mem hv) _

private theorem reduce_necessary (hG : Acyclic G)
    (base : ∀ R : Fin 4 → Finset (Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y →
      Reduced G t y (R 2) (R 3) → C.HoldsSets G R)
    (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    Crit.Pruned C D G R := by
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases rem : ∃ i : Fin 2, ∃ v ∈ R i.succ.succ,
        (D i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i,v,hin,hd⟩ := rem
      apply Crit.Pruned.step R i v hin hd
      refine ih _ ((size_remove i v hin).trans_eq hm) (remove_binding hr i v) ?_ rfl
      intro card M x
      rw [← remove_eval M hG hr hin hd, hv card M x]
    · apply Crit.Pruned.base
      refine base R hr hv ⟨?_,?_,?_⟩
      · intro v h
        unfold Both
        rw [← eraseB (apart hr).2.2.2.2.2 h]
        exact not_or.mp (fun hh => rem ⟨1,v,h,(dropB_iff G hr v).mpr hh⟩)
      · intro v h he
        unfold Both
        rw [← eraseA (apart hr).2.2.2.2.2 h]
        exact ⟨fun d => rem ⟨0,v,h,(dropA_iff G hr v).mpr (.inr (.inr (.inl ⟨he,d⟩)))⟩,
          fun d => rem ⟨0,v,h,(dropA_iff G hr v).mpr (.inr (.inr (.inr (.inl ⟨he,d⟩))))⟩⟩
      · intro v h hd
        rw [← eraseA (apart hr).2.2.2.2.2 h]
        exact fun d => rem ⟨0,v,h,(dropA_iff G hr v).mpr (.inr (.inl ⟨hd,d⟩))⟩

end Sets

private def agree {n : ℕ} {card : Fin n → ℕ} (S : Finset (Fin n))
    (z : ∀ i, Fin (card i)) : Finset (∀ i, Fin (card i)) :=
  univ.filter (fun w => ∀ i ∈ S, w i = z i)

private theorem mem_agree {n : ℕ} {card : Fin n → ℕ}
    {S : Finset (Fin n)} {z w : ∀ i, Fin (card i)} :
    w ∈ agree S z ↔ ∀ i ∈ S, w i = z i := by
  simp [agree]

private theorem marg_eq_agree {n : ℕ} {card : Fin n → ℕ}
    (P : (∀ i, Fin (card i)) → ℝ)
    (S : Finset (Fin n)) (z : ∀ i, Fin (card i)) :
    marg P S z = ∑ w ∈ agree S z, P w := by
  unfold marg
  apply sum_congr ?_ (fun _ _ => rfl)
  ext w
  simp [agree]

section Obstacles

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

private abbrev State (n : ℕ) := Fin n → Fin 4

-- Use four assignments, one for each numerator. If a numerator
-- requires one unlikely table entry, so must its denominator.
private theorem rare_obstruction (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (good : Fin n → State n → Fin 4 → Prop)
    (hlocal : ∀ i x x', (∀ j ∈ G i, x j = x' j) → good i x = good i x')
    (hd : ∀ i x, good i x 3)
    (w₀ w₁ w₂ w₃ : State n)
    (agreeA : ∀ i ∈ R 2, w₀ i = w₁ i)
    (agreeAB : ∀ i ∈ R 2 ∪ R 3, w₂ i = w₁ i)
    (hT : w₃ t = w₁ t)
    (h₀ : ∀ i, good i w₀ (w₀ i))
    (h₃ : ∀ i, good i w₃ (w₃ i))
    (p q : Fin n)
    (h₁ : ∀ i, i ≠ p → good i w₁ (w₁ i))
    (h₂ : ∀ i, i ≠ q → good i w₂ (w₂ i))
    (c₁ : good p w₁ (w₁ p) ∨ ∀ x, (∀ i ∈ insert t (R 2), x i = w₁ i) → (∀ i, good i x (x i)) → False)
    (c₂ : good q w₂ (w₂ q) ∨ ∀ x, (∀ i ∈ insert t (R 2 ∪ R 3), x i = w₂ i) → (∀ i, good i x (x i)) → False)
    (c₃ : ∀ x, x t = w₂ t → x y = w₂ y → (∀ i, i ≠ t → good i x (x i)) → False) :
    False := by
  classical
  let N : ℝ := Fintype.card (State n)
  let L : ℝ := (1/4 : ℝ)^n
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hl : 0 < L := pow_pos (by norm_num) _
  let e := min 1 ((L*L*L*L) / (N*N*N) / 2)
  have ep : 0 < e := lt_min zero_lt_one (half_pos (div_pos
    (mul_pos (mul_pos (mul_pos hl hl) hl) hl) (mul_pos (mul_pos hn hn) hn)))
  have es : e ≤ 1 := min_le_left _ _
  have small : N*N*N*e < L*L*L*L := by
    rw [mul_comm, ← lt_div_iff₀ (mul_pos (mul_pos hn hn) hn)]
    exact (min_le_right _ _).trans_lt (half_lt_self (by
      exact div_pos (mul_pos (mul_pos (mul_pos hl hl) hl) hl) (mul_pos (mul_pos hn hn) hn)))
  let f (i : Fin n) (x : State n) (v : Fin 4) : ℝ := if good i x v then 1 else e
  have fp (i x v) : 0 < f i x v := by unfold f; split <;> first | exact zero_lt_one | exact ep
  have fle (i x v) : f i x v ≤ 1 := by unfold f; split <;> first | exact le_rfl | exact es
  let d (i : Fin n) (x : State n) := ∑ v, f i x v
  have dlo (i x) : 1 ≤ d i x := by
    have hh := single_le_sum (s := univ) (f := f i x) (fun v _ => (fp i x v).le) (mem_univ 3)
    simpa only [f, ite_eq_left (hd i x)] using hh
  have dhi (i x) : d i x ≤ 4 := by
    have hh := sum_le_sum (s := univ) (fun v _ => fle i x v)
    simpa [d] using hh
  have dp (i x) : 0 < d i x := zero_lt_one.trans_le (dlo i x)
  let M : Model G (fun _ => Fin 4) := {
    cpt := fun i x v => f i x v / d i x
    local_ := by
      intro i x x' h
      simp only [d, f, hlocal i x x' h]
    pos := fun i x v => div_pos (fp i x v) (dp i x)
    norm := by
      intro i x
      rw [← sum_div]
      exact div_self (dp i x).ne'
  }
  have hi (i x) : M.cpt i x (x i) ≤ 1 :=
    (div_le_one (dp i x)).mpr ((fle _ _ _).trans (dlo i x))
  have low (i x) (h : good i x (x i)) : 1 / 4 ≤ M.cpt i x (x i) := by
    change _ ≤ f i x _ / d i x
    rw [show f i x (x i) = 1 from ite_eq_left h]
    exact one_div_le_one_div_of_le (dp _ _) (dhi _ _)
  have upper (x : State n) (S : Finset (Fin n)) (h : ¬ ∀ i ∈ S, good i x (x i)) :
      ∏ i ∈ S, M.cpt i x (x i) ≤ e := by
    obtain ⟨i, hin⟩ := not_forall.mp h
    obtain ⟨hiS,hbad⟩ := not_imp.mp hin
    rw [← mul_prod_erase _ _ hiS]
    apply le_trans (mul_le_of_le_one_right (M.pos i x _).le
      (prod_le_one₀ (fun j _ => (M.pos j x _).le) (fun j _ => hi j x)))
    change f i x _ / d i x ≤ e
    rw [show f i x (x i) = e from ite_eq_right hbad]
    exact div_le_self ep.le (dlo i x)
  have lower (x : State n) (k : Fin n) (h : ∀ i, i ≠ k → good i x (x i)) :
      e * L ≤ M.joint x := by
    have eq : L = ∏ _i : Fin n, (1/4 : ℝ) := by simp [L]
    rw [eq, ← mul_prod_erase _ _ (mem_univ k), Model.joint,
      ← mul_prod_erase _ _ (mem_univ k), ← mul_assoc]
    refine mul_le_mul ?_ (prod_le_prod₀ (by intros; norm_num)
      (fun i hi => low i x (h i (ne_of_mem_erase hi)))) (prod_nonneg (by intros; norm_num)) (M.pos _ _ _).le
    change _ ≤ f k x _ / d k x
    rw [← mul_div_assoc, mul_one]
    exact div_le_div₀ (fp _ _ _).le (by unfold f; split; exact es; exact le_rfl)
      (dp _ _) (dhi _ _)
  have lo₀ : L ≤ M.joint w₀ := by
    have eq : L = ∏ _i : Fin n, (1/4 : ℝ) := by simp [L]
    rw [eq]
    exact prod_le_prod₀ (by intros; norm_num) (fun i _ => low i w₀ (h₀ i))
  have lo₃ : L ≤ M.joint w₃ := by
    have eq : L = ∏ _i : Fin n, (1/4 : ℝ) := by simp [L]
    rw [eq]
    exact prod_le_prod₀ (by intros; norm_num) (fun i _ => low i w₃ (h₃ i))
  have up (P : State n → ℝ) (S : Finset (Fin n)) (z : State n)
      (h : ∀ w, (∀ i ∈ S, w i = z i) → P w ≤ e) : marg P S z ≤ N * e := by
    rw [marg_eq_agree]
    calc
      _ ≤ ∑ _w ∈ agree S z, e := sum_le_sum fun w hw => h w (mem_agree.mp hw)
      _ ≤ ∑ _w : State n, e := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ep.le)
      _ = _ := by simp [N]

  obtain ⟨hty,ta,tb,hya,hyb,_⟩ := apart hr
  let z := w₂
  let u := Function.update z t (w₁ t)
  have hu : u ∈ off {t} z := by simp [off,u]; intros; exact Function.update_of_ne (by assumption) _ _
  have ut : u t = w₁ t := Function.update_self _ _ _
  have us (i) (hi : i ∈ R 2 ∪ R 3) : u i = w₁ i := by
    have ne : i ≠ t := ne_of_mem_of_not_mem hi (by simp [ta,tb])
    rw [show u i = z i from Function.update_of_ne ne _ _, show z i = w₁ i from agreeAB _ hi]
  have ua (i) (hi : i ∈ insert t (R 2)) : u i = w₁ i := by
    rcases mem_insert.mp hi with rfl | h
    · exact ut
    · exact us _ (mem_union_left _ h)
  have u₃ : M.effect t y z ≤ N * e := by
    apply up
    intro w hw
    unfold Model.doJoint
    split
    next hh =>
      exact upper w _ fun h => c₃ w (hh t (by simp))
        (hw y (by simp)) (fun i hi => h i (by simp [hi]))
    next => exact ep.le
  have lm (z : State n) (S : Finset (Fin n)) (w : State n) (h : ∀ i ∈ S, w i = z i) :
      M.joint w ≤ marg M.joint S z := by
    rw [marg_eq_agree]
    exact single_le_sum (fun w _ => (joint_pos M w).le) (mem_agree.mpr h)

  have bound (z : State n) (U W : Finset (Fin n)) (w : State n) (k : Fin n)
      (hw : ∀ i ∈ U ∪ W, w i = z i) (hk : ∀ i, i ≠ k → good i w (w i))
      (hc : good k w (w k) ∨ ∀ x, (∀ i ∈ W, x i = z i) → (∀ i, good i x (x i)) → False) :
      L / N ≤ cond M.joint U W z := by
    rw [cond,div_le_div_iff₀ hn (positive_margin M _ _)]
    rcases hc with h|h
    · have low' : L ≤ M.joint w := by
        rw [show L = ∏ _i : Fin n, (1/4 : ℝ) by simp [L]]
        refine prod_le_prod₀ (by intros; norm_num) fun i _ => low i w ?_
        by_cases e : i = k
        · exact e.symm ▸ h
        exact hk i e
      have hu : marg M.joint W z ≤ N := by
        rw [marg_eq_agree]
        calc
          _ ≤ ∑ _w ∈ agree W z, (1:ℝ) := sum_le_sum fun x _ =>
            prod_le_one₀ (fun i _ => (M.pos _ _ _).le) (fun i _ => hi i x)
          _ ≤ ∑ _w : State n, (1:ℝ) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; norm_num)
          _ = _ := by simp [N]
      exact mul_le_mul (low'.trans (lm z _ _ hw)) hu (positive_margin _ _ _).le (positive_margin _ _ _).le
    have hu := up M.joint W z fun x hx => upper x univ fun g => h x hx (fun i => g i (mem_univ _))
    calc
      _ ≤ L * (N * e) := mul_le_mul_of_nonneg_left hu hl.le
      _ = (e * L) * N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((lower w k hk).trans (lm z _ _ hw)) hn.le

  have l₁ : L / N ≤ cond M.joint (R 3) (insert t (R 2)) u := by
    refine bound u _ _ w₁ p ?_ h₁ (c₁.imp_right ?_)
    · intro i hi
      exact (mem_union.mp hi).elim (fun h => (us i (mem_union_right _ h)).symm) (fun h => (ua i h).symm)
    · exact fun h w hw => h w fun i hi => (hw i hi).trans (ua _ hi)
  have l₂ : L / N ≤ cond M.joint {y} (insert t (R 2 ∪ R 3)) z :=
    bound z _ _ w₂ q (fun _ _ => rfl) h₂ c₂
  have nm (v : State n) (S : Finset (Fin n)) : cond M.joint S ∅ v = marg M.joint S v := by
    rw [cond, union_empty, marg_empty, ← M.doJoint_empty v, M.sum_doJoint hG,div_one]
  have l₀ : L ≤ cond M.joint (R 2) ∅ z := by
    rw [nm]
    exact lo₀.trans (lm z _ _ fun i hi => (agreeA i hi).trans (agreeAB i (mem_union_left _ hi)).symm)
  have l₃ : L ≤ cond M.joint {t} ∅ u := by
    rw [nm]
    apply lo₃.trans (lm u _ _ ?_)
    simpa only [mem_singleton, forall_eq] using hT.trans ut.symm
  have hval := hv (fun _ => 4) M z
  simp only [eval_expr,expr,avg,pr,Model.doJoint_empty,hr.treatment,hr.outcome,singleton_union] at hval
  have nn (S H : Finset (Fin n)) (w : State n) : 0 ≤ cond M.joint S H w :=
    (div_pos (positive_margin _ _ _) (positive_margin _ _ _)).le
  have lo (v : State n) : 0 ≤ ∑ w ∈ off {t} v,
      cond M.joint (R 3) (insert t (R 2)) w * cond M.joint {t} ∅ w :=
    sum_nonneg fun _ _ => mul_nonneg (nn _ _ _) (nn _ _ _)
  have inner : L/N * L ≤ ∑ w ∈ off {t} z,
      cond M.joint (R 3) (insert t (R 2)) w * cond M.joint {t} ∅ w :=
    (mul_le_mul l₁ l₃ hl.le (nn _ _ _)).trans
      (single_le_sum (fun w _ => mul_nonneg (nn _ _ w) (nn _ _ w)) hu)
  have nl := (div_pos hl hn).le
  have bad : L * (L/N * (L/N * L)) ≤ N * e := by
    apply le_trans _ u₃
    rw [← hval]
    exact (mul_le_mul l₀ (mul_le_mul l₂ inner (mul_nonneg nl hl.le) (nn _ _ _))
      (mul_nonneg nl (mul_nonneg nl hl.le)) (nn _ _ _)).trans
        (single_le_sum (fun v _ => mul_nonneg (nn _ _ v) (mul_nonneg (nn _ _ v) (lo v)))
          (show z ∈ off (R 2 ∪ R 3) z by simp [off]))
  have last : L*L*L*L ≤ N*N*N*e := by
    calc
      _ = (L * (L/N * (L/N * L))) * (N*N) := by
        rw [show L * (L/N * (L/N * L)) * (N*N) = L * ((L/N * N) * ((L/N * N) * L)) by ring, div_mul_cancel₀ _ hn.ne']
        ring
      _ ≤ (N*e) * (N*N) := mul_le_mul_of_nonneg_right bad (mul_pos hn hn).le
      _ = _ := by ring
  exact (not_lt_of_ge last) small

private theorem sep_coloring {X Y Z : Finset (Fin n)} (P : Fin n → Prop)
    (hx : ∀ i ∈ X, P i) (hy : ∀ i ∈ Y, ¬ P i)
    (he : ∀ c ∈ ancestors G (X ∪ Y ∪ Z),
      ∀ i ∈ insert c (G c), i ∉ Z → ∀ j ∈ insert c (G c), j ∉ Z → (P i ↔ P j)) :
    DSep G X Y Z := by
  have step (A : Finset (Fin n)) (h : A = ancestors G (X ∪ Y ∪ Z))
      (i j : Fin n) (hi : i ∉ Z) (hj : j ∉ Z) (e : moralAdj G A i j) : P i ↔ P j := by
    subst A
    rcases e with ⟨iA,jA,hji|hij|⟨c,hc,hic,hjc⟩⟩
    · exact he i iA i (mem_insert_self _ _) hi j (mem_insert_of_mem hji) hj
    · exact he j jA i (mem_insert_of_mem hij) hi j (mem_insert_self _ _) hj
    · exact he c hc i (mem_insert_of_mem hic) hi j (mem_insert_of_mem hjc) hj
  have inv (U V : Finset (Fin n)) (h : U ∪ V = X ∪ Y)
      (k : ℕ) (i : Fin n)
      (hi : i ∈ (addNeighbours G (ancestors G (U ∪ V ∪ Z)) Z)^[k] (U \ Z)) :
      i ∉ Z ∧ ∃ u ∈ U, (P u ↔ P i) := by
    induction k generalizing i with
    | zero =>
      obtain ⟨hu,hz⟩ := mem_sdiff.mp hi
      exact ⟨hz, i, hu, Iff.rfl⟩
    | succ k ih =>
      simp only [Function.iterate_succ_apply', addNeighbours,mem_union,mem_filter,mem_univ,
        true_and] at hi
      rcases hi with hi | ⟨hz,j,hj,he⟩
      · exact ih i hi
      obtain ⟨hjz,u,hu,hp⟩ := ih j hj
      exact ⟨hz,u,hu,hp.trans (step _ (by rw [h]) j i hjz hz he)⟩
  constructor
  · apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨_,u,hu,hp⟩ := inv X Y rfl _ i hi
    exact hy i (mem_sdiff.mp hj).1 (hp.mp (hx u hu))
  · apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨_,u,hu,hp⟩ := inv Y X (union_comm _ _) _ i hi
    exact hy u hu (hp.mpr (hx i (mem_sdiff.mp hj).1))

private theorem reach_cut_last {Z : Finset (Fin n)} {u v : Fin n}
    (p : Reaches G u v) : Reaches (under G Z) u v ∨ u ∈ ancestors G Z := by
  rcases reach_under_or_through Z p with h | ⟨i,hi,hui,_⟩
  · exact Or.inl h
  · exact Or.inr (anc_iff_reaches.mpr ⟨i,hi,hui⟩)

private def ClosedOn (G : Graph (Fin n)) (A : Finset (Fin n)) (P : Fin n → Prop) :=
  ∀ c ∈ ancestors G A, ∀ i ∈ insert c (G c), i ∉ A →
    ∀ j ∈ insert c (G c), j ∉ A → (P i ↔ P j)

private theorem back_prop (G : Graph (Fin n)) (S : Finset (Fin n))
    (P : Fin n → Prop) (hs : ∀ i ∈ S, P i)
    (he : ∀ i, P i → ∀ j ∈ G i, P j) : ∀ i ∈ ancestors G S, P i := by
  intro i hi
  obtain ⟨k,hk,h⟩ := anc_iff_reaches.mp hi
  exact Relation.ReflTransGen.head_induction_on h (hs k hk) (fun e _ ih => he _ ih _ e)

-- The treatment component in the ancestors of t and B, avoiding B.
private def Linked (G : Graph (Fin n)) (t : Fin n) (B : Finset (Fin n)) (u : Fin n) :=
  ∀ P : Fin n → Prop, P t → (∀ c ∈ ancestors G (insert t B),
    ∀ i ∈ insert c (G c), i ∉ B → ∀ j ∈ insert c (G c), j ∉ B → (P i ↔ P j)) → P u

private theorem link_step {c i j : Fin n} (hc : c ∈ ancestors G (insert t B))
    (hi : i ∈ insert c (G c)) (ib : i ∉ B) (hj : j ∈ insert c (G c)) (jb : j ∉ B)
    (h : Linked G t B i) : Linked G t B j :=
  fun P ht he => (he c hc i hi ib j hj jb).mp (h P ht he)

private theorem link_self (G : Graph (Fin n)) (t : Fin n) (B : Finset (Fin n)) :
    Linked G t B t := fun _ ht _ => ht

-- Components of the moral graph on the ancestors of A and B, avoiding B.
-- We mark the components meeting A.
private def Active (G : Graph (Fin n)) (A B : Finset (Fin n)) (u : Fin n) :=
  ∀ P : Fin n → Prop, (∀ a ∈ A, P a) → (∀ c ∈ ancestors G (A ∪ B),
    ∀ i ∈ insert c (G c), i ∉ B → ∀ j ∈ insert c (G c), j ∉ B → (P i ↔ P j)) → P u

private theorem active_step {c i j : Fin n} (hc : c ∈ ancestors G (A ∪ B))
    (hi : i ∈ insert c (G c)) (ib : i ∉ B) (hj : j ∈ insert c (G c)) (jb : j ∉ B)
    (h : Active G A B i) : Active G A B j :=
  fun P ht he => (he c hc i hi ib j hj jb).mp (h P ht he)

private theorem active_of_mem {i : Fin n} (hi : i ∈ A) : Active G A B i :=
  fun _ h _ => h _ hi

private theorem sink_parent {b : Fin n} (hb : b ∈ B) (ht : t ∉ B)
    (hs : ∀ c ∈ ancestors G (insert t B), b ∉ G c)
    (h : ¬ DSep G {t} {b} (B \ {b})) :
    ∃ p ∈ G b, p ∉ B ∧ Linked G t B p := by
  classical
  have hu : {t} ∪ {b} ∪ (B \ {b}) = insert t B := by
    rw [union_assoc, ← insert_eq, ← insert_eq, ← erase_eq, insert_erase hb]
  by_contra hn
  apply h
  apply sep_coloring (fun i => i ∉ B ∧ Linked G t B i)
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact ⟨ht,link_self _ _ _⟩
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact fun hi => hi.1 hb
  · rw [hu]
    intro c hc i hi ib j hj jb
    have step (i j) (hi : i ∈ insert c (G c)) (hj : j ∈ insert c (G c))
        (jb : j ∉ B \ {b}) (ip : i ∉ B ∧ Linked G t B i) : j ∉ B ∧ Linked G t B j := by
      by_cases he : j = b
      · subst j
        rcases mem_insert.mp hj with rfl | hj
        · rcases mem_insert.mp hi with rfl | hi
          · exact (ip.1 hb).elim
          exact (hn ⟨_,hi,ip⟩).elim
        exact (hs _ hc hj).elim
      · have nb : j ∉ B := fun h => jb (mem_sdiff.mpr ⟨h,by simp [he]⟩)
        exact ⟨nb,link_step hc hi ip.1 hj nb ip.2⟩
    exact ⟨step i j hi hj jb,step j i hj hi ib⟩

-- A directed path through a summed node would require the same
-- unlikely entry both to match the evidence and to reach the outcome.
private theorem no_path (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) {b : Fin n}
    (hb' : b ∈ R 2 ∪ R 3) (pt : Reaches G t b) (pa : Reaches G b y) : False := by
  classical
  rcases pt.cases_head with rfl|⟨s,ts,sb⟩
  · obtain ⟨_,ta,tb,_⟩ := apart hr; simp [ta,tb] at hb'
  let w₀ : State n := fun i => if i = t then 0 else 1
  let w₁ : State n := fun _ => 1
  let good (i : Fin n) (x : State n) (v : Fin 4) :=
    v = 3 ∨ (v = w₀ i ∧ ∀ j ∈ G i, x j = w₀ j) ∨
      (i ≠ s ∧ v = 1 ∧ ∀ j ∈ G i, x j = 1)
  obtain ⟨r,h⟩ := hG
  have block (x : State n) (xt : x t = 1) (hg : ∀ i, i ≠ t → good i x (x i))
      {u} (p : Reaches G s u) (xu : x u = 1) : False := by
    induction p with
    | refl =>
      have ne : s ≠ t := fun e => lt_irrefl _ (e ▸ h s t ts : r t < r t)
      rcases hg s ne with hd|hd|hd
      · rw [xu] at hd; contradiction
      · have e := hd.2 _ ts; simp [xt,w₀] at e
      · exact hd.1 rfl
    | @tail i j p e ih =>
      have hi : r t < r i := (h s t ts).trans_le (rank_le_reaches h p)
      have hj := hi.trans (h j i e)
      apply ih
      rcases hg j (ne_of_apply_ne r (ne_of_gt hj)) with hd|hd|hd
      · rw [xu] at hd; contradiction
      · exact (hd.2 i e).trans (ite_eq_right (ne_of_apply_ne r (ne_of_gt hi)))
      · exact hd.2.2 _ e

  obtain ⟨ty,ta,tb,_⟩ := apart hr
  have ts' : t ∉ R 2 ∪ R 3 := by simp [ta,tb]
  have ok (i) : good i w₀ (w₀ i) := Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)
  refine rare_obstruction ⟨r,h⟩ hr hv good ?_ (fun _ _ => Or.inl rfl) w₀ w₀ w₁ w₀
    (fun _ _ => rfl) (fun i hi => (ite_eq_right (α := Fin 4)
      (ne_of_mem_of_not_mem hi ts')).symm) rfl ok ok t s
    (fun i _ => ok i) (fun i hi => Or.inr (Or.inr ⟨hi,rfl,fun _ _ => rfl⟩))
    (Or.inl (ok t)) (Or.inr ?_) ?_
  · intro i x x' h
    funext v
    have e (w : State n) : (∀ j ∈ G i, x j = w j) = (∀ j ∈ G i, x' j = w j) :=
      propext (forall₂_congr fun j hj => by rw [h j hj])
    unfold good
    rw [e, show (∀ j ∈ G i, x j = 1) = (∀ j ∈ G i, x' j = 1) from e w₁]
  · intro x hx hg
    exact block x (hx _ (mem_insert_self _ _)) (fun i _ => hg i) sb (hx _ (mem_insert_of_mem hb'))

  intro x hx hY hg
  exact block x hx hg (sb.trans pa) hY

-- Propagate a forced value back from the outcome, stopping at W.
private theorem conflict {W : Finset (Fin n)} (ht : t ∈ W) (hy : y ∉ W)
    {u : Fin n} (hu : u ∈ ancestors (under G W) {y})
    (x : State n) (xy : x y = 1)
    (step : ∀ i, i ∉ W → x i = 1 → i ≠ t →
      i ≠ u ∧ ∀ j ∈ G i, j ∉ W → x j = 1) : False := by
  have h : ∀ i ∈ ancestors (under G W) {y}, i ∉ W ∧ x i = 1 := by
    apply back_prop
    · intro i hi; obtain rfl := mem_singleton.mp hi; exact ⟨hy,xy⟩
    intro i hi j e
    obtain ⟨e,nj⟩ := mem_sdiff.mp e
    exact ⟨nj,(step _ hi.1 hi.2 (ne_of_mem_of_not_mem ht hi.1).symm).2 _ e nj⟩
  exact (step _ (h _ hu).1 (h _ hu).2 (ne_of_mem_of_not_mem ht (h _ hu).1).symm).1 rfl

-- At fixed treatment and covariate values the second assignment must
-- propagate through each unconditioned member of an ancestral family.
private theorem outer_test (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) {u : Fin n}
    (link : Linked G t (R 2 ∪ R 3) u)
    (hu : u ∈ ancestors (under G (insert t (R 2 ∪ R 3))) {y}) : False := by
  classical
  obtain ⟨ty,ta,tb,ya,yb,_⟩ := apart hr
  let S := R 2 ∪ R 3
  have nt : t ∉ S := by simp [S,ta,tb]
  have ny : y ∉ insert t S := by simp [S,ty.symm,ya,yb]
  let w : State n := fun i => if i ∈ S then 0 else 1
  let z : State n := fun _ => 0
  let good (i : Fin n) (x : State n) (v : Fin 4) :=
    v = 3 ∨ (v = 0 ∧ ∀ j ∈ G i, x j = 0) ∨
      (i ≠ u ∧ v = w i ∧ ∀ j ∈ G i, x j = w j)
  have ok (i) : good i z (z i) := Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)
  have force (x : State n) (i) (e : x i = 1) (h : good i x (x i)) :
      i ≠ u ∧ ∀ j ∈ G i, x j = w j := by
    rcases h with h | h | h
    · rw [e] at h; contradiction
    · rw [e] at h; exact (by decide : (1 : Fin 4) ≠ 0) h.1 |>.elim
    exact ⟨h.1,h.2.2⟩
  refine rare_obstruction hG hr hv good ?_ (fun _ _ => Or.inl rfl) z z w z
    (fun _ _ => rfl) (fun _ h => ite_eq_left h) rfl ok ok t u
    (fun i _ => ok i) (fun _ h => Or.inr (Or.inr ⟨h,rfl,fun _ _ => rfl⟩))
    (Or.inl (ok t)) (Or.inr ?_) ?_
  · intro i x x' h
    funext v
    have e (a : State n) : (∀ j ∈ G i, x j = a j) = (∀ j ∈ G i, x' j = a j) :=
      propext (forall₂_congr fun j hj => by rw [h j hj])
    unfold good
    rw [e w, show (∀ j ∈ G i, x j = 0) = (∀ j ∈ G i, x' j = 0) from e z]
  · intro x hx hg
    have nd : ∀ i ∈ ancestors G (insert t S), x i ≠ 3 := by
      apply back_prop
      · intro i hi; rw [hx _ hi]; unfold w; split <;> decide
      intro i hi j hj
      rcases hg i with d | d | d
      · exact (hi d).elim
      · rw [d.2 _ hj]; decide
      · rw [d.2.2 _ hj]; unfold w; split <;> decide
    apply (force x u (link (fun i => x i = 1) ((hx t (mem_insert_self _ _)).trans
      (ite_eq_right nt)) ?_) (hg u)).1 rfl
    intro c hc i hi ni j hj nj
    rcases hg c with d | d | d
    · exact (nd c hc d).elim
    · have all k (hk : k ∈ insert c (G c)) : x k = 0 :=
        (mem_insert.mp hk).elim (fun e => e.symm ▸ d.1) (d.2 k)
      rw [all _ hi,all _ hj]
    · have all k (hk : k ∈ insert c (G c)) : x k = w k :=
        (mem_insert.mp hk).elim (fun e => e.symm ▸ d.2.1) (d.2.2 k)
      rw [all _ hi,all _ hj]; unfold w; rw [ite_eq_right ni,ite_eq_right nj]
  · intro x _ xy hg
    apply conflict (mem_insert_self _ _) ny hu x
      (xy.trans (ite_eq_right (fun h => ny (mem_insert_of_mem h))))
    intro i _ hi ne
    have d := force x i hi (hg i ne)
    exact ⟨d.1,fun j hj nj => (d.2 _ hj).trans (ite_eq_right (fun h => nj (mem_insert_of_mem h)))⟩

-- For the inner treatment sum we can realize the two marginals
-- separately. In the conditioning event, the treatment component
-- excludes 0, and the components meeting A exclude 2.
private def Mark (G : Graph (Fin n)) (t : Fin n) (A : Finset (Fin n)) (u : Fin n) :=
  Linked G t A u ∧ Active G A {t} u

private theorem inner_test (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) {u : Fin n}
    (mark : Mark G t (R 2) u)
    (hu : u ∈ ancestors (under G (insert t (R 2))) {y}) : False := by
  classical
  obtain ⟨ty,ta,_,ya,_⟩ := apart hr
  let A := R 2
  let W := insert t A
  have ny : y ∉ W := by simp [W,A,ty.symm,ya]
  let a : State n := fun i => if i ∈ A then 1 else 0
  let b : State n := fun i => if i = t then 1 else 2
  let w : State n := fun _ => 1
  let fits (i : Fin n) (x : State n) (v : Fin 4) (z : State n) :=
    v = z i ∧ ∀ j ∈ G i, x j = z j
  let good (i : Fin n) (x : State n) (v : Fin 4) :=
    v = 3 ∨ fits i x v a ∨ fits i x v b ∨ (i ≠ u ∧ fits i x v w)
  have one i (h : i ≠ u) : good i w (w i) :=
    Or.inr (Or.inr (Or.inr ⟨h,rfl,fun _ _ => rfl⟩))
  have free : u ∉ W := by
    have f : ∀ i ∈ ancestors (under G W) {y}, i ∉ W := by
      apply back_prop
      · simpa using ny
      exact fun _ _ _ h => (mem_sdiff.mp h).2
    exact f u hu
  have force (x : State n) (i) (ni : i ∉ W) (e : x i = 1) (h : good i x (x i)) :
      i ≠ u ∧ ∀ j ∈ G i, x j = 1 := by
    have d : i ≠ t ∧ i ∉ A := not_or.mp (mt mem_insert.mpr ni)
    rcases h with h | h | h | h
    · rw [e] at h; contradiction
    · simp [fits,a,d.2,e] at h
    · simp [fits,b,d.1,e] at h
    exact ⟨h.1,h.2.2⟩
  have impossible (x : State n) (hx : ∀ i ∈ W, x i = w i)
      (hg : ∀ i, good i x (x i)) : False := by
    have nd : ∀ i ∈ ancestors G W, x i ≠ 3 := by
      apply back_prop
      · intro i hi; rw [hx _ hi]; exact (by decide : (1 : Fin 4) ≠ 3)
      intro i hi j hj
      rcases hg i with d | d | d | d
      · exact (hi d).elim
      · rw [d.2 _ hj]; unfold a; split <;> decide
      · rw [d.2 _ hj]; unfold b; split <;> decide
      · rw [d.2.2 _ hj]; exact (by decide : (1 : Fin 4) ≠ 3)
    have all (c) (z : State n) (h : fits c x (x c) z) (i) (hi : i ∈ insert c (G c)) :
        x i = z i := (mem_insert.mp hi).elim (fun e => e.symm ▸ h.1) (h.2 i)
    have nozero : x u ≠ 0 := by
      apply mark.1 (fun i => x i ≠ 0)
      · rw [hx _ (mem_insert_self _ _)]; decide
      intro c hc i hi ni j hj nj
      rcases hg c with d | d | d | d
      · exact (nd c hc d).elim
      · rw [all c a d _ hi,all c a d _ hj]; unfold a; rw [ite_eq_right ni,ite_eq_right nj]
      · rw [all c b d _ hi,all c b d _ hj]; unfold b; split_ifs <;> decide
      · rw [all c w d.2 _ hi,all c w d.2 _ hj]
    have notwo : x u ≠ 2 := by
      apply mark.2 (fun i => x i ≠ 2)
      · intro i hi; rw [hx _ (mem_insert_of_mem hi)]; decide
      intro c hc i hi ni j hj nj
      rw [union_comm,singleton_union] at hc
      simp only [mem_singleton] at ni nj
      rcases hg c with d | d | d | d
      · exact (nd c hc d).elim
      · rw [all c a d _ hi,all c a d _ hj]; unfold a; split_ifs <;> decide
      · rw [all c b d _ hi,all c b d _ hj]; unfold b; rw [ite_eq_right ni,ite_eq_right nj]
      · rw [all c w d.2 _ hi,all c w d.2 _ hj]
    have inW := mark.1 (fun i => i ∈ ancestors G W) (ancSelf _ _ (mem_insert_self _ _))
      (fun c hc i hi _ j hj _ => by
        have s : insert c (G c) ⊆ ancestors G W := insert_subset hc (paClosed _ _ hc)
        exact iff_of_true (s hi) (s hj))
    have nothree := nd u inW
    exact (force _ _ free (by omega) (hg u)).1 rfl
  refine rare_obstruction hG hr hv good ?_ (fun _ _ => Or.inl rfl) a w w b
    (fun _ h => ite_eq_left h) (fun _ _ => rfl) (ite_eq_left rfl)
    (fun _ => Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩))
    (fun _ => Or.inr (Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)))
    u u one one (Or.inr impossible) (Or.inr (fun x hx => impossible x
      (fun i hi => hx i (insert_subset_insert t subset_union_left hi)))) ?_
  · intro i x x' h
    funext v
    have e (z : State n) : fits i x v z = fits i x' v z := by
      unfold fits
      congr 1
      exact propext (forall₂_congr fun j hj => by rw [h j hj])
    simp only [good,e]
  · intro x _ xy hg
    exact conflict (mem_insert_self _ _) ny hu x xy (fun i ni hi ne =>
      ⟨(force _ _ ni hi (hg i ne)).1, fun j hj _ => (force _ _ ni hi (hg i ne)).2 j hj⟩)

-- A color constant across each family outside W stays constant
-- after adjoining the ancestors of y if it misses all paths to y
-- whose edges start outside W.
private def ClosedAt (G : Graph (Fin n)) (L W : Finset (Fin n)) (P : Fin n → Prop) :=
  ∀ c ∈ L, ∀ i ∈ insert c (G c), i ∉ W →
    ∀ j ∈ insert c (G c), j ∉ W → (P i ↔ P j)

variable {S W L Z X : Finset (Fin n)} {P : Fin n → Prop} {a : Fin n}

private theorem extend_color (hc : ClosedOn G W P)
    (h : ∀ i, P i → i ∈ ancestors (under G W) {y} → False) :
    ClosedAt G (ancestors G (insert y W)) W P ∧ ¬ P y := by
  refine ⟨?_,fun e => h _ e (ancSelf _ _ (mem_singleton_self _))⟩
  intro c ac i hi ni j hj nj
  by_cases aw : c ∈ ancestors G W
  · exact hc c aw i hi ni j hj nj
  have p : Reaches (under G W) c y := by
    obtain ⟨v,hv,q⟩ := anc_iff_reaches.mp ac
    rcases mem_insert.mp hv with rfl|hv
    · exact (reach_cut_last q).resolve_right aw
    exact (aw (anc_iff_reaches.mpr ⟨_,hv,q⟩)).elim
  have no (k) (hk : k ∈ insert c (G c)) (nk : k ∉ W) : ¬ P k := by
    intro e
    apply h k e
    apply (mem_ancestors_singleton_iff _ _ _).mpr
    rcases mem_insert.mp hk with rfl|hk
    · exact p
    exact p.head (mem_sdiff.mpr ⟨hk,nk⟩)
  exact iff_of_false (no i hi ni) (no j hj nj)

private theorem outer_color (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (es : S = R 2 ∪ R 3) :
    ClosedAt G (ancestors G (insert y (insert t S))) (insert t S) (Linked G t S) ∧
      ¬ Linked G t S y := by
  subst S
  refine extend_color ?_ (fun _ => outer_test hG hr hv)
  intro c hc i hi ni j hj nj
  have ei := fun p => ni (mem_insert_of_mem p)
  have ej := fun p => nj (mem_insert_of_mem p)
  exact ⟨link_step hc hi ei hj ej,link_step hc hj ej hi ei⟩

private theorem inner_color (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    ClosedAt G (ancestors G (insert y (insert t (R 2)))) (insert t (R 2)) (Mark G t (R 2)) ∧
      ¬ Mark G t (R 2) y := by
  refine extend_color ?_ (fun _ => inner_test hG hr hv)
  intro c hc i hi ni j hj nj
  have h (i j) (hi : i ∈ insert c (G c)) (ni : i ∉ insert t (R 2))
      (hj : j ∈ insert c (G c)) (nj : j ∉ insert t (R 2))
      (m : Mark G t (R 2) i) : Mark G t (R 2) j := by
    obtain ⟨it,ia⟩ := not_or.mp (mt mem_insert.mpr ni)
    obtain ⟨jt,ja⟩ := not_or.mp (mt mem_insert.mpr nj)
    have ac : c ∈ ancestors G (R 2 ∪ {t}) := by rw [union_comm,singleton_union]; exact hc
    exact ⟨link_step hc hi ia hj ja m.1,active_step ac hi (by simpa) hj (by simpa) m.2⟩
  exact ⟨h i j hi ni hj nj,h j i hj nj hi ni⟩

private theorem sub_under (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ h => (mem_sdiff.mp h).1

private theorem backdoor (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (es : S = R 2 ∪ R 3) :
    DSep (under G {t}) {t} {y} S := by
  obtain ⟨cl,ny⟩ := outer_color hG hr hv es
  apply sep_coloring (Linked G t S) (by simpa using link_self G t S) (by simpa using ny)
  intro c hc i hi ni j hj nj
  have sub := sub_under G {t}
  have a : c ∈ ancestors G (insert y (insert t S)) := by
    obtain ⟨v,hv',p⟩ := anc_iff_reaches.mp hc
    apply anc_iff_reaches.mpr
    exact ⟨v,by rw [union_assoc,singleton_union,singleton_union,insert_comm t y] at hv'; exact hv',reaches_sub sub p⟩
  have f : insert c (under G {t} c) ⊆ insert c (G c) := insert_subset_insert _ (sub c)
  by_cases e : c = t
  · subst c
    have ac := ancSelf G (insert t S) (mem_insert_self _ _)
    exact ⟨link_step ac (f hi) ni (f hj) nj,link_step ac (f hj) nj (f hi) ni⟩
  have aux k (hk : k ∈ insert c (under G {t} c)) (nk : k ∉ S) : k ∉ insert t S := by
    refine mt mem_insert.mp (not_or.mpr ⟨?_,nk⟩)
    rcases mem_insert.mp hk with rfl|p
    · exact e
    exact mt mem_singleton.mpr (mem_sdiff.mp p).2
  exact cl c a i (f hi) (aux i hi ni) j (f hj) (aux j hj nj)

-- Uncondition a sink whose unconditioned parents all have the same color.
private theorem sink_sep (cl : ClosedAt G L W P)
    (sub : ancestors G (X ∪ {a} ∪ Z) ⊆ L)
    (sink : ∀ c ∈ ancestors G (X ∪ {a} ∪ Z), a ∉ G c)
    (pa : ∀ i ∈ G a, i ∉ W → P i)
    (neg : ∀ i ∈ X, i ≠ a ∧ ¬ P i)
    (cond : ∀ i ∈ W, i ≠ a → i ∈ Z) : DSep G X {a} Z := by
  apply sep_coloring (fun i => ¬ (i = a ∨ P i))
    (fun i hi => not_or.mpr (neg i hi)) (by simp)
  intro c hc i hi ni j hj nj
  apply not_congr
  by_cases ca : c = a
  · subst c
    have yes k (hk : k ∈ insert a (G a)) (nk : k ∉ Z) : k = a ∨ P k := by
      by_cases e : k = a
      · exact Or.inl e
      exact Or.inr (pa k ((mem_insert.mp hk).resolve_left e) (fun m => nk (cond k m e)))
    exact iff_of_true (yes _ hi ni) (yes _ hj nj)
  have no k (hk : k ∈ insert c (G c)) (nk : k ∉ Z) : k ≠ a ∧ k ∉ W := by
    have e : k ≠ a := by
      rintro rfl
      exact (mem_insert.mp hk).elim (Ne.symm ca) (sink _ hc)
    exact ⟨e,fun m => nk (cond k m e)⟩
  obtain ⟨ei,ui⟩ := no i hi ni
  obtain ⟨ej,uj⟩ := no j hj nj
  simp only [ei,ej,false_or]
  exact cl _ (sub hc) _ hi ui _ hj uj

private theorem no_sink (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (es : S = R 2 ∪ R 3)
    (ha : a ∈ S) (dep : Both G t y S a)
    (sink : ∀ c ∈ ancestors G (insert y (insert t S)), a ∉ G c) : False := by
  obtain ⟨_,ta,tb,ya,yb,_⟩ := apart hr
  have nt : t ∉ S := by simp [es,ta,tb]
  have ny : y ∉ S := by simp [es,ya,yb]
  obtain ⟨cl,out⟩ := outer_color hG hr hv es
  obtain ⟨p,hp,np,lp⟩ := sink_parent ha nt
    (fun _ h => sink _ (anc_sub h (subset_insert _ _))) dep.1
  have eq : {y} ∪ {a} ∪ insert t (S \ {a}) = insert y (insert t S) := by
    rw [union_assoc,singleton_union,singleton_union,insert_comm a t,← erase_eq,insert_erase ha]
  apply dep.2
  apply sink_sep cl (by rw [eq]) (by rw [eq]; exact sink)
  · intro i hi ni
    exact link_step (ancSelf _ _ (mem_insert_of_mem ha)) (mem_insert_of_mem hp) np
      (mem_insert_of_mem hi) (fun h => ni (mem_insert_of_mem h)) lp
  · simpa using And.intro (ne_of_mem_of_not_mem ha ny).symm out
  · intro i hi ne
    exact mem_insert.mpr ((mem_insert.mp hi).imp_right fun h => mem_sdiff.mpr ⟨h,by simp [ne]⟩)

-- Select a last vertex among a forward-closed set of summed vertices.
private theorem last_vertex (hG : Acyclic G) (bad : Fin n → Prop)
    (fwd : ∀ i j, bad i → Reaches G i j → bad j)
    (nt : ∀ i ∈ S, bad i → Reaches G i t → False)
    (ny : ∀ i ∈ S, bad i → Reaches G i y → False)
    (ex : ∃ i ∈ S, bad i) :
    ∃ a ∈ S, bad a ∧ ∀ c ∈ ancestors G (insert y (insert t S)), a ∉ G c := by
  classical
  obtain ⟨r,le⟩ := hG
  obtain ⟨a,ha,hm⟩ := (S.filter bad).exists_max_image r (by
    obtain ⟨i,hi,h⟩ := ex
    exact ⟨i,mem_filter.mpr ⟨hi,h⟩⟩)
  obtain ⟨ha,ba⟩ := mem_filter.mp ha
  refine ⟨a,ha,ba,?_⟩
  intro c hc e
  obtain ⟨z,hz,q⟩ := anc_iff_reaches.mp hc
  have p : Reaches G a z := q.head e
  rcases mem_insert.mp hz with rfl|hz
  · exact ny a ha ba p
  rcases mem_insert.mp hz with rfl|hz
  · exact nt a ha ba p
  exact not_lt_of_ge (hm z (mem_filter.mpr ⟨hz,fwd a z ba p⟩))
    ((le c a e).trans_le (rank_le_reaches le q))

private theorem ancestry (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) (es : S = R 2 ∪ R 3) :
    ancestors G (insert y (insert t S)) ⊆ ancestors G (insert y (insert t (R 2))) := by
  let L := ancestors G (insert y (insert t (R 2)))
  have sub : S ⊆ L := by
    by_contra hn
    obtain ⟨a,ha,ba,sink⟩ := last_vertex (t := t) (y := y) (S := S) hG (fun i => i ∉ L)
      (fun _ _ h p e => h (anc_trans p e))
      (fun _ _ h p => h (anc_trans p (ancSelf _ _ (by simp))))
      (fun _ _ h p => h (anc_trans p (ancSelf _ _ (by simp))))
      (by exact not_subset.mp hn)
    have hb := (mem_union.mp (es ▸ ha : a ∈ R 2 ∪ R 3)).resolve_left
      (fun m => ba (ancSelf _ _ (mem_insert_of_mem (mem_insert_of_mem m))))
    exact no_sink hG hr hv es ha (by rw [es]; exact red.1 a hb) sink
  intro i hi
  obtain ⟨v,hv',p⟩ := anc_iff_reaches.mp hi
  apply anc_trans p
  rcases mem_insert.mp hv' with rfl|hv'
  · exact ancSelf _ _ (mem_insert_self _ _)
  rcases mem_insert.mp hv' with rfl|hv'
  · exact ancSelf _ _ (mem_insert_of_mem (mem_insert_self _ _))
  exact sub hv'

private theorem unmarked (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) {b : Fin n} (hb : b ∈ R 3) :
    ¬ Mark G t (R 2) b := by
  obtain ⟨_,_,tb,_,_,ab⟩ := apart hr
  obtain ⟨cl,ny⟩ := inner_color hG hr hv
  intro m
  apply (red.1 b hb).2
  apply sep_coloring (fun i => ¬ Mark G t (R 2) i) (by simpa using ny) (by simpa using m)
  intro c hc i hi ni j hj nj
  have bs : b ∈ R 2 ∪ R 3 := mem_union_right _ hb
  have eq : {y} ∪ {b} ∪ insert t ((R 2 ∪ R 3) \ {b}) = insert y (insert t (R 2 ∪ R 3)) := by
    rw [union_assoc,singleton_union,singleton_union,insert_comm b t,← erase_eq,insert_erase bs]
  rw [eq] at hc
  have sub : insert t (R 2) ⊆ insert t ((R 2 ∪ R 3) \ {b}) := by
    apply insert_subset_insert
    intro i hi
    exact mem_sdiff.mpr ⟨mem_union_left _ hi,mt mem_singleton.mp
      (ne_of_mem_of_not_mem hi (disjoint_right.mp ab hb))⟩
  exact not_congr (cl c (ancestry hG hr hv red rfl hc) i hi (mt (@sub i) ni) j hj (mt (@sub j) nj))

-- At a last summed vertex, failure of the B tests contradicts the
-- outer coloring. For A, use the inner coloring if the treatment
-- remains dependent on this vertex given the other members of A.
private theorem post_sink (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) (es : S = R 2 ∪ R 3)
    (ha : a ∈ S) (sink : ∀ c ∈ ancestors G (insert y (insert t S)), a ∉ G c) :
    False := by
  obtain ⟨_,ta,_,ya,_,ab⟩ := apart hr
  have no := no_sink hG hr hv es ha
  subst S
  rcases mem_union.mp ha with aa|ba
  case inr => exact no (red.1 a ba) sink
  have at' : a ≠ t := ne_of_mem_of_not_mem aa ta
  have ay : a ≠ y := ne_of_mem_of_not_mem aa ya
  have sub : insert t (R 2) ⊆ insert y (insert t (R 2 ∪ R 3)) :=
    (insert_subset_insert t subset_union_left).trans (subset_insert _ _)
  have dep : ¬ DSep G {t} {a} (R 2 \ {a}) := fun d => no (red.2.1 a aa d) sink
  obtain ⟨p,hp,np,lp⟩ := sink_parent aa ta (fun _ h => sink _ (anc_sub h sub)) dep
  obtain ⟨cl,ny⟩ := inner_color hG hr hv
  have pa (i) (hi : i ∈ G a) (ni : i ∉ insert t (R 2)) : Mark G t (R 2) i := by
    obtain ⟨it,ia⟩ := not_or.mp (mt mem_insert.mpr ni)
    exact ⟨link_step (ancSelf _ _ (mem_insert_of_mem aa)) (mem_insert_of_mem hp) np
      (mem_insert_of_mem hi) ia lp,
      active_step (ancSelf _ _ (mem_union_left _ aa)) (mem_insert_self _ _) (by simpa)
        (mem_insert_of_mem hi) (by simpa) (active_of_mem aa)⟩
  have sep (X Z : Finset (Fin n))
      (sub : X ∪ {a} ∪ Z ⊆ insert y (insert t (R 2 ∪ R 3)))
      (neg : ∀ i ∈ X, i ≠ a ∧ ¬ Mark G t (R 2) i)
      (cond : ∀ i ∈ insert t (R 2), i ≠ a → i ∈ Z) : DSep G X {a} Z :=
    sink_sep cl (fun _ h => ancestry hG hr hv red rfl (anc_sub h sub))
      (fun _ h => sink _ (anc_sub h sub)) pa neg cond
  apply red.2.2 a aa
  · apply sep
    · rw [union_assoc,singleton_union,insert_comm a t,← erase_eq,insert_erase aa,
        union_insert,union_comm (R 3)]
      exact subset_insert _ _
    · exact fun i hi => ⟨ne_of_mem_of_not_mem hi (disjoint_left.mp ab aa),unmarked hG hr hv red hi⟩
    · intro i hi ne
      exact mem_insert.mpr ((mem_insert.mp hi).imp_right fun h => mem_sdiff.mpr ⟨h,by simp [ne]⟩)
  · apply sep
    · rw [union_assoc,singleton_union,singleton_union,insert_comm a t,← erase_eq,insert_erase ha]
    · simpa using And.intro ay.symm ny
    · intro i hi ne
      exact mem_insert.mpr ((mem_insert.mp hi).imp_right fun h => mem_sdiff.mpr
        ⟨mem_union_left _ h,by simp [ne]⟩)

private theorem pre (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) :
    t ∉ ancestors G (R 2 ∪ R 3) := by
  intro h
  obtain ⟨_,ta,tb,_⟩ := apart hr
  obtain ⟨a,ha,_,sink⟩ := last_vertex (t := t) (y := y) (S := R 2 ∪ R 3) hG
    (Reaches G t) (fun _ _ p q => p.trans q)
    (fun i hi p q => reaches_asymm_of_ne hG p (ne_of_mem_of_not_mem hi (by simp [ta,tb])) q)
    (fun i hi => no_path hG hr hv hi) (anc_iff_reaches.mp h)
  exact post_sink hG hr hv red rfl ha sink

private theorem treatment_sink (hG : Acyclic G) (preT : t ∉ ancestors G S) :
    ∀ c ∈ ancestors G (insert t S), t ∉ G c := by
  intro c hc e
  obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp hc
  rcases mem_insert.mp hv with rfl|hv
  · exact mem_parent_no_reverse hG e p
  exact preT (anc_iff_reaches.mpr ⟨v,hv,p.head e⟩)

private theorem root_sep (hG : Acyclic G) (preT : t ∉ ancestors G S) :
    DSep (bar G {t}) {t} S ∅ := by
  have nt : t ∉ S := fun h => preT (ancSelf _ _ h)
  have sub : (bar G {t}).Sub G := by intro i; unfold bar; split <;> simp
  apply sep_coloring (fun i => i = t) (by simp)
    (fun _ hi => ne_of_mem_of_not_mem hi nt)
  intro c hc i hi _ j hj _
  by_cases ct : c = t
  · subst c
    simp [bar] at hi hj
    exact iff_of_true hi hj
  have ac : c ∈ ancestors G (insert t S) := by
    obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp hc
    exact anc_iff_reaches.mpr ⟨v,by simpa using hv,reaches_sub sub p⟩
  have no k (hk : k ∈ insert c (bar G {t} c)) : k ≠ t := by
    rintro rfl
    exact (mem_insert.mp hk).elim (Ne.symm ct) (fun e => treatment_sink hG preT _ ac (sub _ e))
  exact iff_of_false (no _ hi) (no _ hj)

-- If t and A are dependent, the treatment family meets a component
-- of A. With t a sink in the ancestors of the summed variables, this
-- would make every remaining b on the treatment side marked.
private theorem active_parent (hG : Acyclic G) (preT : t ∉ ancestors G A)
    (dep : ¬ DSep G {t} A ∅) : ∃ p ∈ G t, Active G A {t} p := by
  by_contra hn
  apply dep
  apply DSep.symm
  have cl : ClosedAt G (ancestors G (A ∪ {t})) {t} (fun i => ¬ Active G A {t} i) := by
    intro c hc i hi ni j hj nj
    exact not_congr ⟨active_step hc hi ni hj nj,active_step hc hj nj hi ni⟩
  apply sink_sep cl (by rw [union_empty]) (by rw [union_empty,union_comm,singleton_union]; exact treatment_sink hG preT)
  · exact fun i hi _ e => hn ⟨i,hi,e⟩
  · exact fun i hi => ⟨ne_of_mem_of_not_mem hi (fun h => preT (ancSelf _ _ h)),
      not_not.mpr (active_of_mem hi)⟩
  · intro i hi n; exact (n (mem_singleton.mp hi)).elim

private theorem empty_B (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) (dep : ¬ DSep G {t} (R 2) ∅) : R 3 = ∅ := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  have before := pre hG hr hv red
  obtain ⟨p,hp,ap⟩ := active_parent hG (fun h => before (anc_sub h subset_union_left)) dep
  have np : p ∉ ({t} : Finset _) := by
    intro h; obtain rfl := mem_singleton.mp h
    exact mem_parent_no_reverse hG hp .refl
  apply eq_empty_iff_forall_notMem.mpr
  intro b hb
  apply (red.1 b hb).1
  apply DSep.symm
  have bs := mem_union_right (R 2) hb
  have e : {b} ∪ {t} ∪ ((R 2 ∪ R 3) \ {b}) = insert t (R 2 ∪ R 3) := by
    rw [union_assoc,singleton_union,singleton_union,insert_comm b t,← erase_eq,insert_erase bs]
  apply sink_sep (inner_color hG hr hv).1
  · rw [e]
    exact fun _ h => ancestry hG hr hv red rfl (anc_sub h (subset_insert _ _))
  · rw [e]; exact treatment_sink hG before
  · intro i hi ni
    obtain ⟨it,ia⟩ := not_or.mp (mt mem_insert.mpr ni)
    exact ⟨link_step (ancSelf _ _ (mem_insert_self _ _)) (mem_insert_self _ _) ta
      (mem_insert_of_mem hi) ia (link_self _ _ _),
      active_step (ancSelf _ _ (mem_union_right _ (mem_singleton_self _)))
        (mem_insert_of_mem hp) np (mem_insert_of_mem hi) (by simpa) ap⟩
  · simpa using And.intro (ne_of_mem_of_not_mem hb tb) (unmarked hG hr hv red hb)
  · intro i hi ne
    have ia := (mem_insert.mp hi).resolve_left ne
    exact mem_sdiff.mpr ⟨mem_union_left _ ia,mt mem_singleton.mp
      (ne_of_mem_of_not_mem ia (disjoint_right.mp ab hb))⟩

private theorem reduced_case (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) : C.HoldsSets G R := by
  have d := backdoor hG hr hv rfl
  have p := root_sep hG (pre hG hr hv red)
  simp only [C,Crit.HoldsSets,Mut.graphSets,roleUnion,List.toFinset_cons,List.toFinset_nil,
    biUnion_insert,biUnion_empty,union_empty,hr.treatment,hr.outcome,under_empty,bar_empty]
  by_cases dep : DSep G {t} (R 2) ∅
  · exact Or.inr (Or.inr ⟨dep,p,d⟩)
  have e := empty_B hG hr hv red dep
  rw [e,union_empty] at p d
  exact Or.inl ⟨Or.inr ⟨p,d⟩,Or.inl (by rw [e]; exact (sepEmpty _ _ _).symm)⟩

end Obstacles

theorem necessary : Formula.SetNecessary F (C.pruned D) := by
  intro n G hG R t y hr hv
  exact reduce_necessary hG (fun _ h v r => reduced_case hG h v r) hr hv

end IdTheory.Discovered.Shape35

example : IdTheory.Formula.SetNecessary IdTheory.Discovered.Shape35.F (IdTheory.Crit.pruned IdTheory.Discovered.Shape35.C IdTheory.Discovered.Shape35.D) :=
  IdTheory.Discovered.Shape35.necessary

example : IdTheory.Formula.SetNecessaryMixed IdTheory.Discovered.Shape35.F (IdTheory.Crit.pruned IdTheory.Discovered.Shape35.C IdTheory.Discovered.Shape35.D) :=
  IdTheory.Formula.SetNecessary.mixed IdTheory.Discovered.Shape35.necessary

#print axioms IdTheory.Discovered.Shape35.necessary
