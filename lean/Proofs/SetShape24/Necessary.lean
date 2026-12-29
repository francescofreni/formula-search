import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetNecessity

namespace IdTheory.Discovered.Shape24

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(y | a, b, t) (sum_{t} P(b | a, t) P(t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 1 {0, 2, 3}) (.sum {0} (.mul (.prob 3 {0, 2}) (.prob 0 ∅))))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ (({B} ⊥ {T} | {A} in G) ∨ ({B} ⊥ {Y} | {T, A} in G))) ∨ (({T} ⊥ {Y} | {A, B} in G[under T]) ∧ ({T} ⊥ {B} | {} in G[bar A,T]) ∧ (({T} ⊥ {A} | {} in G) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G[under A]))))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [3] [0] [2]) (.dsep ⟨[], []⟩ [3] [1] [0, 2]))) (.and (.dsep ⟨[], [0]⟩ [0] [1] [2, 3]) (.and (.dsep ⟨[2, 0], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], [2]⟩ [2] [3] [0]))))))

/-- When a variable `C` may be removed, from A: (({B} ⊥ {C} | {T, A} in G) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))); from B: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2, 3])) (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])))), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to the effect: (({C} ⊥ {T} | {} in G) ∧ (¬(A ∈ An(C) in G) ∧ ¬(A ∈ An(T) in G)) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({B} ⊥ {A} | {T, C} in G[bar T; under A]) ∧ ({B} ⊥ {T} | {A, C} in G[bar A,T]) ∧ ({B} ⊥ {A} | {T, C} in G[under A]) ∧ ({Y} ⊥ {T} | {A, B, C} in G[under T])). -/
def W_1 : Crit 5 := (.and (.dsep ⟨[], []⟩ [4] [0] []) (.and (.and (.not (.anc ⟨[], []⟩ 2 4)) (.not (.anc ⟨[], []⟩ 2 0))) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], [2]⟩ [3] [2] [0, 4]) (.and (.dsep ⟨[2, 0], []⟩ [3] [0] [2, 4]) (.and (.dsep ⟨[], [2]⟩ [3] [2] [0, 4]) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3, 4])))))))

/-- Its criterion: true. -/
def C_1 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_1 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- A step to the effect: (({C} ⊥ {T} | {} in G) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({B} ⊥ {T} | {A, C} in G[bar T]) ∧ ({Y} ⊥ {T} | {A, B, C} in G[under T])). -/
def W_2 : Crit 5 := (.and (.dsep ⟨[], []⟩ [4] [0] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], []⟩ [3] [0] [2, 4]) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3, 4]))))

/-- Its criterion: true. -/
def C_2 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_2 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- A step to Σ_{a, b} P(a | t) P(y | a, b, t) [Σ_{t'} P(b | a, t') P(t')]: ({C} ⊥ {T} | {A} in G). -/
def W_3 : Crit 5 := (.dsep ⟨[], []⟩ [4] [0] [2])

/-- Its criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ (({B} ⊥ {T} | {A} in G) ∨ ({B} ⊥ {Y} | {T, A} in G))) ∨ (({T} ⊥ {Y} | {A, B} in G[under T]) ∧ ({T} ⊥ {B} | {} in G[bar A,T]) ∧ (({T} ⊥ {A} | {} in G) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G[under A]))))). -/
def C_3 : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [3] [0] [2]) (.dsep ⟨[], []⟩ [3] [1] [0, 2]))) (.and (.dsep ⟨[], [0]⟩ [0] [1] [2, 3]) (.and (.dsep ⟨[2, 0], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], [2]⟩ [2] [3] [0]))))))

/-- Its removals: (({B} ⊥ {C} | {T, A} in G) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))); (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_3 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2, 3])) (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])))), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to the effect: (({C} ⊥ {T} | {} in G) ∧ (¬(A ∈ An(C) in G) ∧ ¬(A ∈ An(T) in G)) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({B} ⊥ {A} | {T, C} in G[bar T; under A]) ∧ ({B} ⊥ {T} | {A, C} in G[bar A,T]) ∧ ({B} ⊥ {A} | {T, C} in G[under A]) ∧ ({Y} ⊥ {T} | {A, B, C} in G[under T])). -/
def W_3_1 : Crit 5 := (.and (.dsep ⟨[], []⟩ [4] [0] []) (.and (.and (.not (.anc ⟨[], []⟩ 2 4)) (.not (.anc ⟨[], []⟩ 2 0))) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], [2]⟩ [3] [2] [0, 4]) (.and (.dsep ⟨[2, 0], []⟩ [3] [0] [2, 4]) (.and (.dsep ⟨[], [2]⟩ [3] [2] [0, 4]) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3, 4])))))))

/-- Its criterion: true. -/
def C_3_1 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_3_1 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- A step to the effect: (({C} ⊥ {T} | {} in G) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({B} ⊥ {T} | {A, C} in G[bar T]) ∧ ({Y} ⊥ {T} | {A, B, C} in G[under T])). -/
def W_3_2 : Crit 5 := (.and (.dsep ⟨[], []⟩ [4] [0] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], []⟩ [3] [0] [2, 4]) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3, 4]))))

/-- Its criterion: true. -/
def C_3_2 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_3_2 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- After removals, the criterion or one of the steps holds. -/
def H_3 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_3.sets
    (GraphCond.or (GraphCond.via 0 W_3_1 ![[0], [1], [2], [3]] (C_3_1.pruned D_3_1))
    (GraphCond.via 0 W_3_2 ![[0], [1], [2], [3]] (C_3_2.pruned D_3_2)))) D_3

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.via 0 W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1))
    (GraphCond.or (GraphCond.via 0 W_2 ![[0], [1], [2], [3]] (C_2.pruned D_2))
    (GraphCond.via 0 W_3 ![[0], [1], [2], [3, 4]] H_3)))) D
/-!
## Necessity for Shape 24

Write S = A ∪ B. Induct on the total size of the blocks, using the
Markov property to preserve validity at every removal. At a terminal
binding each b in B is connected to t given S minus b, and to y given
t and S minus b. If B is empty then A is empty too.

The four-state construction adapts the witnesses of SetShape35.
The extra condition on the assignment for P(A | t) is that its
treatment value must agree with the one for P(y | t,A,B). We allow
the event t itself to be rare. Each of the three conditional factors
then has a uniform lower bound in the selected summand, whereas the
effect can be made smaller than that summand.

The resulting path exclusions give colorings of ancestral moral graphs.
The outer coloring rules out terminal B vertices outside An(t,A,y).
The inner coloring then separates B from components that meet both
t and A. Applying these facts to the children and parents of t yields
the separations of W_2 with the empty split.
-/

open SetTools
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

-- The removal identities from the set sufficiency proof only need the
-- observational Markov property, which holds for every model used here.
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
  {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (M : Model G V) {X S K W T Y A B : Finset ι}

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
  ∑ z ∈ off (A ∪ B) x, pr M ∅ A T z *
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

-- A common summation step for the two roles. If the added block W
-- contributes its conditional distribution given T,A,B, integrate it out.
private lemma integrate {A' B' : Finset ι}
    (hwt : Disjoint W T) (hwy : Disjoint W Y) (hwa : Disjoint W A) (hwb : Disjoint W B)
    (hu : A' ∪ B' = W ∪ (A ∪ B))
    (hw : ∀ z, pr M ∅ A' T z * avg M T A' B' z =
      pr M ∅ W (T ∪ (A ∪ B)) z * (pr M ∅ A T z * avg M T A B z))
    (x : ∀ j, V j) : expr M T Y A' B' x = expr M T Y A B x := by
  have hd := disjoint_union_right.mpr ⟨hwa, hwb⟩
  unfold expr
  rw [hu, union_comm W (A ∪ B), sum_off_union hd.symm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [pr_total M (disjoint_empty_right W) hwy (disjoint_union_right.mpr ⟨hwt, hd⟩) q,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [union_comm (A ∪ B) W, union_left_comm T W (A ∪ B),
    mul_left_comm (pr M ∅ A' T z), hw,
    pr_const M (disjoint_empty_right W) hwa hwt hz, avg_const M hwt hwa hwb hz]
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
    pr_const M (disjoint_empty_right W) hwa hwt hz]

include hG in
private lemma drop_B (hwt : Disjoint W T) (hwy : Disjoint W Y)
    (hwa : Disjoint W A) (hwb : Disjoint W B)
    (hta : Disjoint T A) (htb : Disjoint T B)
    (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (h : DSep G T W (A ∪ B) ∨ DSep G Y W (T ∪ (A ∪ B))) (x : ∀ j, V j) :
    expr M T Y A (W ∪ B) x = expr M T Y A B x := by
  rcases h with h | h
  · refine integrate M hwt hwy hwa hwb (union_left_comm A W B) ?_ x
    intro z
    have e : avg M T A (W ∪ B) z =
        pr M ∅ W (T ∪ (A ∪ B)) z * avg M T A B z := by
      unfold avg
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [union_comm W B, ← pr_chain M ∅ B W (T ∪ A),
        union_left_comm B T A, union_comm B A,
        stable M hG hwt (disjoint_union_right.mpr ⟨hwa, hwb⟩)
          (disjoint_union_right.mpr ⟨hta, htb⟩) h hq]
      ring
    rw [e, mul_left_comm]
  · exact drop_ignored M hG hwt hwy hwa hwb hyt hya hyb h x

-- Under independence from T given A, W has the same conditional
-- distribution at the treatment and at its copy. Move it from A to B.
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
  rw [e, union_comm W A, ← pr_chain M ∅ A W T, union_comm A T]
  ring

include hG in
private lemma drop_A (hwt : Disjoint W T) (hwy : Disjoint W Y)
    (hwa : Disjoint W A) (hwb : Disjoint W B)
    (hta : Disjoint T A) (htb : Disjoint T B)
    (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (h : DSep G B W (T ∪ A) ∨
       (DSep G T W A ∧ DSep G T W (A ∪ B)) ∨
       (DSep G T W A ∧ DSep G Y W (T ∪ (A ∪ B)))) (x : ∀ j, V j) :
    expr M T Y (W ∪ A) B x = expr M T Y A B x := by
  rcases h with h | ⟨h, h'⟩ | ⟨h, h'⟩
  · have hb := disjoint_union_right.mpr ⟨htb.symm, hab.symm⟩
    have hw := disjoint_union_right.mpr ⟨hwt, hwa⟩
    refine integrate M hwt hwy hwa hwb (union_assoc W A B) ?_ x
    intro z
    have e : avg M T (W ∪ A) B z = avg M T A B z := by
      unfold avg
      simp only [union_left_comm T W A, obs_drop M hG hwb.symm hb hw h]
    rw [e, union_comm W A, ← pr_chain M ∅ A W T, union_comm A T,
      ← obs_drop M hG hwb hw hb h.symm z, union_left_comm B T A, union_comm B A]
    ring
  · rw [move_to_B M hG hwt hwa hta h]
    exact drop_B M hG hwt hwy hwa hwb hta htb hyt hya hyb (Or.inl h') x
  · rw [move_to_B M hG hwt hwa hta h]
    exact drop_B M hG hwt hwy hwa hwb hta htb hyt hya hyb (Or.inr h') x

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
    DSep G (R 3) {v} (insert t (R 2 \ {v})) ∨
    (DSep G {t} {v} (R 2 \ {v}) ∧ DSep G {t} {v} ((R 2 \ {v}) ∪ R 3)) ∨
    (DSep G {t} {v} (R 2 \ {v}) ∧ DSep G {y} {v} (insert t ((R 2 \ {v}) ∪ R 3))) := by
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
  (B = ∅ → A = ∅)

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
      Reduced G t y (R 2) (R 3) → H n G R)
    (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    H n G R := by
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases rem : ∃ i : Fin 2, ∃ v ∈ R i.succ.succ,
        (D i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i,v,hin,hd⟩ := rem
      apply GraphCond.Pruned.step R i v hin hd
      refine ih _ ((size_remove i v hin).trans_eq hm) (remove_binding hr i v) ?_ rfl
      intro card M x
      rw [← remove_eval M hG hr hin hd, hv card M x]
    · refine base R hr hv ⟨?_,?_⟩
      · intro v h
        unfold Both
        rw [← eraseB (apart hr).2.2.2.2.2 h]
        exact not_or.mp (fun hh => rem ⟨1,v,h,(dropB_iff G hr v).mpr hh⟩)
      · intro eb
        apply eq_empty_iff_forall_notMem.mpr
        intro v h
        apply rem
        refine ⟨0,v,h,(dropA_iff G hr v).mpr (.inl ?_)⟩
        rw [eb]
        exact (sepEmpty _ _ _).symm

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
    (hT₀ : w₀ t = w₂ t)
    (h₃ : ∀ i, good i w₃ (w₃ i))
    (p q : Fin n)
    (h₀ : ∀ i, i ≠ q → good i w₀ (w₀ i))
    (c₀ : good q w₀ (w₀ q) ∨ ∀ x, x t = w₂ t → (∀ i, good i x (x i)) → False)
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
  let e := min 1 ((L*L*L*L) / (N*N*N*N) / 2)
  have ep : 0 < e := lt_min zero_lt_one (half_pos (div_pos
    (mul_pos (mul_pos (mul_pos hl hl) hl) hl) (mul_pos (mul_pos (mul_pos hn hn) hn) hn)))
  have es : e ≤ 1 := min_le_left _ _
  have small : N*N*N*N*e < L*L*L*L := by
    rw [mul_comm, ← lt_div_iff₀ (mul_pos (mul_pos (mul_pos hn hn) hn) hn)]
    exact (min_le_right _ _).trans_lt (half_lt_self (by
      exact div_pos (mul_pos (mul_pos (mul_pos hl hl) hl) hl) (mul_pos (mul_pos (mul_pos hn hn) hn) hn)))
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
  have l₀ : L/N ≤ cond M.joint (R 2) {t} z := by
    refine bound z _ _ w₀ q ?_ h₀ (c₀.imp_right ?_)
    · intro i hi
      rcases mem_union.mp hi with h|h
      · exact (agreeA i h).trans (agreeAB i (mem_union_left _ h)).symm
      · rw [mem_singleton.mp h]; exact hT₀
    · exact fun h w hw => h w (hw t (mem_singleton_self t))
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
  have bad : L/N * (L/N * (L/N * L)) ≤ N * e := by
    apply le_trans _ u₃
    rw [← hval]
    exact (mul_le_mul l₀ (mul_le_mul l₂ inner (mul_nonneg nl hl.le) (nn _ _ _))
      (mul_nonneg nl (mul_nonneg nl hl.le)) (nn _ _ _)).trans
        (single_le_sum (fun v _ => mul_nonneg (nn _ _ v) (mul_nonneg (nn _ _ v) (lo v)))
          (show z ∈ off (R 2 ∪ R 3) z by simp [off]))
  have last : L*L*L*L ≤ N*N*N*N*e := by
    calc
      _ = (L/N * (L/N * (L/N * L))) * (N*N*N) := by
        rw [show L/N * (L/N * (L/N * L)) * (N*N*N) =
          L * ((L/N * N) * ((L/N * N) * (L/N * N))) by ring, div_mul_cancel₀ _ hn.ne']
        ring
      _ ≤ (N*e) * (N*N*N) := mul_le_mul_of_nonneg_right bad (mul_pos (mul_pos hn hn) hn).le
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

-- For a child s of t outside An(t,A), a path from s through B
-- to y would force an unlikely entry both in the conditioning event
-- and in the interventional outcome. The assignment for P(A | t)
-- can freely use the default value on every descendant of s.
private theorem no_path (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) {b : Fin n}
    (hb' : b ∈ R 2 ∪ R 3) {s : Fin n} (ts : t ∈ G s)
    (ns : s ∉ ancestors G (insert t (R 2))) (sb : Reaches G s b)
    (pa : Reaches G b y) : False := by
  classical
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
  let a : State n := fun i => if Reaches G s i then 3 else 1
  have ag (i) (hi : i ∈ insert t (R 2)) : a i = 1 :=
    ite_eq_right (fun p => ns (anc_iff_reaches.mpr ⟨i,hi,p⟩))
  have ga (i) : good i a (a i) := by
    by_cases h : Reaches G s i
    · exact Or.inl (ite_eq_left h)
    exact Or.inr (Or.inr ⟨fun e => h (e ▸ Relation.ReflTransGen.refl),ite_eq_right h,
      fun j hj => ite_eq_right fun p => h (p.tail hj)⟩)
  refine rare_obstruction ⟨r,h⟩ hr hv good ?_ (fun _ _ => Or.inl rfl) a w₀ w₁ w₀
    (fun i hi => (ag i (mem_insert_of_mem hi)).trans
      (ite_eq_right (ne_of_mem_of_not_mem hi ta)).symm) (fun i hi => (ite_eq_right (α := Fin 4)
      (ne_of_mem_of_not_mem hi ts')).symm) rfl (ag t (mem_insert_self _ _)) ok t s
    (fun i _ => ga i) (Or.inl (ga s))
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

-- A common source reaching t outside S and y outside S and t
-- would force the same rare entry in the treatment and outcome events.
private theorem common_test (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) {u : Fin n}
    (p : Reaches (under G (R 2 ∪ R 3)) u t)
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
  have block (x : State n) (xt : x t = w t) (hg : ∀ i, good i x (x i)) : False := by
    have m : ∀ i ∈ ancestors (under G S) {t}, x i = 1 := by
      apply back_prop
      · simpa only [mem_singleton,forall_eq] using xt.trans (ite_eq_right nt)
      intro i h j e
      obtain ⟨ej,nj⟩ := mem_sdiff.mp e
      exact ((force x i h (hg i)).2 j ej).trans (ite_eq_right nj)
    exact (force x u (m _ ((mem_ancestors_singleton_iff _ _ _).mpr p)) (hg u)).1 rfl
  have one i (h : i ≠ u) : good i w (w i) :=
    Or.inr (Or.inr ⟨h,rfl,fun _ _ => rfl⟩)
  refine rare_obstruction hG hr hv good ?_ (fun _ _ => Or.inl rfl) w z w z
    (fun _ h => ite_eq_left (mem_union_left _ h)) (fun _ h => ite_eq_left h)
    rfl rfl ok t u one (Or.inr block) (fun i _ => ok i) one
    (Or.inl (ok t)) (Or.inr (fun x hx => block x (hx _ (mem_insert_self _ _)))) ?_
  · intro i x x' h
    funext v
    have e (a : State n) : (∀ j ∈ G i, x j = a j) = (∀ j ∈ G i, x' j = a j) :=
      propext (forall₂_congr fun j hj => by rw [h j hj])
    unfold good
    rw [e w, show (∀ j ∈ G i, x j = 0) = (∀ j ∈ G i, x' j = 0) from e z]
  · intro x _ xy hg
    apply conflict (mem_insert_self _ _) ny hu x
      (xy.trans (ite_eq_right (fun h => ny (mem_insert_of_mem h))))
    intro i _ hi ne
    have d := force x i hi (hg i ne)
    exact ⟨d.1,fun j hj nj => (d.2 _ hj).trans (ite_eq_right (fun h => nj (mem_insert_of_mem h)))⟩

private theorem free_ancestor {u : Fin n} (ny : y ∉ W)
    (hu : u ∈ ancestors (under G W) {y}) : u ∉ W := by
  have f : ∀ i ∈ ancestors (under G W) {y}, i ∉ W := by
    apply back_prop
    · simpa using ny
    exact fun _ _ _ h => (mem_sdiff.mp h).2
  exact f u hu

-- The outcome denominator fixes t and both summed blocks. The
-- treatment side excludes the all-zero assignment. The B side
-- excludes the assignment witnessing the outer weight P(A | t).
private theorem outer_test (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) {u : Fin n}
    (link : Linked G t (R 2 ∪ R 3) u)
    (act : Active G (R 3) (insert t (R 2)) u)
    (hu : u ∈ ancestors (under G (insert t (R 2 ∪ R 3))) {y}) : False := by
  classical
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  let S := R 2 ∪ R 3
  have nt : t ∉ S := by simp [S,ta,tb]
  have ny : y ∉ insert t S := by simp [S,ty.symm,ya,yb]
  have free := free_ancestor ny hu
  let a : State n := fun i => if i ∈ R 2 then 0 else if i = t then 1 else 2
  let w : State n := fun i => if i ∈ S then 0 else 1
  let z : State n := fun _ => 0
  let fits (i : Fin n) (x : State n) (v : Fin 4) (d : State n) :=
    v = d i ∧ ∀ j ∈ G i, x j = d j
  let good (i : Fin n) (x : State n) (v : Fin 4) :=
    v = 3 ∨ fits i x v a ∨ fits i x v z ∨ (i ≠ u ∧ fits i x v w)
  have ok (i) : good i z (z i) := Or.inr (Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩))
  have ga (i) : good i a (a i) := Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)
  have force (x : State n) (i) (ni : i ∉ insert t S) (e : x i = 1) (h : good i x (x i)) :
      i ≠ u ∧ ∀ j ∈ G i, x j = w j := by
    have it := ne_of_mem_of_not_mem (mem_insert_self t S) ni
    rcases h with h | h | h | h
    · rw [e] at h; contradiction
    · have d := h.1; rw [e] at d; unfold a at d; split_ifs at d <;> first | contradiction | exact (it (by symm; assumption)).elim
    · have d := h.1; rw [e] at d; exact (by decide : (1 : Fin 4) ≠ 0) d |>.elim
    exact ⟨h.1,h.2.2⟩
  refine rare_obstruction hG hr hv good ?_ (fun _ _ => Or.inl rfl) a z w z
    (fun _ h => ite_eq_left h) (fun _ h => ite_eq_left h) rfl (by simp [a,w,ta,nt])
    ok t u (fun i _ => ga i) (Or.inl (ga _)) (fun i _ => ok i)
    (fun i h => Or.inr (Or.inr (Or.inr ⟨h,rfl,fun _ _ => rfl⟩)))
    (Or.inl (ok _)) (Or.inr ?_) ?_
  · intro i x x' h
    funext v
    have e (d : State n) : fits i x v d = fits i x' v d := by
      unfold fits
      congr 1
      exact propext (forall₂_congr fun j hj => by rw [h j hj])
    simp only [good,e]
  · intro x hx hg
    have nd : ∀ i ∈ ancestors G (insert t S), x i ≠ 3 := by
      apply back_prop
      · intro i hi; rw [hx _ hi]; unfold w; split <;> decide
      intro i hi j hj
      rcases hg i with d | d | d | d
      · exact (hi d).elim
      · rw [d.2 _ hj]; unfold a; split_ifs <;> decide
      · rw [d.2 _ hj]; decide
      · rw [d.2.2 _ hj]; unfold w; split <;> decide
    have all (c) (d : State n) (h : fits c x (x c) d) (i) (hi : i ∈ insert c (G c)) :
        x i = d i := (mem_insert.mp hi).elim (fun e => e.symm ▸ h.1) (h.2 i)
    have nozero : x u ≠ 0 := by
      apply link (fun i => x i ≠ 0)
      · rw [hx _ (mem_insert_self _ _)]; simp [w,nt]
      intro c hc i hi ni j hj nj
      rcases hg c with d | d | d | d
      · exact (nd c hc d).elim
      · have nia : i ∉ R 2 := fun h => ni (mem_union_left _ h)
        have nja : j ∉ R 2 := fun h => nj (mem_union_left _ h)
        rw [all c a d _ hi,all c a d _ hj]; unfold a
        rw [ite_eq_right nia,ite_eq_right nja]; split_ifs <;> decide
      · rw [all c z d _ hi,all c z d _ hj]
      · rw [all c w d.2 _ hi,all c w d.2 _ hj]
        unfold w; rw [ite_eq_right ni,ite_eq_right nj]
    have notwo : x u ≠ 2 := by
      apply act (fun i => x i ≠ 2)
      · intro i hi
        rw [hx _ (mem_insert_of_mem (mem_union_right _ hi))]
        unfold w; split <;> decide
      intro c hc i hi ni j hj nj
      rw [union_insert,union_comm (R 3)] at hc
      rcases hg c with d | d | d | d
      · exact (nd c hc d).elim
      · obtain ⟨ei,ai⟩ := not_or.mp (mt mem_insert.mpr ni)
        obtain ⟨ej,aj⟩ := not_or.mp (mt mem_insert.mpr nj)
        rw [all c a d _ hi,all c a d _ hj]; simp [a,ai,aj,ei,ej]
      · rw [all c z d _ hi,all c z d _ hj]
      · rw [all c w d.2 _ hi,all c w d.2 _ hj]; unfold w; split_ifs <;> decide
    have inW := link (fun i => i ∈ ancestors G (insert t S)) (ancSelf _ _ (mem_insert_self _ _))
      (fun c hc i hi _ j hj _ => by
        have s : insert c (G c) ⊆ ancestors G (insert t S) := insert_subset hc (paClosed _ _ hc)
        exact iff_of_true (s hi) (s hj))
    have nothree := nd u inW
    exact (force x u free (by omega) (hg u)).1 rfl
  · intro x _ xy hg
    apply conflict (mem_insert_self _ _) ny hu x
      (xy.trans (ite_eq_right (fun h => ny (mem_insert_of_mem h))))
    intro i ni hi ne
    have d := force x i ni hi (hg i ne)
    exact ⟨d.1,fun j hj nj => (d.2 _ hj).trans (ite_eq_right (fun h => nj (mem_insert_of_mem h)))⟩

-- For the denominator at the copied treatment, the treatment
-- component excludes 0 and the components meeting A exclude 2.
-- For the denominator at the original treatment, the components
-- meeting B force 1 outside t and A.
private def Mark (G : Graph (Fin n)) (t : Fin n) (A : Finset (Fin n)) (u : Fin n) :=
  Linked G t A u ∧ Active G A {t} u

private theorem inner_test (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) {u : Fin n}
    (mark : Mark G t (R 2) u)
    (act : Active G (R 3) (insert t (R 2)) u)
    (hu : u ∈ ancestors (under G (insert t (R 2))) {y}) : False := by
  classical
  obtain ⟨ty,ta,tb,ya,_⟩ := apart hr
  let A := R 2
  let W := insert t A
  have ny : y ∉ W := by simp [W,A,ty.symm,ya]
  let a : State n := fun i => if i ∈ A then 1 else 0
  let b : State n := fun i => if i = t then 1 else 2
  let w : State n := fun _ => 1
  let v : State n := fun i => if i = t then 0 else 1
  let high (i : Fin n) (d : Fin 4) := d = 1 ∨ (i = t ∧ d = 0)
  let fits (i : Fin n) (x : State n) (v : Fin 4) (z : State n) :=
    v = z i ∧ ∀ j ∈ G i, x j = z j
  let good (i : Fin n) (x : State n) (v : Fin 4) :=
    v = 3 ∨ fits i x v a ∨ fits i x v b ∨
      (i ≠ u ∧ high i v ∧ ∀ j ∈ G i, high j (x j))
  have one i (h : i ≠ u) : good i w (w i) :=
    Or.inr (Or.inr (Or.inr ⟨h,Or.inl rfl,fun _ _ => Or.inl rfl⟩))
  have vh i : high i (v i) := by by_cases e : i = t <;> simp [v,high,e]
  have two i (h : i ≠ u) : good i v (v i) :=
    Or.inr (Or.inr (Or.inr ⟨h,vh _,fun _ _ => vh _⟩))
  have free := free_ancestor ny hu
  have force (x : State n) (i) (ni : i ∉ W) (e : x i = 1) (h : good i x (x i)) :
      i ≠ u ∧ ∀ j ∈ G i, high j (x j) := by
    have d : i ≠ t ∧ i ∉ A := not_or.mp (mt mem_insert.mpr ni)
    rcases h with h | h | h | h
    · rw [e] at h; contradiction
    · simp [fits,a,d.2,e] at h
    · simp [fits,b,d.1,e] at h
    exact ⟨h.1,h.2.2⟩
  have nd (x : State n) (hg : ∀ i, good i x (x i)) (U : Finset (Fin n))
      (hx : ∀ i ∈ U, x i ≠ 3) : ∀ i ∈ ancestors G U, x i ≠ 3 := by
    apply back_prop _ _ _ hx
    intro i hi j hj
    rcases hg i with d | d | d | d
    · exact (hi d).elim
    · rw [d.2 _ hj]; unfold a; split <;> decide
    · rw [d.2 _ hj]; unfold b; split <;> decide
    · rcases d.2.2 j hj with h|⟨_,h⟩ <;> rw [h] <;> decide
  have all (x : State n) (c) (z : State n) (h : fits c x (x c) z) (i)
      (hi : i ∈ insert c (G c)) : x i = z i :=
    (mem_insert.mp hi).elim (fun e => e.symm ▸ h.1) (h.2 i)
  have highAll (x : State n) (c) (h : high c (x c) ∧ ∀ j ∈ G c, high j (x j))
      (i) (hi : i ∈ insert c (G c)) : high i (x i) :=
    (mem_insert.mp hi).elim (fun e => e.symm ▸ h.1) (h.2 i)
  have impossible (x : State n) (hx : ∀ i ∈ W, x i = w i)
      (hg : ∀ i, good i x (x i)) : False := by
    have nd := nd x hg W (fun i hi => by rw [hx _ hi]; decide)
    have all := all x
    have full (c) (h : high c (x c) ∧ ∀ j ∈ G c, high j (x j))
        (i) (hi : i ∈ insert c (G c)) : x i = 1 := by
      rcases highAll x c h i hi with h|⟨rfl,_⟩
      · exact h
      exact hx _ (mem_insert_self _ _)
    have nozero : x u ≠ 0 := by
      apply mark.1 (fun i => x i ≠ 0)
      · rw [hx _ (mem_insert_self _ _)]; decide
      intro c hc i hi ni j hj nj
      rcases hg c with d | d | d | d
      · exact (nd c hc d).elim
      · rw [all c a d _ hi,all c a d _ hj]; unfold a; rw [ite_eq_right ni,ite_eq_right nj]
      · rw [all c b d _ hi,all c b d _ hj]; unfold b; split_ifs <;> decide
      · rw [full c d.2 _ hi,full c d.2 _ hj]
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
      · rw [full c d.2 _ hi,full c d.2 _ hj]
    have inW := mark.1 (fun i => i ∈ ancestors G W) (ancSelf _ _ (mem_insert_self _ _))
      (fun c hc i hi _ j hj _ => by
        have s : insert c (G c) ⊆ ancestors G W := insert_subset hc (paClosed _ _ hc)
        exact iff_of_true (s hi) (s hj))
    have nothree := nd u inW
    exact (force _ _ free (by omega) (hg u)).1 rfl
  have ga (i) : good i a (a i) := Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)
  have ts : t ∉ R 2 ∪ R 3 := by simp [ta,tb]
  refine rare_obstruction hG hr hv good ?_ (fun _ _ => Or.inl rfl) a w v b
    (fun _ h => ite_eq_left h) (fun _ h => ite_eq_right (ne_of_mem_of_not_mem h ts))
    (ite_eq_left rfl) (by simp [v,a,A,ta])
    (fun _ => Or.inr (Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)))
    u u (fun i _ => ga i) (Or.inl (ga u)) one two (Or.inr impossible) (Or.inr ?_) ?_
  · intro i x x' h
    funext v
    have e (z : State n) : fits i x v z = fits i x' v z := by
      unfold fits
      congr 1
      exact propext (forall₂_congr fun j hj => by rw [h j hj])
    have g : (∀ j ∈ G i, high j (x j)) = (∀ j ∈ G i, high j (x' j)) :=
      propext (forall₂_congr fun j hj => by rw [h j hj])
    simp only [good,e,g]
  · intro x hx hg
    have na := nd x hg (insert t (R 2 ∪ R 3)) (fun i hi => by
      rw [hx _ hi]; unfold v; split <;> decide)
    have m : x u = 1 := by
      apply act (fun i => x i = 1)
      · intro i hi
        rw [hx _ (mem_insert_of_mem (mem_union_right _ hi))]
        exact ite_eq_right (ne_of_mem_of_not_mem hi tb)
      intro c hc i hi ni j hj nj
      rw [union_insert,union_comm (R 3)] at hc
      obtain ⟨ei,ai⟩ := not_or.mp (mt mem_insert.mpr ni)
      obtain ⟨ej,aj⟩ := not_or.mp (mt mem_insert.mpr nj)
      rcases hg c with d | d | d | d
      · exact (na c hc d).elim
      · rw [all x c a d _ hi,all x c a d _ hj]; simp [a,A,ai,aj]
      · rw [all x c b d _ hi,all x c b d _ hj]; simp [b,ei,ej]
      · exact iff_of_true ((highAll x c d.2 i hi).resolve_right (fun h => ei h.1))
          ((highAll x c d.2 j hj).resolve_right (fun h => ej h.1))
    exact (force _ _ free m (hg u)).1 rfl
  · intro x _ xy hg
    apply conflict (mem_insert_self _ _) ny hu x (xy.trans (ite_eq_right ty.symm))
    intro i ni hi ne
    have d := force x i ni hi (hg i ne)
    exact ⟨d.1,fun j hj nj => (d.2 j hj).resolve_right (fun e => nj (mem_insert.mpr (.inl e.1)))⟩

-- Pairs of colors. For each assignment there is a different set
-- of fixed variables in whose complement the color propagates.
private def Outer (G : Graph (Fin n)) (t : Fin n) (A B : Finset (Fin n)) (i : Fin n) :=
  Linked G t (A ∪ B) i ∧ Active G B (insert t A) i

private def Inner (G : Graph (Fin n)) (t : Fin n) (A B : Finset (Fin n)) (i : Fin n) :=
  Mark G t A i ∧ Active G B (insert t A) i

private theorem active_cl (G : Graph (Fin n)) (A B : Finset (Fin n)) :
    ClosedAt G (ancestors G (A ∪ B)) B (Active G A B) :=
  fun _ hc _ hi ni _ hj nj => ⟨active_step hc hi ni hj nj,active_step hc hj nj hi ni⟩

private theorem linked_cl (G : Graph (Fin n)) (t : Fin n) (A : Finset (Fin n)) :
    ClosedAt G (ancestors G (insert t A)) A (Linked G t A) :=
  fun _ hc _ hi ni _ hj nj => ⟨link_step hc hi ni hj nj,link_step hc hj nj hi ni⟩

private theorem mark_cl (G : Graph (Fin n)) (t : Fin n) (A : Finset (Fin n)) :
    ClosedOn G (insert t A) (Mark G t A) := by
  intro c hc i hi ni j hj nj
  obtain ⟨it,ia⟩ := not_or.mp (mt mem_insert.mpr ni)
  obtain ⟨jt,ja⟩ := not_or.mp (mt mem_insert.mpr nj)
  have ac : c ∈ ancestors G (A ∪ {t}) := by rw [union_comm,singleton_union]; exact hc
  exact and_congr (linked_cl G t A c hc i hi ia j hj ja)
    (active_cl G A {t} c ac i hi (by simpa) j hj (by simpa))

private theorem b_cl (G : Graph (Fin n)) (t : Fin n) (A B : Finset (Fin n)) :
    ClosedAt G (ancestors G (insert t (A ∪ B))) (insert t A) (Active G B (insert t A)) := by
  have e := active_cl G B (insert t A)
  rw [union_insert,union_comm B] at e
  exact e

private theorem outer_color (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (es : S = R 2 ∪ R 3) :
    ClosedAt G (ancestors G (insert y (insert t S))) (insert t S) (Outer G t (R 2) (R 3)) ∧
      ¬ Outer G t (R 2) (R 3) y := by
  subst S
  refine extend_color ?_ (fun _ h => outer_test hG hr hv h.1 h.2)
  intro c hc i hi ni j hj nj
  have sub : insert t (R 2) ⊆ insert t (R 2 ∪ R 3) := insert_subset_insert _ subset_union_left
  exact and_congr (linked_cl G t _ c hc i hi (fun h => ni (mem_insert_of_mem h))
    j hj (fun h => nj (mem_insert_of_mem h)))
    (b_cl G t (R 2) (R 3) c hc i hi (mt (@sub i) ni) j hj (mt (@sub j) nj))

private theorem inner_color (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    ClosedAt G (ancestors G (insert y (insert t (R 2)))) (insert t (R 2))
      (Inner G t (R 2) (R 3)) ∧ ¬ Inner G t (R 2) (R 3) y := by
  refine extend_color ?_ (fun _ h => inner_test hG hr hv h.1 h.2)
  intro c hc i hi ni j hj nj
  exact and_congr (mark_cl G t _ c hc i hi ni j hj nj)
    (b_cl G t (R 2) (R 3) c (anc_sub hc (insert_subset_insert _ subset_union_left))
      i hi ni j hj nj)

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
    (ha : a ∈ S) (hb : a ∈ R 3) (dep : Both G t y S a)
    (sink : ∀ c ∈ ancestors G (insert y (insert t S)), a ∉ G c) : False := by
  obtain ⟨_,ta,tb,ya,yb,ab⟩ := apart hr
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
    subst S
    constructor
    · exact link_step (ancSelf _ _ (mem_insert_of_mem ha)) (mem_insert_of_mem hp) np
        (mem_insert_of_mem hi) (fun h => ni (mem_insert_of_mem h)) lp
    · have na : a ∉ insert t (R 2) := by
        simp [ne_of_mem_of_not_mem hb tb,disjoint_right.mp ab hb]
      have sub : insert t (R 2) ⊆ insert t (R 2 ∪ R 3) :=
        insert_subset_insert _ subset_union_left
      exact (b_cl G t (R 2) (R 3) a (ancSelf _ _ (mem_insert_of_mem ha)) a (mem_insert_self _ _) na
        i (mem_insert_of_mem hi) (mt (@sub i) ni)).mp (active_of_mem hb)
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
    exact no_sink hG hr hv es ha hb (by rw [es]; exact red.1 a hb) sink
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
  have im : Inner G t (R 2) (R 3) b := ⟨m,active_of_mem hb⟩
  apply sep_coloring (fun i => ¬ Inner G t (R 2) (R 3) i) (by simpa using ny) (by simpa using im)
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

private theorem anc_lift {J : Graph (Fin n)} (sub : J.Sub G) {i : Fin n}
    (hi : i ∈ ancestors J S) : i ∈ ancestors G S := by
  obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp hi
  exact anc_iff_reaches.mpr ⟨v,hv,reaches_sub sub p⟩

private theorem sub_under (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ h => (mem_sdiff.mp h).1

-- A directed path into a block, avoiding the conditioning variables,
-- lies in its active component.
private theorem active_anc (d : Disjoint A W) {i : Fin n}
    (hi : i ∈ ancestors (under G W) A) : Active G A W i := by
  have step : ∀ j ∈ ancestors (under G W) A,
      j ∈ ancestors G (A ∪ W) ∧ j ∉ W ∧ Active G A W j := by
    apply back_prop
    · intro j hj
      exact ⟨ancSelf _ _ (mem_union_left _ hj), disjoint_left.mp d hj,active_of_mem hj⟩
    intro k hk j e
    obtain ⟨ej,nj⟩ := mem_sdiff.mp e
    exact ⟨paClosed _ _ hk.1 ej,nj,active_step hk.1 (mem_insert_self _ _) hk.2.1
      (mem_insert_of_mem ej) nj hk.2.2⟩
  exact (step i hi).2.2

-- Every additional family in An(t,A,B) outside An(t,A) meets the
-- B component through an unconditioned path.
private theorem extra_family (hr : Binding R t y) {c : Fin n}
    (hc : c ∈ ancestors G (insert t (R 2 ∪ R 3)))
    (nc : c ∉ ancestors G (insert t (R 2))) :
    ∀ i ∈ insert c (G c), i ∉ insert t (R 2) → Active G (R 3) (insert t (R 2)) i := by
  obtain ⟨_,_,tb,_,_,ab⟩ := apart hr
  have nx : c ∉ insert t (R 2) := fun h => nc (ancSelf _ _ h)
  obtain ⟨b,hb,p⟩ := anc_iff_reaches.mp hc
  have hb' : b ∈ R 3 := by
    rcases mem_insert.mp hb with e|h
    · exact (nc (anc_iff_reaches.mpr ⟨_,mem_insert.mpr (.inl e),p⟩)).elim
    exact (mem_union.mp h).resolve_left fun e =>
      nc (anc_iff_reaches.mpr ⟨_,mem_insert_of_mem e,p⟩)
  have act : Active G (R 3) (insert t (R 2)) c :=
    active_anc (disjoint_insert_right.mpr ⟨tb,ab.symm⟩)
      (anc_iff_reaches.mpr ⟨b,hb',(reach_cut_last p).resolve_right nc⟩)
  intro i hi ni
  exact (b_cl G t (R 2) (R 3) c hc c (mem_insert_self _ _) nx i hi ni).mp act

private theorem marked_cl (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) :
    ClosedAt G (ancestors G (insert t (R 2 ∪ R 3))) (insert t (R 2)) (Mark G t (R 2)) := by
  intro c hc i hi ni j hj nj
  by_cases h : c ∈ ancestors G (insert t (R 2))
  · exact mark_cl _ _ _ c h i hi ni j hj nj
  have a := extra_family hr hc h
  have b := ancestry hG hr hv red rfl (anc_sub hc (subset_insert _ _))
  have e := (inner_color hG hr hv).1 c b i hi ni j hj nj
  exact ⟨fun m => (e.mp ⟨m,a i hi ni⟩).1,fun m => (e.mpr ⟨m,a j hj nj⟩).1⟩

-- Every child of t relevant to the two blocks must lead to A.
private theorem child_active (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) {c : Fin n}
    (hc : c ∈ ancestors G (insert t (R 2 ∪ R 3))) (tc : t ∈ G c) :
    c ∈ ancestors G (insert t (R 2)) ∧ Active G (R 2) {t} c := by
  have ct := mem_parent_no_reverse hG tc
  have ac : c ∈ ancestors G (insert t (R 2)) := by
    by_contra hn
    obtain ⟨b,hb,p⟩ := anc_iff_reaches.mp hc
    have bs := (mem_insert.mp hb).resolve_left (fun e => ct (e ▸ p))
    have h := ancestry hG hr hv red rfl (ancSelf _ _ (mem_insert_of_mem hb))
    obtain ⟨v,he,q⟩ := anc_iff_reaches.mp h
    rcases mem_insert.mp he with rfl|he
    · exact no_path hG hr hv bs tc hn p q
    exact hn (anc_iff_reaches.mpr ⟨v,he,p.trans q⟩)
  obtain ⟨v,hv',p⟩ := anc_iff_reaches.mp ac
  have va := (mem_insert.mp hv').resolve_left (fun e => ct (e ▸ p))
  exact ⟨ac,active_anc (disjoint_singleton_right.mpr (apart hr).2.1)
    (anc_iff_reaches.mpr ⟨v,va,reach_cut_out_of_no_reaches p ct⟩)⟩

-- If every retained parent of t is active, the marked components
-- separate t from B given A. This includes the graph with t randomized.
private theorem cut (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    {J : Graph (Fin n)} (sub : J.Sub G)
    (parents : ∀ i ∈ J t, Active G (R 2) {t} i)
    (xb : X ⊆ R 3) (az : R 2 ⊆ Z) (xz : X ∪ Z = R 2 ∪ R 3) : DSep J {t} X Z := by
  obtain ⟨_,ta,tb,_,_,_⟩ := apart hr
  apply sep_coloring (fun i => i = t ∨ Mark G t (R 2) i) (by simp)
    (fun i hi => not_or.mpr ⟨ne_of_mem_of_not_mem (xb hi) tb,unmarked hG hr hv red (xb hi)⟩)
  intro c hc i hi ni j hj nj
  rw [union_assoc,xz,singleton_union] at hc
  have ac := anc_lift sub hc
  have f : insert c (J c) ⊆ insert c (G c) := insert_subset_insert _ (sub c)
  by_cases e : t ∈ insert c (J c)
  · have yes (k) (hk : k ∈ insert c (J c)) (nk : k ∉ Z) :
        k = t ∨ Mark G t (R 2) k := by
      by_cases kt : k = t
      · exact Or.inl kt
      right
      have ka : k ∉ R 2 := fun h => nk (az h)
      rcases mem_insert.mp e with e|e
      · subst c
        exact ⟨link_step (ancSelf _ _ (mem_insert_self t (R 2))) (mem_insert_self _ _) ta
          (f hk) ka (link_self _ _ _),parents k ((mem_insert.mp hk).resolve_left kt)⟩
      obtain ⟨ca,act⟩ := child_active hG hr hv red ac (sub c e)
      have ct : c ≠ t := fun h => mem_parent_no_reverse hG (sub c e) (by rw [h])
      refine ⟨link_step ca (mem_insert_of_mem (sub c e)) ta (f hk) ka (link_self _ _ _),?_⟩
      rw [← singleton_union,union_comm] at ca
      exact active_step ca (mem_insert_self _ _) (by simpa) (f hk) (by simpa) act
    exact iff_of_true (yes _ hi ni) (yes _ hj nj)
  have free (k) (hk : k ∈ insert c (J c)) (nk : k ∉ Z) :
      k ≠ t ∧ k ∉ insert t (R 2) := by
    have kt := ne_of_mem_of_not_mem hk e
    exact ⟨kt,mt mem_insert.mp (not_or.mpr ⟨kt,fun h => nk (az h)⟩)⟩
  obtain ⟨it,fw⟩ := free _ hi ni
  obtain ⟨jt,gw⟩ := free _ hj nj
  simp only [it,jt,false_or]
  exact marked_cl hG hr hv red c ac i (f hi) fw j (f hj) gw

-- The parents are a clique in the moral graph. If one met the
-- A component then all would, and every b could be removed.
private theorem no_active_parent (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) :
    ∀ i ∈ G t, ¬ Active G (R 2) {t} i := by
  intro i hi ai
  obtain ⟨b,hb⟩ : (R 3).Nonempty := by
    by_contra he
    have e := red.2 (not_nonempty_iff_eq_empty.mp he)
    rw [e] at ai
    exact ai (fun _ => False) (by simp) (by intros; rfl)
  have nt (j) (hj : j ∈ G t) : j ∉ ({t} : Finset _) := by
    intro h
    have e := mem_singleton.mp h
    exact mem_parent_no_reverse hG hj (by rw [e])
  have all (j) (hj : j ∈ G t) : Active G (R 2) {t} j :=
    active_step (ancSelf _ _ (mem_union_right _ (mem_singleton_self t)))
      (mem_insert_of_mem hi) (nt i hi) (mem_insert_of_mem hj) (nt j hj) ai
  apply (red.1 b hb).1
  have bs := mem_union_right (R 2) hb
  refine cut hG hr hv red (fun _ => Subset.rfl) all (singleton_subset_iff.mpr hb) ?_ ?_
  · intro a ha
    exact mem_sdiff.mpr ⟨mem_union_left _ ha,mt mem_singleton.mp
      (ne_of_mem_of_not_mem ha (disjoint_right.mp (apart hr).2.2.2.2.2 hb))⟩
  · rw [singleton_union,← erase_eq,insert_erase bs]

private theorem sep_A (hr : Binding R t y)
    (np : ∀ i ∈ G t, ¬ Active G (R 2) {t} i) :
    DSep (under G {t}) {t} (R 2) ∅ := by
  apply sep_coloring (fun i => i = t ∨ ¬ Active G (R 2) {t} i) (by simp)
  · intro i hi
    exact not_or.mpr ⟨ne_of_mem_of_not_mem hi (apart hr).2.1,not_not.mpr (active_of_mem hi)⟩
  intro c hc i hi _ j hj _
  have sub := sub_under G {t}
  have ac := anc_lift sub hc
  rw [union_empty,union_comm] at ac
  have f : insert c (under G {t} c) ⊆ insert c (G c) := insert_subset_insert _ (sub c)
  by_cases ct : c = t
  · subst c
    have yes k (hk : k ∈ insert t (G t)) : k = t ∨ ¬ Active G (R 2) {t} k :=
      (mem_insert.mp hk).imp_right (np k)
    exact iff_of_true (yes _ (f hi)) (yes _ (f hj))
  have ne k (hk : k ∈ insert c (under G {t} c)) : k ≠ t := by
    rcases mem_insert.mp hk with rfl|e
    · exact ct
    exact mt mem_singleton.mpr (mem_sdiff.mp e).2
  simp only [ne i hi,ne j hj,false_or]
  exact not_congr (active_cl _ _ _ c ac i (f hi) (mt mem_singleton.mp (ne i hi))
    j (f hj) (mt mem_singleton.mp (ne j hj)))

private theorem to_t (hr : Binding R t y) {i : Fin n}
    (hi : i ∈ ancestors G (insert t (R 2 ∪ R 3)))
    (na : ¬ Active G (R 2) {t} i) (nb : ¬ Active G (R 3) (insert t (R 2)) i) :
    Reaches (under G (R 2 ∪ R 3)) i t := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  have noS (v) (h : v ∈ R 2 ∪ R 3) (p : Reaches (under G {t}) i v) : False := by
    have forbid (a) (ha : a ∈ R 2) (q : Reaches (under G {t}) i a) : False :=
      na (active_anc (disjoint_singleton_right.mpr ta) (anc_iff_reaches.mpr ⟨a,ha,q⟩))
    have vb := (mem_union.mp h).resolve_left (fun va => forbid _ va p)
    rcases reach_under_or_through (R 2) p with q|⟨a,ha,q,_⟩
    · have sub : (under (under G {t}) (R 2)).Sub (under G (insert t (R 2))) := by
        intro j k hk
        simpa only [under,mem_sdiff,mem_singleton,mem_insert,not_or,and_assoc] using hk
      exact nb (active_anc (disjoint_insert_right.mpr ⟨tb,ab.symm⟩)
        (anc_iff_reaches.mpr ⟨v,vb,reaches_sub sub q⟩))
    exact forbid _ ha q
  obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp (ancCut (Or.inl (mem_insert_self _ _)) hi)
  have vt := (mem_insert.mp hv).resolve_right (fun e => noS _ e p)
  subst v
  rcases reach_under_or_through (R 2 ∪ R 3) p with q|⟨a,ha,q,_⟩
  · exact reaches_sub (fun _ _ e => mem_sdiff.mpr
      ⟨(mem_sdiff.mp (mem_sdiff.mp e).1).1,(mem_sdiff.mp e).2⟩) q
  exact (noS _ ha q).elim

-- On the treatment side, keep components meeting B and components
-- missing A. Their paths to y are excluded by the two outer tests.
private def Back (G : Graph (Fin n)) (t : Fin n) (A B : Finset (Fin n)) (i : Fin n) :=
  i = t ∨ (Linked G t (A ∪ B) i ∧ (Active G B (insert t A) i ∨ ¬ Active G A {t} i))

private theorem back_cl (hr : Binding R t y) :
    ClosedOn G (insert t (R 2 ∪ R 3)) (Back G t (R 2) (R 3)) := by
  intro c hc i hi ni j hj nj
  obtain ⟨it,is'⟩ := not_or.mp (mt mem_insert.mpr ni)
  obtain ⟨jt,js⟩ := not_or.mp (mt mem_insert.mpr nj)
  have sub : insert t (R 2) ⊆ insert t (R 2 ∪ R 3) := insert_subset_insert _ subset_union_left
  have ai := mt (@sub i) ni
  have aj := mt (@sub j) nj
  simp only [Back,it,jt,false_or]
  apply and_congr (linked_cl G t _ c hc i hi is' j hj js)
  by_cases h : c ∈ ancestors G (insert t (R 2))
  · rw [← singleton_union,union_comm] at h
    exact or_congr (b_cl G t _ _ c hc i hi ai j hj aj)
      (not_congr (active_cl _ _ _ c h i hi (by simpa) j hj (by simpa)))
  have d := extra_family hr hc h
  exact iff_of_true (Or.inl (d i hi ai)) (Or.inl (d j hj aj))

private theorem back_color (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (es : S = R 2 ∪ R 3) :
    ClosedAt G (ancestors G (insert y (insert t S))) (insert t S) (Back G t (R 2) (R 3)) ∧
      ¬ Back G t (R 2) (R 3) y := by
  subst S
  obtain ⟨ty,_,_,ya,yb,_⟩ := apart hr
  apply extend_color (back_cl hr)
  intro i m hu
  have free := free_ancestor (by simp [ty.symm,ya,yb]) hu
  obtain ⟨link,h⟩ := m.resolve_left (fun e => free (mem_insert.mpr (.inl e)))
  have nb : ¬ Active G (R 3) (insert t (R 2)) i := fun a => outer_test hG hr hv link a hu
  have hi := link (fun j => j ∈ ancestors G (insert t (R 2 ∪ R 3)))
    (ancSelf _ _ (mem_insert_self _ _)) (fun c hc u u' _ v v' _ => by
      have s : insert c (G c) ⊆ ancestors G (insert t (R 2 ∪ R 3)) := insert_subset hc (paClosed _ _ hc)
      exact iff_of_true (s u') (s v'))
  exact common_test hG hr hv (to_t hr hi (h.resolve_left nb) nb) hu

private theorem backdoor (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (np : ∀ i ∈ G t, ¬ Active G (R 2) {t} i) (es : S = R 2 ∪ R 3) :
    DSep (under G {t}) {t} {y} S := by
  obtain ⟨cl,ny⟩ := back_color hG hr hv es
  apply sep_coloring (Back G t (R 2) (R 3)) (by simp [Back]) (by simpa using ny)
  intro c hc i hi ni j hj nj
  have sub := sub_under G {t}
  have a : c ∈ ancestors G (insert y (insert t S)) := by
    obtain ⟨v,hv',p⟩ := anc_iff_reaches.mp hc
    apply anc_iff_reaches.mpr
    exact ⟨v,by rw [union_assoc,singleton_union,singleton_union,insert_comm t y] at hv'; exact hv',reaches_sub sub p⟩
  have f : insert c (under G {t} c) ⊆ insert c (G c) := insert_subset_insert _ (sub c)
  by_cases e : c = t
  · subst c
    subst S
    obtain ⟨_,ta,tb,_⟩ := apart hr
    have nt : t ∉ R 2 ∪ R 3 := by simp [ta,tb]
    have ac := ancSelf G (insert t (R 2 ∪ R 3)) (mem_insert_self _ _)
    have yes k (hk : k ∈ insert t (G t)) (nk : k ∉ R 2 ∪ R 3) :
        Back G t (R 2) (R 3) k := by
      rcases mem_insert.mp hk with h|h
      · exact Or.inl h
      exact Or.inr ⟨link_step ac (mem_insert_self _ _) nt hk nk (link_self _ _ _),Or.inr (np k h)⟩
    exact iff_of_true (yes _ (f hi) ni) (yes _ (f hj) nj)
  have aux k (hk : k ∈ insert c (under G {t} c)) (nk : k ∉ S) : k ∉ insert t S := by
    refine mt mem_insert.mp (not_or.mpr ⟨?_,nk⟩)
    rcases mem_insert.mp hk with rfl|p
    · exact e
    exact mt mem_singleton.mpr (mem_sdiff.mp p).2
  exact cl c a i (f hi) (aux i hi ni) j (f hj) (aux j hj nj)

-- In fact step 2 with an empty split suffices on every reduced binding.
private theorem reduced_case (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) : H n G R := by
  have np := no_active_parent hG hr hv red
  have ha := sep_A hr np
  have hy := backdoor hG hr hv np rfl
  have sub : (bar G {t}).Sub G := by intro i; unfold bar; split <;> simp
  have hb : DSep (bar G {t}) {t} (R 3) (R 2) :=
    cut hG hr hv red sub (by simp [bar]) Subset.rfl Subset.rfl (union_comm _ _)
  apply GraphCond.Pruned.base
  refine Or.inr (Or.inr (Or.inl ⟨∅,empty_subset _,?_,Crit.Pruned.base _ trivial⟩))
  simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty]
  change DSep G ∅ (R 0) ∅ ∧ DSep (under G (R 0)) (R 2 \ ∅) (R 0) ∅ ∧
    DSep (bar G (R 0)) (R 3) (R 0) ((R 2 \ ∅) ∪ ∅) ∧
    DSep (under G (R 0)) (R 1) (R 0) ((R 2 \ ∅) ∪ (R 3 ∪ ∅))
  simp only [sdiff_empty,union_empty,hr.treatment,hr.outcome]
  exact ⟨(sepEmpty G {t} ∅).symm,ha.symm,hb.symm,hy.symm⟩

end Obstacles

theorem necessary : Formula.SetNecessary F H := by
  intro n G hG R t y hr hv
  exact reduce_necessary hG (fun _ h v r => reduced_case hG h v r) hr hv

end IdTheory.Discovered.Shape24

example : IdTheory.Formula.SetNecessary IdTheory.Discovered.Shape24.F IdTheory.Discovered.Shape24.H :=
  IdTheory.Discovered.Shape24.necessary

example : IdTheory.Formula.SetNecessaryMixed IdTheory.Discovered.Shape24.F IdTheory.Discovered.Shape24.H :=
  IdTheory.Formula.SetNecessary.mixed IdTheory.Discovered.Shape24.necessary

#print axioms IdTheory.Discovered.Shape24.necessary
