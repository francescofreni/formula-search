import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula

namespace IdTheory.Discovered.Shape38

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(y | b, t) (sum_{t} P(b | t) P(t | a))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 1 {0, 3}) (.sum {0} (.mul (.prob 3 {0}) (.prob 0 {2}))))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ (({Y} ⊥ {B} | {T} in G) ∨ ({B} ⊥ {T} | {} in G))) ∨ (({A} ⊥ {T} | {} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [1] [3] [0]) (.dsep ⟨[], []⟩ [3] [0] []))) (.and (.dsep ⟨[], []⟩ [2] [0] []) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))))

/-- When a variable `C` may be removed, from A: ({T} ⊥ {C} | {A} in G); from B: (({T} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {T, B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.dsep ⟨[], []⟩ [0] [4] [2]), (.or (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 3]))]
-- Set versions of the graph and summation lemmas, adapted from SetShape25.
section GraphLemmas

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
  {X Y Z : Finset ι}

omit [Fintype ι] [DecidableEq ι] in
private lemma iter_bound {f : Finset ι → Finset ι}
    (h : ∀ S, S ⊆ Y → f S ⊆ Y) (h₀ : X ⊆ Y) (n : ℕ) :
    f^[n] X ⊆ Y := by
  induction n with
  | zero => exact h₀
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact h _ ih

private lemma par_ext (G : Graph ι) (S : Finset ι) : S ⊆ addParents G S :=
  fun _ hi => mem_union_left _ hi

private lemma par_mem {S : Finset ι} {i j : ι} (hi : i ∈ S) (hj : j ∈ G i) :
    j ∈ addParents G S :=
  mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

-- Both ancestor closure and reachability in a moral graph stabilize
-- after at most one iteration per vertex.
omit [DecidableEq ι] in
private lemma iter_closed (f : Finset ι → Finset ι) (hf : ∀ R, R ⊆ f R) (X : Finset ι) :
    X ⊆ f^[Fintype.card ι] X ∧ f (f^[Fintype.card ι] X) = f^[Fintype.card ι] X := by
  constructor
  · induction Fintype.card ι with
    | zero => exact Subset.rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (hf _)
  have growth (n : ℕ) : let R := f^[n] X; f R = R ∨ n ≤ R.card := by
    induction n with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with he | hn
      · exact Or.inl (congrArg f he)
      by_cases he : f (f^[n] X) = f^[n] X
      · exact Or.inl (congrArg f he)
      exact Or.inr (Nat.lt_of_le_of_lt hn (card_lt_card
        ⟨hf _, fun hs => he (Subset.antisymm hs (hf _))⟩))
  rcases growth (Fintype.card ι) with h | h
  · exact h
  by_contra hn
  let L := f^[Fintype.card ι] X
  have lt := card_lt_card (show L ⊂ f L from
    ⟨hf _, fun hs => hn (Subset.antisymm hs (hf _))⟩)
  exact (Nat.not_lt_of_ge (card_le_univ _)) (Nat.lt_of_le_of_lt h lt)

private lemma anc_self (G : Graph ι) (X : Finset ι) : X ⊆ ancestors G X :=
  (iter_closed (addParents G) (par_ext G) X).1

private lemma anc_closed (G : Graph ι) (X : Finset ι) :
    ∀ i ∈ ancestors G X, G i ⊆ ancestors G X := by
  have fix : addParents G (ancestors G X) = ancestors G X :=
    (iter_closed (addParents G) (par_ext G) X).2
  intro i hi j hj
  exact fix ▸ (par_mem hi hj : j ∈ addParents G (ancestors G X))

-- The vertices in Z become roots. If a parent-closed set avoids Z,
-- its moral graph cannot connect to the new roots.
private lemma sep_root {U : Finset ι} (hX : X ⊆ U) (hd : Disjoint U Z)
    (hc : ∀ i ∈ U, G i ⊆ U) : DSep (bar G Z) X Z ∅ := by
  let K := bar G Z
  let E := ancestors K (X ∪ Z)
  have hp (i : ι) (hi : i ∈ U ∪ Z) : K i ⊆ U := by
    by_cases he : i ∈ Z
    · simp [K, bar, he]
    simpa [K, bar, he] using hc i ((mem_union.mp hi).resolve_right he)
  have ha : E ⊆ U ∪ Z := by
    apply iter_bound _ (union_subset_union hX Subset.rfl)
    intro S hs j hj
    rcases mem_union.mp hj with hj | hj
    · exact hs hj
    obtain ⟨_, i, hi, he⟩ := mem_filter.mp hj
    exact mem_union_left _ (hp i (hs hi) he)
  have adj (i j : ι) (h : moralAdj K E i j) : i ∈ U ∧ j ∈ U := by
    have he (u v : ι) (hu : u ∈ E) (hv : v ∈ K u) : u ∈ U ∧ v ∈ U := by
      refine ⟨(mem_union.mp (ha hu)).resolve_right ?_, hp u (ha hu) hv⟩
      intro huz
      simp [K, bar, huz] at hv
    rcases h with ⟨hi, hj, h | h | ⟨c, hca, hi', hj'⟩⟩
    · exact he i j hi h
    · exact (he j i hj h).symm
    · exact ⟨hp c (ha hca) hi', hp c (ha hca) hj'⟩
  simp only [DSep, DSepDir, union_empty, sdiff_empty]
  constructor
  · apply Finset.disjoint_of_subset_left _ hd
    apply iter_bound _ hX
    intro S hs j hj
    rcases mem_union.mp hj with hj | hj
    · exact hs hj
    obtain ⟨_, _, i, _, he⟩ := mem_filter.mp hj
    exact (adj i j he).2
  · rw [union_comm Z X]
    apply Finset.disjoint_of_subset_left _ (Finset.disjoint_of_subset_right hX hd.symm)
    apply iter_bound _ Subset.rfl
    intro S hs j hj
    rcases mem_union.mp hj with hj | hj
    · exact hs hj
    obtain ⟨_, _, i, hi, he⟩ := mem_filter.mp hj
    exact (disjoint_left.mp hd (adj i j he).1 (hs hi)).elim

end GraphLemmas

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

-- The weight on B obtained by drawing a fresh treatment given A.
private def avg (T A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off T x, pr M ∅ B T z * pr M ∅ T A z

private def expr (T Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, pr M ∅ A T z *
    (pr M ∅ Y (T ∪ B) z * avg M T A B z)

-- Swap the block W and the copy of the treatment, then marginalize W.
private lemma avg_marg (hwt : Disjoint W T) (hwa : Disjoint W A)
    (hwb : Disjoint W B) (x : ∀ j, V j) :
    ∑ z ∈ off W x, avg M T A (W ∪ B) z = avg M T A B x := by
  unfold avg
  rw [← sum_off_union hwt, union_comm W T, sum_off_union hwt.symm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← pr_marg M (disjoint_empty_right W) hwb hwt q, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [pr_const M (disjoint_empty_right W) hwt hwa hz]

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
  rw [pr_const M (disjoint_empty_right W) hwb hwt hu',
    pr_const M (disjoint_empty_right W) hwt hwa hu']

-- When T is independent of W given A, its copied law ignores W.
-- Only the outer conditional of A ∪ W remains to be marginalized.
include dc hG in
private lemma drop_A (hwt : Disjoint W T) (hwy : Disjoint W Y)
    (hwa : Disjoint W A) (hwb : Disjoint W B) (hta : Disjoint T A)
    (h : DSep G T W A) (x : ∀ j, V j) :
    expr M T Y (W ∪ A) B x = expr M T Y A B x := by
  have eq (z : ∀ j, V j) : avg M T (W ∪ A) B z = avg M T A B z := by
    simp only [avg, obs_drop M dc hG hwt.symm hta hwa h]
  unfold expr
  rw [union_assoc W A B, union_comm W (A ∪ B),
    sum_off_union (disjoint_union_right.mpr ⟨hwa,hwb⟩).symm]
  refine sum_congr rfl fun q _ => ?_
  rw [← pr_marg M (disjoint_empty_right W) hwa hwt q, sum_mul]
  refine sum_congr rfl fun z hz => ?_
  rw [eq, avg_const M hwt hwa hwb hz,
    pr_const M (disjoint_empty_right W) hwy (disjoint_union_right.mpr ⟨hwt,hwb⟩) hz]

-- For W in B, independence from T given the remaining B lets us
-- evaluate P(W | T,B) at the original treatment inside the mixture.
include dc hG in
private lemma avg_split (hwt : Disjoint W T) (hwb : Disjoint W B)
    (htb : Disjoint T B) (h : DSep G T W B) (x : ∀ j, V j) :
    avg M T A (W ∪ B) x = pr M ∅ W (T ∪ B) x * avg M T A B x := by
  have drop := obs_drop M dc hG hwt hwb htb h.symm
  unfold avg
  rw [mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [union_comm W B, ← pr_chain M ∅ B W, union_comm B T,
    drop z, drop x, pr_const M (disjoint_empty_right T) hwt.symm htb hz]
  ac_rfl

include dc hG in
private lemma drop_B (hwt : Disjoint W T) (hwy : Disjoint W Y)
    (hwa : Disjoint W A) (hwb : Disjoint W B)
    (htb : Disjoint T B) (hyt : Disjoint Y T) (hyb : Disjoint Y B)
    (h : DSep G T W B ∨ DSep G Y W (T ∪ B)) (x : ∀ j, V j) :
    expr M T Y A (W ∪ B) x = expr M T Y A B x := by
  have hk := disjoint_union_right.mpr ⟨hwt,hwb⟩
  unfold expr
  rw [union_left_comm A W B, union_comm W (A ∪ B), union_left_comm T W B,
    sum_off_union (disjoint_union_right.mpr ⟨hwa,hwb⟩).symm]
  refine sum_congr rfl fun q _ => ?_
  rcases h with h | h
  · -- Average the outcome over W using its original conditional.
    rw [pr_total M (disjoint_empty_right W) hwy hk q, sum_mul, mul_sum]
    refine sum_congr rfl fun z hz => ?_
    rw [avg_split M dc hG hwt hwb htb h,
      avg_const M hwt hwa hwb hz, pr_const M (disjoint_empty_right W) hwa hwt hz]
    ac_rfl
  · -- The outcome ignores W, so marginalize the mixture directly.
    rw [← avg_marg M hwt hwa hwb q, mul_sum, mul_sum]
    refine sum_congr rfl fun z hz => ?_
    rw [obs_drop M dc hG hwy.symm (disjoint_union_right.mpr ⟨hyt,hyb⟩) hk h,
      pr_const M (disjoint_empty_right W) hwy hk hz,
      pr_const M (disjoint_empty_right W) hwa hwt hz]

-- With B empty the mixture has total mass one, and the outer
-- conditional on A also sums to one.
private lemma empty_B (hta : Disjoint T A) (hya : Disjoint Y A) (x : ∀ j, V j) :
    expr M T Y A ∅ x = pr M ∅ Y T x := by
  have norm (z : ∀ j, V j) : avg M T A ∅ z = 1 := by
    simp only [avg, pr_empty, one_mul, pr_norm M (disjoint_empty_right _) hta]
  simp only [expr, union_empty, norm, mul_one]
  conv_rhs => rw [← one_mul (pr M ∅ Y T x), ← pr_norm M (disjoint_empty_right _) hta.symm x]
  rw [sum_mul]
  refine sum_congr rfl fun z hz => ?_
  rw [pr_const M (disjoint_empty_right _) hya.symm hta.symm hz]

-- With A empty the copied treatment has its marginal distribution.
-- The mixture then supplies exactly the adjustment weight P(B).
private lemma empty_A (htb : Disjoint T B) (x : ∀ j, V j) :
    expr M T Y ∅ B x =
      ∑ z ∈ off B x, pr M ∅ B ∅ z * pr M ∅ Y (T ∪ B) z := by
  have mix (z : ∀ j, V j) : avg M T ∅ B z = pr M ∅ B ∅ z := by
    rw [avg, pr_total M (disjoint_empty_right _) htb (disjoint_empty_right _) z]
    simp only [union_empty]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  simp only [expr, empty_union, pr_empty, one_mul, mix]
  exact sum_congr rfl fun _ _ => mul_comm _ _

-- Apply each removal lemma to a whole role in the corresponding base case.
include dc hG in
private lemma base_case (hyt : Disjoint Y T) (hta : Disjoint T A)
    (htb : Disjoint T B) (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hab : Disjoint A B)
    (hc : (DSep (under G T) T Y ∅ ∧ (DSep G Y B T ∨ DSep G B T ∅)) ∨
          (DSep G A T ∅ ∧ (¬ ∃ i ∈ T, i ∈ ancestors G B) ∧ DSep (under G T) T Y B))
    (x : ∀ j, V j) : expr M T Y A B x = pr M T Y ∅ x := by
  rcases hc with ⟨back, sep⟩ | ⟨hat, hna, back⟩
  · have e := drop_B M dc hG htb.symm hyb.symm hab.symm (disjoint_empty_right _)
      (disjoint_empty_right _) hyt (disjoint_empty_right _)
      (by rw [union_empty]; exact sep.elim Or.inr (fun h => Or.inl h.symm)) x
    rw [union_empty] at e
    rw [e, empty_B M hta hya,
      ← obs_do M dc hG hyt (disjoint_empty_right _) (disjoint_empty_right _) back.symm,
      union_empty]
  · have e := drop_A M dc hG hta.symm hya.symm (disjoint_empty_right _) hab
      (disjoint_empty_right _) hat.symm x
    rw [union_empty] at e
    have hd : Disjoint (ancestors G B) T :=
      disjoint_left.mpr fun i hi hit => hna ⟨i, hit, hi⟩
    have hb := sep_root (anc_self G B) hd (anc_closed G B)
    rw [e, empty_A M htb,
      pr_total M htb.symm hyb.symm (disjoint_empty_right _) x]
    refine sum_congr rfl fun z _ => ?_
    rw [union_empty, do_drop M dc hG htb.symm hb, obs_do M dc hG hyt hyb htb back.symm]

private lemma eval_expr (R : Fin 4 → Finset ι) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = expr M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion,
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
      (hs 0 2 (by decide)) hd x
    change {v} ∪ remove R 0 v 2 = R 2 at hu
    rw [hu] at e
    exact e
  · simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets,
      Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
      biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hd
    have e := drop_B M dc hG (hw 0) (hw 1) (hw 2) (hw 3)
      (hs 0 3 (by decide)) (hs 1 0 (by decide)) (hs 1 3 (by decide)) hd x
    change {v} ∪ remove R 1 v 3 = R 3 at hu
    rw [hu] at e
    exact e

end Bindings

theorem sufficient : Formula.SetSufficient F (C.pruned D) := by
  intro dc n G hG R t y hr hc card M x
  change Crit.Pruned C D G R at hc
  induction hc with
  | base R hc =>
    simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hc
    rw [eval_expr, M.effect_eq_cond hG, ← hr.treatment, ← hr.outcome]
    have d := hr.disjoint
    exact base_case M (dc n card) hG (d 1 0 (by decide)) (d 0 2 (by decide))
      (d 0 3 (by decide)) (d 1 2 (by decide)) (d 1 3 (by decide)) (d 2 3 (by decide)) hc x
  | step R i v hv hd _ ih =>
    rw [remove_eval M (dc n card) hG hr hv hd x]
    exact ih (remove_binding hr i v)

end IdTheory.Discovered.Shape38

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape38.F (IdTheory.Crit.pruned IdTheory.Discovered.Shape38.C IdTheory.Discovered.Shape38.D) :=
  IdTheory.Discovered.Shape38.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape38.F (IdTheory.Crit.pruned IdTheory.Discovered.Shape38.C IdTheory.Discovered.Shape38.D) :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape38.sufficient

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape38.F IdTheory.Discovered.Shape38.C.sets :=
  IdTheory.Formula.SetSufficient.of_pruned IdTheory.Discovered.Shape38.sufficient

#print axioms IdTheory.Discovered.Shape38.sufficient
