import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetPart
import IdTheory.SetNecessity

namespace IdTheory.Discovered.Shape25

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(y | b, t) (sum_{t} P(b | a, t) P(t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 1 {0, 3}) (.sum {0} (.mul (.prob 3 {0, 2}) (.prob 0 ∅))))))

/-- The criterion: (¬(B ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {} in G[under T])). -/
def C : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 3 3)) (.dsep ⟨[], [0]⟩ [0] [1] []))

/-- When a variable `C` may be removed, from A: (({B} ⊥ {C} | {T, A} in G) ∨ ({T} ⊥ {C} | {A} in G)); from B: (({Y} ⊥ {C} | {B, T} in G) ∨ (for some part D of A: (({C} ⊥ {A, T} | {B, D} in G) ∧ ({D} ⊥ {A} | {B, T} in G)) and B can be emptied one variable E at a time by (({E} ⊥ {T} | {A, B, D} in G) ∨ ({E} ⊥ {D} | {A, B, T} in G)))). -/
def D : Fin 2 → GraphCond 5 := ![(GraphCond.or (Crit.sets ((.dsep ⟨[], []⟩ [3] [4] [0, 2]) : Crit 5))
    (Crit.sets ((.dsep ⟨[], []⟩ [0] [4] [2]) : Crit 5))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[], []⟩ [1] [4] [3, 0]) : Crit 5))
    (GraphCond.someEmptied 0 (.and (.dsep ⟨[], []⟩ [4] [2, 0] [3, 5]) (.dsep ⟨[], []⟩ [5] [2] [3, 0])) 1 (.or (.dsep ⟨[], []⟩ [6] [0] [2, 3, 5]) (.dsep ⟨[], []⟩ [6] [5] [2, 3, 0]))))]

/-- A step to P(y | b, do(t)) averaged with the weights of the formula: ({T} ⊥ {Y} | {B} in G[under T]). -/
def W_1 : Crit 4 := (.dsep ⟨[], [0]⟩ [0] [1] [3])

/-- Its criterion: (¬(B ∈ An(B) in G) ∨ (({T} ⊥ {B} | {} in G[bar T]) ∧ (({A} ⊥ {T} | {} in G) ∨ ({A} ⊥ {B} | {T} in G)))). -/
def C_1 : Crit 4 := (.or (.not (.anc ⟨[], []⟩ 3 3)) (.and (.dsep ⟨[0], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [2] [3] [0]))))

/-- Its removals: (({B} ⊥ {C} | {T, A} in G) ∨ ({T} ⊥ {C} | {A} in G)); (({Y} ⊥ {C} | {B, T} in G[bar T]) ∨ (for some part D of A: (({C} ⊥ {A, T} | {B, D} in G) ∧ ({D} ⊥ {A} | {B, T} in G) ∧ ({C} ⊥ {T} | {B, D} in G[under T]) ∧ ({D} ⊥ {T} | {B} in G[under T])) and B can be emptied one variable E at a time by (({E} ⊥ {T} | {A, B, D} in G) ∨ ({E} ⊥ {D} | {A, B, T} in G)))). -/
def D_1 : Fin 2 → GraphCond 5 := ![(GraphCond.or (Crit.sets ((.dsep ⟨[], []⟩ [3] [4] [0, 2]) : Crit 5))
    (Crit.sets ((.dsep ⟨[], []⟩ [0] [4] [2]) : Crit 5))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[0], []⟩ [1] [4] [3, 0]) : Crit 5))
    (GraphCond.someEmptied 0 (.and (.dsep ⟨[], []⟩ [4] [2, 0] [3, 5]) (.and (.dsep ⟨[], []⟩ [5] [2] [3, 0]) (.and (.dsep ⟨[], [0]⟩ [4] [0] [3, 5]) (.dsep ⟨[], [0]⟩ [5] [0] [3])))) 1 (.or (.dsep ⟨[], []⟩ [6] [0] [2, 3, 5]) (.dsep ⟨[], []⟩ [6] [5] [2, 3, 0]))))]

/-- A step to the effect: (({C} ⊥ {T} | {} in G) ∧ (¬(A ∈ An(C) in G) ∧ ¬(A ∈ An(T) in G)) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({B} ⊥ {A} | {T, C} in G[bar T; under A]) ∧ ({B} ⊥ {T} | {A, C} in G[bar A,T]) ∧ ({B} ⊥ {A} | {T, C} in G[under A])). -/
def W_1_1 : Crit 5 := (.and (.dsep ⟨[], []⟩ [4] [0] []) (.and (.and (.not (.anc ⟨[], []⟩ 2 4)) (.not (.anc ⟨[], []⟩ 2 0))) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], [2]⟩ [3] [2] [0, 4]) (.and (.dsep ⟨[2, 0], []⟩ [3] [0] [2, 4]) (.dsep ⟨[], [2]⟩ [3] [2] [0, 4]))))))

/-- Its criterion: true. -/
def C_1_1 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_1_1 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- A step to the effect: (({C} ⊥ {T} | {} in G) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({B} ⊥ {T} | {A, C} in G[bar T])). -/
def W_1_2 : Crit 5 := (.and (.dsep ⟨[], []⟩ [4] [0] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.dsep ⟨[0], []⟩ [3] [0] [2, 4])))

/-- Its criterion: true. -/
def C_1_2 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_1_2 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- After removals, the criterion or one of the steps holds. -/
def H_1 : GraphCond 4 := GraphCond.PrunedBy
  (GraphCond.or C_1.sets
    (GraphCond.or (GraphCond.via 0 W_1_1 ![[0], [1], [2], [3]] (C_1_1.pruned D_1_1))
    (GraphCond.via 0 W_1_2 ![[0], [1], [2], [3]] (C_1_2.pruned D_1_2)))) D_1

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.PrunedBy
  (GraphCond.or C.sets
    (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] H_1)) D
/- This proof uses two consequences of validity at a binding with no
available removal. Tests of the outcome mechanism either recover the
intervention law of B or find a coordinate b with the stability identity
Stable3. If b reaches T, a binary signal gives the two separations of
W_1_2. Otherwise varying a child of T gives conditional independences
that construct a part of A for the second removal of b. -/

open SetTools

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

noncomputable section

section Probability

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  {G : Graph ι} (M : Model G V)
  {T Y A B W K S : Finset ι}

-- Assignment sums and the mixture over the internal treatment copy.
lemma sum_off_union (h : Disjoint A B) (x : ∀ j, V j)
    (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off (A ∪ B) x, f z = ∑ q ∈ off A x, ∑ z ∈ off B q, f z := by
  induction B using Finset.induction_on generalizing f with
  | empty => simp only [union_empty, off_empty, Finset.sum_singleton]
  | @insert i B hi ih =>
    obtain ⟨hiA, hab⟩ := disjoint_insert_right.mp h
    rw [union_insert, sum_off_insert (by simp [hi, hiA] : i ∉ A ∪ B), ih hab]
    simp only [sum_off_insert hi]

lemma off_agree {z x : ∀ j, V j} (hz : z ∈ off W x) (h : Disjoint W K) :
    ∀ i ∈ K, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i (disjoint_left.mp h.symm hi)

lemma sum_marg_union (P : (∀ j, V j) → ℝ) (h : Disjoint W K)
    (x : ∀ j, V j) :
    ∑ z ∈ off W x, marg P (W ∪ K) z = marg P K x := by
  induction W using Finset.induction_on with
  | empty => simp only [empty_union, off_empty, Finset.sum_singleton]
  | @insert i W hi ih =>
    obtain ⟨hiK, hw⟩ := disjoint_insert_left.mp h
    rw [insert_union, sum_off_insert hi]
    simp only [sum_marg_insert P (by simp [hi, hiK] : i ∉ W ∪ K)]
    exact ih hw

lemma cond_const (P : (∀ j, V j) → ℝ)
    (hs : Disjoint W S) (hk : Disjoint W K)
    {z x : ∀ j, V j} (hz : z ∈ off W x) :
    cond P S K z = cond P S K x :=
  cond_congr P S K (off_agree hz (disjoint_union_right.mpr ⟨hs, hk⟩))

lemma cond_marg (hs : Disjoint W S) (hk : Disjoint W K)
    (x : ∀ j, V j) :
    ∑ z ∈ off W x, cond M.joint (W ∪ S) K z = cond M.joint S K x := by
  unfold cond
  rw [union_assoc W S K, ← sum_marg_union M.joint
    (disjoint_union_right.mpr ⟨hs, hk⟩) x, Finset.sum_div]
  exact Finset.sum_congr rfl fun z hz => by
    rw [marg_congr _ K (off_agree hz hk)]

lemma cond_total_sets (hs : Disjoint W S) (hk : Disjoint W K)
    (x : ∀ j, V j) :
    cond M.joint S K x =
      ∑ z ∈ off W x, cond M.joint W K z * cond M.joint S (W ∪ K) z := by
  simp only [← condChain M, union_comm S W, cond_marg M hs hk]

lemma sum_cond_sets (hk : Disjoint W K) (x : ∀ j, V j) :
    ∑ z ∈ off W x, cond M.joint W K z = 1 := by
  have h := cond_marg M (disjoint_empty_right W) hk x
  simpa only [union_empty, cond, empty_union, div_self (massPos M _ _)] using h

def avg (P : (∀ j, V j) → ℝ) (T A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off T x, cond P B (T ∪ A) z * cond P T ∅ z

def value (P : (∀ j, V j) → ℝ) (T Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond P A T z *
    (cond P Y (T ∪ B) z * avg P T A B z)

lemma eval_value (R : Fin 4 → Finset ι) (P : (∀ j, V j) → ℝ)
    (x : ∀ j, V j) :
    (F.bindSets R).eval P x = value P (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, value, avg, off]

lemma avg_marg (hwt : Disjoint W T) (hwa : Disjoint W A)
    (hwb : Disjoint W B) (x : ∀ j, V j) :
    ∑ z ∈ off W x, avg M.joint T A (W ∪ B) z = avg M.joint T A B x := by
  unfold avg
  rw [← sum_off_union hwt, union_comm W T, sum_off_union hwt.symm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← cond_marg M hwb (disjoint_union_right.mpr ⟨hwt, hwa⟩) q,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun z hz => by
    rw [cond_const M.joint hwt (disjoint_empty_right W) hz]

lemma avg_const (P : (∀ j, V j) → ℝ)
    (hwt : Disjoint W T) (hwa : Disjoint W A) (hwb : Disjoint W B)
    {z x : ∀ j, V j} (hz : z ∈ off W x) :
    avg P T A B z = avg P T A B x := by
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
  rw [cond_const P hwb (disjoint_union_right.mpr ⟨hwt, hwa⟩) hu',
    cond_const P hwt (disjoint_empty_right W) hu']

-- Both rules for A preserve the value, even for a whole disjoint block.
lemma drop_A_ignored (hG : Acyclic G)
    (hwt : Disjoint W T) (hwy : Disjoint W Y)
    (hwa : Disjoint W A) (hwb : Disjoint W B)
    (h : DSep G B W (T ∪ A)) (x : ∀ j, V j) :
    value M.joint T Y (W ∪ A) B x = value M.joint T Y A B x := by
  have he (z : ∀ j, V j) : avg M.joint T (W ∪ A) B z = avg M.joint T A B z := by
    unfold avg
    simp only [union_left_comm T W A, markov hG M h]
  unfold value
  rw [union_assoc W A B, union_comm W (A ∪ B),
    sum_off_union (disjoint_union_right.mpr ⟨hwa, hwb⟩).symm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← cond_marg M hwa hwt q, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [he, cond_const M.joint hwy (disjoint_union_right.mpr ⟨hwt, hwb⟩) hz,
    avg_const M.joint hwt hwa hwb hz]

lemma drop_A_chain (hG : Acyclic G)
    (hwt : Disjoint W T) (hwy : Disjoint W Y)
    (hwa : Disjoint W A) (hwb : Disjoint W B) (hta : Disjoint T A)
    (h : DSep G T W A) (x : ∀ j, V j) :
    value M.joint T Y (W ∪ A) B x = value M.joint T Y A B x := by
  have he (z : ∀ j, V j) :
      cond M.joint (W ∪ A) T z * avg M.joint T (W ∪ A) B z =
        cond M.joint A T z *
          ∑ q ∈ off T z, cond M.joint W A q *
            (cond M.joint B (W ∪ (T ∪ A)) q * cond M.joint T ∅ q) := by
    rw [condChain M, union_comm A T, markov hG M h.symm, mul_assoc]
    congr 1
    unfold avg
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [union_left_comm T W A, cond_const M.joint hwt.symm hta hq]
  unfold value
  rw [union_assoc W A B, union_comm W (A ∪ B),
    sum_off_union (disjoint_union_right.mpr ⟨hwa, hwb⟩).symm]
  refine Finset.sum_congr rfl fun q _ => ?_
  have cy (z : ∀ j, V j) (hz : z ∈ off W q) :
      cond M.joint Y (T ∪ B) z = cond M.joint Y (T ∪ B) q :=
    cond_const M.joint hwy (disjoint_union_right.mpr ⟨hwt, hwb⟩) hz
  have ca (z : ∀ j, V j) (hz : z ∈ off W q) :
      cond M.joint A T z = cond M.joint A T q := cond_const M.joint hwa hwt hz
  simp_rw [show ∀ z, cond M.joint (W ∪ A) T z *
      (cond M.joint Y (T ∪ B) z * avg M.joint T (W ∪ A) B z) =
      cond M.joint Y (T ∪ B) z *
        (cond M.joint (W ∪ A) T z * avg M.joint T (W ∪ A) B z) by
      intro z; ring, he]
  have hc : (∑ z ∈ off W q, cond M.joint Y (T ∪ B) z *
      (cond M.joint A T z *
        ∑ u ∈ off T z, cond M.joint W A u *
          (cond M.joint B (W ∪ (T ∪ A)) u * cond M.joint T ∅ u))) =
      cond M.joint Y (T ∪ B) q * cond M.joint A T q *
        ∑ z ∈ off W q, ∑ u ∈ off T z, cond M.joint W A u *
          (cond M.joint B (W ∪ (T ∪ A)) u * cond M.joint T ∅ u) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z hz => by rw [cy z hz, ca z hz]; ring
  rw [hc, ← sum_off_union hwt, union_comm W T, sum_off_union hwt.symm]
  have ht (z : ∀ j, V j) :
      (∑ u ∈ off W z, cond M.joint W A u *
        (cond M.joint B (W ∪ (T ∪ A)) u * cond M.joint T ∅ u)) =
          cond M.joint B (T ∪ A) z * cond M.joint T ∅ z := by
    have ee (u : ∀ j, V j) (hu : u ∈ off W z) :
        cond M.joint W A u *
          (cond M.joint B (W ∪ (T ∪ A)) u * cond M.joint T ∅ u) =
        (cond M.joint W (T ∪ A) u * cond M.joint B (W ∪ (T ∪ A)) u) *
          cond M.joint T ∅ z := by
      rw [markov hG M h.symm,
        cond_const M.joint hwt (disjoint_empty_right W) hu]
      ring
    rw [Finset.sum_congr rfl ee, ← Finset.sum_mul,
      ← cond_total_sets M hwb (disjoint_union_right.mpr ⟨hwt, hwa⟩)]
  simp only [ht]
  unfold avg
  ring

lemma drop_A (hG : Acyclic G)
    (hwt : Disjoint W T) (hwy : Disjoint W Y)
    (hwa : Disjoint W A) (hwb : Disjoint W B) (hta : Disjoint T A)
    (h : DSep G B W (T ∪ A) ∨ DSep G T W A) (x : ∀ j, V j) :
    value M.joint T Y (W ∪ A) B x = value M.joint T Y A B x := by
  rcases h with h | h
  · exact drop_A_ignored M hG hwt hwy hwa hwb h x
  · exact drop_A_chain M hG hwt hwy hwa hwb hta h x

lemma drop_B_ignored (hG : Acyclic G)
    (hwt : Disjoint W T) (hwy : Disjoint W Y)
    (hwa : Disjoint W A) (hwb : Disjoint W B)
    (h : DSep G Y W (T ∪ B)) (x : ∀ j, V j) :
    value M.joint T Y A (W ∪ B) x = value M.joint T Y A B x := by
  unfold value
  rw [union_left_comm A W B, union_comm W (A ∪ B),
    sum_off_union (disjoint_union_right.mpr ⟨hwa, hwb⟩).symm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← avg_marg M hwt hwa hwb q, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [union_left_comm T W B, markov hG M h,
    cond_const M.joint hwy (disjoint_union_right.mpr ⟨hwt, hwb⟩) hz,
    cond_const M.joint hwa hwt hz]

lemma value_empty_B (_hG : Acyclic G) (hta : Disjoint T A)
    (hty : Disjoint A Y) (x : ∀ j, V j) :
    value M.joint T Y A ∅ x = cond M.joint Y T x := by
  have em (z : ∀ j, V j) : avg M.joint T A ∅ z = 1 := by
    unfold avg
    have he (u : ∀ j, V j) : cond M.joint ∅ (T ∪ A) u = 1 := by
      simp only [cond, empty_union, div_self (massPos M _ _)]
    simp only [he, one_mul]
    exact sum_cond_sets M (disjoint_empty_right T) z
  unfold value
  simp only [union_empty, em, mul_one]
  have he (z : ∀ j, V j) (hz : z ∈ off A x) :
      cond M.joint Y T z = cond M.joint Y T x :=
    cond_const M.joint hty hta.symm hz
  rw [Finset.sum_congr rfl (fun z hz => by rw [he z hz]), ← Finset.sum_mul,
    sum_cond_sets M hta.symm x, one_mul]

end Probability

end

section Bindings

variable {n : ℕ} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

lemma remove_binding (hr : Binding R t y) (i : Fin 2) (v : Fin n) :
    Binding (remove R i v) t y := by
  have sub (j : Fin 4) : remove R i v j ⊆ R j := by
    by_cases hj : j = i.succ.succ
    · subst j
      rw [remove, Function.update_self]
      exact sdiff_subset
    rw [remove, Function.update_of_ne hj]
  constructor
  · rw [remove, Function.update_of_ne
      ((show ∀ j : Fin 2, (0 : Fin 4) ≠ j.succ.succ by decide) i)]
    exact hr.treatment
  · rw [remove, Function.update_of_ne
      ((show ∀ j : Fin 2, (1 : Fin 4) ≠ j.succ.succ by decide) i)]
    exact hr.outcome
  · intro a b hab
    exact Finset.disjoint_of_subset_left (sub a)
      (Finset.disjoint_of_subset_right (sub b) (hr.disjoint a b hab))

lemma size_remove (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ) :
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

lemma isolated_disjoint (hr : Binding R t y) {i : Fin 2} {v : Fin n}
    (hv : v ∈ R i.succ.succ) (j : Fin 4) :
    Disjoint {v} (remove R i v j) := by
  by_cases hj : j = i.succ.succ
  · subst j
    rw [remove, Function.update_self]
    exact disjoint_sdiff
  rw [remove, Function.update_of_ne hj]
  exact Finset.disjoint_of_subset_left (singleton_subset_iff.mpr hv)
    (hr.disjoint _ _ (Ne.symm hj))

lemma removed_reconstruct {i : Fin 2} {v : Fin n} (hv : v ∈ R i.succ.succ) :
    {v} ∪ remove R i v i.succ.succ = R i.succ.succ := by
  rw [remove, Function.update_self, union_sdiff_of_subset (singleton_subset_iff.mpr hv)]

lemma remove_A_eval {G : Graph (Fin n)} {V : Fin n → Type}
    [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (M : Model G V) (hG : Acyclic G) (hr : Binding R t y)
    {v : Fin n} (hv : v ∈ R 2)
    (hd : D 0 n G (isolateRole R 0 v)) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x =
      (F.bindSets (remove R 0 v)).eval M.joint x := by
  have hw := isolated_disjoint hr (i := 0) hv
  have hs := (remove_binding hr 0 v).disjoint
  have hu := removed_reconstruct (R := R) (i := 0) hv
  simp only [D, Matrix.cons_val_zero, GraphCond.or, Crit.sets, Crit.HoldsSets,
    Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
    biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hd
  have e := drop_A M hG (hw 0) (hw 1) (hw 2) (hw 3)
    (hs 0 2 (by decide)) hd x
  change {v} ∪ remove R 0 v 2 = R 2 at hu
  rw [hu] at e
  rw [eval_value, eval_value]
  exact e

lemma remove_B_ignored_eval {G : Graph (Fin n)} {V : Fin n → Type}
    [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (M : Model G V) (hG : Acyclic G) (hr : Binding R t y)
    {v : Fin n} (hv : v ∈ R 3)
    (hd : DSep G (R 1) {v} (R 0 ∪ (R 3 \ {v}))) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x =
      (F.bindSets (remove R 1 v)).eval M.joint x := by
  have hw := isolated_disjoint hr (i := 1) hv
  have hu := removed_reconstruct (R := R) (i := 1) hv
  have hd' : DSep G (remove R 1 v 1) {v}
      (remove R 1 v 0 ∪ remove R 1 v 3) := hd
  have e := drop_B_ignored M hG (hw 0) (hw 1) (hw 2) (hw 3) hd' x
  change {v} ∪ remove R 1 v 3 = R 3 at hu
  rw [hu] at e
  rw [eval_value, eval_value]
  exact e

lemma treatment_ne_outcome (hr : Binding R t y) : t ≠ y := by
  have h := hr.disjoint 0 1 (by decide)
  simpa only [hr.treatment, hr.outcome, disjoint_singleton_left, mem_singleton] using h

lemma criterion_iff {G : Graph (Fin n)} (hr : Binding R t y) :
    C.HoldsSets G R ↔ R 3 = ∅ ∧ DSep (under G {t}) {t} {y} ∅ := by
  have he : (¬ ∃ i ∈ R 3, i ∈ ancestors G (R 3)) ↔ R 3 = ∅ := by
    constructor
    · intro h
      exact eq_empty_iff_forall_notMem.mpr fun i hi => h ⟨i, hi, ancSelf G _ hi⟩
    · rintro h
      simp only [h, notMem_empty, false_and, exists_false, not_false_eq_true]
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty, hr.treatment, hr.outcome, he]

lemma necessary_empty_B {G : Graph (Fin n)} (hG : Acyclic G)
    (hr : Binding R t y) (hb : R 3 = ∅)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) : H n G R := by
  apply GraphCond.PrunedBy.base
  left
  apply (criterion_iff hr).mpr
  refine ⟨hb, noObsBias hG (treatment_ne_outcome hr).symm ?_⟩
  intro M x
  rw [← hv (fun _ => 2) M x, eval_value, hb]
  have hta := hr.disjoint 0 2 (by decide)
  have hay := hr.disjoint 2 1 (by decide)
  rw [hr.treatment] at hta
  rw [hr.outcome] at hay
  simpa only [hr.treatment, hr.outcome] using
    (value_empty_B M hG hta hay x).symm

end Bindings

noncomputable section

section Rectangles

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

def splice (S : Finset ι) (u x : ∀ i, V i) : ∀ i, V i :=
  fun i => if i ∈ S then u i else x i

lemma splice_off (S : Finset ι) (u x : ∀ i, V i) : splice S u x ∈ off S x := by
  exact mem_filter.mpr ⟨mem_univ _, fun i hi => by simp [splice, hi]⟩

lemma splice_off_other {T S : Finset ι} {x q z : ∀ i, V i}
    (_hts : Disjoint T S) (hq : q ∈ off T x) (hz : z ∈ off S x) :
    splice T q z ∈ off S q := by
  refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
  by_cases hit : i ∈ T
  · simp [splice, hit]
  simp only [splice, hit, ↓reduceIte]
  rw [(mem_filter.mp hz).2 i hi, (mem_filter.mp hq).2 i hit]

/-- A multiplicative rectangle in the two independently varied blocks. -/
def Rectangle (f : (∀ i, V i) → ℝ) (T S : Finset ι) : Prop :=
  ∀ x q z, q ∈ off T x → z ∈ off S x →
    f (splice T q z) * f x = f z * f q

lemma rectangle_const (a : ℝ) (T S : Finset ι) :
    Rectangle (fun _ : ∀ i, V i => a) T S := by
  intro x q z hq hz
  rfl

lemma rectangle_mul {f g : (∀ i, V i) → ℝ} {T S : Finset ι}
    (hf : Rectangle f T S) (hg : Rectangle g T S) :
    Rectangle (fun x => f x * g x) T S := by
  intro x q z hq hz
  calc
    (f (splice T q z) * g (splice T q z)) * (f x * g x) =
        (f (splice T q z) * f x) * (g (splice T q z) * g x) := by ring
    _ = (f z * f q) * (g z * g q) := by rw [hf x q z hq hz, hg x q z hq hz]
    _ = (f z * g z) * (f q * g q) := by ring

lemma rectangle_ignores_left {f : (∀ i, V i) → ℝ} {T S : Finset ι}
    (h : ∀ x q, q ∈ off T x → f q = f x) : Rectangle f T S := by
  intro x q z hq hz
  rw [h z (splice T q z) (splice_off T q z), h x q hq]

lemma rectangle_ignores_right {f : (∀ i, V i) → ℝ} {T S : Finset ι}
    (hts : Disjoint T S) (h : ∀ x q, q ∈ off S x → f q = f x) :
    Rectangle f T S := by
  intro x q z hq hz
  rw [h q (splice T q z) (splice_off_other hts hq hz), h x z hz, mul_comm]

end Rectangles

section Emptying

def emptyRule : Crit 7 := .or
  (.dsep ⟨[], []⟩ [6] [0] [2, 3, 5])
  (.dsep ⟨[], []⟩ [6] [5] [2, 3, 0])

variable {n : ℕ} {G : Graph (Fin n)}
  {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

lemma remove_pairwise {k : ℕ} {R : Fin (k + 2) → Finset (Fin n)}
    (hr : ∀ i j, i ≠ j → Disjoint (R i) (R j)) (i : Fin k) (v : Fin n) :
    ∀ a b, a ≠ b → Disjoint (remove R i v a) (remove R i v b) := by
  have sub (j : Fin (k + 2)) : remove R i v j ⊆ R j := by
    by_cases hj : j = i.succ.succ
    · subst j
      rw [remove, Function.update_self]
      exact sdiff_subset
    rw [remove, Function.update_of_ne hj]
  intro a b hab
  exact (hr a b hab).mono (sub a) (sub b)

lemma emptied_rectangle (M : Model G V) (hG : Acyclic G)
    {R : Fin 6 → Finset (Fin n)}
    (hr : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (he : Emptied emptyRule 1 n G R) :
    Rectangle (fun z => cond M.joint (R 3) (R 0 ∪ (R 2 ∪ R 5)) z) (R 0) (R 5) := by
  induction he with
  | done R hb =>
    have hb' : R 3 = ∅ := hb
    simp only [hb']
    have hc (z : ∀ i, V i) : cond M.joint ∅ (R 0 ∪ (R 2 ∪ R 5)) z = 1 := by
      simp only [cond, empty_union, div_self (massPos M _ _)]
    simp only [hc]
    exact rectangle_const _ _ _
  | step R v hv hd he ih =>
    have hv' : v ∈ R 3 := hv
    have ih' := ih (remove_pairwise hr 1 v)
    have hv0 : Disjoint (R 0) {v} :=
      (hr 0 3 (by decide)).mono_right (singleton_subset_iff.mpr hv')
    have hv5 : Disjoint (R 5) {v} :=
      (hr 5 3 (by decide)).mono_right (singleton_subset_iff.mpr hv')
    have hd' : DSep G {v} (R 0) (R 2 ∪ ((R 3 \ {v}) ∪ R 5)) ∨
        DSep G {v} (R 5) (R 2 ∪ ((R 3 \ {v}) ∪ R 0)) := by
      simp only [emptyRule, Crit.HoldsSets, Mut.graphSets, roleUnion,
        List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
        union_empty, bar_empty, under_empty] at hd
      exact hd
    have ha : Rectangle
        (fun z => cond M.joint {v} ((R 3 \ {v}) ∪ (R 0 ∪ (R 2 ∪ R 5))) z)
        (R 0) (R 5) := by
      rcases hd' with hd' | hd'
      · apply rectangle_ignores_left
        intro x q hq
        have hc (z : ∀ i, V i) :
            cond M.joint {v} ((R 3 \ {v}) ∪ (R 0 ∪ (R 2 ∪ R 5))) z =
              cond M.joint {v} (R 2 ∪ ((R 3 \ {v}) ∪ R 5)) z := by
          convert markov hG M hd' z using 1; congr 1; ext i; simp; tauto
        rw [hc, hc]
        exact cond_const M.joint hv0
          (disjoint_union_right.mpr ⟨hr 0 2 (by decide),
            disjoint_union_right.mpr ⟨(hr 0 3 (by decide)).mono_right sdiff_subset,
              hr 0 5 (by decide)⟩⟩) hq
      · apply rectangle_ignores_right (hr 0 5 (by decide))
        intro x q hq
        have hc (z : ∀ i, V i) :
            cond M.joint {v} ((R 3 \ {v}) ∪ (R 0 ∪ (R 2 ∪ R 5))) z =
              cond M.joint {v} (R 2 ∪ ((R 3 \ {v}) ∪ R 0)) z := by
          convert markov hG M hd' z using 1; congr 1; ext i; simp; tauto
        rw [hc, hc]
        exact cond_const M.joint hv5
          (disjoint_union_right.mpr ⟨hr 5 2 (by decide),
            disjoint_union_right.mpr ⟨(hr 5 3 (by decide)).mono_right sdiff_subset,
              hr 5 0 (by decide)⟩⟩) hq
    have ih'' : Rectangle
        (fun z => cond M.joint (R 3 \ {v}) (R 0 ∪ (R 2 ∪ R 5)) z)
        (R 0) (R 5) := ih'
    have hm := rectangle_mul ih'' ha
    have hc (z : ∀ i, V i) :
        cond M.joint (R 3 \ {v}) (R 0 ∪ (R 2 ∪ R 5)) z *
          cond M.joint {v} ((R 3 \ {v}) ∪ (R 0 ∪ (R 2 ∪ R 5))) z =
        cond M.joint (R 3) (R 0 ∪ (R 2 ∪ R 5)) z := by
      rw [← condChain M, singleton_union, ← erase_eq, insert_erase hv']
    simpa only [hc] using hm

end Emptying

section Mixtures

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  {G : Graph ι} (M : Model G V)
  {t : ι} {A B S : Finset ι}

lemma avg_single (P : (∀ i, V i) → ℝ) (t : ι) (A B : Finset ι)
    (x : ∀ i, V i) :
    avg P {t} A B x = ∑ u : V t,
      cond P B ({t} ∪ A) (Function.update x t u) *
        cond P {t} ∅ (Function.update x t u) := by
  unfold avg
  rw [← insert_empty_eq, sum_off_insert (notMem_empty _), off_empty, sum_singleton]

lemma update_off (x : ∀ i, V i) (t : ι) (u : V t) :
    Function.update x t u ∈ off {t} x := by
  refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
  exact Function.update_of_ne (by simpa only [mem_singleton] using hi) _ _

omit [Fintype ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
lemma splice_update (x z : ∀ i, V i) (t : ι) (u : V t) :
    splice {t} (Function.update x t u) z = Function.update z t u := by
  funext i
  by_cases hit : i = t
  · subst i
    simp [splice]
  · simp [splice, hit]

lemma avg_rectangle (h : Rectangle
      (fun x => cond M.joint B ({t} ∪ (A ∪ S)) x) {t} S)
    {x z : ∀ i, V i} (hz : z ∈ off S x) :
    avg M.joint {t} (A ∪ S) B z * cond M.joint B ({t} ∪ (A ∪ S)) x =
      cond M.joint B ({t} ∪ (A ∪ S)) z * avg M.joint {t} (A ∪ S) B x := by
  rw [avg_single, avg_single, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hc : cond M.joint {t} ∅ (Function.update z t u) =
      cond M.joint {t} ∅ (Function.update x t u) := by
    apply cond_congr
    intro i hi
    have hit : i = t := by simpa only [union_empty, mem_singleton] using hi
    subst i
    simp only [Function.update_self]
  have he := h x (Function.update x t u) z (update_off x t u) hz
  rw [splice_update] at he
  calc
    cond M.joint B ({t} ∪ (A ∪ S)) (Function.update z t u) *
        cond M.joint {t} ∅ (Function.update z t u) *
        cond M.joint B ({t} ∪ (A ∪ S)) x =
      (cond M.joint B ({t} ∪ (A ∪ S)) (Function.update z t u) *
        cond M.joint B ({t} ∪ (A ∪ S)) x) *
          cond M.joint {t} ∅ (Function.update x t u) := by rw [hc]; ring
    _ = _ := by rw [he]; ring

/-- The emptying condition makes the weight on the split block its
observational conditional law given B and the external treatment. -/
lemma weight_on_part (hG : Acyclic G)
    (hsa : Disjoint S A) (hsb : Disjoint S B) (hst : Disjoint S {t})
    (h : DSep G S A (B ∪ {t}))
    (hr : Rectangle (fun z => cond M.joint B ({t} ∪ (A ∪ S)) z) {t} S)
    (x : ∀ i, V i) :
    ∃ c : ℝ, ∀ z ∈ off S x,
      cond M.joint (A ∪ S) {t} z * avg M.joint {t} (A ∪ S) B z =
        c * cond M.joint S (B ∪ {t}) z := by
  have hp (z : ∀ i, V i) :
      cond M.joint (A ∪ S) {t} z * cond M.joint B ({t} ∪ (A ∪ S)) z =
        cond M.joint A {t} z * cond M.joint B ({t} ∪ A) z *
          cond M.joint S (B ∪ {t}) z := by
    calc
      _ = cond M.joint (B ∪ (A ∪ S)) {t} z := by
        rw [union_comm ({t} : Finset ι) (A ∪ S), ← condChain M]
      _ = cond M.joint (S ∪ (A ∪ B)) {t} z := by
        rw [show B ∪ (A ∪ S) = S ∪ (A ∪ B) by
          ext i
          simp only [mem_union]
          tauto]
      _ = cond M.joint (A ∪ B) {t} z *
          cond M.joint S ((A ∪ B) ∪ {t}) z := condChain M _ _ _ z
      _ = _ := by
        rw [union_assoc A B {t}, markov hG M h, union_comm A B,
          condChain M A B {t} z, union_comm A {t}]
  let k := cond M.joint B ({t} ∪ (A ∪ S)) x
  have hk : k ≠ 0 := div_ne_zero (massPos M _ _) (massPos M _ _)
  let p := cond M.joint A {t} x * cond M.joint B ({t} ∪ A) x *
    avg M.joint {t} (A ∪ S) B x
  refine ⟨p / k, fun z hz => ?_⟩
  apply mul_right_cancel₀ hk
  have he := avg_rectangle M hr hz
  have ha := cond_const M.joint hsa hst hz
  have hb := cond_const M.joint hsb (disjoint_union_right.mpr ⟨hst, hsa⟩) hz
  calc
    (cond M.joint (A ∪ S) {t} z * avg M.joint {t} (A ∪ S) B z) * k =
        cond M.joint (A ∪ S) {t} z *
          (avg M.joint {t} (A ∪ S) B z * k) := by ring
    _ = (cond M.joint (A ∪ S) {t} z *
        cond M.joint B ({t} ∪ (A ∪ S)) z) *
          avg M.joint {t} (A ∪ S) B x := by rw [he]; ring
    _ = p * cond M.joint S (B ∪ {t}) z := by rw [hp, ha, hb]; dsimp [p]; ring
    _ = (p / k * cond M.joint S (B ∪ {t}) z) * k := by
      symm
      calc
        _ = (p / k * k) * cond M.joint S (B ∪ {t}) z := by ring
        _ = _ := by rw [div_mul_cancel₀ p hk]

lemma avg_B_empty (x : ∀ i, V i) : avg M.joint {t} A ∅ x = 1 := by
  unfold avg
  have he (z : ∀ i, V i) : cond M.joint ∅ ({t} ∪ A) z = 1 := by
    simp only [cond, empty_union, div_self (massPos M _ _)]
  simp only [he, one_mul]
  exact sum_cond_sets M (disjoint_empty_right _) x

end Mixtures

end

section Reduction

variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}

def Terminal (G : Graph (Fin n)) (R : Fin 4 → Finset (Fin n)) : Prop :=
  ∀ (i : Fin 2) v, v ∈ R i.succ.succ → ¬ D i n G (isolateRole R i v)

/-- Induct on the total number of summed variables. Each permitted
removal preserves validity, so only terminal bindings need classification. -/
theorem necessary_of_terminal
    (preserve_B : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
      ∀ v ∈ R 3, D 1 n G (isolateRole R 1 v) →
      ∀ (card : Fin n → ℕ) (M : Model G (fun i => Fin (card i))) x,
        (F.bindSets R).eval M.joint x =
          (F.bindSets (remove R 1 v)).eval M.joint x)
    (terminal_case : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y → Terminal G R → H n G R) :
    Formula.SetNecessary F H := by
  intro n G hG R t y hR hv
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases hd : ∃ i : Fin 2, ∃ v ∈ R i.succ.succ,
        D i n G (isolateRole R i v)
    · obtain ⟨i, v, hin, hd⟩ := hd
      apply GraphCond.PrunedBy.step R i v hin hd
      refine ih _ ((size_remove i v hin).trans_eq hm) (remove R i v)
        (remove_binding hR i v) ?_ rfl
      intro card M x
      have he : (F.bindSets R).eval M.joint x =
          (F.bindSets (remove R i v)).eval M.joint x := by
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · exact remove_A_eval M hG hR hin hd x
        · exact preserve_B n G hG R t y hR v hin hd card M x
      rw [← he, hv card M x]
    · apply terminal_case n G hG R t y hR hv
      intro i v hin hd'
      exact hd ⟨i, v, hin, hd'⟩

end Reduction

noncomputable section

section SplitRemoval

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  {G : Graph ι} (M : Model G V)
  {t : ι} {Y A B S W : Finset ι}

lemma sep_subset_dir {X Z K X' Z' : Finset ι}
    (h : DSepDir G X Z K) (hx : X' ⊆ X) (hz : Z' ⊆ Z) :
    DSepDir G X' Z' K := by
  have ha : ancestors G (X' ∪ Z' ∪ K) ⊆ ancestors G (X ∪ Z ∪ K) := by
    intro i hi
    obtain ⟨j, hj, hij⟩ := anc_iff_reaches.mp hi
    exact anc_iff_reaches.mpr ⟨j,
      (union_subset_union (union_subset_union hx hz) Subset.rfl) hj, hij⟩
  have hm {i j : ι} (he : moralAdj G (ancestors G (X' ∪ Z' ∪ K)) i j) :
      moralAdj G (ancestors G (X ∪ Z ∪ K)) i j := by
    refine ⟨ha he.1, ha he.2.1, ?_⟩
    rcases he.2.2 with e | e | ⟨c, hc, e₁, e₂⟩
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr ⟨c, ha hc, e₁, e₂⟩)
  have hs (k : ℕ) :
      (addNeighbours G (ancestors G (X' ∪ Z' ∪ K)) K)^[k] (X' \ K) ⊆
        (addNeighbours G (ancestors G (X ∪ Z ∪ K)) K)^[k] (X \ K) := by
    induction k with
    | zero => exact sdiff_subset_sdiff hx Subset.rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      intro i hi
      rcases mem_union.mp hi with hi | hi
      · exact mem_union_left _ (ih hi)
      · obtain ⟨hiK, j, hj, hji⟩ := (mem_filter.mp hi).2
        exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hiK, j, ih hj, hm hji⟩)
  exact h.mono (hs _) (sdiff_subset_sdiff hz Subset.rfl)

lemma sep_subset {X Z K X' Z' : Finset ι}
    (h : DSep G X Z K) (hx : X' ⊆ X) (hz : Z' ⊆ Z) :
    DSep G X' Z' K :=
  ⟨sep_subset_dir h.1 hx hz, sep_subset_dir h.2 hz hx⟩

lemma avg_split_B (hG : Acyclic G)
    (htw : Disjoint {t} W) (htb : Disjoint {t} B) (hts : Disjoint {t} S)
    (h : DSep G W (A ∪ {t}) (B ∪ S)) (x : ∀ i, V i) :
    avg M.joint {t} (A ∪ S) (W ∪ B) x =
      avg M.joint {t} (A ∪ S) B x * cond M.joint W (B ∪ S) x := by
  have hc (z : ∀ i, V i) :
      cond M.joint W (B ∪ ({t} ∪ (A ∪ S))) z =
        cond M.joint W (B ∪ S) z := by
    convert markov hG M h z using 1; congr 1; ext i; simp; tauto
  unfold avg
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [condChain M, hc]
  have he : cond M.joint W (B ∪ S) z = cond M.joint W (B ∪ S) x :=
    cond_const M.joint htw (disjoint_union_right.mpr ⟨htb, hts⟩) hz
  rw [he]
  ring

lemma sum_part_weight (hG : Acyclic G)
    (hsa : Disjoint S A) (hsb : Disjoint S B) (hst : Disjoint S {t})
    (hsw : Disjoint S W)
    (h : DSep G S A (B ∪ {t}))
    (hw : DSep G W (A ∪ {t}) (B ∪ S))
    (hr : Rectangle (fun z => cond M.joint B ({t} ∪ (A ∪ S)) z) {t} S)
    (x : ∀ i, V i) :
    (∑ z ∈ off S x, cond M.joint (A ∪ S) {t} z *
        avg M.joint {t} (A ∪ S) B z * cond M.joint W (B ∪ S) z) =
      (∑ z ∈ off S x, cond M.joint (A ∪ S) {t} z *
        avg M.joint {t} (A ∪ S) B z) * cond M.joint W (B ∪ {t}) x := by
  obtain ⟨c, hc⟩ := weight_on_part M hG hsa hsb hst h hr x
  have hw' (z : ∀ i, V i) :
      cond M.joint W (S ∪ (B ∪ {t})) z = cond M.joint W (B ∪ S) z := by
    have hd : DSep G W {t} (B ∪ S) :=
      sep_subset hw (Subset.refl W) subset_union_right
    convert markov hG M hd z using 1; congr 1; ext i; simp; tauto
  have he : (∑ z ∈ off S x, cond M.joint S (B ∪ {t}) z *
      cond M.joint W (B ∪ S) z) = cond M.joint W (B ∪ {t}) x := by
    simp_rw [← hw']
    exact (cond_total_sets M hsw (disjoint_union_right.mpr ⟨hsb, hst⟩) x).symm
  calc
    _ = c * ∑ z ∈ off S x, cond M.joint S (B ∪ {t}) z *
        cond M.joint W (B ∪ S) z := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z hz => by rw [hc z hz]; ring
    _ = c * cond M.joint W (B ∪ {t}) x := by rw [he]
    _ = _ := by
      have hn : (∑ z ∈ off S x, cond M.joint (A ∪ S) {t} z *
          avg M.joint {t} (A ∪ S) B z) = c := by
        rw [Finset.sum_congr rfl hc, ← Finset.mul_sum,
          sum_cond_sets M (disjoint_union_right.mpr ⟨hsb, hst⟩), mul_one]
      rw [hn]

lemma sum_off_const {f : (∀ i, V i) → ℝ}
    (h : ∀ x z, z ∈ off W x → f z = f x)
    {x z : ∀ i, V i} (hz : z ∈ off W x) :
    (∑ u ∈ off S z, f u) = ∑ u ∈ off S x, f u := by
  have inv (q r u : ∀ i, V i) (hu : u ∈ off S q) :
      splice S (splice S u r) q = u := by
    funext i
    by_cases hi : i ∈ S
    · simp [splice, hi]
    · simp [splice, hi, (mem_filter.mp hu).2 i hi]
  refine Finset.sum_nbij' (fun u => splice S u x) (fun u => splice S u z)
    (fun u _ => splice_off S u x) (fun u _ => splice_off S u z)
    (inv z x) (inv x z) ?_
  intro u hu
  apply h (splice S u x) u
  refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
  by_cases his : i ∈ S
  · simp [splice, his]
  · simp only [splice, his, ↓reduceIte]
    rw [(mem_filter.mp hu).2 i his, (mem_filter.mp hz).2 i hi]

lemma drop_B_part (hG : Acyclic G)
    (htb : Disjoint {t} B)
    (hwt : Disjoint W {t}) (hwy : Disjoint W Y)
    (hwa : Disjoint W A) (hwb : Disjoint W B) (hws : Disjoint W S)
    (hst : Disjoint S {t}) (hsy : Disjoint S Y)
    (hsa : Disjoint S A) (hsb : Disjoint S B)
    (h : DSep G W (A ∪ {t}) (B ∪ S))
    (hs : DSep G S A (B ∪ {t}))
    (hr : Rectangle (fun z => cond M.joint B ({t} ∪ (A ∪ S)) z) {t} S)
    (x : ∀ i, V i) :
    value M.joint {t} Y (A ∪ S) (W ∪ B) x =
      value M.joint {t} Y (A ∪ S) B x := by
  let f := fun z => cond M.joint (A ∪ S) {t} z * avg M.joint {t} (A ∪ S) B z
  have hf (q z : ∀ i, V i) (hz : z ∈ off W q) : f z = f q := by
    dsimp [f]
    rw [cond_const M.joint (disjoint_union_right.mpr ⟨hwa, hws⟩) hwt hz,
      avg_const M.joint hwt (disjoint_union_right.mpr ⟨hwa, hws⟩) hwb hz]
  have hsum (q : ∀ i, V i) :
      (∑ z ∈ off (W ∪ S) q, cond M.joint (A ∪ S) {t} z *
        (cond M.joint Y ({t} ∪ (W ∪ B)) z *
          avg M.joint {t} (A ∪ S) (W ∪ B) z)) =
        ∑ z ∈ off S q, cond M.joint (A ∪ S) {t} z *
          (cond M.joint Y ({t} ∪ B) z * avg M.joint {t} (A ∪ S) B z) := by
    rw [sum_off_union hws]
    have hsinner (u : ∀ i, V i) :
        (∑ z ∈ off S u, cond M.joint (A ∪ S) {t} z *
          (cond M.joint Y ({t} ∪ (W ∪ B)) z *
            avg M.joint {t} (A ∪ S) (W ∪ B) z)) =
        (∑ z ∈ off S u, f z) * cond M.joint W (B ∪ {t}) u *
          cond M.joint Y ({t} ∪ (W ∪ B)) u := by
      have he (z : ∀ i, V i) (hz : z ∈ off S u) :
          cond M.joint (A ∪ S) {t} z *
            (cond M.joint Y ({t} ∪ (W ∪ B)) z *
              avg M.joint {t} (A ∪ S) (W ∪ B) z) =
          (f z * cond M.joint W (B ∪ S) z) *
            cond M.joint Y ({t} ∪ (W ∪ B)) u := by
        rw [avg_split_B M hG hwt.symm htb hst.symm h z]
        rw [cond_const M.joint hsy
          (disjoint_union_right.mpr ⟨hst, disjoint_union_right.mpr ⟨hws.symm, hsb⟩⟩) hz]
        dsimp [f]
        ring
      rw [Finset.sum_congr rfl he, ← Finset.sum_mul]
      exact congrArg (fun r => r * cond M.joint Y ({t} ∪ (W ∪ B)) u)
        (sum_part_weight M hG hsa hsb hst hws.symm hs h hr u)
    simp_rw [hsinner]
    have he (u : ∀ i, V i) (hu : u ∈ off W q) :
        (∑ z ∈ off S u, f z) * cond M.joint W (B ∪ {t}) u *
          cond M.joint Y ({t} ∪ (W ∪ B)) u =
        (∑ z ∈ off S q, f z) * (cond M.joint W ({t} ∪ B) u *
          cond M.joint Y (W ∪ ({t} ∪ B)) u) := by
      rw [sum_off_const hf hu, union_comm B {t}, union_left_comm W {t} B]
      ring
    rw [Finset.sum_congr rfl he, ← Finset.mul_sum,
      ← cond_total_sets M hwy (disjoint_union_right.mpr ⟨hwt, hwb⟩), Finset.sum_mul]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [cond_const M.joint hsy (disjoint_union_right.mpr ⟨hst, hsb⟩) hz]
    dsimp [f]
    ring
  have hgroup : (A ∪ S) ∪ (W ∪ B) = (A ∪ B) ∪ (W ∪ S) := by
    ext i; simp only [mem_union]; tauto
  have hdis : Disjoint (A ∪ B) (W ∪ S) := disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨hwa.symm, hsa.symm⟩,
      disjoint_union_right.mpr ⟨hwb.symm, hsb.symm⟩⟩
  unfold value
  rw [hgroup, sum_off_union hdis,
    show (A ∪ S) ∪ B = (A ∪ B) ∪ S by ext i; simp only [mem_union]; tauto,
    sum_off_union (disjoint_union_left.mpr ⟨hsa.symm, hsb.symm⟩)]
  exact Finset.sum_congr rfl fun q _ => hsum q

end SplitRemoval

end

section SplitBindings

variable {n : ℕ}

lemma isolateSet_pairwise {k : ℕ} {R : Fin (k + 2) → Finset (Fin n)}
    (hr : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (i : Fin k) {S : Finset (Fin n)} (hS : S ⊆ R i.succ.succ) :
    ∀ a b, a ≠ b → Disjoint (isolateSet R i S a) (isolateSet R i S b) := by
  let Q := Function.update R i.succ.succ (R i.succ.succ \ S)
  have sub (j : Fin (k + 2)) : Q j ⊆ R j := by
    by_cases hj : j = i.succ.succ
    · subst j; simp only [Q, Function.update_self]; exact sdiff_subset
    · simp only [Q, Function.update_of_ne hj]; exact Subset.rfl
  have hsq (j : Fin (k + 2)) : Disjoint S (Q j) := by
    by_cases hj : j = i.succ.succ
    · subst j; simp only [Q, Function.update_self]; exact disjoint_sdiff
    · exact ((hr _ _ (Ne.symm hj)).mono_left hS).mono_right (sub j)
  intro a b hab
  rcases Fin.eq_castSucc_or_eq_last a with ⟨a, rfl⟩ | rfl
  · rcases Fin.eq_castSucc_or_eq_last b with ⟨b, rfl⟩ | rfl
    · simp only [isolateSet, Fin.snoc_castSucc]
      exact (hr a b (fun h => hab (congrArg Fin.castSucc h))).mono (sub a) (sub b)
    · simpa only [isolateSet, Fin.snoc_castSucc, Fin.snoc_last] using (hsq a).symm
  · rcases Fin.eq_castSucc_or_eq_last b with ⟨b, rfl⟩ | rfl
    · simpa only [isolateSet, Fin.snoc_castSucc, Fin.snoc_last] using hsq b
    · exact (hab rfl).elim

lemma isolateRole_pairwise {k : ℕ} {R : Fin (k + 2) → Finset (Fin n)}
    (hr : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (i : Fin k) {v : Fin n} (hv : v ∈ R i.succ.succ) :
    ∀ a b, a ≠ b → Disjoint (isolateRole R i v a) (isolateRole R i v b) :=
  isolateSet_pairwise hr i (singleton_subset_iff.mpr hv)

variable {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

lemma remove_B_eval {V : Fin n → Type}
    [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (M : Model G V) (hG : Acyclic G) (hr : Binding R t y)
    {v : Fin n} (hv : v ∈ R 3)
    (hd : D 1 n G (isolateRole R 1 v)) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x =
      (F.bindSets (remove R 1 v)).eval M.joint x := by
  have hp := isolateRole_pairwise hr.disjoint 1 hv
  simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero,
    GraphCond.or, Crit.sets, GraphCond.someEmptied] at hd
  rcases hd with hd | ⟨S, hS, hd, he⟩
  · have hd' : DSep G (R 1) {v} (R 0 ∪ (R 3 \ {v})) := by
      have hd0 : DSep G (remove R 1 v 1) {v}
          (remove R 1 v 3 ∪ remove R 1 v 0) := by
        simpa [Crit.HoldsSets, Mut.graphSets, roleUnion, isolateRole, remove, Fin.snoc] using hd
      change DSep G (R 1) {v} ((R 3 \ {v}) ∪ R 0) at hd0
      rwa [union_comm] at hd0
    exact remove_B_ignored_eval M hG hr hv hd' x
  · let Q := isolateSet (isolateRole R 1 v) 0 S
    have hq := isolateSet_pairwise hp 0 hS
    have hq' : ∀ i j, i ≠ j → Disjoint (Q i) (Q j) := hq
    have ht : Q 0 = {t} := hr.treatment
    have hrec : (R 2 \ S) ∪ S = R 2 :=
      sdiff_union_of_subset hS
    have hd' : DSep G (Q 4) (Q 2 ∪ Q 0) (Q 3 ∪ Q 5) ∧
        DSep G (Q 5) (Q 2) (Q 3 ∪ Q 0) := by
      simpa only [Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
        List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
        under_empty] using hd
    have he' : Emptied emptyRule 1 n G Q := he
    have rect := emptied_rectangle M hG hq' he'
    have eq := drop_B_part M hG
      (show Disjoint {t} (Q 3) by rw [← ht]; exact hq' 0 3 (by decide))
      (show Disjoint (Q 4) {t} by rw [← ht]; exact hq' 4 0 (by decide))
      (hq' 4 1 (by decide)) (hq' 4 2 (by decide))
      (hq' 4 3 (by decide)) (hq' 4 5 (by decide))
      (show Disjoint (Q 5) {t} by rw [← ht]; exact hq' 5 0 (by decide))
      (hq' 5 1 (by decide)) (hq' 5 2 (by decide)) (hq' 5 3 (by decide))
      (show DSep G (Q 4) (Q 2 ∪ {t}) (Q 3 ∪ Q 5) by rw [← ht]; exact hd'.1)
      (show DSep G (Q 5) (Q 2) (Q 3 ∪ {t}) by rw [← ht]; exact hd'.2)
      (show Rectangle (fun z => cond M.joint (Q 3) ({t} ∪ (Q 2 ∪ Q 5)) z)
        {t} (Q 5) by rw [← ht]; exact rect) x
    have hu : {v} ∪ (R 3 \ {v}) = R 3 :=
      union_sdiff_of_subset (singleton_subset_iff.mpr hv)
    have eq' : value M.joint {t} (R 1) ((R 2 \ S) ∪ S)
        ({v} ∪ (R 3 \ {v})) x =
      value M.joint {t} (R 1) ((R 2 \ S) ∪ S) (R 3 \ {v}) x := eq
    rw [hrec, hu] at eq'
    rw [eval_value, eval_value]
    change value M.joint (R 0) (R 1) (R 2) (R 3) x =
      value M.joint (R 0) (R 1) (R 2) (R 3 \ {v}) x
    rw [hr.treatment]
    exact eq'

theorem necessary_of_terminal_only
    (terminal_case : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y → Terminal G R → H n G R) :
    Formula.SetNecessary F H := by
  apply necessary_of_terminal ?_ terminal_case
  intro n G hG R t y hr v hv hd card M x
  exact remove_B_eval M hG hr hv hd x

end SplitBindings

section CompletedReduction

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

lemma remove_eval {V : Fin n → Type}
    [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (M : Model G V) (hG : Acyclic G) (hr : Binding R t y)
    (i : Fin 2) {v : Fin n} (hv : v ∈ R i.succ.succ)
    (hd : D i n G (isolateRole R i v)) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x =
      (F.bindSets (remove R i v)).eval M.joint x := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact remove_A_eval M hG hr hv hd x
  · exact remove_B_eval M hG hr hv hd x

lemma remove_validAll_iff (hG : Acyclic G) (hr : Binding R t y)
    (i : Fin 2) {v : Fin n} (hv : v ∈ R i.succ.succ)
    (hd : D i n G (isolateRole R i v)) :
    SetFormula.ValidAll G (F.bindSets R) t y ↔
      SetFormula.ValidAll G (F.bindSets (remove R i v)) t y := by
  constructor
  · intro h card M x
    rw [← remove_eval M hG hr i hv hd x, h card M x]
  · intro h card M x
    rw [remove_eval M hG hr i hv hd x, h card M x]

lemma regroup_identity (Q : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3]] Q = Q := by
  funext i
  rcases (show ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by decide) i with
    rfl | rfl | rfl | rfl <;>
    simp [regroup, roleUnion]

/-- It suffices to classify terminal valid bindings with nonempty B.
The empty-B case and all preservation and pruning steps are proved above. -/
theorem necessary_of_terminal_nonempty
    (terminal_case : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y → Terminal G R →
      (R 3).Nonempty → H n G R) : Formula.SetNecessary F H := by
  apply necessary_of_terminal_only
  intro n G hG R t y hr hv hd
  rcases (R 3).eq_empty_or_nonempty with hb | hb
  · exact necessary_empty_B hG hr hb hv
  · exact terminal_case n G hG R t y hr hv hd hb

/-- Reduce necessity to the outcome step at terminal bindings with
nonempty B. -/
theorem necessary_of_terminal_step
    (terminal_step : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y → Terminal G R →
      (R 3).Nonempty → W_1.HoldsSets G R ∧ H_1 n G R) :
    Formula.SetNecessary F H := by
  apply necessary_of_terminal_nonempty
  intro n G hG R t y hr hv hd hb
  obtain ⟨hw, hc⟩ := terminal_step n G hG R t y hr hv hd hb
  apply GraphCond.PrunedBy.base
  right
  refine ⟨hw, ?_⟩
  change H_1 n G (regroup ![[0], [1], [2], [3]] R)
  rw [regroup_identity]
  exact hc

end CompletedReduction

namespace Outcome
section Sets

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)}

private theorem joint_pos (M : Model G (fun i => Fin (card i)))
    (x : ∀ j, Fin (card j)) : 0 < M.joint x :=
  prod_pos (fun i _ => M.pos i x (x i))

private theorem positive_margin (M : Model G (fun i => Fin (card i)))
    (S : Finset (Fin n)) (x : ∀ j, Fin (card j)) : 0 < marg M.joint S x :=
  marg_pos (fun w => (joint_pos M w).le) S (joint_pos M x)

private noncomputable def inner (P : (∀ i, Fin (card i)) → ℝ) (t : Fin n)
    (A B : Finset (Fin n)) (z : ∀ i, Fin (card i)) :=
  ∑ w ∈ off {t} z, cond P B (insert t A) w * cond P {t} ∅ w

private theorem inner_sum (P : (∀ i, Fin (card i)) → ℝ) (t : Fin n)
    (A B : Finset (Fin n)) (z : ∀ i, Fin (card i)) :
    inner P t A B z = ∑ v, cond P B (insert t A) (Function.update z t v) *
      cond P {t} ∅ (Function.update z t v) := by
  unfold inner
  rw [← insert_empty_eq, sum_off_insert (notMem_empty _),off_empty,sum_singleton]

private theorem innerEq (P : (∀ i, Fin (card i)) → ℝ) {v : Fin n}
    (h : v ∉ A ∪ B) (ht : v ≠ t) (z : ∀ i, Fin (card i)) (u : Fin (card v)) :
    inner P t A B (Function.update z v u) = inner P t A B z := by
  simp only [inner_sum]
  apply sum_congr rfl; intro w _
  rw [Function.update_comm ht,condEq P (by simp_all : v ∉ B ∪ insert t A),
    condEq P (by simp [ht] : v ∉ {t} ∪ (∅ : Finset _))]

private noncomputable def score (P : (∀ i, Fin (card i)) → ℝ) (t y : Fin n)
    (A B : Finset (Fin n)) (x : ∀ i, Fin (card i)) : ℝ :=
  ∑ z ∈ off (A ∪ B) x,
    cond P A {t} z * (inner P t A B z * cond P {y} (insert t B) z)

private theorem eval_score {R : Fin 4 → Finset (Fin n)} (hr : Binding R t y)
    (P : (∀ i, Fin (card i)) → ℝ) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval P x = score P t y (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion,
    hr.treatment, hr.outcome, score,inner, biUnion_empty, ← insert_eq]
  unfold off
  exact sum_congr rfl fun z _ => by rw [mul_comm (cond P {y} _ _)]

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

private theorem sum_cond_added (P : (∀ i, Fin (card i)) → ℝ)
    (S H : Finset (Fin n)) {v : Fin n} (hv : v ∉ S) (hh : v ∉ H)
    (x : ∀ i, Fin (card i)) :
    ∑ u, cond P (insert v S) H (Function.update x v u) = cond P S H x := by
  have he (u : Fin (card v)) : marg P H (Function.update x v u) = marg P H x :=
    marg_congr _ _ fun i hi => Function.update_of_ne (by rintro rfl; exact hh hi) _ _
  simp only [cond, insert_union, he, ← sum_div]
  rw [sum_marg_insert P (by simp [hv,hh])]

private theorem const_cond (P : (∀ i, Fin (card i)) → ℝ)
    {S H : Finset (Fin n)} {v : Fin n} (hs : v ∉ S) (hh : v ∉ H)
    (x : ∀ i, Fin (card i)) (u : Fin (card v)) :
    cond P S H (Function.update x v u) = cond P S H x :=
  cond_congr _ _ _ fun i hi => Function.update_of_ne
    (fun e : i = v => (show v ∉ S ∪ H by simp [hs,hh]) (e ▸ hi)) _ _

end Sets
section Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

/-- Sum out the coordinates of A one at a time, keeping the values on S. -/
private theorem sum_marg_set (f : (∀ j, V j) → ℝ) {A S : Finset ι}
    (h : Disjoint A S) (x : ∀ j, V j) :
    ∑ z ∈ off A x, marg f (A ∪ S) z = marg f S x := by
  induction A using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert v A hv ih =>
    obtain ⟨hvS, hAS⟩ := disjoint_insert_left.mp h
    have hv' : v ∉ A ∪ S := by simp [hv, hvS]
    rw [sum_off_insert hv, insert_union]
    simp only [sum_marg_insert f hv']
    exact ih hAS

private theorem fixed_off {A S : Finset ι} (h : Disjoint A S)
    {z x : ∀ j, V j} (hz : z ∈ off A x) :
    ∀ i ∈ S, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i (disjoint_left.mp h.symm hi)

private theorem marg_ne (S : Finset ι) (x : ∀ j, V j) :
    marg M.joint S x ≠ 0 := by
  rw [← M.doJoint_empty x]
  exact (M.marg_doJoint_pos ∅ S x).ne'

private theorem jointChain (A Y W : Finset ι) (z : ∀ j, V j) :
    cond M.joint A W z * cond M.joint Y (A ∪ W) z =
      cond M.joint (A ∪ Y) W z := by
  unfold cond
  rw [union_assoc, union_left_comm Y A W, div_mul_div_comm,
    mul_comm (marg M.joint W z), mul_div_mul_left _ _ (marg_ne M _ _)]

private theorem sum_cond_set {A Y W : Finset ι}
    (hAY : Disjoint A Y) (hAW : Disjoint A W) (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond M.joint (A ∪ Y) W z = cond M.joint Y W x := by
  unfold cond
  rw [union_assoc, ← sum_marg_set M.joint (disjoint_union_right.mpr ⟨hAY, hAW⟩) x,
    Finset.sum_div]
  refine sum_congr rfl fun z hz => ?_
  rw [marg_congr M.joint W (fixed_off hAW hz)]

private theorem total {A Y W : Finset ι}
    (hAY : Disjoint A Y) (hAW : Disjoint A W) (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond M.joint A W z * cond M.joint Y (A ∪ W) z =
      cond M.joint Y W x := by
  simp only [jointChain]
  exact sum_cond_set M hAY hAW x

private theorem weights_one {A W : Finset ι} (hAW : Disjoint A W) (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond M.joint A W z = 1 := by
  simpa [cond, div_self (marg_ne M W x)] using
    sum_cond_set M (disjoint_empty_right A) hAW x

end Probability
private theorem memOff3 {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] {x z : ∀ i, V i} {S : Finset ι} (h : z ∈ off S x) : ∀ i ∉ S, z i = x i := (mem_filter.mp h).2
private def Reach {n : ℕ} (G : Graph (Fin n)) (s i : Fin n) : Prop :=
  Relation.ReflTransGen (fun p c => p ∈ G c) s i

private theorem inflate_iterate_fixed {n : ℕ}
    (step : Finset (Fin n) → Finset (Fin n))
    (hinflate : ∀ S, S ⊆ step S) (S : Finset (Fin n)) :
    step (step^[n] S) = step^[n] S := by
  classical
  let L := fun k : ℕ => step^[k] S
  have hinc (k : ℕ) : L k ⊆ L (k + 1) := by
    change _ ⊆ step^[k + 1] S
    rw [Function.iterate_succ_apply']
    exact hinflate _
  by_contra hn
  have hstrict (k : ℕ) (hk : k ≤ n) : (L k).card < (L (k + 1)).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hinc k, ?_⟩
    intro he
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    have hfix : step (L k) = L k := by
      simpa only [L, Function.iterate_succ_apply'] using he.symm
    have hsame : L n = L k := calc
      L n = L (d + k) := congrArg L (hd.trans (Nat.add_comm k d))
      _ = L k := by
        change step^[d + k] S = L k
        rw [Function.iterate_add_apply]
        exact Function.iterate_fixed hfix d
    apply hn
    change step (L n) = L n
    rw [hsame, hfix]
  have hsize (k : ℕ) (hk : k ≤ n + 1) : k ≤ (L k).card := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      exact (ih (Nat.le_of_succ_le hk)).trans_lt (hstrict k (Nat.le_of_succ_le_succ hk))
  have hmax : (L (n + 1)).card ≤ n := by simpa using Finset.card_le_univ (L (n + 1))
  exact Nat.not_succ_le_self n ((hsize (n + 1) le_rfl).trans hmax)

private theorem seed_mem_ancestors {n : ℕ} (G : Graph (Fin n))
    (S : Finset (Fin n)) : S ⊆ ancestors G S := by
  have h (k : ℕ) : S ⊆ (addParents G)^[k] S := by
    induction k with
    | zero => exact Subset.rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans Finset.subset_union_left
  simpa [ancestors] using h n

private theorem ancestors_parent_closed {n : ℕ} (G : Graph (Fin n))
    (S : Finset (Fin n)) {i j : Fin n}
    (hi : i ∈ ancestors G S) (hj : j ∈ G i) : j ∈ ancestors G S := by
  have hf : addParents G (ancestors G S) = ancestors G S := by
    simpa [ancestors] using
      inflate_iterate_fixed (addParents G) (fun _ => Finset.subset_union_left) S
  rw [← hf]
  simp only [addParents, mem_union, mem_filter, mem_univ, true_and]
  exact Or.inr ⟨i, hi, hj⟩

private theorem mem_ancestors_iff_reaches {n : ℕ} (G : Graph (Fin n))
    (S : Finset (Fin n)) (i : Fin n) :
    i ∈ ancestors G S ↔ ∃ j ∈ S, Reach G i j := by
  refine ⟨?_, ?_⟩
  · have h (k : ℕ) {i : Fin n} (hi : i ∈ (addParents G)^[k] S) :
        ∃ j ∈ S, Reach G i j := by
      induction k generalizing i with
      | zero => exact ⟨i, hi, .refl⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply'] at hi
        simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hi
        rcases hi with hi | ⟨j, hj, hij⟩
        · exact ih hi
        · obtain ⟨u, hu, p⟩ := ih hj
          exact ⟨u, hu, p.head hij⟩
    simpa [ancestors] using fun hi => h n hi
  · rintro ⟨j, hj, p⟩
    exact Relation.ReflTransGen.head_induction_on p (seed_mem_ancestors G S hj)
      (fun he _ ih => ancestors_parent_closed G S ih he)

private theorem mem_ancestors_singleton_iff {n : ℕ} (G : Graph (Fin n)) (i j : Fin n) :
    i ∈ ancestors G {j} ↔ Reach G i j := by
  rw [mem_ancestors_iff_reaches]
  simp

private theorem reach_rank {n : ℕ} {G : Graph (Fin n)} {rank : Fin n → ℕ}
    (hRank : ∀ i, ∀ j ∈ G i, rank j < rank i)
    {s v : Fin n} (p : Reach G s v) : rank s ≤ rank v := by
  induction p with
  | refl => exact le_rfl
  | tail _ he ih => exact ih.trans (hRank _ _ he).le

private theorem reach_under_or_through {n : ℕ} {G : Graph (Fin n)} (S : Finset (Fin n))
    {s v : Fin n} (p : Reach G s v) :
    Reach (under G S) s v ∨ ∃ u ∈ S, Reach G s u ∧ Reach G u v := by
  induction p with
  | refl => exact Or.inl .refl
  | @tail i j p he ih =>
    rcases ih with ph | ⟨u, hu, hp, hq⟩
    · by_cases hi : i ∈ S
      · exact Or.inr ⟨i, hi, p, .single he⟩
      · exact Or.inl (ph.tail (mem_sdiff.mpr ⟨he, hi⟩))
    · exact Or.inr ⟨u, hu, hp, hq.tail he⟩

private theorem reach_under_of_no_through {n : ℕ} {G : Graph (Fin n)}
    (S : Finset (Fin n)) {s v : Fin n} (p : Reach G s v)
    (hS : ∀ u ∈ S, ¬ (Reach G s u ∧ Reach G u v)) :
    Reach (under G S) s v := by
  rcases reach_under_or_through S p with ph | ⟨u, hu, hs, hv⟩
  · exact ph
  · exact (hS u hu ⟨hs, hv⟩).elim

private theorem reach_mono {n : ℕ} {G H : Graph (Fin n)} (h : G.Sub H)
    {s v : Fin n} (p : Reach G s v) : Reach H s v :=
  Relation.ReflTransGen.mono (fun _ j hj => h j hj) s v p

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

private theorem agree_anti {n : ℕ} {card : Fin n → ℕ}
    {S D : Finset (Fin n)} (h : S ⊆ D) (z : ∀ i, Fin (card i)) :
    agree D z ⊆ agree S z :=
  fun _ hw => mem_agree.mpr (fun i hi => mem_agree.mp hw i (h hi))

section Obstacles

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

private theorem weight_sum (P : (∀ i, Fin (card i)) → ℝ) (hp : ∀ w, 0 < P w)
    (ha : t ∉ A) (tb : t ∉ B) (hab : Disjoint A B) (z : ∀ i, Fin (card i)) :
    ∑ w ∈ off (A ∪ B) z, cond P A {t} w * inner P t A B w = 1 := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    have he (w : ∀ i, Fin (card i)) (Z) : cond P ∅ Z w = 1 := by
      simp only [cond, empty_union]
      exact div_self (marg_pos (fun v => (hp v).le) _ (hp w)).ne'
    simp only [inner_sum, he, one_mul, union_empty,
      sum_cond_one P (notMem_empty t) _ (marg_pos (fun v => (hp v).le) _ (hp _)),mul_one]
    clear hab
    induction A using Finset.induction_on with
    | empty => simp [off_empty,he]
    | @insert v A hv ih =>
      rw [sum_off_insert hv]
      simp only [sum_cond_added P A {t} hv (show v ∉ ({t} : Finset _) by simp [show v ≠ t by rintro rfl; exact ha (mem_insert_self _ _)])]
      exact ih (fun h => ha (mem_insert_of_mem h))
  | @insert v B hv ih =>
    rw [disjoint_insert_right] at hab
    have hvt : v ≠ t := by rintro rfl; exact tb (mem_insert_self _ _)
    rw [union_insert, sum_off_insert (by simp [hv,hab.1])]
    refine Eq.trans ?_ (ih (fun h => tb (mem_insert_of_mem h)) hab.2)
    apply sum_congr rfl; intro w _
    simp only [const_cond P hab.1 (show v ∉ ({t} : Finset _) by simp [hvt]), ← mul_sum,inner_sum]
    congr 1
    rw [sum_comm]
    simp only [Function.update_comm hvt, const_cond P (show v ∉ ({t} : Finset _) by simp [hvt]) (notMem_empty v),
      ← sum_mul,sum_cond_added P B (insert t A) hv (by simp [hvt,hab.1])]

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

-- Elementary interpolation on a line of conditional probability tables.
private def Degree : ℕ → (ℝ → ℝ) → Prop
  | 0, f => ∀ x y, f x = f y
  | k+1, f => ∀ a, ∃ g, Degree k g ∧ ∀ x, f x - f a = (x-a)*g x

private theorem deg_const (k : ℕ) (c : ℝ) : Degree k (fun _ => c) := by
  induction k generalizing c with
  | zero => exact fun _ _ => rfl
  | succ k ih => exact fun _ => ⟨_,ih 0,fun _ => by ring⟩

private theorem deg_succ {k : ℕ} {f : ℝ → ℝ} (h : Degree k f) : Degree (k+1) f := by
  induction k generalizing f with
  | zero =>
    exact fun a => ⟨_,deg_const 0 0,fun x => by rw [h x a]; ring⟩
  | succ k ih =>
    intro a
    obtain ⟨g,hg,e⟩ := h a
    exact ⟨g,ih hg,e⟩

private theorem deg_mono {k l : ℕ} {f : ℝ → ℝ} (h : Degree k f) (e : k ≤ l) :
    Degree l f := by
  induction e with
  | refl => exact h
  | step _ ih => exact deg_succ ih

private theorem deg_add {k : ℕ} {f g : ℝ → ℝ} (hf : Degree k f) (hg : Degree k g) :
    Degree k (fun x => f x + g x) := by
  induction k generalizing f g with
  | zero => exact fun x y => congrArg₂ (· + ·) (hf x y) (hg x y)
  | succ k ih =>
    intro a
    obtain ⟨p,hp,ep⟩ := hf a
    obtain ⟨q,hq,eq⟩ := hg a
    refine ⟨_,ih hp hq,fun x => ?_⟩
    rw [mul_add,← ep,← eq]
    ring

private theorem deg_scale {k : ℕ} {f : ℝ → ℝ} (hf : Degree k f) (c : ℝ) :
    Degree k (fun x => c * f x) := by
  induction k generalizing f with
  | zero => exact fun x y => congrArg (c * ·) (hf x y)
  | succ k ih =>
    intro a
    obtain ⟨g,hg,e⟩ := hf a
    refine ⟨_,ih hg,fun x => ?_⟩
    rw [← mul_sub, e]
    ring

private theorem deg_mul {k l : ℕ} {f g : ℝ → ℝ} (hf : Degree k f) (hg : Degree l g) :
    Degree (k+l) (fun x => f x * g x) := by
  induction k generalizing f with
  | zero =>
    rw [zero_add, show (fun x => f x * g x) = (fun x => f 0 * g x) from
      funext (fun x => congrArg (· * g x) (hf x 0))]
    exact deg_scale hg _
  | succ k ih =>
    rw [Nat.succ_add]
    intro a
    obtain ⟨p,hp,ep⟩ := hf a
    obtain ⟨q,hq,eq⟩ := deg_succ hg a
    refine ⟨_,deg_add (ih hp) (deg_mono (deg_scale hq (f a)) (by omega)),fun x => ?_⟩
    change f x * g x - f a * g a = (x-a)*(p x * g x + f a * q x)
    rw [mul_add, ← mul_assoc, ← ep, mul_left_comm (x-a) (f a), ← eq]
    ring

private theorem deg_eq {k : ℕ} {f g : ℝ → ℝ} (hf : Degree k f) (hg : Degree k g)
    {b : ℝ} (hb : 0 < b) (h : ∀ x, 0 < x → x < b → f x = g x) : f = g := by
  induction k generalizing f g b with
  | zero =>
    funext x
    exact (hf x (b/2)).trans ((h _ (half_pos hb) (half_lt_self hb)).trans (hg _ _))
  | succ k ih =>
    let a := b/2
    have ha := h a (half_pos hb) (half_lt_self hb)
    obtain ⟨p,hp,ep⟩ := hf a
    obtain ⟨q,hq,eq⟩ := hg a
    have he : p = q := by
      apply ih hp hq (half_pos hb)
      intro x hx hxa
      apply mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_lt hxa))
      rw [← ep,← eq,ha,h x hx (hxa.trans (half_lt_self hb))]
    funext x
    exact sub_left_inj.mp (by rw [← ha] at eq; rw [ep x, eq x, he] :
      f x - f a = g x - f a)

private def Pol (f : ℝ → ℝ) := ∃ k, Degree k f

private theorem pol_add {f g : ℝ → ℝ} (hf : Pol f) (hg : Pol g) :
    Pol (fun z => f z + g z) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  exact ⟨k+l,deg_add (deg_mono hk (by omega)) (deg_mono hl (by omega))⟩

private theorem pol_mul {f g : ℝ → ℝ} (hf : Pol f) (hg : Pol g) :
    Pol (fun z => f z * g z) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  exact ⟨_,deg_mul hk hl⟩

private theorem pol_sum {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ) (h : ∀ i, Pol (f i)) :
    Pol (fun z => ∑ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (show Pol (fun _ => 0) from ⟨0,deg_const 0 0⟩)
  | insert i S hi ih => simp only [sum_insert hi]; exact pol_add (h i) ih

private theorem pol_prod {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ) (h : ∀ i, Pol (f i)) :
    Pol (fun z => ∏ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (show Pol (fun _ => 1) from ⟨0,deg_const 0 1⟩)
  | insert i S hi ih => simp only [prod_insert hi]; exact pol_mul (h i) ih

private theorem interpolate_sum {ι : Type} (S : Finset ι)
    (f g : ι → ℝ → ℝ) (q : ℝ → ℝ) (hf : ∀ i, Pol (f i)) (hg : ∀ i, Pol (g i))
    (hq : Pol q) (hn : ∀ i, ∀ z, 0 < z → z ≤ 1 → 0 < g i z)
    {b : ℝ} (hb : 0 < b) (hle : b ≤ 1)
    (h : ∀ z, 0 < z → z < b → ∑ i ∈ S, f i z / g i z = q z) :
    ∑ i ∈ S, f i 1 / g i 1 = q 1 := by
  classical
  let F (z : ℝ) := ∑ i ∈ S, f i z * ∏ j ∈ S.erase i, g j z
  let G (z : ℝ) := ∏ i ∈ S, g i z
  have eq (z : ℝ) (hz : 0 < z) (hz' : z ≤ 1) :
      F z = (∑ i ∈ S, f i z / g i z) * G z := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    unfold G
    rw [← mul_prod_erase _ _ hi, ← mul_assoc, div_mul_cancel₀ _ (hn i z hz hz').ne']
  have hp : Pol F := pol_sum S (fun i x => f i x * ∏ j ∈ S.erase i, g j x)
    (fun i => pol_mul (hf i) (pol_prod _ _ hg))
  obtain ⟨k,hk⟩ := hp
  obtain ⟨l,hl⟩ := pol_mul hq (pol_prod S g hg)
  have e : F = fun z => q z * G z := by
    apply deg_eq (deg_mono hk (show k ≤ k+l by omega)) (deg_mono hl (by omega)) hb
    intro z hz hz'
    rw [eq z hz (hz'.le.trans hle), h z hz hz']
  have hG : 0 < G 1 := prod_pos (fun i _ => hn i 1 zero_lt_one le_rfl)
  exact mul_right_cancel₀ hG.ne' ((eq 1 zero_lt_one le_rfl).symm.trans (congrFun e 1))
private theorem test_marginal (P : (∀ i, Fin (card i)) → ℝ)
    (y : Fin n) (g : Fin (card y) → ℝ) (hy : y ∉ A)
    (z : ∀ i, Fin (card i)) :
    ∑ v, g v * marg P (insert y A) (Function.update z y v) =
      marg (fun w => g (w y) * P w) A z := by
  classical
  simp only [marg, sum_filter, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  have e (v : Fin (card y)) : (∀ i ∈ insert y A, w i = Function.update z y v i) ↔
      w y = v ∧ (∀ i ∈ A, w i = z i) := by
    simp only [forall_mem_insert,Function.update_self]
    exact and_congr_right fun _ => forall₂_congr fun i hi => by
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hy)]
  simp only [e, ite_and, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]

private noncomputable def signs (E : Finset (Fin n × Fin n))
    (bit : Fin n → Fin n → ℝ) (i : Fin n) :=
    ∏ e ∈ E, ((if i = e.1 then bit e.1 e.2 else (1 : ℝ)) *
               (if i = e.2 then bit e.1 e.2 else (1 : ℝ)))

private theorem signs_prod (E : Finset (Fin n × Fin n))
    (bit : Fin n → Fin n → ℝ) (S : Finset (Fin n)) :
    (∏ i ∈ S, signs E bit i) =
    ∏ e ∈ E, ((if e.1 ∈ S then bit e.1 e.2 else (1 : ℝ)) *
               (if e.2 ∈ S then bit e.1 e.2 else (1 : ℝ))) := by
  unfold signs
  rw [prod_comm]
  simp only [prod_mul_distrib,prod_ite_eq']

private theorem sign_cut {E : Finset (Fin n × Fin n)}
    {bit bit' : Fin n → Fin n → ℝ} {i j : Fin n} (S : Finset (Fin n))
    (e : (i,j) ∈ E) (cut : ¬ (i ∈ S ↔ j ∈ S))
    (diff : bit' i j = -bit i j)
    (same : ∀ a b, (a,b) ≠ (i,j) → bit' a b = bit a b) :
    (∏ k ∈ S, signs E bit' k) = -(∏ k ∈ S, signs E bit k) := by
  rw [signs_prod,signs_prod,← mul_prod_erase _ _ e,← mul_prod_erase _ _ e]
  let z (b : Fin n → Fin n → ℝ) (u : Fin n × Fin n) :=
    (if u.1 ∈ S then b u.1 u.2 else 1) * (if u.2 ∈ S then b u.1 u.2 else 1)
  have eq : ∏ u ∈ E.erase (i,j), z bit' u = ∏ u ∈ E.erase (i,j), z bit u := by
    refine prod_congr rfl fun u hu => ?_
    unfold z
    rw [same _ _ (ne_of_mem_erase hu)]
  change z bit' (i,j) * (∏ u ∈ E.erase (i,j), z bit' u) =
    -(z bit (i,j) * (∏ u ∈ E.erase (i,j), z bit u))
  rw [eq,← neg_mul]
  congr 1
  simp only [z,diff]
  split_ifs <;> first | ring1 | tauto

private abbrev Shade (n : ℕ) := Fin n → Bool
private abbrev Colors (n m : ℕ) := Fin (Fintype.card (Fin m × Shade n))

variable {m : ℕ}
private noncomputable def paint (n m : ℕ) := Fintype.equivFin (Fin m × Shade n)
private noncomputable def core (v : Colors n m) : Fin m := ((paint n m).symm v).1
private noncomputable def tint (v : Colors n m) (j : Fin n) : ℝ :=
  if ((paint n m).symm v).2 j then 1 else -1
private noncomputable def toggle (v : Colors n m) (j : Fin n) : Colors n m :=
  let z := (paint n m).symm v
  paint n m (z.1, Function.update z.2 j (!z.2 j))
private theorem toggled (v : Colors n m) (j : Fin n) :
    toggle (toggle v j) j = v ∧ core (toggle v j) = core v ∧
    tint (toggle v j) j = -tint v j ∧
    (∀ i, i ≠ j → tint (toggle v j) i = tint v i) := by
  simp only [toggle,core,tint,Equiv.symm_apply_apply,Function.update_self,
    Function.update_idem,Bool.not_not,Function.update_eq_self,Prod.mk.eta,
    Equiv.apply_symm_apply,true_and]
  constructor
  · cases ((paint n m).symm v).2 j <;> simp
  intro i hi
  rw [Function.update_of_ne hi]

private abbrev Scene (n m : ℕ) := Fin n → Colors n m

private noncomputable def reverseBit (w : Scene n m) (i j : Fin n) : Scene n m :=
  Function.update w i (toggle (w i) j)

private theorem reverse_prop (w : Scene n m) (i j : Fin n) :
    reverseBit (reverseBit w i j) i j = w ∧ core ∘ reverseBit w i j = core ∘ w ∧
    tint (reverseBit w i j i) j = -tint (w i) j ∧
    (∀ a b, (a,b) ≠ (i,j) → tint (reverseBit w i j a) b = tint (w a) b) := by
  have h := toggled (w i) j
  simp only [reverseBit,Function.update_self,Function.update_idem,h.1,Function.update_eq_self]
  refine ⟨trivial,?_,h.2.2.1,?_⟩
  · funext a
    by_cases e : a = i
    · subst a; simp [h.2.1]
    simp [e]
  intro a b ne
  by_cases e : a = i
  · subst a
    rw [Function.update_self]
    exact h.2.2.2 b (fun e => ne (by rw [e]))
  rw [Function.update_of_ne e]

private theorem vanish {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (u : ι → ι) (inv : ∀ w, u (u w) = w) (mem : ∀ w ∈ s, u w ∈ s)
    (neg : ∀ w, f (u w) = -f w) : ∑ w ∈ s, f w = 0 := by
  apply sum_involution (fun w _ => u w)
  · intro w _; rw [neg]; ring
  · intro w _ h e
    have he := neg w
    rw [e] at he
    exact h (by linarith)
  · exact mem
  · exact fun w _ => inv w

private noncomputable def wide (M : Model G (fun _ => Fin m)) :
    Model G (fun _ => Colors n m) where
  cpt i w v := M.cpt i (core ∘ w) (core v) / Fintype.card (Shade n)
  local_ i w w' h := by rw [M.local_ _ (core ∘ w) (core ∘ w') (fun j hj => congrArg core (h j hj))]
  pos i w v := div_pos (M.pos _ _ _) (Nat.cast_pos.mpr Fintype.card_pos)
  norm i w := by
    rw [← (paint n m).sum_comp, Fintype.sum_prod_type]
    have h : (Fintype.card (Shade n) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    simp only [core,Equiv.symm_apply_apply,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ h,M.norm]

private theorem core_update (w : Scene n m) (i : Fin n) (v : Colors n m) :
    core ∘ Function.update w i v = Function.update (core ∘ w) i (core v) := by
  funext j
  by_cases e : j = i <;> simp [e]

private noncomputable def tagSet (S : Finset (Fin n)) : Finset (Fin n → Shade n) :=
  univ.filter fun b => ∀ i ∈ S, b i = fun _ => false

private theorem expand_sum (S : Finset (Fin n)) (x : Scene n m) (f : (Fin n → Fin m) → ℝ) :
    (∑ z ∈ agree S x, f (core ∘ z)) =
      ((tagSet S).card : ℝ) * marg f S (core ∘ x) := by
  classical
  let enc := paint n m
  let tag (z : Scene n m) (i : Fin n) := (enc.symm (z i)).2
  let pack (w : Fin n → Fin m) (b : Fin n → Shade n) (i : Fin n) :=
    enc (w i,if i ∈ S then tag x i else b i)
  let unpack (z : Scene n m) (i : Fin n) := if i ∈ S then (fun _ => false) else tag z i
  have cp (w b) : core ∘ pack w b = w := by funext i; simp [core,pack,enc]
  rw [marg_eq_agree,← nsmul_eq_mul,← sum_const,← sum_product']
  apply sum_nbij' (fun z => (unpack z,core ∘ z)) (fun p => pack p.2 p.1)
  · intro z hz
    refine mem_product.mpr ⟨by simp [tagSet,unpack]; intros; simp_all,?_⟩
    exact mem_agree.mpr fun i hi => congrArg core (mem_agree.mp hz i hi)
  · intro p hp
    refine mem_agree.mpr fun i hi => ?_
    have h : p.2 i = core (x i) := mem_agree.mp (mem_product.mp hp).2 _ hi
    simp [pack,h,hi,tag,core,enc]
  · intro z hz
    funext i
    by_cases h : i ∈ S
    · simp [pack,h,tag,core,enc,mem_agree.mp hz i h]
    · simp [pack,h,tag,core,enc,unpack]
  · intro p hp
    refine Prod.ext ?_ (cp _ _)
    funext i
    have ht := (mem_product.mp hp).1
    simp only [tagSet,mem_filter,mem_univ,true_and] at ht
    by_cases h : i ∈ S
    · exact (ite_eq_left h).trans (ht i h).symm
    simp [unpack,tag,pack,h]
  · intro z _; rfl

private theorem wide_marg (M : Model G (fun _ => Fin m)) (S : Finset (Fin n))
    (x : Scene n m) (f : (Fin n → Fin m) → ℝ) :
    marg (fun z => (wide M).joint z * f (core ∘ z)) S x =
      ((tagSet S).card / (Fintype.card (Shade n) : ℝ)^n) *
      marg (fun z => M.joint z * f z) S (core ∘ x) := by
  rw [marg_eq_agree,div_mul_eq_mul_div,← expand_sum, sum_div]
  apply sum_congr rfl
  intro w _
  simp only [wide,Model.joint,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,div_mul_eq_mul_div]
  rfl

private theorem expand_off (S : Finset (Fin n)) (x : Scene n m) (f : (Fin n → Fin m) → ℝ) :
    (∑ z ∈ off S x, f (core ∘ z)) =
      ((tagSet Sᶜ).card : ℝ) * ∑ z ∈ off S (core ∘ x), f z := by
  have h := expand_sum Sᶜ x f
  simpa [agree,off,marg] using h

private theorem projected_do (hG : Acyclic G) (M : Model G (fun _ => Fin m))
    (x : Scene n m) (D : Finset (Fin n)) (f : (Fin n → Fin m) → ℝ) :
    (∑ z, (wide M).doJoint D x z * f (core ∘ z)) =
      ∑ z, M.doJoint D (core ∘ x) z * f z := by
  let W := univ \ D
  let c := (tagSet D).card / (Fintype.card (Shade n) : ℝ)^W.card
  have expand (g : (Fin n → Fin m) → ℝ) :
      (∑ z, (wide M).doJoint D x z * g (core ∘ z)) =
        c * ∑ z, M.doJoint D (core ∘ x) z * g z := by
    let h (z : Fin n → Fin m) := (∏ i ∈ W, M.cpt i z (z i)) * g z
    have eq : (∑ z, M.doJoint D (core ∘ x) z * g z) = marg h D (core ∘ x) := by
      simp only [Model.doJoint,marg,h,W,sum_filter,ite_mul,zero_mul]
    rw [eq]
    unfold c
    rw [div_mul_eq_mul_div,← expand_sum,sum_div]
    simp only [wide,Model.doJoint,prod_div_distrib,prod_const,agree,sum_filter,h,W,
      ite_mul,zero_mul,div_mul_eq_mul_div]
    rfl
  have one := expand (fun _ => 1)
  simp only [mul_one, Model.sum_doJoint _ hG] at one
  rw [expand,← one,one_mul]

variable {a : Fin n} {H : Finset (Fin n)}
private abbrev Vec (n m : ℕ) := Fin n → Fin m

private structure Test (G : Graph (Fin n)) where
  k : ℕ
  M : Model G (fun _ => Fin k)
  x : Vec n k
  K : Fin n → Vec n k → ℝ
  loc : ∀ i z w, (∀ j ∈ insert i (G i), z j = w j) → K i z = K i w
  bd : ∀ i z, |K i z| ≤ 1

private def Center (P : Test G) (a : Fin n) :=
  ∀ z, ∑ v, P.M.cpt a z v * P.K a (Function.update z a v) = 0

private noncomputable def rhsV (H D : Finset (Fin n)) (P : Test G) :=
  ∑ w, P.M.doJoint D P.x w * ∏ i ∈ H, P.K i w

private noncomputable def zipVal (m k : ℕ) := Fintype.equivFin (Fin m × Fin k)
private abbrev Zip (m k : ℕ) := Fin (Fintype.card (Fin m × Fin k))
variable {k : ℕ}

private noncomputable def fstV (w : Fin n → Zip m k) : Vec n m :=
  fun i => ((zipVal m k).symm (w i)).1
private noncomputable def sndV (w : Fin n → Zip m k) : Vec n k :=
  fun i => ((zipVal m k).symm (w i)).2
private noncomputable def zipV (u : Vec n m) (v : Vec n k) : Fin n → Zip m k :=
  fun i => zipVal m k (u i,v i)

private theorem fz (u : Vec n m) (v : Vec n k) : fstV (zipV u v) = u := by
  funext i; simp [fstV,zipV]
private theorem sz (u : Vec n m) (v : Vec n k) : sndV (zipV u v) = v := by
  funext i; simp [sndV,zipV]

private theorem zipSum (x : Fin n → Zip m k) (S : Finset (Fin n))
    (f : Vec n m → ℝ) (g : Vec n k → ℝ) :
    marg (fun w => f (fstV w) * g (sndV w)) S x =
    marg f S (fstV x) * marg g S (sndV x) := by
  simp only [marg_eq_agree, sum_mul_sum]
  rw [← sum_product']
  symm
  apply sum_nbij' (fun z => zipV z.1 z.2) (fun w => (fstV w,sndV w))
  · rintro ⟨u,v⟩ h
    obtain ⟨hu,hv⟩ := mem_product.mp h; dsimp only at hu hv
    refine mem_agree.mpr fun i hi => ?_
    simp only [zipV,mem_agree.mp hu i hi,mem_agree.mp hv i hi,fstV,sndV,
      Prod.mk.eta,Equiv.apply_symm_apply]
  · intro w h
    refine mem_product.mpr ⟨mem_agree.mpr ?_,mem_agree.mpr ?_⟩ <;>
      intro i hi <;> simp [fstV,sndV,mem_agree.mp h i hi]
  · rintro ⟨u,v⟩ _
    simp [fz,sz]
  · intro w _
    funext i; simp [zipV,fstV,sndV]
  · rintro ⟨u,v⟩ _
    simp [fz,sz]

private theorem zipOne (f : Fin m → ℝ) (g : Fin k → ℝ) :
    (∑ v : Zip m k, f ((zipVal m k).symm v).1 * g ((zipVal m k).symm v).2) =
    (∑ v, f v) * ∑ v, g v := by
  rw [← Equiv.sum_comp (zipVal m k)]
  simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type,← mul_sum,← sum_mul]

private noncomputable abbrev pairTest (P Q : Test G) : Test G where
  k := Fintype.card (Fin P.k × Fin Q.k)
  M := {
    cpt := fun i z v => P.M.cpt i (fstV z) ((zipVal P.k Q.k).symm v).1 *
      Q.M.cpt i (sndV z) ((zipVal P.k Q.k).symm v).2
    local_ := by
      intro i z w h
      rw [P.M.local_ i (fstV z) (fstV w) (by intro j hj; simp [fstV,h j hj]),
        Q.M.local_ i (sndV z) (sndV w) (by intro j hj; simp [sndV,h j hj])]
    pos := fun _ _ _ => mul_pos (P.M.pos _ _ _) (Q.M.pos _ _ _)
    norm := by
      intro i z
      rw [zipOne, P.M.norm,Q.M.norm,one_mul]
  }
  x := zipV P.x Q.x
  K := fun i z => P.K i (fstV z) * Q.K i (sndV z)
  loc := by
    intro i z w h
    rw [P.loc i (fstV z) (fstV w) (by intro j hj; simp [fstV,h j hj]),
      Q.loc i (sndV z) (sndV w) (by intro j hj; simp [sndV,h j hj])]
  bd := by
    intro i z
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (P.bd _ _)).trans (Q.bd _ _)

private theorem pair_center (P Q : Test G) (a) (h : Center P a ∨ Center Q a) :
    Center (pairTest P Q) a := by
  intro z
  change Fin n → Zip P.k Q.k at z
  have ef (v : Zip P.k Q.k) :
      fstV (Function.update z a v) =
      Function.update (fstV z) a ((zipVal P.k Q.k).symm v).1 := by
    funext j
    by_cases hj : j = a <;> simp [hj,fstV]
  have eg (v : Zip P.k Q.k) :
      sndV (Function.update z a v) =
      Function.update (sndV z) a ((zipVal P.k Q.k).symm v).2 := by
    funext j
    by_cases hj : j = a <;> simp [hj,sndV]
  simp only [pairTest,ef,eg]
  refine Eq.trans ?_ ((zipOne
    (fun v => P.M.cpt a (fstV z) v * P.K a (Function.update (fstV z) a v))
    (fun v => Q.M.cpt a (sndV z) v * Q.K a (Function.update (sndV z) a v))).trans ?_)
  · apply sum_congr rfl; intros; ring
  rcases h with h|h
  · rw [h,zero_mul]
  · rw [h,mul_zero]

private theorem pair_rhs (P Q : Test G) (H D : Finset (Fin n)) :
    rhsV H D (pairTest P Q) = rhsV H D P * rhsV H D Q := by
  let g (U : Test G) (z : Vec n U.k) :=
    (∏ i ∈ univ \ D, U.M.cpt i z (z i)) * ∏ i ∈ H, U.K i z
  have e (U : Test G) : rhsV H D U = marg (g U) D U.x := by
    simp only [rhsV,Model.doJoint,marg,g,sum_filter,ite_mul,zero_mul]
  have eq : g (pairTest P Q) = fun z => g P (fstV z) * g Q (sndV z) := by
    funext z
    simp only [g,pairTest,prod_mul_distrib,fstV,sndV]
    ring
  rw [e,e,e,eq,zipSum]
  simp [fz,sz]

private theorem projected_adjust (M : Model G (fun _ => Fin m))
    (x : Scene n m) (ha : t ∉ A) (tb : t ∉ B) (hab : Disjoint A B) (f : (Fin n → Fin m) → ℝ) :
    (∑ z ∈ off (A ∪ B) x, cond (wide M).joint A {t} z *
      (inner (wide M).joint t A B z * f (core ∘ z))) =
    ∑ z ∈ off (A ∪ B) (core ∘ x), cond M.joint A {t} z *
      (inner M.joint t A B z * f z) := by
  let r (S : Finset (Fin n)) := (tagSet S).card / (Fintype.card (Shade n) : ℝ)^n
  let h := (r (B ∪ insert t A) / r (insert t A)) * (r {t} / r ∅) * (tagSet ({t} : Finset _)ᶜ).card
  let c := (r (A ∪ {t}) / r {t}) * h * (tagSet (A ∪ B)ᶜ).card
  have wc (z : Scene n m) (U V : Finset (Fin n)) :
      cond (wide M).joint U V z = r (U ∪ V) / r V * cond M.joint U V (core ∘ z) := by
    have e (S : Finset (Fin n)) : marg (wide M).joint S z = r S * marg M.joint S (core ∘ z) := by
      simpa only [mul_one] using wide_marg M S z (fun _ => 1)
    rw [cond,cond,e,e,div_mul_div_comm]

  have wi (z : Scene n m) : inner (wide M).joint t A B z = h * inner M.joint t A B (core ∘ z) := by
    unfold inner h
    rw [mul_assoc _ ((tagSet ({t} : Finset _)ᶜ).card : ℝ),← expand_off,mul_sum]
    apply sum_congr rfl
    intro w _
    rw [wc,wc,union_empty]; ring
  have expand (g : (Fin n → Fin m) → ℝ) :
      (∑ z ∈ off (A ∪ B) x, cond (wide M).joint A {t} z *
        (inner (wide M).joint t A B z * g (core ∘ z))) =
      c * ∑ z ∈ off (A ∪ B) (core ∘ x), cond M.joint A {t} z *
        (inner M.joint t A B z * g z) := by
    unfold c
    rw [mul_assoc _ ((tagSet (A ∪ B)ᶜ).card : ℝ),← expand_off, mul_sum]
    apply sum_congr rfl
    intro z _
    rw [wc,wi]
    ring
  have one := expand (fun _ => 1)
  simp only [mul_one,weight_sum _ (joint_pos _) ha tb hab] at one
  rw [expand,← one,one_mul]

private theorem wvalid (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ) (x : ∀ i, Fin (card i)) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) {t} z *
      (inner M.joint t (R 2) (R 3) z *
      (marg (fun w => g (w y) * M.joint w) (insert t (R 3)) z / marg M.joint (insert t (R 3)) z))) =
      ∑ w, g (w y) * M.doJoint {t} x w := by
  classical
  obtain ⟨ty,_,_,ya,yb,_⟩ := apart hr
  have yu : y ∉ R 2 ∪ R 3 := by simp [ya,yb]
  have eq (v : Fin (card y)) :
      (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) {t} z *
        (inner M.joint t (R 2) (R 3) z *
          (marg M.joint (insert y (insert t (R 3))) (Function.update z y v) /
            marg M.joint (insert t (R 3)) z))) =
      marg (M.doJoint {t} x) (insert y ∅) (Function.update x y v) := by
    have e := hv card M (Function.update x y v)
    rw [eval_score hr,score,Model.effect,M.doJoint_congr {t} (x0' := x)
      (by simp [Function.update_of_ne ty])] at e
    rw [insert_empty,← e]
    apply sum_nbij' (fun z => Function.update z y v) (fun z => Function.update z y (x y))
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at *
      intro i hi
      by_cases h : i = y
      · subst i; simp
      simp [Function.update_of_ne h,hz i hi]
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at *
      intro i hi
      by_cases h : i = y
      · subst i; simp
      simpa [Function.update_of_ne h] using hz i hi
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at hz
      have h := hz y yu
      simp [← h]
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at hz
      have h := hz y yu
      rw [Function.update_self] at h
      simp [← h]
    · intro z _
      have cm (S H) (h : y ∉ S ∪ H) :
          cond M.joint S H (Function.update z y v) = cond M.joint S H z :=
        cond_congr _ _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi h) _ _
      rw [cm (R 2) _ (by simp [ya,ty.symm]),innerEq _ (by simp [ya,yb]) ty.symm]
      simp only [cond]
      rw [← insert_eq, marg_congr M.joint (insert t (R 3)) (z' := z)
        (z := Function.update z y v) (fun i hi => Function.update_of_ne
          (ne_of_mem_of_not_mem hi (by simp [yb,Ne.symm ty])) _ _)]
  have e := congrArg (fun f : Fin (card y) → ℝ => ∑ v, g v * f v) (funext eq)
  rw [test_marginal _ _ _ (notMem_empty _) _,marg_empty] at e
  rw [← e]
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := off _ _)]
  apply sum_congr rfl
  intro z _
  rw [← test_marginal M.joint y g (by simp [yb,Ne.symm ty]) z, sum_div, mul_sum, mul_sum]
  apply sum_congr rfl
  intro v _
  ring

private theorem transfer3 (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ)
    (x : ∀ i, Fin (card i)) (H : Finset (Fin n))
    (L : (i : Fin n) → (∀ j, Fin (card j)) → Fin (card i) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w')
    (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0)
    (small : ∀ i w v, -1 ≤ L i w v)
    (D : Finset (Fin n)) (ht : t ∈ H) (hd : D = {t})
    (zero : ∀ S : Finset (Fin n), S ≠ H → ∀ z,
      marg (fun w => g (w y) * M.joint w * ∏ i ∈ S, L i w (w i)) (insert t (R 3)) z = 0)
    (target : ∀ S : Finset (Fin n), Disjoint S D → S ≠ H →
      ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ S, L i w (w i) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) {t} z *
      (inner M.joint t (R 2) (R 3) z *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) (insert t (R 3)) z /
        marg M.joint (insert t (R 3)) z))) =
      0 := by
  classical
  let f (w : ∀ i, Fin (card i)) (i : Fin n) := L i w (w i)
  let U := univ \ D
  let K (s : ℝ) (w : ∀ i, Fin (card i)) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : ∀ i, Fin (card i)) := M.joint w * ∏ i, K s w i
  let q (z : ∀ i, Fin (card i)) :=
    marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, f w i) (insert t (R 3)) z
  let goal := (0:ℝ)
  have expn (s : ℝ) (w : ∀ i, Fin (card i)) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : ∀ i, Fin (card i)) :
      marg (fun w => g (w y) * P s w) (insert t (R 3)) z = (1-s)^H.card * q z := by
    simp only [P,expn,marg,mul_sum]
    rw [sum_comm, sum_eq_single_of_mem H (mem_powerset.mpr (subset_univ _))]
    · simp only [q,marg,mul_sum]
      apply sum_congr rfl
      intro w _
      ring
    · intro J _ ne
      have h := congrArg ((1-s)^J.card * ·) (zero J ne z)
      simp only [marg,mul_sum,mul_zero] at h
      rw [← h]
      apply sum_congr rfl
      intro w _
      change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
      ring
  have ex (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1) :
      ∃ N : Model G (fun i => Fin (card i)), N.joint = P s ∧
        ∑ w, g (w y) * N.doJoint D x w = (1-s)^H.card * goal := by
    let N : Model G (fun i => Fin (card i)) := {
      cpt := fun i w v => M.cpt i w v * ((1-s) * L i w v + 1)
      local_ := by intro i w w' h; rw [M.local_ _ _ _ h,loc _ _ _ h]
      pos := by
        intro i w v
        apply mul_pos (M.pos _ _ _)
        linarith [mul_le_mul_of_nonneg_left (small i w v) (sub_nonneg.mpr hs')]
      norm := by
        intro i w
        simp only [mul_add,mul_one,mul_left_comm (M.cpt i w _) (1-s),sum_add_distrib,
          ← mul_sum,norm,M.norm,mul_zero,zero_add]
    }
    refine ⟨N,?_,?_⟩
    · funext w
      simp only [N, P, Model.joint,prod_mul_distrib]
      rfl
    have ed (w) : N.doJoint D x w = M.doJoint D x w * ∏ i ∈ U, K s w i := by
      simp only [Model.doJoint,N,prod_mul_distrib]
      split
      · rfl
      · rw [zero_mul]
    simp only [ed,expn,mul_sum]
    rw [sum_comm]
    rw [show goal = 0 from rfl,mul_zero]
    apply sum_eq_zero
    intro J hJ
    have ne : J ≠ H := by
      rintro rfl
      exact (mem_sdiff.mp (mem_powerset.mp hJ ht)).2 (by simp [hd])
    have h := congrArg ((1-s)^J.card * ·) (target J (disjoint_left.mpr fun _ hi =>
      (mem_sdiff.mp (mem_powerset.mp hJ hi)).2) ne)
    simp only [mul_sum,mul_zero] at h
    rw [← h]
    apply sum_congr rfl
    intro w _
    change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
    ring

  let a := R 2
  let b := R 3
  let Z := (∀ i, Fin (card i)) × Fin (card t)
  let u (z : Z) := Function.update z.1 t z.2
  let numer (z : Z) (s : ℝ) :=
    marg (P s) (a ∪ {t}) z.1 * ((marg (P s) (b ∪ insert t a) (u z) * marg (P s) ({t} ∪ ∅) (u z)) * q z.1)
  let denom (z : Z) (s : ℝ) :=
    marg (P s) {t} z.1 * ((marg (P s) (insert t a) (u z) * marg (P s) ∅ (u z)) * marg (P s) (insert t b) z.1)
  have pol (S : Finset (Fin n)) (z : ∀ i, Fin (card i)) :
      Pol (fun s => marg (P s) S z) := by
    apply pol_sum _ (fun w s => P s w)
    intro w
    refine pol_mul ⟨0,deg_const 0 _⟩ (pol_prod _ (fun i s => K s w i) ?_)
    intro i
    refine ⟨1,fun u => ⟨_,deg_const 0 (-f w i),?_⟩⟩
    intro s
    unfold K
    ring

  have frac (z s) :
      numer z s / denom z s = cond (P s) a {t} z.1 *
        ((cond (P s) b (insert t a) (u z) * cond (P s) {t} ∅ (u z)) * (q z.1 / marg (P s) (insert t b) z.1)) := by
    simp only [numer,denom,cond,div_mul_div_comm]
  have h : ∑ z ∈ (off (a ∪ b) x ×ˢ univ), numer z 1 / denom z 1 = goal := by
    apply interpolate_sum _ numer denom (fun _ => goal)
      (fun z => pol_mul (pol _ _) (pol_mul (pol_mul (pol _ _) (pol _ _)) ⟨0,deg_const _ _⟩))
      (fun z => pol_mul (pol _ _) (pol_mul (pol_mul (pol _ _) (pol _ _)) (pol _ _)))
      ⟨0,deg_const 0 _⟩ _ zero_lt_one le_rfl
    · intro s hs hs'
      obtain ⟨N,e,he⟩ := ex s hs hs'.le
      have eq := wvalid hr hv N g x
      subst D; rw [he,e] at eq
      apply mul_left_cancel₀ (pow_pos (sub_pos.mpr hs') H.card).ne'
      rw [← eq,mul_sum,sum_product]
      apply sum_congr rfl
      intro z _
      rw [inner_sum,sum_mul,mul_sum]
      apply sum_congr rfl
      intro j _
      rw [frac,signed]
      dsimp only [a,b,u]
      ring
    · intro z s hs hs'
      obtain ⟨N,e,_⟩ := ex s hs hs'
      unfold denom
      rw [← e]
      exact mul_pos (positive_margin _ _ _) (mul_pos (mul_pos (positive_margin _ _ _) (positive_margin _ _ _)) (positive_margin _ _ _))
  have ep : P 1 = M.joint := by funext w; simp [P,K]
  rw [sum_product] at h
  simp only [frac,ep,u] at h
  simp only [inner_sum,sum_mul,mul_sum]
  exact h

structure Group3 (G : Graph (Fin n)) (A : Finset (Fin n)) (t y : Fin n) where
  H : Finset (Fin n)
  E : Finset (Fin n × Fin n)
  start : y ∈ H
  edge : ∀ e ∈ E, e.1 ∈ H ∧ e.2 ∈ H ∧ e.1 ∉ A ∧ e.1 ∈ G e.2
  exit : ∀ i ∈ H, i ∉ A → i ≠ y → ∃ j, (i,j) ∈ E
  connected : ∀ S ⊆ H, y ∈ S → (∀ e ∈ E, e.1 ∈ S ↔ e.2 ∈ S) → S = H

private noncomputable def flag3 (N : Group3 G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (i : Fin n) (w : Scene n m) : ℝ :=
  if i ∈ N.H then K i (core ∘ w) *
    ((if i = y then tint (w y) y else 1) * signs N.E (tint ∘ w) i) else 0

private theorem flag3_prod (N : Group3 G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (S : Finset (Fin n)) (hs : S ⊆ N.H)
    (w : Scene n m) :
    (∏ i ∈ S, flag3 N K i w) = (∏ i ∈ S, K i (core ∘ w)) *
    ((if y ∈ S then tint (w y) y else 1) * ∏ i ∈ S, signs N.E (tint ∘ w) i) := by
  unfold flag3
  rw [prod_congr rfl (fun i hi => ite_eq_left (hs hi))]
  simp only [prod_mul_distrib,prod_ite_eq']

private theorem flag3_all (N : Group3 G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (w : Scene n m) :
    tint (w y) y * (∏ i ∈ N.H, flag3 N K i w) = ∏ i ∈ N.H, K i (core ∘ w) := by
  have sq (a b : Fin n) : tint (w a) b * tint (w a) b = 1 := by
    unfold tint; split <;> norm_num
  rw [flag3_prod N K _ Subset.rfl,ite_eq_left N.start, signs_prod]
  have eq : (∏ e ∈ N.E,
    ((if e.1 ∈ N.H then tint (w e.1) e.2 else 1) *
    (if e.2 ∈ N.H then tint (w e.1) e.2 else 1))) = 1 := by
    apply prod_eq_one
    intro e he
    rw [ite_eq_left (N.edge e he).1,ite_eq_left (N.edge e he).2.1,sq]
  simp only [Function.comp_apply,eq,mul_one]
  rw [mul_left_comm, sq, mul_one]

private theorem no_loop8 (hG : Acyclic G) (N : Group3 G A t y) (i : Fin n) :
    (i,i) ∉ N.E := by
  obtain ⟨r,hr⟩ := hG
  exact fun h => lt_irrefl _ (hr i i (N.edge _ h).2.2.2)

private theorem flag3_zero (hG : Acyclic G) (hy : y ∉ A)
    (N : Group3 G A t y) (K : Fin n → (Fin n → Fin m) → ℝ)
    (S : Finset (Fin n)) (ne : S ≠ N.H)
    (D : Finset (Scene n m)) (P : Scene n m → ℝ)
    (hD : ∀ i ∉ A, i ∈ N.H → ∀ j w, w ∈ D → reverseBit w i j ∈ D)
    (hP : ∀ i ∉ A, i ∈ N.H → ∀ j w, P (reverseBit w i j) = P w) :
    ∑ w ∈ D, tint (w y) y * P w * ∏ i ∈ S, flag3 N K i w = 0 := by
  classical
  by_cases sub : S ⊆ N.H
  case neg =>
    obtain ⟨i,hi,ni⟩ := not_subset.mp sub
    exact sum_eq_zero fun w _ => by rw [prod_eq_zero hi (by simp [flag3,ni]),mul_zero]
  have nt (i) (h : i ∈ N.H) := h
  by_cases ys : y ∈ S
  · have h : ∃ e ∈ N.E, ¬ (e.1 ∈ S ↔ e.2 ∈ S) := by
      by_contra hn
      exact ne (N.connected _ sub ys fun e he => by_contra fun n => hn ⟨e,he,n⟩)
    obtain ⟨⟨i,j⟩,e,cut⟩ := h
    have ia : i ∉ A := (N.edge _ e).2.2.1
    have it : i ∈ N.H := nt i (N.edge _ e).1
    apply vanish D _ (fun w => reverseBit w i j) (fun w => (reverse_prop w i j).1) (hD i ia it j)
    intro w
    have r := reverse_prop w i j
    have yy : (y,y) ≠ (i,j) := fun h => no_loop8 hG N y (h.symm ▸ e)
    rw [flag3_prod _ _ _ sub,flag3_prod N K S sub w, hP i ia it, r.2.1, r.2.2.2 _ _ yy,
      sign_cut (bit' := tint ∘ reverseBit w i j) (bit := tint ∘ w) S e cut r.2.2.1 r.2.2.2]
    ring
  · have yt := nt y N.start
    apply vanish D _ (fun w => reverseBit w y y) (fun w => (reverse_prop w y y).1) (hD y hy yt y)
    intro w
    have r := reverse_prop w y y
    rw [flag3_prod _ _ _ sub,flag3_prod N K S sub w, hP y hy yt, r.2.1, r.2.2.1,ite_eq_right ys]
    have eq (i : Fin n) : signs N.E (tint ∘ reverseBit w y y) i = signs N.E (tint ∘ w) i := by
      apply prod_congr rfl
      intro e he
      have h : (e.1,e.2) ≠ (y,y) := fun h => no_loop8 hG N y (h ▸ he)
      simp only [Function.comp_apply,r.2.2.2 _ _ h]
    simp only [eq,ys,ite_false]
    ring

private theorem flag3_local (N : Group3 G A t y) {K : Fin n → (Fin n → Fin m) → ℝ}
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (i : Fin n) (w w' : Scene n m) (h : ∀ j ∈ insert i (G i), w j = w' j) :
    flag3 N K i w = flag3 N K i w' := by
  have s : signs N.E (tint ∘ w) i = signs N.E (tint ∘ w') i := by
    apply prod_congr rfl
    intro e he
    by_cases ei : i = e.1
    · rw [Function.comp_apply,Function.comp_apply,h e.1 (mem_insert.mpr (Or.inl ei.symm))]
    by_cases ej : i = e.2
    · subst i
      rw [Function.comp_apply,Function.comp_apply,h e.1 (mem_insert_of_mem (N.edge _ he).2.2.2)]
    simp [ei,ej]
  unfold flag3
  rw [s,loc i (core ∘ w) (core ∘ w') (fun j hj => congrArg core (h j hj))]
  by_cases e : i = y
  · subst i; rw [h y (mem_insert_self _ _)]
  simp [e]

private theorem flag3_bound (N : Group3 G A t y) {K : Fin n → (Fin n → Fin m) → ℝ}
    (bound : ∀ i w, |K i w| ≤ 1) (i : Fin n) (w : Scene n m) :
    -1 ≤ flag3 N K i w := by
  have abs (a b : Fin n) : |tint (w a) b| = 1 := by
    unfold tint; split <;> norm_num
  apply (abs_le.mp (show |flag3 N K i w| ≤ 1 from ?_)).1
  unfold flag3
  split
  · rw [abs_mul,abs_mul]
    have h : |signs N.E (tint ∘ w) i| = 1 := by
      unfold signs
      rw [show ∀ (s : Finset (Fin n × Fin n)) (f : Fin n × Fin n → ℝ), |∏ i ∈ s, f i| = ∏ i ∈ s, |f i| by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s h ih => rw [prod_insert h,prod_insert h,abs_mul,ih]]
      apply prod_eq_one
      intro e _
      rw [abs_mul]
      split_ifs <;> simp [abs]
    rw [h]
    split <;> simpa [abs] using bound i (core ∘ w)
  · simp

private theorem flag3_norm (hG : Acyclic G) (N : Group3 G A t y)
    (M : Model G (fun _ => Fin m)) (K : Fin n → (Fin n → Fin m) → ℝ)
    (norm : ∀ i ∈ N.H, i ∈ A → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0)
    (i : Fin n) (w : Scene n m) :
    ∑ v, (wide M).cpt i w v * flag3 N K i (Function.update w i v) = 0 := by
  classical
  by_cases hi : i ∈ N.H
  case neg => simp [flag3,hi]
  by_cases ha : i ∈ A ∧ i ≠ y
  · have sig (v) : signs N.E (tint ∘ Function.update w i v) i = signs N.E (tint ∘ w) i := by
      apply prod_congr rfl
      intro e he
      have ni : e.1 ≠ i := ne_of_mem_of_not_mem ha.1 (N.edge e he).2.2.1 |>.symm
      simp only [Function.comp_apply,Function.update_of_ne ni]
    simp only [flag3,ite_eq_left hi,ite_eq_right ha.2,sig,wide,one_mul,core_update]
    rw [← (paint n m).sum_comp,Fintype.sum_prod_type]
    simp only [core,Equiv.symm_apply_apply,sum_const,card_univ,nsmul_eq_mul]
    have nn := norm i hi ha.1 (core ∘ w)
    have hs : (Fintype.card (Shade n) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    rw [← zero_mul (signs N.E (tint ∘ w) i),← nn,sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [← mul_assoc,← mul_assoc,mul_div_cancel₀ _ hs]
  obtain ⟨j,hj⟩ : ∃ j, (i = y ∧ j = y) ∨ ((i,j) ∈ N.E ∧ i ≠ y) := by
    by_cases e : i = y
    · exact ⟨y,Or.inl ⟨e,rfl⟩⟩
    obtain ⟨j,h⟩ := N.exit i hi (fun h => ha ⟨h,e⟩) e
    exact ⟨j,Or.inr ⟨h,e⟩⟩
  apply vanish _ _ (fun v => toggle v j) (fun v => (toggled v j).1) (fun _ _ => mem_univ _)
  intro v
  let z := Function.update w i v
  have eq : Function.update w i (toggle v j) = reverseBit z i j := by simp [reverseBit,z]
  have h := reverse_prop z i j
  have wideeq : (wide M).cpt i w (toggle v j) = (wide M).cpt i w v := by
    simp only [wide,(toggled v j).2.1]
  rw [wideeq,eq]
  change _ = -(_ * flag3 N K i z)
  simp only [flag3,ite_eq_left hi,h.2.1]
  rcases hj with ⟨rfl,rfl⟩|⟨e,iy⟩
  · have sig : signs N.E (tint ∘ reverseBit z j j) j = signs N.E (tint ∘ z) j := by
      apply prod_congr rfl
      intro a he
      have ne : (a.1,a.2) ≠ (j,j) := fun h => no_loop8 hG N j (h ▸ he)
      simp only [Function.comp_apply,h.2.2.2 _ _ ne]
    rw [sig]; simp [h.2.2.1]
  · have ji : j ≠ i := fun e' => no_loop8 hG N i (e' ▸ e)
    have sig := sign_cut (bit' := tint ∘ reverseBit z i j) (bit := tint ∘ z) {i} e
      (by simp [ji]) h.2.2.1 h.2.2.2
    rw [prod_singleton,prod_singleton] at sig
    simp [iy,sig]

theorem network3 (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Group3 G (insert t (R 3)) t y) (ht : t ∈ N.H)
    (M : Model G (fun _ => Fin m)) (x : Fin n → Fin m)
    (K : Fin n → (Fin n → Fin m) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (bound : ∀ i w, |K i w| ≤ 1)
    (norm : ∀ i ∈ N.H, i ∈ insert t (R 3) → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) {t} z *
      (inner M.joint t (R 2) (R 3) z *
      (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w) (insert t (R 3)) z /
        marg M.joint (insert t (R 3)) z))) =
      0 := by
  classical
  obtain ⟨_,ta,_,_,ya,ab⟩ := apart hr
  let z : Scene n m := fun i => paint n m (x i,fun _ => false)
  have zx : core ∘ z = x := by funext i; simp [core,z]
  let L (i : Fin n) (w : Scene n m) (v : Colors n m) := flag3 N K i (Function.update w i v)
  let g (v : Colors n m) := tint v y
  have ll : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w' := by
    intro i w w' h
    funext v
    apply flag3_local N loc
    intro j hj
    by_cases e : j = i
    · subst j; simp
    rw [Function.update_of_ne e,Function.update_of_ne e,h j ((mem_insert.mp hj).resolve_left e)]
  have inv (i j : Fin n) (w : Scene n m) (a : Fin n) :
      (wide M).cpt a (reverseBit w i j) (reverseBit w i j a) = (wide M).cpt a w (w a) := by
    have e := (reverse_prop w i j).2.1
    have h : core (reverseBit w i j a) = core (w a) := congrFun e a
    simp only [wide,e,h]
  have zero (S : Finset (Fin n)) (ne : S ≠ N.H) (v : Scene n m) :
      marg (fun w => g (w y) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) (insert t (R 3)) v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]
    apply flag3_zero hG (by simp [ya,Ne.symm (apart hr).1]) N K S ne
    · intro i hi _ j w hw
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ j w
    exact prod_congr rfl (fun a _ => inv i j w a)
  let D : Finset (Fin n) := {t}
  have target (S : Finset (Fin n)) (_ : Disjoint S D) (ne : S ≠ N.H) :
      ∑ w, g (w y) * (wide M).doJoint D z w * ∏ i ∈ S, L i w (w i) = 0 := by
    simp only [L,Function.update_eq_self]
    apply flag3_zero hG (by simp [ya,Ne.symm (apart hr).1]) N K S ne _ _ (fun _ _ _ _ _ _ => mem_univ _)
    intro i hi it j w
    have h : (∀ a ∈ D, reverseBit w i j a = z a) ↔ ∀ a ∈ D, w a = z a :=
      forall₂_congr fun a ha => by
        rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem ha (show i ∉ D from fun e => hi (mem_insert.mpr (.inl (mem_singleton.mp e)))))]
    simp only [Model.doJoint,h,inv]
    split <;> rfl
  have e := transfer3 hr hv (wide M) g z N.H L ll (flag3_norm hG N M K norm)
    (fun i w v => flag3_bound N bound i _) D ht rfl zero target
  let k (w : Fin n → Fin m) := ∏ i ∈ N.H, K i w
  have e' (P : Scene n m → ℝ) (w : Scene n m) :
      g (w y) * P w * ∏ i ∈ N.H, L i w (w i) = P w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,mul_assoc]
    rw [mul_left_comm,flag3_all]
  have ratio (u : Scene n m) :
      marg (fun w => (wide M).joint w * k (core ∘ w)) (insert t (R 3)) u / marg (wide M).joint (insert t (R 3)) u =
        marg (fun w => M.joint w * k w) (insert t (R 3)) (core ∘ u) / marg M.joint (insert t (R 3)) (core ∘ u) := by
    have h := wide_marg M (insert t (R 3)) u (fun _ => 1)
    simp only [mul_one] at h
    rw [wide_marg,h]
    apply mul_div_mul_left
    intro hz
    rw [hz,zero_mul] at h
    exact (positive_margin _ _ _).ne' h
  simp only [e',ratio] at e
  rw [projected_adjust M z ta (apart hr).2.2.1 ab (fun v => marg (fun w => M.joint w * k w) (insert t (R 3)) v /
    marg M.joint (insert t (R 3)) v),zx] at e
  exact e

private noncomputable def adjusted (M : Model G (fun _ => Fin m))
    (A B : Finset (Fin n)) (t : Fin n) (x : Vec n m) :=
  ∑ z ∈ off B x, cond M.joint B {t} z * inner M.joint t B A z

private noncomputable def left3 (H A B : Finset (Fin n)) (t : Fin n) (P : Test G) :=
  ∑ z ∈ off (B ∪ A) P.x, cond P.M.joint B {t} z * (inner P.M.joint t B A z *
    (marg (fun w => P.M.joint w * ∏ i ∈ H, P.K i w) (insert t A) z / marg P.M.joint (insert t A) z))

private theorem pair3 (P Q : Test G) (H : Finset (Fin n)) :
    left3 H A B t (pairTest P Q) = left3 H A B t P * left3 H A B t Q := by
  let f (U : Test G) (z : Vec n U.k) :=
    cond U.M.joint B {t} z * (inner U.M.joint t B A z *
      (marg (fun w => U.M.joint w * ∏ i ∈ H, U.K i w) (insert t A) z / marg U.M.joint (insert t A) z))
  have e (U : Test G) : left3 H A B t U = marg (f U) (B ∪ A)ᶜ U.x := by
    unfold left3 marg off
    simp [f,marg]
  have val (w : Fin n → Zip P.k Q.k) :
      (pairTest P Q).M.joint w = P.M.joint (fstV w) * Q.M.joint (sndV w) := by
    simp only [Model.joint,prod_mul_distrib,fstV,sndV]
  have mv (S) (w : Fin n → Zip P.k Q.k) :
      marg (pairTest P Q).M.joint S w =
      marg P.M.joint S (fstV w) * marg Q.M.joint S (sndV w) := by
    rw [← zipSum]
    exact congrArg (fun g => marg g S w) (funext val)
  have mk (w : Fin n → Zip P.k Q.k) :
      marg (fun z => (pairTest P Q).M.joint z * ∏ i ∈ H, (pairTest P Q).K i z) (insert t A) w =
      marg (fun z => P.M.joint z * ∏ i ∈ H, P.K i z) (insert t A) (fstV w) *
      marg (fun z => Q.M.joint z * ∏ i ∈ H, Q.K i z) (insert t A) (sndV w) := by
    rw [← zipSum]
    refine congrArg (fun g => marg g (insert t A) w) (funext fun z => ?_)

    rw [val]
    simp only [prod_mul_distrib]
    ring

  have inn (w : Fin n → Zip P.k Q.k) :
      inner (pairTest P Q).M.joint t B A w =
      inner P.M.joint t B A (fstV w) * inner Q.M.joint t B A (sndV w) := by
    have e (U : Test G) (v) : inner U.M.joint t B A v =
        marg (fun z => cond U.M.joint A (insert t B) z * cond U.M.joint {t} ∅ z)
          ({t} : Finset _)ᶜ v := by simp [inner,marg,off]
    rw [e,e,e,← zipSum]
    refine congrArg (fun f => marg f _ w) (funext fun z => ?_)
    simp only [cond,mv,← div_mul_div_comm]
    ring
  have eq : f (pairTest P Q) = fun z => f P (fstV z) * f Q (sndV z) := by
    funext z
    simp only [f,inn,cond,mv,mk,← div_mul_div_comm]
    ring
  rw [e,e,e,eq,zipSum]
  simp [fz,sz]

private def Silent (G : Graph (Fin n)) (H A B : Finset (Fin n)) (t a : Fin n) :=
  ∀ P : Test G, Center P a → left3 H A B t P = 0

theorem hasSilent (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Group3 G (insert t (R 3)) t y) (ht : t ∈ N.H) :
    ∃ a ∈ N.H ∩ R 3, Silent G N.H (R 3) (R 2) t a := by
  by_contra! hn
  let P : Test G := ⟨2,Binary.fair G,fun _ => 0,
    fun i w => if i = t then -bitSign (w t) else 1, by
      intro i z w h
      by_cases e : i = t
      · subst i; simp [h _ (mem_insert_self _ _)]
      simp [e],by intro i z; unfold bitSign; split_ifs <;> norm_num⟩
  have pc : Center P t := by
    intro z
    simp only [P,Binary.fair,ite_true,Function.update_self]
    norm_num [Fin.sum_univ_two,bitSign]
  let L := left3 (G := G) N.H (R 3) (R 2) t
  have work (S : Finset (Fin n)) (hs : S ⊆ N.H ∩ R 3) :
      ∃ Q : Test G, L Q ≠ 0 ∧ (∀ a ∈ S, Center Q a) ∧ Center Q t := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨P,?_,by simp,pc⟩
      have eq : L P = 1 := by
        have h (z : Fin n → Fin 2) (hz : z ∈ off (R 2 ∪ R 3) P.x) :
            marg (fun w => P.M.joint w * ∏ i ∈ N.H, P.K i w) (insert t (R 3)) z =
              marg P.M.joint (insert t (R 3)) z := by
          apply sum_congr rfl
          intro w hw
          simp only [off, mem_filter] at hw hz
          have wt : w t = 0 := (hw.2 t (mem_insert_self _ _)).trans
            (hz.2 t (by simp [(apart hr).2.1,(apart hr).2.2.1]))
          simp [P,wt,bitSign]
        apply Eq.trans _ (weight_sum _ (joint_pos P.M) (apart hr).2.1 (apart hr).2.2.1 (apart hr).2.2.2.2.2 P.x)
        refine sum_congr rfl fun z hz => ?_
        rw [h _ hz,div_self (positive_margin _ _ _).ne',mul_one]
      exact eq ▸ one_ne_zero
    | @insert a S _ ih =>
      obtain ⟨ha,hS⟩ := insert_subset_iff.mp hs
      obtain ⟨Q,hQ,cQ,ct⟩ := ih hS
      obtain ⟨U,hu⟩ := not_forall.mp (hn a ha)
      obtain ⟨cu,nu⟩ := not_imp.mp hu
      refine ⟨pairTest U Q,?_,?_,pair_center U Q _ (.inr ct)⟩
      · unfold L; rw [pair3]; exact mul_ne_zero nu hQ
      intro i hi
      apply pair_center
      rcases mem_insert.mp hi with rfl | hi
      · exact Or.inl cu
      exact Or.inr (cQ _ hi)
  obtain ⟨Q,nq,cq,qt⟩ := work _ Subset.rfl
  apply nq
  apply network3 hG hr hv N ht Q.M Q.x Q.K Q.loc Q.bd
  intro i hi ha
  rcases mem_insert.mp ha with rfl|ha
  · exact qt
  · exact cq i (mem_inter.mpr ⟨hi,ha⟩)
private theorem silent_leaf (hG : Acyclic G) (ht : t ∉ A) (tb : t ∉ B) (hab : Disjoint A B)
    (ah : a ∈ H) (mu : Silent G H A B t a) :
    ∀ i ∈ H, a ∉ G i := by
  classical
  intro i hi e
  obtain ⟨r,h⟩ := hG
  have ne : i ≠ a := (ne_of_apply_ne r (ne_of_lt (h i a e))).symm
  let M : Model G (fun _ => Fin 2) := {
    cpt := fun _ _ _ => 1/2
    local_ := by intros; rfl
    pos := by intros; norm_num
    norm := by intros; norm_num
  }
  let K (j : Fin n) (w : Vec n 2) : ℝ :=
    if j ∈ ({a,i} : Finset (Fin n)) then if w a = 0 then 1 else -1 else 1
  have loc (j z w) (hj : ∀ k ∈ insert j (G j), z k = w k) : K j z = K j w := by
    by_cases hh : j ∈ ({a,i} : Finset (Fin n))
    · have ha : a ∈ insert j (G j) := by
        simp only [mem_insert,mem_singleton] at hh
        rcases hh with rfl|rfl
        · simp
        exact mem_insert_of_mem e
      simp only [K,hj _ ha]
    simp only [K,ite_eq_right hh]
  let P : Test G := ⟨2,M,fun _ => 0,K,loc,by intros; unfold K; split_ifs <;> norm_num⟩
  have cen : Center P a := by
    intro z
    change (∑ v : Fin 2, (1/2 : ℝ) * K a (Function.update z a v)) = 0
    norm_num [Fin.sum_univ_two,K]
  have val (w) : ∏ j ∈ H, K j w = 1 := by
    rw [← mul_prod_erase H _ ah, ← mul_prod_erase (H.erase a) _ (mem_erase.mpr ⟨ne,hi⟩)]
    have p : ∏ j ∈ (H.erase a).erase i, K j w = 1 := by
      apply prod_eq_one
      intro j hj
      simp only [mem_erase] at hj
      simp [K,hj.1,hj.2.1]
    rw [p]; simp [K]; split <;> norm_num
  have div (z : Vec n 2) : marg M.joint (insert t A) z / marg M.joint (insert t A) z = 1 :=
    div_self (positive_margin M (insert t A) z).ne'
  have h0 := mu P cen
  simp only [left3,P,val,mul_one,div,weight_sum _ (joint_pos M) tb ht hab.symm] at h0
  exact one_ne_zero h0

private noncomputable def ratio3 (M : Model G (fun _ => Fin m))
    (A B : Finset (Fin n)) (t a : Fin n) (x : Vec n m) :=
  adjusted M A B t x * (marg (M.doJoint {a} x) (insert t A) x / marg M.joint (insert t A) x)

private theorem evalRatio3 (ha : a ∈ A) (ab : Disjoint A B) (_at : t ∉ A) (tb : t ∉ B)
    (M : Model G (fun _ => Fin m)) (x u : Vec n m) (hu : ∀ i ∉ A, u i = x i) :
    (∑ z ∈ off (B ∪ A) x, cond M.joint B {t} z * (inner M.joint t B A z *
      (marg (fun w => if ∀ j ∈ A, w j = u j then M.joint w / M.cpt a w (w a) else 0)
        (insert t A) z / marg M.joint (insert t A) z))) = ratio3 M A B t a u := by
  classical
  let g (w : Vec n m) := if ∀ j ∈ A, w j = u j then M.joint w / M.cpt a w (w a) else 0
  have eq : marg g (insert t A) u = marg (M.doJoint {a} u) (insert t A) u := by
    simp only [marg_eq_agree]
    apply sum_congr rfl
    intro w hw
    have ww := mem_agree.mp hw
    have hwa : ∀ i ∈ ({a} : Finset (Fin n)), w i = u i := by simpa using ww _ (mem_insert_of_mem ha)
    rw [Model.doJoint,ite_eq_left hwa, show g w = M.joint w / M.cpt a w (w a) from ite_eq_left (fun j h => ww j (mem_insert_of_mem h))]
    rw [Model.joint, ← prod_sdiff (subset_univ ({a} : Finset (Fin n))), prod_singleton,
      mul_div_cancel_right₀ _ (M.pos _ _ _).ne']
  unfold ratio3 adjusted
  rw [sum_mul]
  symm
  have sub : off B u ⊆ off (B ∪ A) x := by
    rw [union_comm]
    intro z hz
    simp only [off,mem_filter,mem_univ,true_and,mem_union,not_or] at hz ⊢
    exact fun i hi => (hz i hi.2).trans (hu i hi.1)
  refine Eq.trans ?_ (sum_subset sub ?_)
  · apply sum_congr rfl
    intro z hz
    simp only [off,mem_filter,mem_univ,true_and] at hz
    have ze : ∀ i ∈ insert t A, z i = u i := fun i hi => hz i (disjoint_left.mp (disjoint_insert_left.mpr ⟨tb,ab⟩) hi)
    rw [mul_assoc, marg_congr M.joint (insert t A) ze, marg_congr g (insert t A) ze,eq]
  · intro z hz nz
    rw [union_comm B A] at hz
    simp only [off,mem_filter,mem_univ,true_and,mem_union,not_or] at hz nz
    have e : marg g (insert t A) z = 0 := by
      rw [marg_eq_agree]
      apply sum_eq_zero
      intro w hw
      apply ite_eq_right
      intro h
      apply nz
      intro i hi
      by_cases hia : i ∈ A
      · exact (mem_agree.mp hw i (mem_insert_of_mem hia)).symm.trans (h i hia)
      exact (hz i ⟨hia,hi⟩).trans (hu i hia).symm
    change _ * (_ * (marg g (insert t A) z / _)) = _
    rw [e,zero_div,mul_zero,mul_zero]

-- The remaining constraint contains neither Y nor the outcome component.
private def Stable3 (G : Graph (Fin n)) (A B : Finset (Fin n)) (t a : Fin n) : Prop :=
  ∀ (m : ℕ) (M : Model G (fun _ => Fin m)) (x u : Vec n m),
    (∀ i, i ≠ a → u i = x i) → ratio3 M A B t a x = ratio3 M A B t a u

private theorem silent_stable (hG : Acyclic G) (ht : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (cover : ∀ i ∈ A, ∃ c ∈ H, i ∈ insert c (G c))
    (ah : a ∈ H) (ha : a ∈ A) (mu : Silent G H A B t a) : Stable3 G A B t a := by
  classical
  intro m M x u hx
  let δ (z w : Vec n m) : ℝ := if w a = z a then 1 else 0
  let r (w : Vec n m) := (δ x w - δ u w) / M.cpt a w (w a)
  let C := 1 + ∑ w, |r w|
  have cp : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => abs_nonneg _)
  let L (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ A, j ≠ a → j ∈ insert i (G i) → w j = x j then 1 else 0
  let K (i : Fin n) (w : Vec n m) := L i w * (if i = a then r w / C else 1)
  have loc (i z w) (h : ∀ j ∈ insert i (G i), z j = w j) : K i z = K i w := by
    have e : L i z = L i w := by
      have hh : (∀ j ∈ A, j ≠ a → j ∈ insert i (G i) → z j = x j) ↔
          (∀ j ∈ A, j ≠ a → j ∈ insert i (G i) → w j = x j) := by
        exact ⟨fun g j hj n e => (h j e).symm.trans (g _ hj n e),
          fun g j hj n e => (h j e).trans (g _ hj n e)⟩
      simp only [L,hh]
    by_cases ei : i = a
    · subst i
      simp only [K,e,r,δ,h a (mem_insert_self _ _),M.local_ a z w
        (fun j hj => h j (mem_insert_of_mem hj))]
    simp only [K,e,ite_eq_right ei]
  have bd (i w) : |K i w| ≤ 1 := by
    have h : |r w / C| ≤ 1 := by
      rw [abs_div,abs_of_pos cp,div_le_one cp]
      exact le_add_of_nonneg_of_le zero_le_one
        (single_le_sum (f := fun z => |r z|) (fun _ _ => abs_nonneg _) (mem_univ w))
    unfold K L
    split_ifs <;> simp [h]
  let P : Test G := ⟨m,M,x,K,loc,bd⟩
  have cen : Center P a := by
    intro z
    change (∑ v, M.cpt a z v * K a (Function.update z a v)) = 0
    have eq (v) : M.cpt a z v * K a (Function.update z a v) =
        (L a z / C) * ((if v = x a then 1 else 0) - (if v = u a then 1 else 0)) := by
      have el : L a (Function.update z a v) = L a z := by
        unfold L
        congr 1
        apply propext
        apply forall_congr'; intro j
        apply forall_congr'; intro _
        apply forall_congr'; intro ne
        rw [Function.update_of_ne ne]
      have em : M.cpt a (Function.update z a v) = M.cpt a z := by
        apply M.local_
        obtain ⟨rank,hh⟩ := hG
        exact fun j hj => Function.update_of_ne (ne_of_apply_ne rank (ne_of_lt (hh _ _ hj))) _ _
      simp only [K,el,r,δ,ite_true,Function.update_self,em]
      rw [mul_left_comm,← mul_div_assoc,mul_div_cancel₀ _ (M.pos _ _ _).ne']
      ring
    simp only [eq,← mul_sum,sum_sub_distrib]
    simp
  let f (z w : Vec n m) := if ∀ j ∈ A, w j = z j then M.joint w / M.cpt a w (w a) else 0
  have eq (w) : C * (M.joint w * ∏ i ∈ H, K i w) = f x w - f u w := by
    have e : (∏ i ∈ H, K i w) = (∏ i ∈ H, L i w) * (r w / C) := by
      simp only [K,prod_mul_distrib,prod_ite_eq',ite_eq_left ah]
    rw [e]
    by_cases h : ∀ j ∈ A, j ≠ a → w j = x j
    · have px : (∏ i ∈ H, L i w) = 1 :=
        prod_eq_one fun i _ => ite_eq_left fun j hj ne _ => h j hj ne
      have p (z : Vec n m) (hz : ∀ i, i ≠ a → z i = x i) :
          (∀ j ∈ A, w j = z j) ↔ w a = z a := by
        refine ⟨fun hh => hh _ ha,fun he j hj => ?_⟩
        by_cases ne : j = a
        · exact ne.symm ▸ he
        exact (h j hj ne).trans (hz j ne).symm
      rw [px,one_mul,mul_left_comm,mul_div_cancel₀ _ cp.ne']
      simp only [f,p x (fun _ _ => rfl),p u hx,r,δ]
      split_ifs <;> ring
    obtain ⟨j,hj⟩ := not_forall.mp h
    obtain ⟨hj,hj'⟩ := not_imp.mp hj
    obtain ⟨ne,no⟩ := not_imp.mp hj'
    obtain ⟨c,hc,e⟩ := cover j hj
    have l : L c w = 0 := ite_eq_right fun h => no (h j hj ne e)
    have fx : f x w = 0 := ite_eq_right fun h => no (h j hj)
    have fu : f u w = 0 := ite_eq_right fun h => no ((h j hj).trans (hx j ne))
    rw [prod_eq_zero hc l,fx,fu]; ring
  have mm (z) : C * marg (fun w => M.joint w * ∏ i ∈ H, K i w) (insert t A) z =
      marg (f x) (insert t A) z - marg (f u) (insert t A) z := by
    simp only [marg,mul_sum,eq,sum_sub_distrib]
  apply sub_eq_zero.mp
  rw [← evalRatio3 ha ab ht tb M x x (fun _ _ => rfl),
    ← evalRatio3 ha ab ht tb M x u (fun i hi => hx i (fun e => hi (e.symm ▸ ha))),
    ← sum_sub_distrib]
  refine Eq.trans ?_ ((congrArg (C * ·) (mu P cen)).trans (mul_zero _))
  unfold left3
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  dsimp only [P]
  rw [mul_left_comm C, mul_left_comm C, ← mul_div_assoc C, mm]
  unfold f
  ring

private theorem anti3 (s : Stable3 G A B t a) {J : Graph (Fin n)} (h : J.Sub G) :
    Stable3 J A B t a :=
  fun m M => s m (M.lift h)
private theorem fullTransfer (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ)
    (x : ∀ i, Fin (card i)) (H : Finset (Fin n))
    (L : (i : Fin n) → (∀ j, Fin (card j)) → Fin (card i) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w')
    (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0)
    (small : ∀ i w v, -1 ≤ L i w v)
    (D : Finset (Fin n)) (ht : Disjoint H D)
    (hd : ∀ N : Model G (fun i => Fin (card i)),
      (∑ w, g (w y) * N.doJoint {t} x w) = ∑ w, g (w y) * N.doJoint D x w)
    (zero : ∀ S : Finset (Fin n), S ≠ H → ∀ z,
      marg (fun w => g (w y) * M.joint w * ∏ i ∈ S, L i w (w i)) (insert t (R 3)) z = 0)
    (target : ∀ S : Finset (Fin n), Disjoint S D → S ≠ H →
      ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ S, L i w (w i) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) {t} z *
      (inner M.joint t (R 2) (R 3) z *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) (insert t (R 3)) z /
        marg M.joint (insert t (R 3)) z))) =
      ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, L i w (w i) := by
  classical
  let f (w : ∀ i, Fin (card i)) (i : Fin n) := L i w (w i)
  let U := univ \ D
  let K (s : ℝ) (w : ∀ i, Fin (card i)) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : ∀ i, Fin (card i)) := M.joint w * ∏ i, K s w i
  let q (z : ∀ i, Fin (card i)) :=
    marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, f w i) (insert t (R 3)) z
  let goal := ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, f w i
  have expn (s : ℝ) (w : ∀ i, Fin (card i)) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : ∀ i, Fin (card i)) :
      marg (fun w => g (w y) * P s w) (insert t (R 3)) z = (1-s)^H.card * q z := by
    simp only [P,expn,marg,mul_sum]
    rw [sum_comm, sum_eq_single_of_mem H (mem_powerset.mpr (subset_univ _))]
    · simp only [q,marg,mul_sum]
      apply sum_congr rfl
      intro w _
      ring
    · intro J _ ne
      have h := congrArg ((1-s)^J.card * ·) (zero J ne z)
      simp only [marg,mul_sum,mul_zero] at h
      rw [← h]
      apply sum_congr rfl
      intro w _
      change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
      ring
  have ex (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1) :
      ∃ N : Model G (fun i => Fin (card i)), N.joint = P s ∧
        ∑ w, g (w y) * N.doJoint D x w = (1-s)^H.card * goal := by
    let N : Model G (fun i => Fin (card i)) := {
      cpt := fun i w v => M.cpt i w v * ((1-s) * L i w v + 1)
      local_ := by intro i w w' h; rw [M.local_ _ _ _ h,loc _ _ _ h]
      pos := by
        intro i w v
        apply mul_pos (M.pos _ _ _)
        linarith [mul_le_mul_of_nonneg_left (small i w v) (sub_nonneg.mpr hs')]
      norm := by
        intro i w
        simp only [mul_add,mul_one,mul_left_comm (M.cpt i w _) (1-s),sum_add_distrib,
          ← mul_sum,norm,M.norm,mul_zero,zero_add]
    }
    refine ⟨N,?_,?_⟩
    · funext w
      simp only [N, P, Model.joint,prod_mul_distrib]
      rfl
    have ed (w) : N.doJoint D x w = M.doJoint D x w * ∏ i ∈ U, K s w i := by
      simp only [Model.doJoint,N,prod_mul_distrib]
      split
      · rfl
      · rw [zero_mul]
    simp only [ed,expn,mul_sum]
    rw [sum_comm]
    have sub : H ⊆ U := fun i hi => mem_sdiff.mpr ⟨mem_univ _,
      disjoint_left.mp ht hi⟩
    rw [sum_eq_single_of_mem H (mem_powerset.mpr sub)]
    · simp only [goal,mul_sum]
      apply sum_congr rfl
      intro w _
      ring
    intro J hJ ne
    have h := congrArg ((1-s)^J.card * ·) (target J (disjoint_left.mpr fun _ hi =>
      (mem_sdiff.mp (mem_powerset.mp hJ hi)).2) ne)
    simp only [mul_sum,mul_zero] at h
    rw [← h]
    apply sum_congr rfl
    intro w _
    change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
    ring

  let a := R 2
  let b := R 3
  let Z := (∀ i, Fin (card i)) × Fin (card t)
  let u (z : Z) := Function.update z.1 t z.2
  let numer (z : Z) (s : ℝ) :=
    marg (P s) (a ∪ {t}) z.1 * ((marg (P s) (b ∪ insert t a) (u z) * marg (P s) ({t} ∪ ∅) (u z)) * q z.1)
  let denom (z : Z) (s : ℝ) :=
    marg (P s) {t} z.1 * ((marg (P s) (insert t a) (u z) * marg (P s) ∅ (u z)) * marg (P s) (insert t b) z.1)
  have pol (S : Finset (Fin n)) (z : ∀ i, Fin (card i)) :
      Pol (fun s => marg (P s) S z) := by
    apply pol_sum _ (fun w s => P s w)
    intro w
    refine pol_mul ⟨0,deg_const 0 _⟩ (pol_prod _ (fun i s => K s w i) ?_)
    intro i
    refine ⟨1,fun u => ⟨_,deg_const 0 (-f w i),?_⟩⟩
    intro s
    unfold K
    ring

  have frac (z s) :
      numer z s / denom z s = cond (P s) a {t} z.1 *
        ((cond (P s) b (insert t a) (u z) * cond (P s) {t} ∅ (u z)) * (q z.1 / marg (P s) (insert t b) z.1)) := by
    simp only [numer,denom,cond,div_mul_div_comm]
  have h : ∑ z ∈ (off (a ∪ b) x ×ˢ univ), numer z 1 / denom z 1 = goal := by
    apply interpolate_sum _ numer denom (fun _ => goal)
      (fun z => pol_mul (pol _ _) (pol_mul (pol_mul (pol _ _) (pol _ _)) ⟨0,deg_const _ _⟩))
      (fun z => pol_mul (pol _ _) (pol_mul (pol_mul (pol _ _) (pol _ _)) (pol _ _)))
      ⟨0,deg_const 0 _⟩ _ zero_lt_one le_rfl
    · intro s hs hs'
      obtain ⟨N,e,he⟩ := ex s hs hs'.le
      have eq := wvalid hr hv N g x
      rw [hd,he,e] at eq
      apply mul_left_cancel₀ (pow_pos (sub_pos.mpr hs') H.card).ne'
      rw [← eq,mul_sum,sum_product]
      apply sum_congr rfl
      intro z _
      rw [inner_sum,sum_mul,mul_sum]
      apply sum_congr rfl
      intro j _
      rw [frac,signed]
      dsimp only [a,b,u]
      ring
    · intro z s hs hs'
      obtain ⟨N,e,_⟩ := ex s hs hs'
      unfold denom
      rw [← e]
      exact mul_pos (positive_margin _ _ _) (mul_pos (mul_pos (positive_margin _ _ _) (positive_margin _ _ _)) (positive_margin _ _ _))
  have ep : P 1 = M.joint := by funext w; simp [P,K]
  rw [sum_product] at h
  simp only [frac,ep,u] at h
  simp only [inner_sum,sum_mul,mul_sum]
  exact h

theorem fullIdentity (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Group3 G (insert t (R 3)) t y) (ht : t ∉ N.H)
    (M : Model G (fun _ => Fin m)) (x : Fin n → Fin m)
    (K : Fin n → (Fin n → Fin m) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (bound : ∀ i w, |K i w| ≤ 1)
    (norm : ∀ i ∈ N.H, i ∈ insert t (R 3) → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) {t} z *
      (inner M.joint t (R 2) (R 3) z *
      (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w) (insert t (R 3)) z /
        marg M.joint (insert t (R 3)) z))) =
      ∑ w, M.doJoint {t} x w * ∏ i ∈ N.H, K i w := by
  classical
  obtain ⟨_,ta,_,_,ya,ab⟩ := apart hr
  let z : Scene n m := fun i => paint n m (x i,fun _ => false)
  have zx : core ∘ z = x := by funext i; simp [core,z]
  let L (i : Fin n) (w : Scene n m) (v : Colors n m) := flag3 N K i (Function.update w i v)
  let g (v : Colors n m) := tint v y
  have ll : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w' := by
    intro i w w' h
    funext v
    apply flag3_local N loc
    intro j hj
    by_cases e : j = i
    · subst j; simp
    rw [Function.update_of_ne e,Function.update_of_ne e,h j ((mem_insert.mp hj).resolve_left e)]
  have inv (i j : Fin n) (w : Scene n m) (a : Fin n) :
      (wide M).cpt a (reverseBit w i j) (reverseBit w i j a) = (wide M).cpt a w (w a) := by
    have e := (reverse_prop w i j).2.1
    have h : core (reverseBit w i j a) = core (w a) := congrFun e a
    simp only [wide,e,h]
  have zero (S : Finset (Fin n)) (ne : S ≠ N.H) (v : Scene n m) :
      marg (fun w => g (w y) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) (insert t (R 3)) v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]
    apply flag3_zero hG (by simp [ya,Ne.symm (apart hr).1]) N K S ne
    · intro i hi _ j w hw
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ j w
    exact prod_congr rfl (fun a _ => inv i j w a)
  let D : Finset (Fin n) := {t}
  have target (S : Finset (Fin n)) (_ : Disjoint S D) (ne : S ≠ N.H) :
      ∑ w, g (w y) * (wide M).doJoint D z w * ∏ i ∈ S, L i w (w i) = 0 := by
    simp only [L,Function.update_eq_self]
    apply flag3_zero hG (by simp [ya,Ne.symm (apart hr).1]) N K S ne _ _ (fun _ _ _ _ _ _ => mem_univ _)
    intro i hi it j w
    have h : (∀ a ∈ D, reverseBit w i j a = z a) ↔ ∀ a ∈ D, w a = z a :=
      forall₂_congr fun a ha => by
        rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem ha (show i ∉ D from fun e => hi (mem_insert.mpr (.inl (mem_singleton.mp e)))))]
    simp only [Model.doJoint,h,inv]
    split <;> rfl
  have e := fullTransfer hr hv (wide M) g z N.H L ll (flag3_norm hG N M K norm)
    (fun i w v => flag3_bound N bound i _) D (disjoint_singleton_right.mpr ht) (fun _ => rfl) zero target
  let k (w : Fin n → Fin m) := ∏ i ∈ N.H, K i w
  have e' (P : Scene n m → ℝ) (w : Scene n m) :
      g (w y) * P w * ∏ i ∈ N.H, L i w (w i) = P w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,mul_assoc]
    rw [mul_left_comm,flag3_all]
  have ratio (u : Scene n m) :
      marg (fun w => (wide M).joint w * k (core ∘ w)) (insert t (R 3)) u / marg (wide M).joint (insert t (R 3)) u =
        marg (fun w => M.joint w * k w) (insert t (R 3)) (core ∘ u) / marg M.joint (insert t (R 3)) (core ∘ u) := by
    have h := wide_marg M (insert t (R 3)) u (fun _ => 1)
    simp only [mul_one] at h
    rw [wide_marg,h]
    apply mul_div_mul_left
    intro hz
    rw [hz,zero_mul] at h
    exact (positive_margin _ _ _).ne' h
  simp only [e',ratio,projected_do hG] at e
  rw [projected_adjust M z ta (apart hr).2.2.1 ab (fun v => marg (fun w => M.joint w * k w) (insert t (R 3)) v /
    marg M.joint (insert t (R 3)) v),zx] at e
  exact e

private theorem fullTensor (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Group3 G (insert t (R 3)) t y) (ht : t ∉ N.H)
    (hn : ∀ a ∈ N.H ∩ R 3, ¬ Silent G N.H (R 3) (R 2) t a)
    (P : Test G) :
    left3 N.H (R 3) (R 2) t P =
      rhsV N.H {t} P := by
  let L := left3 (G := G) N.H (R 3) (R 2) t
  let J := rhsV (G := G) N.H {t}
  have work (S : Finset (Fin n)) (hs : S ⊆ N.H ∩ R 3) :
      ∃ Q : Test G, L Q ≠ 0 ∧ ∀ a ∈ S, Center Q a := by
    induction S using Finset.induction_on with
    | empty =>
      let Q : Test G := ⟨P.k,P.M,P.x,fun _ _ => 1,by intros; rfl,by intros; simp⟩
      refine ⟨Q,?_,by simp⟩
      have eq : L Q = 1 := by
        have h (x) : marg P.M.joint (insert t (R 3)) x / marg P.M.joint (insert t (R 3)) x = 1 :=
          div_self (positive_margin _ _ _).ne'
        simp only [L,Q,left3,prod_const_one,mul_one,h]
        exact weight_sum _ (joint_pos _) (apart hr).2.1 (apart hr).2.2.1 (apart hr).2.2.2.2.2 P.x
      exact eq ▸ one_ne_zero
    | @insert a S _ ih =>
      obtain ⟨ha,hS⟩ := insert_subset_iff.mp hs
      obtain ⟨Q,hQ,cQ⟩ := ih hS
      obtain ⟨U,hu⟩ := not_forall.mp (hn a ha)
      obtain ⟨cu,nu⟩ := not_imp.mp hu
      refine ⟨pairTest U Q,?_,?_⟩
      · unfold L; rw [pair3]; exact mul_ne_zero nu hQ
      intro i hi
      apply pair_center
      rcases mem_insert.mp hi with rfl | hi
      · exact Or.inl cu
      exact Or.inr (cQ _ hi)
  obtain ⟨Q,nq,cq⟩ := work _ Subset.rfl
  have ok (U : Test G) (c : ∀ a ∈ N.H ∩ R 3, Center U a) : L U = J U :=
    fullIdentity hG hr hv N ht U.M U.x U.K U.loc U.bd
      (fun i hi ha => c i (mem_inter.mpr ⟨hi,(mem_insert.mp ha).resolve_left (fun h => ht (h ▸ hi))⟩))
  have e := ok (pairTest P Q) fun a ha => pair_center P Q a (Or.inr (cq a ha))
  have eq := ok Q cq
  unfold L J at e eq
  rw [pair3,pair_rhs,← eq] at e
  exact mul_right_cancel₀ nq e

end Obstacles
section Alternatives
variable {n m : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y a : Fin n} {A B H : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
private theorem sub_under (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ hi => (mem_sdiff.mp hi).1

private theorem sepOne (hg : Acyclic G) {X Y Z : Finset (Fin n)}
    (h : ∀ i ∈ X, ∀ j ∈ Y, DSep G {i} {j} Z) : DSep G X Y Z := by
  apply Binary.complete hg
  intro i hi j hj M
  have e := markov hg M (h _ hi _ hj) (Binary.nil _)
  rw [cond,cond,div_eq_div_iff (massPos M _ _) (massPos M _ _),singleton_union,singleton_union,
    singleton_union] at e
  exact sub_eq_zero.mpr e

theorem anyGroup    (hr : Binding R t y) (red : Terminal G R) :
    ∃ N : Group3 G (insert t (R 3)) t y,
      (∀ a ∈ R 3, ∃ c ∈ N.H, a ∈ insert c (G c)) ∧
      (∀ c ∈ N.H, ∀ i ∈ G c, i ∉ insert t (R 3) → i ∈ N.H) ∧
      (t ∉ N.H → DSep (under G {t}) {y} {t} (R 3)) := by
  classical
  let A := insert t (R 3)
  let U := ancestors G (insert y A)
  let L (v : Fin n) := ∀ P : Fin n → Prop, P y →
    (∀ c ∈ U, ∀ j ∈ G c, j ∉ A → (P j ↔ P c)) → P v
  let H := univ.filter L
  have mem (v) : v ∈ H ↔ L v := by simp [H]
  have ym : y ∈ H := (mem _).mpr fun _ h _ => h
  have sub : H ⊆ U := by
    intro i hi
    refine (mem _).mp hi (fun i => i ∈ U) (seed_mem_ancestors _ _ (mem_insert_self _ _)) ?_
    exact fun _ hc _ e _ => iff_of_true (ancestors_parent_closed _ _ hc e) hc
  have edge {c j} (hu : c ∈ U) (e : j ∈ G c) (nj : j ∉ A) : j ∈ H ↔ c ∈ H := by
    rw [mem,mem]
    exact ⟨fun l P hy h => (h c hu j e nj).mp (l P hy h),
      fun l P hy h => (h c hu j e nj).mpr (l P hy h)⟩
  let E := (univ : Finset (Fin n × Fin n)).filter fun e =>
    e.2 ∈ H ∧ e.1 ∉ A ∧ e.1 ∈ G e.2
  have em (i j) : (i,j) ∈ E ↔ j ∈ H ∧ i ∉ A ∧ i ∈ G j := by simp [E]

  obtain ⟨ty,_,ta,_,ya,_⟩ := apart hr
  have yA : y ∉ A := by simp [A,Ne.symm ty,ya]
  have out (i) (hi : i ∈ H) (ni : i ∉ A) (ny : i ≠ y) : ∃ j, (i,j) ∈ E := by
    obtain ⟨d,hd,q⟩ := (mem_ancestors_iff_reaches _ _ _).mp (sub hi)
    rcases q.cases_head with rfl | ⟨j,e,r⟩
    · exact ((mem_insert.mp hd).elim ny ni).elim
    have uj := (mem_ancestors_iff_reaches _ _ _).mpr ⟨d,hd,r⟩
    exact ⟨j,(em i j).mpr ⟨(edge uj e ni).mp hi,ni,e⟩⟩
  have conn (S : Finset (Fin n)) (ss : S ⊆ H) (sy : y ∈ S)
      (he : ∀ e ∈ E, e.1 ∈ S ↔ e.2 ∈ S) : S = H := by
    refine Subset.antisymm ss ?_
    intro v hv
    apply (mem _).mp hv (fun i => i ∈ S) sy
    intro c hc j e nj
    by_cases h : c ∈ H
    · exact he (j,c) ((em _ _).mpr ⟨h,nj,e⟩)
    exact iff_of_false (fun h' => h ((edge hc e nj).mp (ss h'))) fun h' => h (ss h')
  let N : Group3 G A t y := {
    H := H, E := E, start := ym, exit := out, connected := conn
    edge := by
      rintro ⟨i,j⟩ he
      obtain ⟨hj,ni,e⟩ := (em _ _).mp he
      exact ⟨(edge (sub hj) e ni).mpr hj,hj,ni,e⟩
  }

  have cover (a) (ha : a ∈ A) (bad : ¬ DSep G {y} {a} (A \ {a})) :
      ∃ c ∈ N.H, a ∈ insert c (G c) := by
    by_contra hn
    apply bad
    have hu : {y} ∪ {a} ∪ (A \ {a}) = insert y A := by
      rw [union_assoc, ← insert_eq, ← insert_eq, ← erase_eq, insert_erase ha]
    apply sep_coloring (fun i => i ∈ H ∧ i ∉ A)
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      exact ⟨ym,yA⟩
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      exact fun h => h.2 ha
    rw [hu]
    intro c hc i hi ni j hj nj
    have prop (k) (hk : k ∈ insert c (G c)) (nk : k ∉ A \ {a}) :
        (k ∈ H ∧ k ∉ A) ↔ c ∈ H := by
      have ne (h : c ∈ H) : k ∉ A := by
        intro m
        have e : k = a := by_contra fun h => nk (mem_sdiff.mpr ⟨m,by simp [h]⟩)
        exact hn ⟨c,h,e ▸ hk⟩
      rcases mem_insert.mp hk with rfl|e
      · exact ⟨And.left,fun h => ⟨h,ne h⟩⟩
      exact ⟨fun h => (edge hc e h.2).mp h.1,fun h => ⟨(edge hc e (ne h)).mpr h,ne h⟩⟩
    exact (prop i hi ni).trans (prop j hj nj).symm
  refine ⟨N,?_,fun c hc i e ni => (edge (sub hc) e ni).mpr hc,?_⟩
  · intro a ha
    have ne := ne_of_mem_of_not_mem ha ta
    apply cover _ (mem_insert_of_mem ha)

    rw [show A \ {a} = insert t (R 3 \ {a}) by ext; simp [A]; grind]
    intro d
    apply red 1 a ha
    left
    simp only [Crit.sets,Crit.HoldsSets,Mut.graphSets,roleUnion,List.toFinset_cons,
      List.toFinset_nil,biUnion_insert,biUnion_empty,union_empty,bar_empty,under_empty]
    change DSep G (R 1) {a} ((R 3 \ {a}) ∪ R 0)
    rwa [hr.outcome,hr.treatment,union_comm,singleton_union]
  intro nt
  apply sep_coloring (fun i => i ∈ H) (by simpa using ym) (by simpa using nt)
  rw [union_assoc, singleton_union, singleton_union]
  intro c hc i hi ni j hj nj
  have cu : c ∈ U := by
    obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp hc
    exact anc_iff_reaches.mpr ⟨v,hv,reaches_sub (sub_under _ _) p⟩
  have step (k) (hk : k ∈ insert c (under G {t} c)) (nk : k ∉ R 3) : k ∈ H ↔ c ∈ H := by
    rcases mem_insert.mp hk with rfl|e
    · rfl
    exact edge cu (mem_sdiff.mp e).1 (by simp [A,nk,show k ≠ t by simpa using (mem_sdiff.mp e).2])
  exact (step _ hi ni).trans (step _ hj nj).symm

end Alternatives
section Strong

variable {n m : ℕ} {G : Graph (Fin n)} {t y a : Fin n} {A B H : Finset (Fin n)}
    {R : Fin 4 → Finset (Fin n)}
private theorem intoOff {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] {x z : ∀ i, V i} {S : Finset ι} (h : ∀ i ∉ S, z i = x i) : z ∈ off S x := mem_filter.mpr ⟨mem_univ _,h⟩

private theorem readB (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Group3 G (insert t (R 3)) t y) (ht : t ∉ N.H)
    (cov : ∀ a ∈ R 3, ∃ c ∈ N.H, a ∈ insert c (G c))
    (hn : ∀ a ∈ N.H ∩ R 3, ¬ Silent G N.H (R 3) (R 2) t a)
    (M : Model G (fun _ => Fin m)) (x : Vec n m) :
    adjusted M (R 3) (R 2) t x = marg (M.doJoint {t} x) (R 3) x := by
  classical
  obtain ⟨_,ta,_,_,_,ab⟩ := apart hr
  let A := R 2
  let B := R 3
  let K (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ B, j ∈ insert i (G i) → w j = x j then 1 else 0
  have loc (i z w) (he : ∀ j ∈ insert i (G i), z j = w j) : K i z = K i w := by
    have e : (∀ j ∈ B, j ∈ insert i (G i) → z j = x j) ↔
        (∀ j ∈ B, j ∈ insert i (G i) → w j = x j) :=
      ⟨fun h j hj ji => (he j ji).symm.trans (h j hj ji),
        fun h j hj ji => (he j ji).trans (h j hj ji)⟩
    simp only [K,e]
  let P : Test G := ⟨m,M,x,K,loc,by intros; unfold K; split_ifs <;> simp⟩
  have val (w) : ∏ i ∈ N.H, K i w = if ∀ i ∈ B, w i = x i then 1 else 0 := by
    split
    · next h => exact prod_eq_one fun i _ => ite_eq_left fun j hj _ => h j hj
    next h =>
      push Not at h
      obtain ⟨i,hi,e⟩ := h
      obtain ⟨c,hc,ic⟩ := cov i hi
      exact prod_eq_zero hc (ite_eq_right fun h => e (h i hi ic))
  have rhs : rhsV N.H {t} P = marg (M.doJoint {t} x) B x := by
    simp only [rhsV,P,val,marg,sum_filter,mul_ite,mul_one,mul_zero]
  rw [← rhs,← fullTensor hg hr hv N ht hn]
  unfold left3 adjusted
  dsimp only [P]
  refine sum_subset (show off A x ⊆ off (A ∪ B) x from fun z hz =>
    intoOff fun i hi => memOff3 hz i (fun h => hi (mem_union_left _ h))) ?_ |>.symm.trans ?_ |>.symm
  · intro z hz nz
    have e : marg (fun w => M.joint w * ∏ i ∈ N.H, K i w) (insert t B) z = 0 := by
      rw [marg_eq_agree]
      refine sum_eq_zero fun w hw => ?_
      rw [val,ite_eq_right,mul_zero]
      intro h
      apply nz
      refine intoOff fun i hi => ?_
      by_cases ib : i ∈ B
      · exact (mem_agree.mp hw i (mem_insert_of_mem ib)).symm.trans (h _ ib)
      exact memOff3 hz _ (by simp [hi,ib])
    rw [e,zero_div,mul_zero,mul_zero]
  · apply sum_congr rfl
    intro z hz
    have e : marg (fun w => M.joint w * ∏ i ∈ N.H, K i w) (insert t B) z = marg M.joint (insert t B) z := by
      rw [marg_eq_agree,marg_eq_agree]
      refine sum_congr rfl fun w hw => ?_
      rw [val,ite_eq_left,mul_one]
      exact fun i hi => (mem_agree.mp hw _ (mem_insert_of_mem hi)).trans (memOff3 hz _ (disjoint_right.mp ab hi))
    rw [e,div_self (massPos _ _ _),mul_one]

end Strong
end Outcome

namespace Front
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

variable {n : ℕ} {G : Graph (Fin n)} {t y k : Fin n}
    {Z B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
abbrev X (n : ℕ) := Fin n → Fin 2

def score (P : Law (Fin n)) (t y : Fin n) (Z : Finset (Fin n)) (x : X n) :=
  ∑ z ∈ off Z x, cond P Z {t} z *
    ∑ u : Fin 2, cond P {t} ∅ (Function.update z t u) *
      cond P {y} (insert t Z) (Function.update z t u)

def Good (G : Graph (Fin n)) (t y : Fin n) (Z : Finset (Fin n)) :=
  ∀ (M : Net G) x, score M.joint t y Z x = M.effect t y x
theorem total (hg : Acyclic G) (M : Net G) (x : X n) : marg M.joint ∅ x = 1 := by
  rw [marg_empty, ← M.doJoint_empty x, M.sum_doJoint hg]

theorem margT (hg : Acyclic G) (M : Net G) (i : Fin n) (x : X n) :
    cond M.joint {i} ∅ x = marg M.joint {i} x := by
  rw [cond, union_empty, total hg, div_one]

theorem drop (hg : Acyclic G) (ht : t ∉ Z) (_hy : y ∉ Z)
    (hk : k ∉ Z) (kt : k ≠ t) (ky : k ≠ y)
    (hd : DSep G {t} {k} Z ∨ DSep G {y} {k} (insert t Z))
    (hv : Good G t y (insert k Z)) : Good G t y Z := by
  intro M x
  rw [← hv M x,score,score,sum_off_insert hk]
  refine sum_congr rfl fun z _ => ?_
  simp only [mul_sum]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  let w := Function.update z t u
  have e (v : Fin 2) : Function.update (Function.update z k v) t u =
      Function.update w k v := Function.update_comm kt _ _ _
  have h₁ : k ∉ Z ∪ ({t} : Finset _) := by simp [hk,kt]
  have h₂ : k ∉ ({y} : Finset _) ∪ insert t Z := by simp [hk,kt,ky]
  have h₃ : k ∉ ({t} : Finset _) ∪ (∅ : Finset _) := by simp [kt]
  have chain (v : Fin 2) :
      cond M.joint (insert k Z) {t} (Function.update z k v) =
      cond M.joint Z {t} z * cond M.joint {k} (Z ∪ {t}) (Function.update z k v) := by
    rw [← singleton_union,condChain M,condEq _ h₁]
  simp only [e,condEq _ h₃, insert_comm t k, chain]
  rcases hd with d|d
  · have ec (v : Fin 2) : cond M.joint {k} (Z ∪ {t}) (Function.update z k v) =
        cond M.joint {k} (insert t Z) (Function.update w k v) := by
      rw [← e,union_comm,singleton_union,← singleton_union,markov hg M d.symm,markov hg M d.symm]
      exact (condEq _ (by simp [kt.symm,ht] : t ∉ ({k} : Finset _) ∪ Z) _ _).symm
    have combine (a : X n) :
        cond M.joint {k} (insert t Z) a * cond M.joint {y} (insert k (insert t Z)) a =
        cond M.joint (insert k {y}) (insert t Z) a := by
      simpa only [singleton_union, pair_comm k y] using (condChain M {k} {y} (insert t Z) a).symm
    simp only [ec, mul_assoc, mul_left_comm (cond M.joint {k} _ _) (cond M.joint {t} ∅ _),
      combine, ← mul_sum, sumCond M h₂]
    rfl
  · have ec (a : X n) : cond M.joint {y} (insert k (insert t Z)) a =
        cond M.joint {y} (insert t Z) a := by
      simpa only [singleton_union] using markov hg M d a
    simp only [ec,condEq _ h₂,← sum_mul,← chain,sumCond M h₁]
    rfl

def oneAt (t : Fin n) (x : X n) := Function.update x t 1

theorem pos (M : Net G) (S : Finset (Fin n)) (z : X n) : 0 < marg M.joint S z :=
  marg_pos (fun w => (prod_pos (fun i _ => M.pos i w (w i))).le) S (prod_pos (fun i _ => M.pos i z _))

theorem memOff {z w : X n} : z ∈ off Z w ↔ ∀ i ∉ Z, z i = w i := by simp [off]

theorem sumOne (ht : t ∉ Z) (f : X n → ℝ) :
    ∑ w ∈ off Z (oneAt t (nil _)), f w =
      ∑ z ∈ off Z (nil _), f (oneAt t z) := by
  symm
  apply sum_nbij' (oneAt t) (fun w => Function.update w t 0)
  · intro z hz
    refine memOff.mpr fun i hi => ?_
    by_cases h : i = t
    · simp [oneAt,h]
    simp only [oneAt,Function.update_of_ne h,(memOff.mp hz) _ hi]
  · intro w hw
    refine memOff.mpr fun i hi => ?_
    by_cases h : i = t
    · simp [nil,h]
    simp only [Function.update_of_ne h,(memOff.mp hw) _ hi,oneAt]
  · intro z hz
    have e : z t = 0 := (memOff.mp hz) t ht
    rw [oneAt, Function.update_idem,← e,Function.update_eq_self]
  · intro w hw
    have e : w t = 1 := ((memOff.mp hw) t ht).trans (Function.update_self _ _ _)
    rw [oneAt,Function.update_idem,← e,Function.update_eq_self]
  · exact fun _ _ => rfl

-- Clear the treatment marginal and the denominator of the diagonal term.
theorem equation (hg : Acyclic G) (ht : t ∉ Z)
    (hv : Good G t y Z) (M : Net G) :
    let x := nil (Fin n)
    let D := insert t Z
    ∑ z ∈ off Z x, (marg M.joint D (oneAt t z) * marg M.joint {t} x *
        marg M.joint (insert y D) z) / marg M.joint D z =
      marg M.joint {t} (oneAt t x) * M.effect t y (oneAt t x) -
        ∑ z ∈ off Z x, marg M.joint {t} (oneAt t x) *
          marg M.joint (insert y D) (oneAt t z) := by
  intro x D
  rw [eq_sub_iff_add_eq, ← hv,score,sumOne ht,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  have ez : z t = 0 := (memOff.mp hz) t ht
  have e₀ : Function.update (oneAt t z) t 0 = z := by
    rw [oneAt,Function.update_idem,← ez,Function.update_eq_self]
  have e₁ : Function.update (oneAt t z) t 1 = oneAt t z := Function.update_idem _ _ _
  have p₀ : marg M.joint {t} z = marg M.joint {t} x :=
    marg_congr _ _ (by simpa using ez)
  have p₁ : marg M.joint {t} (oneAt t z) = marg M.joint {t} (oneAt t x) :=
    marg_congr _ _ (by simp [oneAt])
  rw [Fin.sum_univ_two,e₀,e₁,margT hg,margT hg]
  unfold cond D
  rw [union_comm Z,singleton_union,singleton_union,p₀,p₁]
  have p := massPos M {t} (oneAt t x)
  have q := massPos M (insert t Z) (oneAt t z)
  rw [← mul_assoc,mul_div_cancel₀ _ p, mul_add, ← mul_assoc,← mul_div_assoc,
    mul_left_comm, mul_div_cancel₀ _ q]

-- Vary one conditional table along a line. Polynomial continuation lets us
-- test the equation at a zero of one of its denominators.
theorem pole (hg : Acyclic G) (ht : t ∉ Z) (hv : Good G t y Z)
    (M N : Net G) (u : ℝ)
    (hu : mass (line M N u) (insert t Z) = 0)
    (hn : ∀ z ∈ (off Z (nil (Fin n))).erase (nil _),
      marg (line M N u) (insert t Z) z ≠ 0) :
    marg (line M N u) (insert t Z) (oneAt t (nil _)) * mass (line M N u) {t} *
      mass (line M N u) (insert y (insert t Z)) = 0 := by
  let D := insert t Z
  let x := nil (Fin n)
  let w := oneAt t x
  let E (s : ℝ) := marg (fun a : X n =>
    if ∀ i ∈ ({t} : Finset _), a i = w i then
      ∏ i ∈ univ \ {t}, blend s (M.cpt i a (a i)) (N.cpt i a (a i)) else 0) {y} w
  have ep : Poly E := by
    unfold E marg
    apply sumP _ (fun a s => if ∀ i ∈ ({t} : Finset _), a i = w i then
      ∏ i ∈ univ \ {t}, blend s (M.cpt i a (a i)) (N.cpt i a (a i)) else 0)
    intro a _
    split
    · exact prodP _ (fun i s => blend s (M.cpt i a (a i)) (N.cpt i a (a i))) (fun _ _ => linear _ _)
    · exact const _
  let c (s : ℝ) := marg (line M N s) {t} w * E s -
    ∑ z ∈ off Z x, marg (line M N s) {t} w * marg (line M N s) (insert y D) (oneAt t z)
  have cp : Poly c :=
    ((margPoly M N {t} w).mul ep).sub (sumP _ (fun z s =>
      marg (line M N s) {t} w * marg (line M N s) (insert y D) (oneAt t z))
        (fun z _ => (margPoly M N _ _).mul (margPoly M N _ _)))
  have he (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 1) : E s = (along M N s hs he).effect t y w := by
    unfold E Model.effect
    congr 1
    funext z
    simp only [Model.doJoint,along,mem_singleton,forall_eq]
  exact isolateRatio (show x ∈ off Z x by simp [off])
    (fun z s => marg (line M N s) D z)
    (fun z s => marg (line M N s) D (oneAt t z) * mass (line M N s) {t} *
      marg (line M N s) (insert y D) z)
    c u cp (fun _ => margPoly M N _ _)
    (fun _ => ((margPoly M N _ _).mul (massPoly M N _)).mul (margPoly M N _ _))
    (fun s hs he' => by unfold c; rw [he s hs he']; exact equation hg ht hv (along M N s hs he'))
    (fun s hs he' i _ => massPos (along M N s hs he') _ i) hu hn

theorem margFix (M : Net G) (hk : k ∉ B) (z : X n) (u : Fin 2) :
    marg M.joint (insert k B) (Function.update z k u) =
    ∑ a ∈ univ.filter (fun a : X n => ∀ i ∈ insert k B, a i = z i),
      M.joint (Function.update a k u) := by
  unfold marg
  simp only [sum_filter,mem_insert,forall_eq_or_imp,Function.update_self]
  rw [← sum_filter, ← sum_filter]
  refine sum_nbij' (fun a => Function.update a k (z k)) (fun a => Function.update a k u)
    ?_ ?_ ?_ ?_ ?_
  · intro a ha
    refine mem_filter.mpr ⟨mem_univ _,Function.update_self _ _ _,fun i hi => ?_⟩
    have ne : i ≠ k := by rintro rfl; contradiction
    rw [Function.update_of_ne ne,(mem_filter.mp ha).2.2 i hi,Function.update_of_ne ne]
  · intro a ha
    refine mem_filter.mpr ⟨mem_univ _,Function.update_self _ _ _,fun i hi => ?_⟩
    have ne : i ≠ k := by rintro rfl; contradiction
    rw [Function.update_of_ne ne,(mem_filter.mp ha).2.2 i hi,Function.update_of_ne ne]
  · intro a ha
    rw [Function.update_idem,← (mem_filter.mp ha).2.1,Function.update_eq_self]
  · intro a ha
    rw [Function.update_idem,← (mem_filter.mp ha).2.1,Function.update_eq_self]
  · intro a ha
    rw [Function.update_idem,← (mem_filter.mp ha).2.1,Function.update_eq_self]

-- At a sink a constant shift in its table shifts each conditional
-- probability of zero by exactly the same amount.
theorem shift (M : Net G) (ho : ∀ i, k ∉ G i) (r : ℝ) :
    ∃ (N : Net G) (u : ℝ),
      (∀ S : Finset (Fin n), k ∉ S → ∀ z : X n,
        marg (line M N u) (insert k S) z = marg M.joint (insert k S) z -
          (if z k = 0 then r else -r) * marg M.joint S z) ∧
      (∀ S : Finset (Fin n), k ∉ S → ∀ z : X n,
        marg (line M N u) S z = marg M.joint S z) := by
  obtain ⟨a,_,ha⟩ := univ.exists_min_image (fun z => M.cpt k z 0) ⟨nil _,mem_univ _⟩
  let d := M.cpt k a 0 / 2
  have hd : 0 < d := half_pos (M.pos k a 0)
  have h (z) : 0 < M.cpt k z 0 - d ∧ M.cpt k z 0 - d < 1 := by
    have e := M.norm k z
    rw [Fin.sum_univ_two] at e
    unfold d
    constructor <;> linarith only [M.pos k a 0,ha z (mem_univ _),M.pos k z 1,e]
  let N := toss M k (fun z => M.cpt k z 0 - d)
    (fun z w e => by rw [M.local_ _ _ _ e]) h
  let u := r / d
  have en (z : X n) : blend u (M.cpt k z (z k)) (N.cpt k z (z k)) =
      M.cpt k z (z k) - (if z k = 0 then r else -r) := by
    have e := M.norm k z
    rw [Fin.sum_univ_two] at e
    have ud : u * d = r := div_mul_cancel₀ _ hd.ne'
    simp only [N,toss,ite_true,blend]
    rcases (show ∀ b : Fin 2, b = 0 ∨ b = 1 by decide) (z k) with h'|h'
    · rw [h',ite_eq_left rfl, ite_eq_left rfl]; linarith
    · rw [h',ite_eq_right (by decide),ite_eq_right (by decide)]
      linarith only [ud,congrArg (fun s => u*s) e]
  have ep (z : X n) : line M N u z = M.joint z -
      (if z k = 0 then r else -r) *
        (M.joint (Function.update z k 0) + M.joint (Function.update z k 1)) := by
    let q := ∏ i ∈ univ.erase k, M.cpt i z (z i)
    have f (b : Fin 2) : M.joint (Function.update z k b) = M.cpt k z b * q := by
      have e (i) : M.cpt i (Function.update z k b) = M.cpt i z :=
        M.local_ _ _ _ fun j hj => Function.update_of_ne
          (show j ≠ k by rintro rfl; exact ho _ hj) _ _
      rw [decomp M k,e,Function.update_self]
      congr 1
      exact prod_congr rfl fun i hi => by rw [e,Function.update_of_ne (ne_of_mem_erase hi)]
    have eq : (∏ i ∈ univ.erase k, blend u (M.cpt i z (z i)) (N.cpt i z (z i))) = q := by
      apply prod_congr rfl
      intro i hi
      simp [N,toss,ne_of_mem_erase hi,blend]
      ring
    have e := M.norm k z
    rw [Fin.sum_univ_two] at e
    rw [line,← mul_prod_erase _ _ (mem_univ k),eq,en,f,f,← add_mul,e,one_mul,
      decomp M k,sub_mul]
  have main (S : Finset (Fin n)) (hs : k ∉ S) (z : X n) :
      marg (line M N u) (insert k S) z = marg M.joint (insert k S) z -
          (if z k = 0 then r else -r) * marg M.joint S z := by
    rw [← sum_marg_insert M.joint hs z,Fin.sum_univ_two,margFix M hs,margFix M hs]
    unfold marg
    simp only [sum_filter,← sum_add_distrib,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun w _ => ?_
    by_cases hw : ∀ i ∈ insert k S, w i = z i
    · simp only [ite_eq_left hw,ep,hw k (mem_insert_self _ _)]
    · simp only [ite_eq_right hw,add_zero,mul_zero,sub_zero]
  refine ⟨N,u,main,?_⟩
  intro S hs z
  rw [← sum_marg_insert (line M N u) hs,Fin.sum_univ_two,main _ hs,main _ hs]
  have e := sum_marg_insert M.joint hs z
  rw [Fin.sum_univ_two] at e
  simp only [Function.update_self,ite_true,show (1 : Fin 2) ≠ 0 by decide,ite_false,
    show ∀ b : Fin 2, marg M.joint S (Function.update z k b) = marg M.joint S z from
      fun b => marg_congr _ _ fun i hi => Function.update_of_ne
        (show i ≠ k by rintro rfl; contradiction) _ _]
  linarith only [e]

-- One isolated zero contradicts the off-diagonal equation whenever
-- the outcome still depends on the selected sink.
theorem exclude (hg : Acyclic G) (ht : t ∉ Z) (hv : Good G t y Z)
    (ho : ∀ i, k ∉ G i) (ky : k ≠ y)
    (hb : k ∉ B) (he : insert t Z = insert k B)
    (M : Net G) (hc : cross M.joint B k y ≠ 0)
    (hd : ∀ z ∈ (off B (nil (Fin n))).erase (nil _), Different B k z M)
    (hm : k = t → cond M.joint {k} B (nil _) ≠ marg M.joint {k} (nil _)) : False := by
  let x := nil (Fin n)
  let r := cond M.joint {k} B x
  have er : r = marg M.joint (insert k B) x / marg M.joint B x := by
    simp only [r,cond,singleton_union]
  have hr : 0 < r := er ▸ div_pos (pos _ _ _) (pos _ _ _)
  obtain ⟨N,u,hs,hu⟩ := shift M ho r
  have zx : x k = 0 := rfl
  have h₀ : mass (line M N u) (insert t Z) = 0 := by
    change marg _ _ x = _
    rw [he,hs _ hb,ite_eq_left zx,er,div_mul_cancel₀ _ (massPos M _ _),sub_self]
  have h₁ (z : X n) (hz : z ∈ off (insert t Z) x) (hn : z ≠ x) :
      marg (line M N u) (insert t Z) z ≠ 0 := by
    rw [he] at hz ⊢
    rw [hs _ hb]
    by_cases e : z k = 0
    · rw [ite_eq_left e]
      have h : z ∈ (off B x).erase x := by
        refine mem_erase.mpr ⟨hn,memOff.mpr fun i hi => ?_⟩
        by_cases p : i = k
        · subst i; exact e
        · exact memOff.mp hz _ (by simp [hi,p])
      intro eq
      apply hd _ h
      change r = _
      rw [cond,singleton_union,eq_div_iff (massPos M _ _)]
      exact (sub_eq_zero.mp eq).symm
    · rw [ite_eq_right e,neg_mul,sub_neg_eq_add]
      exact (add_pos (pos M _ _) (mul_pos hr (pos M _ _))).ne'
  have h₂ : marg (line M N u) (insert t Z) (oneAt t x) ≠ 0 := by
    apply h₁
    · refine memOff.mpr fun i hi => Function.update_of_ne ?_ _ _
      exact fun e => hi (e.symm ▸ mem_insert_self _ _)
    · intro e
      have := congrFun e t
      simp [oneAt,x,nil] at this
  have h₃ : mass (line M N u) {t} ≠ 0 := by
    change marg _ _ x ≠ _
    by_cases e : k = t
    · subst t
      rw [← insert_empty_eq,hs _ (notMem_empty _),ite_eq_left zx,total hg,mul_one,insert_empty_eq]
      exact sub_ne_zero.mpr (Ne.symm (hm rfl))
    · rw [hu _ (by simp [e])]
      exact massPos _ _ _
  have hz := pole hg ht hv M N u h₀ (by
    intro z hz
    exact h₁ z (memOff.mpr fun i hi =>
      memOff.mp (mem_of_mem_erase hz) i (fun h => hi (mem_insert_of_mem h))) (ne_of_mem_erase hz))
  have hy := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero h₂ h₃)
  change marg _ _ x = 0 at hy
  rw [he,insert_comm y k,hs _ (by simp [ky,hb]),ite_eq_left zx,er,sub_eq_zero,div_mul_eq_mul_div,
      eq_div_iff (massPos M _ _)] at hy
  exact hc (sub_eq_zero.mpr hy)

-- Composition and contraction for singleton endpoints.
theorem unite {a b c : Fin n}
    (hg : Acyclic G) (h : DSep G {a} {b} Z) (e : DSep G {a} {c} Z) :
    DSep G {a} {b,c} Z := by
  apply complete hg
  intro i hi j hj M
  obtain rfl := mem_singleton.mp hi
  have d : DSep G {i} {j} Z := by
    rcases mem_insert.mp hj with rfl|p
    · exact h
    · rwa [mem_singleton.mp p]
  have q := markov hg M d (nil (Fin n))
  simp only [cond,singleton_union] at q
  rw [div_eq_div_iff (massPos M _ _) (massPos M _ _)] at q
  exact sub_eq_zero.mpr q

theorem byCond {a b : Fin n} (hg : Acyclic G)
    (h : ∀ M : Net G, cond M.joint {a} (insert b Z) (nil _) =
        cond M.joint {a} Z (nil _)) : DSep G {a} {b} Z := by
  apply complete hg
  intro i hi j hj M
  obtain rfl := mem_singleton.mp hi
  obtain rfl := mem_singleton.mp hj
  have q := h M
  simp only [cond,singleton_union] at q
  rw [div_eq_div_iff (massPos M _ _) (massPos M _ _)] at q
  exact sub_eq_zero.mpr q

theorem addCond {a b c : Fin n} (hg : Acyclic G)
    (h : DSep G {a} {b} Z)
    (e : DSep G {a} {c} Z ∨ DSep G {a} {c} (insert b Z)) :
    DSep G {a} {b} (insert c Z) := by
  rcases e with e|e
  · have s := unite hg h e
    apply byCond hg
    intro M
    have p := markov hg M s (nil _)
    have q := markov hg M e (nil _)
    simp only [insert_union,singleton_union] at p q
    exact p.trans q.symm
  · have d : DSep G {a} {c} Z := by
      apply byCond hg
      intro M
      have eq (x : X n) : cond M.joint {a} (insert b (insert c Z)) x =
          cond M.joint {a} Z x := by
        rw [insert_comm,← singleton_union,markov hg M e,← singleton_union,markov hg M h]
      by_cases hb : b ∈ insert c Z
      · simpa only [insert_eq_of_mem hb] using eq (nil _)
      by_cases ba : b = a
      · subst b
        by_cases ha : a ∈ Z
        · simp [cond,ha,massPos M,div_self]
        exact (noSelf ha M (by
          have hh := markov hg M h (nil _)
          simp only [cond,singleton_union] at hh
          exact sub_eq_zero.mpr ((div_eq_div_iff (massPos M _ _) (massPos M _ _)).mp hh))).elim
      have u := cond_total M.joint (v := a) hb (Ne.symm ba) (nil _) (fun _ => pos M _ _)
      have hb' := (not_or.mp (mt mem_insert.mpr hb)).2
      simp only [eq,condEq M.joint (show b ∉ ({a} : Finset _) ∪ Z by simp [ba,hb']),
        ← sum_mul,sum_cond_one M.joint hb _ (pos M _ _),one_mul] at u
      exact u
    apply byCond hg
    intro M
    rw [insert_comm,← singleton_union,markov hg M e,← singleton_union,markov hg M h]
    exact (by simpa only [singleton_union] using (markov hg M d (nil _)).symm)

theorem subGood {H : Graph (Fin n)} (hs : H.Sub G) (hv : Good G t y Z) :
    Good H t y Z := fun M x => hv (M.lift hs) x

theorem barSub (G : Graph (Fin n)) (S : Finset (Fin n)) : (bar G S).Sub G := by
  intro i
  unfold bar
  split <;> simp

theorem underSub (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ h => (mem_sdiff.mp h).1

theorem rootEffect (hg : Acyclic G) (h : G t = ∅) (M : Net G) (x : X n) :
    M.effect t y x = cond M.joint {y} {t} x := by
  have eq (S : Finset (Fin n)) : marg M.joint (insert t S) x =
      M.cpt t x (x t) * marg (M.doJoint {t} x) S x := by
    unfold marg
    rw [mul_sum]
    simp only [sum_filter, mem_insert, forall_eq_or_imp]
    refine sum_congr rfl fun w _ => ?_
    by_cases hs : ∀ i ∈ S, w i = x i
    · by_cases ht : w t = x t
      · have e := M.local_ t w x (by simp [h])
        simp only [ht,true_and,ite_true,Model.doJoint,mem_singleton,forall_eq,
          ← erase_eq,decomp M t w,e]
      · simp [ht,Model.doJoint]
    · simp [hs]
  have e := eq ∅
  rw [insert_empty_eq,marg_empty,M.sum_doJoint hg,mul_one] at e
  rw [cond,union_comm,singleton_union,eq,e,mul_div_cancel_left₀ _ (M.pos _ _ _).ne']
  rfl

-- Other sink variables can be ignored in tests by making them independent.
theorem smaller (hg : Acyclic G) (rt : G t = ∅)
    (ht : t ∉ insert k Z) (hy : y ∉ insert k Z)
    (hk : k ∉ Z) (ho : ∀ i, k ∉ G i)
    (hv : Good G t y (insert k Z)) : Good G t y Z := by
  simp only [mem_insert,not_or] at ht hy
  let H := bar G {k}
  have hs : H.Sub G := barSub _ _
  have ha := acyclic_subgraph hg hs
  have hh : H t = ∅ := by simp [H,bar,ht.1,rt]
  have hd : Detached H k :=
    ⟨by simp [H,bar],fun j h => ho j (hs _ h)⟩
  have hv' := drop ha ht.2 hy.2 hk (Ne.symm ht.1) (Ne.symm hy.1)
    (.inl (sepDetached hd ht.1 ht.2 hk)) (subGood hs hv)
  intro M x
  let N : Net H := {
    cpt := (reset M k).cpt
    norm := (reset M k).norm
    pos := (reset M k).pos
    local_ := by
      intro i z w h
      by_cases e : i = k
      · simp [reset,toss,e]
      · exact (reset M k).local_ _ _ _ (by simpa [H,bar,e] using h) }
  have e (S : Finset (Fin n)) (hk : k ∉ S) (z : X n) :
      marg M.joint S z = marg N.joint S z :=
    (sameMarginSink hg ho M (reset M k) (fun i hi => by simp [reset,toss,hi]) S hk z).symm
  have c (U W : Finset (Fin n)) (hu : k ∉ U) (hw : k ∉ W) (z : X n) :
      cond M.joint U W z = cond N.joint U W z := by
    rw [cond,cond,e W hw,e _ (by simp [hu,hw])]
  rw [rootEffect hg rt, c {y} {t} (by simp [Ne.symm hy.1]) (by simp [Ne.symm ht.1]),
    ← rootEffect ha hh, ← hv' N]
  have kt : k ∉ ({t} : Finset _) := by simp [Ne.symm ht.1]
  simp only [score,c Z {t} hk kt,c {t} ∅ kt (notMem_empty _),
    c {y} (insert t Z) (by simp [Ne.symm hy.1]) (by simp [Ne.symm ht.1,hk])]

def Sinks (G : Graph (Fin n)) (S : Finset (Fin n)) :=
  ∀ i ∈ S, ∀ j, i ∉ G j

-- If a second sink cannot distinguish the chosen sink's conditional
-- probabilities, delete that second sink and apply induction.
theorem sinkDrop (hg : Acyclic G) (rt : G t = ∅) (kt : k ≠ t) (ky : k ≠ y)
    (ho : ∀ i, k ∉ G i) (ht : t ∉ Z) (hy : y ∉ Z) (hk : k ∉ Z)
    (hs : Sinks G Z) (hv : Good G t y (insert k Z)) :
    DSep G {t} {k} Z ∨ DSep G {y} {k} (insert t Z) := by
  induction Z using Finset.strongInduction with
  | H Z ih =>
    by_cases h : ∃ v ∈ Z, DSep G {k} {v} (insert t (Z.erase v))
    · obtain ⟨v,hvZ,hd⟩ := h
      have ne : v ≠ k := by rintro rfl; contradiction
      have e : insert v (insert k (Z.erase v)) = insert k Z := by rw [insert_comm,insert_erase hvZ]
      have g : Good G t y (insert k (Z.erase v)) :=
        smaller hg rt (by rw [e]; simp [Ne.symm kt,ht]) (by rw [e]; simp [Ne.symm ky,hy])
          (by simp [ne]) (hs v hvZ) (by rw [e]; exact hv)
      rcases ih _ (erase_ssubset hvZ) (fun h => ht (mem_of_mem_erase h))
        (fun h => hy (mem_of_mem_erase h)) (fun h => hk (mem_of_mem_erase h))
        (fun i hi => hs i (mem_of_mem_erase hi)) g with d|d
      · left
        simpa only [insert_erase hvZ] using (addCond hg d.symm (.inr hd)).symm
      · right
        simpa only [insert_comm v t,insert_erase hvZ] using (addCond hg d.symm (.inl hd)).symm
    by_cases h₁ : DSep G {t} {k} Z
    · exact .inl h₁
    right
    by_contra h₂
    have hb : k ∉ insert t Z := by simp [kt,hk]
    have full : ∀ v ∈ insert t Z, ¬ DSep G {k} {v} ((insert t Z).erase v) := by
      intro v he
      rcases mem_insert.mp he with rfl|he
      · rw [erase_insert ht]
        exact fun p => h₁ p.symm
      · have vt : v ≠ t := by rintro rfl; contradiction
        rw [erase_insert_of_ne vt.symm]
        exact fun p => h ⟨_,he,p⟩
    obtain ⟨M,hc,hd⟩ := separate (y := y) hg hb full (fun e => h₂ e.symm)
    exact exclude hg (by simp [Ne.symm kt,ht]) hv ho ky hb (insert_comm _ _ _) M hc hd
      (fun e => (kt e).elim)

theorem rootSep (hg : Acyclic G) (rt : G t = ∅) (ty : t ≠ y)
    (ht : t ∉ Z) (hy : y ∉ Z) (hs : Sinks G Z) (hv : Good G t y Z) :
    DSep G {t} {y} Z := by
  induction Z using Finset.induction_on with
  | empty =>
    apply DSep.symm
    apply byCond hg
    intro M
    rw [insert_empty_eq,← rootEffect hg rt,← hv M,score,off_empty,sum_singleton,
      show cond M.joint ∅ {t} (nil _) = 1 by rw [cond,empty_union,div_self (massPos M _ _)],one_mul]
    exact (cond_total _ (notMem_empty t) ty.symm _ (fun _ => pos M _ _)).symm
  | @insert k Z hk ih =>
    simp only [mem_insert,not_or] at ht hy
    have sk := hs k (mem_insert_self _ _)
    have s : Sinks G Z := fun i hi => hs i (mem_insert_of_mem hi)
    have d := sinkDrop hg rt (Ne.symm ht.1) (Ne.symm hy.1) sk ht.2 hy.2 hk s hv
    have a := ih ht.2 hy.2 s (drop hg ht.2 hy.2 hk (Ne.symm ht.1) (Ne.symm hy.1) d hv)
    rcases d with d|d
    · exact addCond hg a (.inl d)
    · exact (addCond hg a.symm (.inr d)).symm

theorem flipLaw (M : Net G) (t : Fin n) :
    ∃ N : Net G, ∀ S, mass N.joint S = marg M.joint S (flipAt t (nil _)) := by
  let N : Net G := {
    cpt := fun i z u => M.cpt i (flipAt t z) (if i = t then u else flipBit u)
    local_ := by
      intro i z w e
      have h : M.cpt i (flipAt t z) = M.cpt i (flipAt t w) :=
        M.local_ _ _ _ fun j hj => by simp [flipAt,e j hj]
      rw [h]
    pos := fun _ _ _ => M.pos _ _ _
    norm := by
      intro i z
      have h := M.norm i (flipAt t z)
      by_cases e : i = t
      · simpa [e] using h
      rw [Fin.sum_univ_two] at h ⊢
      simpa [e,flipBit,add_comm] using h }
  refine ⟨N,fun S => ?_⟩
  unfold mass marg
  rw [sum_filter,sum_filter]
  apply Fintype.sum_equiv (flipEquiv t)
  intro z
  have eq : flipEquiv t z = flipAt t z := rfl
  rw [eq]
  have same (i) : flipAt t z i = flipAt t (nil _) i ↔ z i = 0 := by
    by_cases e : i = t
    · simp [e,flipAt,nil]
    simp only [flipAt,e,ite_false,nil]
    exact (show Function.Involutive flipBit from flipBit_flipBit).injective.eq_iff
  split_ifs with h h' h'
  · rfl
  · exact (h' (fun i hi => (same i).mpr (h i hi))).elim
  · exact (h (fun i hi => (same i).mp (h' i hi))).elim
  · rfl

theorem differs (hg : Acyclic G) (ht : t ∉ Z) (hk : k ∈ Z)
    (h : ¬ DSep G {t} {k} (Z.erase k)) :
    ∃ M : Net G, cond M.joint {t} Z (nil _) ≠ marg M.joint {t} (nil _) := by
  by_contra! he
  have kt : k ≠ t := by rintro rfl; contradiction
  apply h
  apply distinguish hg ht hk (z := flipAt t (nil _)) (by simp [kt,flipAt,nil,flipBit])
  intro M
  obtain ⟨N,hn⟩ := flipLaw M t
  have e := he N
  unfold cond at e
  change mass N.joint _ / mass N.joint _ = mass N.joint _ at e
  rw [hn,hn,hn] at e
  rw [he M,cond,e]
  exact marg_congr _ _ (by simp [flipAt,nil])

theorem genMarg (G : Graph (Fin n)) (Z : Finset (Fin n)) (t : Fin n) :
    Generic G (fun M => cond M.joint {t} Z (nil _) ≠ marg M.joint {t} (nil _)) := by
  apply genLaw _ (fun p => mass p ({t} ∪ Z) - mass p {t} * mass p Z)
  · intro M
    rw [cond, ne_eq,div_eq_iff (massPos M _ _),ne_eq,sub_eq_zero]
    rfl
  · exact fun M N => (massPoly M N _).sub ((massPoly M N _).mul (massPoly M N _))

theorem sinkT (hg : Acyclic G) (ht : t ∉ Z) (ty : t ≠ y)
    (ho : ∀ i, t ∉ G i) (hv : Good G t y Z)
    (full : ∀ v ∈ Z, ¬ DSep G {t} {v} (Z.erase v)) (ne : Z.Nonempty) :
    DSep G {t} {y} Z := by
  by_contra bad
  obtain ⟨v,hvZ⟩ := ne
  let S := (off Z (nil (Fin n))).erase (nil _)
  obtain ⟨M,hc,hd⟩ := separate hg ht full bad
  have g : Generic G (fun M => cross M.joint Z t y ≠ 0) :=
    genLaw _ (fun P => cross P Z t y) (fun _ => Iff.rfl) (fun _ _ => crossPoly _ _ _ _ _)
  have e := genMany S (Different (G := G) Z t) (fun _ _ => genDiff _ _ _ _)
    (fun i hi => ⟨M,hd i hi⟩)
  obtain ⟨N,⟨c,d⟩,p⟩ := meet (genAnd g e.1) (genMarg G Z t) ⟨M,hc,hd⟩
    (differs hg ht hvZ (full v hvZ))
  exact exclude hg ht hv ho ty ht rfl N c d (fun _ => p)

theorem constantCond (hg : Acyclic G) (ht : t ∉ Z)
    (h : ∀ (M : Net G) (x : X n), cond M.joint {t} Z x = cond M.joint {t} ∅ x) :
    DSep G {t} Z ∅ := by
  apply complete hg
  intro i hi v hv M
  obtain rfl := mem_singleton.mp hi
  let x := nil (Fin n)
  have iv : i ≠ v := by rintro rfl; contradiction
  have d : Disjoint (Z.erase v) ({v} : Finset _) := by simp
  have d' : Disjoint (Z.erase v) (insert i {v}) := by simp [ht]
  have e := sumMargSet M.joint d x
  have a := sumMargSet M.joint d' x
  have ev : Z.erase v ∪ {v} = Z := by rw [union_comm,singleton_union,insert_erase hv]
  rw [union_insert,ev] at a
  rw [ev] at e
  have b : marg M.joint (insert i {v}) x =
      marg M.joint {i} x * marg M.joint {v} x := by
    rw [← a,← e,mul_sum]
    apply sum_congr rfl
    intro z hz
    have p := h M z
    rw [margT hg,cond,singleton_union,div_eq_iff (massPos M _ _)] at p
    rw [p]
    congr 1
    exact marg_congr _ _ (fun j hj => memOff.mp hz _ (by rw [mem_singleton.mp hj]; simp [ht]))
  rw [cross,insert_empty_eq,insert_empty_eq]
  change marg _ _ x * marg _ ∅ x - marg _ _ x * marg _ _ x = 0
  rw [total hg,b,mul_one,sub_self]

theorem obs (hg : Acyclic G) (ht : t ∉ Z) (hy : y ∉ Z)
    (hd : DSep G {t} {y} Z) (hv : Good G t y Z) (M : Net G) (x : X n) :
    cond M.joint {y} {t} x = M.effect t y x := by
  have e (z : X n) :
      (∑ u : Fin 2, cond M.joint {t} ∅ (Function.update z t u) *
        cond M.joint {y} (insert t Z) (Function.update z t u)) =
        cond M.joint {y} (insert t Z) z := by
    have d (w : X n) : cond M.joint {y} (insert t Z) w = cond M.joint {y} Z w := by
      simpa only [singleton_union] using markov hg M hd.symm w
    by_cases ty : t = y
    · subst t
      exact False.elim (noSelf hy M (by
        have p := markov hg M hd (nil _)
        simp only [cond,singleton_union] at p
        exact sub_eq_zero.mpr ((div_eq_div_iff (massPos M _ _) (massPos M _ _)).mp p)))
    simp only [d,condEq _ (show t ∉ ({y} : Finset _) ∪ Z by simp [ty,ht]),← sum_mul]
    rw [sum_cond_one M.joint (notMem_empty _) _ (by rw [total hg]; norm_num),one_mul]
  have d (z : X n) : cond M.joint Z {t} z * cond M.joint {y} (insert t Z) z =
      marg M.joint (Z ∪ ({y} ∪ {t})) z / marg M.joint {t} z := by
    have p := condChain M Z {y} {t} z
    rw [union_comm Z {t},singleton_union t Z] at p
    rw [← p,cond,union_comm {y} Z,union_assoc]
  have dis : Disjoint Z ({y} ∪ ({t} : Finset _)) := by simp [hy,ht]
  rw [← hv M x,score]
  have den (z : X n) (hz : z ∈ off Z x) : marg M.joint {t} z = marg M.joint {t} x :=
    marg_congr _ _ fun i hi => memOff.mp hz i (by rwa [mem_singleton.mp hi])
  simp only [e,d]
  rw [cond,← sumMargSet M.joint dis x,sum_div]
  exact sum_congr rfl fun z hz => by rw [den z hz]

theorem underCase (hg : Acyclic G) (ty : t ≠ y) (ht : t ∉ Z) (hy : y ∉ Z)
    (ho : ∀ i, t ∉ G i) (hv : Good G t y Z) :
    (∀ (M : Net G) (x : X n), cond M.joint {t} Z x = cond M.joint {t} ∅ x) ∨
    (DSep G {t} {y} Z ∧ DSep G {t} {y} ∅) := by
  induction Z using Finset.strongInduction with
  | H Z ih =>
    by_cases h : ∃ k ∈ Z, DSep G {t} {k} (Z.erase k)
    · obtain ⟨k,hk,hd⟩ := h
      have ht' : t ∉ Z.erase k := fun h => ht (mem_of_mem_erase h)
      have hy' : y ∉ Z.erase k := fun h => hy (mem_of_mem_erase h)
      have g := drop hg ht' hy' (notMem_erase k Z) (by rintro rfl; contradiction)
        (by rintro rfl; contradiction) (.inl hd) (by rwa [insert_erase hk])
      rcases ih _ (erase_ssubset hk) ht' hy' g with p|⟨p,q⟩
      · left
        intro M x
        have a := markov hg M hd x
        rw [singleton_union,insert_erase hk] at a
        exact a.trans (p M x)
      · exact .inr ⟨by simpa only [insert_erase hk] using addCond hg p (.inl hd),q⟩
    by_cases he : Z.Nonempty
    · have d := sinkT hg ht ty ho hv (fun i hi hi' => h ⟨i,hi,hi'⟩) he
      have e := noObsBias hg ty.symm (obs hg ht hy d hv)
      have eq : under G {t} = G := by
        funext i
        simp [under,← erase_eq,erase_eq_of_notMem (ho i)]
      exact .inr ⟨d,eq ▸ e⟩
    · rw [not_nonempty_iff_eq_empty.mp he]
      exact .inl (fun _ _ => rfl)

theorem restore (S : Finset (Fin n)) (hs : S ⊆ Z)
    (h : DSep (under G S) {t} {y} Z) : DSep G {t} {y} Z := by
  induction S using Finset.induction_on with
  | empty => simpa using h
  | @insert k S hk ih =>
    have eq : under G (insert k S) = under (under G S) {k} := by
      funext i
      ext j
      simp [under]
      tauto
    rw [eq] at h
    exact ih (fun i hi => hs (mem_insert_of_mem hi)) (uncutCond (hs (mem_insert_self _ _)) h)

-- Hold every use of the treatment fixed at its observed value.
def freeze (M : Net G) (t : Fin n) (x : X n) : Net (under G {t}) where
  cpt i z := M.cpt i (Function.update z t (x t))
  local_ i z w e := M.local_ _ _ _ fun j hj => by
    by_cases h : j = t
    · simp [h]
    · rw [Function.update_of_ne h,Function.update_of_ne h]
      exact e j (mem_sdiff.mpr ⟨hj,by simp [h]⟩)
  pos := fun _ _ _ => M.pos _ _ _
  norm := fun _ _ => M.norm _ _

theorem frozen (hg : Acyclic G) (h : DSep (under G {t}) {t} {y} Z)
    (M : Net G) (x : X n) :
    cond M.joint {y} (insert t Z) x = cond (freeze M t x).joint {y} Z x := by
  have e (S : Finset (Fin n)) (ht : t ∈ S) :
      marg M.joint S x = marg (freeze M t x).joint S x := by
    unfold marg
    rw [sum_filter,sum_filter]
    refine sum_congr rfl fun z _ => ?_
    split
    · next p =>
      have eq : Function.update z t (x t) = z := by rw [← p t ht,Function.update_eq_self]
      simp only [Model.joint,freeze,eq]
    · rfl
  have d := markov (acyclic_subgraph hg (underSub _ _)) (freeze M t x) h.symm x
  rw [singleton_union] at d
  rw [← d,cond,cond,e _ (by simp),e _ (by simp)]

theorem combine (hg : Acyclic G) (ty : t ≠ y) (ht : t ∉ Z)
    (h : DSep (under G {t}) {t} {y} Z) (p : DSep (bar G {t}) {t} {y} Z) :
    DSep G {t} {y} Z := by
  apply DSep.symm
  apply byCond hg
  intro M
  let N : Net (bar G {t}) := {
    cpt := (reset M t).cpt
    pos := (reset M t).pos
    norm := (reset M t).norm
    local_ := by
      intro i z w e
      by_cases k : i = t
      · simp [reset,toss,k]
      · exact (reset M t).local_ _ _ _ (by simpa [bar,k] using e) }
  have a := acyclic_subgraph hg (underSub G {t})
  have s (x : X n) : cond M.joint {y} (insert t Z) x = cond N.joint {y} Z x := by
    have q := markov (acyclic_subgraph hg (barSub _ _)) N p.symm x
    rw [singleton_union] at q
    rw [← q]
    change _ = cond (reset M t).joint {y} (insert t Z) x
    rw [frozen hg h,frozen hg h]
    have same := sameMarginSink a (t := t) (by simp [under]) (freeze (reset M t) t x)
      (freeze M t x) (fun i hi => by simp [freeze,reset,toss,hi])
    rw [cond,cond,same _ (by simp [ty,ht]),same _ ht]
  rw [s,cond_total M.joint ht ty.symm _ (fun _ => pos M _ _)]
  simp only [s,condEq N.joint (show t ∉ ({y} : Finset _) ∪ Z by simp [ht,ty]),← sum_mul,
    sum_cond_one M.joint ht _ (pos M _ _),one_mul]

end
end Front

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

namespace Outcome
section Weights
variable {n m : ℕ} {G : Graph (Fin n)} {t y b : Fin n}
  {R : Fin 4 → Finset (Fin n)} {A B S : Finset (Fin n)}

/-- Marginalizing the adjusted law commutes with both averages. -/
theorem marginal_adjusted (_ta : t ∉ A) (ts : t ∉ S)
    (as' : Disjoint A S) (bs : Disjoint B S)
    (M : Model G (fun _ => Fin m)) (x : Vec n m) :
    ∑ w ∈ off S x, adjusted M (S ∪ B) A t w = adjusted M B A t x := by
  unfold adjusted
  rw [← sum_off_union as'.symm,union_comm S A,sum_off_union as']
  apply sum_congr rfl
  intro z _
  have e : ∀ w ∈ off S z, cond M.joint A {t} w = cond M.joint A {t} z :=
    fun _ hw => cond_const M.joint as'.symm (disjoint_singleton_right.mpr ts) hw
  rw [sum_congr rfl (fun w hw => congrArg (· * inner M.joint t A (S ∪ B) w) (e w hw)),
    ← mul_sum]
  congr 1
  simpa only [avg, singleton_union,inner] using avg_marg M
    (disjoint_singleton_right.mpr ts) as'.symm bs.symm z

theorem frontGood (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B) (hb : b ∈ B)
    (h : ∀ (M : Binary.Net G) (x : Vec n 2),
      adjusted M B A t x = marg (M.doJoint {t} x) B x) :
    Front.Good G t b A := by
  intro M x
  let S := B.erase b
  have eq : S ∪ {b} = B := by rw [union_comm,singleton_union,insert_erase hb]
  have ds : Disjoint {b} S := disjoint_singleton_left.mpr (notMem_erase b B)
  have st : t ∉ S := fun h => tb (mem_of_mem_erase h)
  have e := marginal_adjusted ta st (ab.mono_right (erase_subset b B)) ds M x
  rw [eq] at e
  have f : Front.score M.joint t b A x = adjusted M {b} A t x := by
    simp only [Front.score,adjusted,inner_sum,mul_comm (cond _ {t} ∅ _)]
  rw [f,← e, Model.effect,← sum_marg_union (M.doJoint {t} x) ds.symm x,eq]
  apply sum_congr rfl
  intro z hz
  rw [h,M.doJoint_congr {t} (x0 := z) (x0' := x)
    (off_agree hz (disjoint_singleton_right.mpr st))]

/-- When T and B are separated given the full A, every B coordinate
can use the removal with the entire A as the chosen part. -/
theorem empty_by_sep {Q : Fin 6 → Finset (Fin n)}
    (he : Q 2 = ∅) (h : DSep G (Q 0) (Q 3) (Q 5)) :
    Emptied emptyRule 1 n G Q := by
  induction hm : (Q 3).card using Nat.strong_induction_on generalizing Q with
  | ind m ih =>
    rcases (Q 3).eq_empty_or_nonempty with e | ⟨v,hv⟩
    · exact .done Q e
    refine Emptied.step Q v hv ?_ ?_
    · left
      simp only [Crit.HoldsSets,Mut.graphSets,roleUnion,List.toFinset_cons,List.toFinset_nil,
        biUnion_insert,biUnion_empty,union_empty,bar_empty,under_empty]
      change DSep G {v} (Q 0) (Q 2 ∪ ((Q 3 \ {v}) ∪ Q 5))
      rw [he,empty_union,← erase_eq]
      exact (sepMove h hv).symm
    · refine ih (Q 3 \ {v}).card ?_ (Q := remove Q 1 v) he
        (sep_subset h Subset.rfl sdiff_subset) rfl
      rw [← erase_eq,← hm]
      exact card_erase_lt_of_mem hv

theorem no_sep (hr : Binding R t y) (red : Terminal G R) (ne : (R 3).Nonempty) :
    ¬ DSep G {t} (R 3) (R 2) := by
  intro h
  obtain ⟨b,hb⟩ := ne
  apply red 1 b hb
  right
  refine ⟨R 2, Subset.rfl, ?_, ?_⟩
  · simp only [Crit.HoldsSets,Mut.graphSets,roleUnion,List.toFinset_cons,List.toFinset_nil,
      biUnion_insert,biUnion_empty,union_empty,bar_empty,under_empty]
    change DSep G {b} ((R 2 \ R 2) ∪ R 0) ((R 3 \ {b}) ∪ R 2) ∧
      DSep G (R 2) (R 2 \ R 2) ((R 3 \ {b}) ∪ R 0)
    rw [sdiff_self,bot_eq_empty,empty_union,hr.treatment,← erase_eq]
    exact ⟨(sepMove h hb).symm,sepEmpty _ _ _⟩
  · apply empty_by_sep
    · exact sdiff_self
    change DSep G (R 0) (R 3 \ {b}) (R 2)
    rw [hr.treatment]
    exact sep_subset h Subset.rfl sdiff_subset

theorem second_step (hr : Binding R t y)
    (a : DSep (under G {t}) {t} (R 2) ∅)
    (b : DSep (bar G {t}) {t} (R 3) (R 2)) : H_1 n G R := by
  apply GraphCond.PrunedBy.base
  refine Or.inr (Or.inr ⟨∅,empty_subset _,?_,Crit.Pruned.base _ trivial⟩)
  simp only [W_1_2,Crit.HoldsSets,Mut.graphSets,roleUnion,List.toFinset_cons,
    List.toFinset_nil,biUnion_insert,biUnion_empty,union_empty,bar_empty,under_empty]
  change DSep G ∅ (R 0) ∅ ∧ DSep (under G (R 0)) (R 2 \ ∅) (R 0) ∅ ∧
    DSep (bar G (R 0)) (R 3) (R 0) ((R 2 \ ∅) ∪ ∅)
  rw [hr.treatment,sdiff_empty,union_empty]
  exact ⟨(sepEmpty _ _ _).symm,a.symm,b.symm⟩

open Front in
theorem weights_force_step (hg : Acyclic G) (hr : Binding R t y)
    (red : Terminal G R) (ne : (R 3).Nonempty)
    (h : ∀ (M : Binary.Net G) (x : Vec n 2),
      adjusted M (R 3) (R 2) t x = marg (M.doJoint {t} x) (R 3) x) :
    H_1 n G R := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  have g b (hb : b ∈ R 3) := frontGood ta tb ab hb h
  have hb : DSep (bar G {t}) {t} (R 3) (R 2) := by
    apply sepOne (acyclic_subgraph hg (barSub _ _))
    intro i hi b hb
    obtain rfl := mem_singleton.mp hi
    let J := under (bar G {i}) (R 2)
    have hs : J.Sub G := fun c => (underSub _ _ c).trans (barSub _ _ c)
    have sink : Sinks J (R 2) := fun _ hi _ e => (mem_sdiff.mp e).2 hi
    exact restore _ Subset.rfl (rootSep (acyclic_subgraph hg hs) (by simp [under,bar])
      (ne_of_mem_of_not_mem hb tb).symm ta (disjoint_right.mp ab hb) sink (subGood hs (g b hb)))
  apply second_step hr _ hb
  by_contra bad
  apply no_sep hr red ne
  apply sepOne hg
  intro i hi b hbi
  obtain rfl := mem_singleton.mp hi
  have ib := (ne_of_mem_of_not_mem hbi tb).symm
  have hu := acyclic_subgraph hg (underSub G {i})
  rcases underCase hu ib ta (disjoint_right.mp ab hbi) (by simp [under])
      (subGood (underSub _ _) (g b hbi)) with hu'|⟨p,_⟩
  · exact (bad (constantCond hu ta hu')).elim
  exact combine hg ib ta p (sep_subset hb Subset.rfl (singleton_subset_iff.mpr hbi))

theorem first_step_iff (hr : Binding R t y) :
    W_1.HoldsSets G R ↔ DSep (under G {t}) {y} {t} (R 3) := by
  simp [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome]
  exact ⟨DSep.symm,DSep.symm⟩

/-- The tests on the outcome component either give both conditions
of the first step, or give a stable coordinate of B. If the first
separation fails, this coordinate cannot reach T while avoiding the
other members of B. -/
theorem terminal_cases (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Terminal G R) (ne : (R 3).Nonempty) :
    (W_1.HoldsSets G R ∧ H_1 n G R) ∨
      ∃ b ∈ R 3, Stable3 G (R 3) (R 2) t b ∧
        (¬ W_1.HoldsSets G R → ¬ Reaches (under G (R 3 \ {b})) b t) := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  obtain ⟨N,cov,back,sep⟩ := anyGroup hr red
  by_cases h : ∃ b ∈ N.H ∩ R 3, Silent G N.H (R 3) (R 2) t b
  · right
    obtain ⟨b,hb,sil⟩ := h
    obtain ⟨bh,bm⟩ := mem_inter.mp hb
    refine ⟨b,bm,silent_stable hg tb ta ab.symm cov bh bm sil,?_⟩
    intro nw p
    have ht : t ∈ N.H := by_contra fun h => nw ((first_step_iff hr).mpr (sep h))
    have hh : ∀ j, Reaches (under G (R 3 \ {b})) b j →
        j ≠ b → Reaches G j t → j ∈ N.H → False := by
      intro j r
      induction r with
      | refl => exact fun e => (e rfl).elim
      | @tail u v r e ih =>
        intro _ vt vh
        obtain ⟨e,nu⟩ := mem_sdiff.mp e
        by_cases ub : u = b
        · subst u
          exact silent_leaf hg tb ta ab.symm bh sil _ vh e
        have ut : u ≠ t := fun f => mem_parent_no_reverse hg e (f.symm ▸ vt)
        have um : u ∉ R 3 := fun k => nu (mem_sdiff.mpr ⟨k,by simp [ub]⟩)
        exact ih ub (vt.head e) (back _ vh _ e (by simp [ut,um]))
    exact hh _ p (ne_of_mem_of_not_mem bm tb).symm .refl ht
  have ht : t ∉ N.H := fun ht => h (hasSilent hg hr hv N ht)
  push Not at h
  left
  exact ⟨(first_step_iff hr).mpr (sep ht),weights_force_step hg hr red ne (readB hg hr hv N ht cov h)⟩
end Weights
end Outcome

/- The ratio in Stable3 is tested one coordinate at a time. Its
constancy rules out directed paths from b to the rest of B that avoid T. -/

namespace Outcome
section Finale
variable {n m : ℕ} {G : Graph (Fin n)} {t y a : Fin n} {A B J : Finset (Fin n)}
    {R : Fin 4 → Finset (Fin n)}
variable {card : Fin n → ℕ}
theorem enough_mass (n : ℕ) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ k : ℕ, k ≤ n → (15 / 16 : ℝ) < q ^ k := by
  let e : ℝ := 1 / (16 * ((n : ℝ) + 1))
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hd : 0 < 16 * ((n : ℝ) + 1) := by linarith
  have he : 0 < e := one_div_pos.mpr hd
  have heHalf : e ≤ 1 / 2 := by
    dsimp [e]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine ⟨1 - e, by linarith, by linarith, ?_⟩
  intro k hk
  have hkn : (k : ℝ) ≤ n := Nat.cast_le.mpr hk
  have hke : (k : ℝ) * e < 1 / 16 := by
    dsimp [e]
    rw [mul_one_div, div_lt_iff₀ hd]
    linarith
  have hpow : ∀ j : ℕ, 1 - (j : ℝ) * e ≤ (1 - e) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Nat.cast_succ]
      have heq := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 - e by linarith)
      have hnonneg : 0 ≤ (j : ℝ) * e * e :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) he.le) he.le
      nlinarith only [heq, hnonneg]
  linarith [hpow k]

theorem binary_copy (G : Graph (Fin n)) (a : Fin n) :
    ∃ (M : Model G (fun _ => Fin 2)) (x : Fin 2 → Vec n 2),
      (∀ i, Reach G a i → x 0 i ≠ x 1 i) ∧
      ∀ b, (15 / 16 : ℝ) < M.doJoint {a} (x b) (x b) := by
  classical
  let U := fun i => Reach G a i
  have step (i : Fin n) (hi : U i ∧ i ≠ a) : ∃ p ∈ G i, U p := by
    rcases hi.1.cases_tail with h | ⟨p, hp, he⟩
    · exact (hi.2 h).elim
    exact ⟨p, he, hp⟩
  let x (b : Fin 2) (i : Fin n) := if U i then b else 0
  let prediction (i : Fin n) (z : Vec n 2) :=
    if hi : U i ∧ i ≠ a then z (step i hi).choose else 0
  obtain ⟨q,hq,hq1,hlarge⟩ := enough_mass n
  let M : Model G (fun _ => Fin 2) := {
    cpt := fun i z v => (if v = prediction i z then q else 0) + (1-q)/2
    local_ := by
      intro i z w e
      have h : prediction i z = prediction i w := by
        unfold prediction
        split
        next hi => exact e _ (step _ hi).choose_spec.1
        · rfl
      rw [h]
    pos := by intros; split <;> linarith
    norm := by
      intros
      rw [sum_add_distrib]
      simp
      ring
  }
  refine ⟨M,x,fun i hi => by simp [x,show U i from hi],?_⟩
  intro b
  apply (hlarge (univ \ {a} : Finset (Fin n)).card
    (by simpa using card_le_univ (univ \ {a} : Finset (Fin n)))).trans_le
  rw [Model.doJoint,ite_eq_left (fun _ _ => rfl),← prod_const]
  refine prod_le_prod₀ (fun _ _ => hq.le) fun i hi => ?_
  have ne : i ≠ a := by simpa using hi
  have e : prediction i (x b) = x b i := by
    by_cases h : U i
    · simp [prediction,x,h,ne,(step i ⟨h,ne⟩).choose_spec.2]
    simp [prediction,x,h]
  simp only [M,e,ite_true]
  linarith

theorem marginal_lt_of_outside {n : ℕ} {card : Fin n → ℕ}
    (f : (∀ i, Fin (card i)) → ℝ) (hf : ∀ w, 0 ≤ f w) (hn : ∑ w, f w = 1)
    (S : Finset (Fin n)) (z w : ∀ i, Fin (card i))
    (hout : ¬ ∀ i ∈ S, w i = z i) {c : ℝ} (hc : c < f w) :
    marg f S z < 1 - c := by
  classical
  let D := univ.filter (fun v : ∀ i, Fin (card i) => ∀ i ∈ S, v i = z i)
  have hd : (∑ v ∈ D, f v) = marg f S z := by
    unfold D marg
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext v
    simp only [Finset.mem_filter]
  rw [← hd]
  have hw : w ∉ D := by simpa [D] using hout
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (insert w D)) (fun v _ _ => hf v)
  rw [Finset.sum_insert hw, hn] at hsum
  linarith

theorem reach_from_sink {n : ℕ} {G : Graph (Fin n)} {s v : Fin n}
    (hs : ∀ i, s ∉ G i) (p : Reach G s v) : s = v := by
  rcases p.cases_head with h | ⟨i, hi, _⟩
  · exact h
  · exact (hs i hi).elim
theorem sum_drop_nonancestors {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    {card : Fin n → ℕ} (K : (i : Fin n) → (∀ j, Fin (card j)) → Fin (card i) → ℝ)
    (hK : ∀ i x x', (∀ j ∈ G i, x j = x' j) → K i x = K i x')
    (hn : ∀ i x, ∑ v, K i x v = 1)
    (S D : Finset (Fin n)) (hS : ∀ i ∈ S, G i ⊆ S) (hD : D ⊆ S)
    (x : ∀ j, Fin (card j)) (U : Finset (Fin n)) (hU : Disjoint S U) :
    (∑ z ∈ off (D ∪ U) x, ∏ i ∈ S ∪ U, K i z (z i)) =
      ∑ z ∈ off D x, ∏ i ∈ S, K i z (z i) := by
  classical
  obtain ⟨rank, hrank⟩ := hG
  induction U using Finset.strongInduction with
  | H U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨m, hm, hmax⟩ := U.exists_max_image rank hne
    have hmS : m ∉ S := fun h => Finset.disjoint_left.mp hU h hm
    have hmD : m ∉ D := fun h => hmS (hD h)
    have hmfree : m ∉ D ∪ U.erase m := by simp [hmD]
    have hmprod : m ∉ S ∪ U.erase m := by simp [hmS]
    have hchild : ∀ i ∈ S ∪ U.erase m, m ∉ G i := by
      intro i hi he
      rcases mem_union.mp hi with hi | hi
      · exact hmS (hS i hi he)
      · exact (not_lt_of_ge (hmax i (mem_of_mem_erase hi))) (hrank i m he)
    have hself : m ∉ G m := fun he => (lt_irrefl _) (hrank m m he)
    have he (L : Finset (Fin n)) : L ∪ U = insert m (L ∪ U.erase m) := by
      rw [← union_insert, insert_erase hm]
    rw [he D, sum_off_insert hmfree, he S]
    have hterm (z : ∀ j, Fin (card j)) (u : Fin (card m)) :
        (∏ i ∈ insert m (S ∪ U.erase m), K i (Function.update z m u)
          (Function.update z m u i)) =
          K m z u * ∏ i ∈ S ∪ U.erase m, K i z (z i) := by
      rw [prod_insert hmprod, Function.update_self]
      congr 1
      · exact congrFun (hK m _ _ fun j hj =>
          Function.update_of_ne (show j ≠ m from fun e => hself (e ▸ hj)) u z) u
      · apply prod_congr rfl
        intro i hi
        rw [Function.update_of_ne (show i ≠ m from fun e => hmprod (e ▸ hi))]
        exact congrFun (hK i _ _ fun j hj =>
          Function.update_of_ne (show j ≠ m from fun e => hchild i hi (e ▸ hj)) u z) (z i)
    simp only [hterm, ← sum_mul, hn, one_mul]
    exact ih _ (erase_ssubset hm) (hU.mono_right (erase_subset _ _))

theorem ancestral (hG : Acyclic G)
    (K : (i : Fin n) → (∀ j, Fin (card j)) → Fin (card i) → ℝ)
    (hK : ∀ i x x', (∀ j ∈ G i, x j = x' j) → K i x = K i x')
    (hn : ∀ i x, ∑ v, K i x v = 1)
    {S : Finset (Fin n)} (hS : ∀ i ∈ S, G i ⊆ S)
    (Z : Finset (Fin n)) (hz : Z ⊆ S) (x : ∀ j, Fin (card j)) :
    marg (fun z => ∏ i, K i z (z i)) Z x =
      ∑ z ∈ off (S \ Z) x, ∏ i ∈ S, K i z (z i) := by
  have hu : S \ Z ∪ (univ \ S) = univ \ Z := by
    ext i
    simp only [mem_union, mem_sdiff, mem_univ, true_and]
    have hh : i ∈ Z → i ∈ S := fun h => hz h
    tauto
  have h := sum_drop_nonancestors hG K hK hn S (S \ Z) hS sdiff_subset x (univ \ S)
    (disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi)
  rw [hu, show S ∪ (univ \ S) = univ by ext; simp] at h
  rw [← h]
  unfold marg off
  apply sum_congr _ (fun _ _ => rfl)
  ext z
  simp

theorem marg_no_source (hG : Acyclic G) (M : Model G (fun _ => Fin m))
    (h : a ∉ ancestors G A) (x : Vec n m) :
    marg (M.doJoint {a} x) A x = marg M.joint A x := by
  let K (i : Fin n) (z : Vec n m) (v : Fin m) :=
    if i = a then (if v = x a then (1:ℝ) else 0) else M.cpt i z v
  have hK (i : Fin n) (z z' : Vec n m) (h : ∀ j ∈ G i, z j = z' j) :
      K i z = K i z' := by
    funext v
    simp [K, M.local_ i z z' h]
  have hn (i : Fin n) (z : Vec n m) : ∑ v, K i z v = 1 := by
    by_cases hi : i = a <;> simp [K, hi, M.norm]
  have e : M.doJoint {a} x = fun z => ∏ i, K i z (z i) := by
    funext z
    rw [Model.doJoint, ← erase_eq, ← mul_prod_erase _ _ (mem_univ a)]
    have hp : ∏ i ∈ univ.erase a, K i z (z i) = ∏ i ∈ univ.erase a, M.cpt i z (z i) :=
      prod_congr rfl (fun i hi => ite_eq_right (ne_of_mem_erase hi))
    simp only [hp,K,ite_eq_left rfl,mem_singleton,forall_eq]
    split_ifs <;> simp
  have hc : ∀ i ∈ ancestors G A, G i ⊆ ancestors G A :=
    fun _ hi _ hj => ancestors_parent_closed _ _ hi hj
  have sub := seed_mem_ancestors G A
  unfold Model.joint
  rw [e, ancestral hG K hK hn hc _ sub, ancestral hG M.cpt M.local_ M.norm hc _ sub]
  exact sum_congr rfl (fun z _ => prod_congr rfl (fun i hi =>
    ite_eq_right (show i ≠ a from fun e => h (e ▸ hi))))

theorem do_sink (hG : Acyclic G) (M : Model G (fun _ => Fin m))
    (nt : a ∉ ancestors G (A.erase a)) (w : Vec n m) :
    marg (M.doJoint {a} w) A w = marg M.joint (A.erase a) w := by
  rw [← marg_no_source hG M nt]
  rw [marg,sum_filter,marg,sum_filter]
  apply sum_congr rfl
  intro z _
  by_cases eq : z a = w a
  · have c : (∀ j ∈ A,z j = w j) ↔ (∀ j ∈ A.erase a,z j = w j) := by
      exact ⟨fun h j hj => h j (mem_of_mem_erase hj),fun h j hj => by
        by_cases ja : j = a
        · rwa [ja]
        exact h _ (mem_erase.mpr ⟨ja,hj⟩)⟩
    split_ifs <;> first | rfl | tauto
  simp [Model.doJoint,eq]

end Finale
theorem offUpdate {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → Type}
    [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] {B : Finset ι} {y : ι}
    (hy : y ∉ B) (x : ∀ i, W i) (u : W y) (k : (∀ i, W i) → ℝ) :
    ∑ z ∈ off B (Function.update x y u), k z =
    ∑ z ∈ off B x, k (Function.update z y u) := by
  symm
  refine sum_nbij' (fun w => Function.update w y u) (fun w => Function.update w y (x y))
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro w hw
    refine mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩
    by_cases e : i = y
    · subst i; simp
    rw [Function.update_of_ne e,Function.update_of_ne e,(mem_filter.mp hw).2 i hi]
  · intro w hw
    refine mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩
    by_cases e : i = y
    · subst i; simp
    rw [Function.update_of_ne e,(mem_filter.mp hw).2 i hi,Function.update_of_ne e]
  · intro w hw
    rw [Function.update_idem,← (mem_filter.mp hw).2 _ hy,Function.update_eq_self]
  · intro w hw
    have h : w y = u := by simpa using (mem_filter.mp hw).2 _ hy
    rw [Function.update_idem,← h,Function.update_eq_self]

section Ad

variable {n m : ℕ} {G : Graph (Fin n)} {t y a : Fin n} {A B H : Finset (Fin n)}
    {R : Fin 4 → Finset (Fin n)}

theorem sepAdjusted (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (e : DSep G {t} A ∅)
    (M : Model G (fun _ => Fin m)) (x : Vec n m) :
    adjusted M B A t x = cond M.joint B ∅ x := by
  unfold adjusted
  have eq (w) := markov hg M e.symm w
  simp only [union_empty] at eq
  simp only [eq]
  · have w := total M (disjoint_singleton_left.mpr tb) (disjoint_empty_right _) x
    rw [← insert_empty_eq,sum_off_insert (notMem_empty _),off_empty,sum_singleton,insert_empty_eq] at w
    rw [← w]
    simp only [inner_sum,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    have h := total M ab (disjoint_singleton_right.mpr ta) (Function.update x t u)
    rw [offUpdate ta] at h
    rw [union_empty,← h,mul_sum]
    refine sum_congr rfl fun z hz => ?_
    have f := markov hg M e.symm (Function.update z t u)
    rw [union_empty,const_cond _ ta (notMem_empty _)] at f
    rw [f,union_comm A {t},singleton_union,cond_congr _ {t} ∅
      (z := Function.update z t u) (z' := Function.update x t u) (by
        intro i hi; simp at hi; simp [hi])]
    ring

end Ad
section SilentCase

variable {n : ℕ} {G : Graph (Fin n)} {t y a b : Fin n} {A B J : Finset (Fin n)}
    {R : Fin 4 → Finset (Fin n)}

theorem sink3 (hG : Acyclic G) (ht : t ∉ A) (ab : Disjoint A B)
    (_ha : a ∈ A) (tb : t ∉ B) (hs : Stable3 G A B t a) {j : Fin n} (hj : j ∈ A)
    (p : Reach (under G {t}) a j) : a = j := by
  classical
  let J := bar (under G {t}) {t}
  have sub : J.Sub G := by
    intro i
    unfold J bar
    split
    · exact empty_subset _
    exact sub_under G _ _
  have ac : Acyclic J := by
    obtain ⟨r,h⟩ := hG
    exact ⟨r,fun i k hk => h _ _ (sub _ hk)⟩
  have jt : ∀ i, t ∉ J i := by
    intro i
    by_cases e : i = t <;> simp [J,bar,under,e]
  have sep : DSep J A {t} B := by
    refine sep_coloring (fun i => i ≠ t) (fun i hi => ne_of_mem_of_not_mem hi ht)
      (fun i hi => not_not.mpr (mem_singleton.mp hi)) ?_
    intro c _ i hi _ j hj _
    have iff (k) (hk : k ∈ insert c (J c)) : k = t ↔ c = t := by
      rcases mem_insert.mp hk with rfl|e
      · rfl
      exact iff_of_false (fun he => jt c (he ▸ e)) (fun he => by simp [J,bar,he] at e)
    exact not_congr ((iff i hi).trans (iff j hj).symm)
  have path : Reach J a j := by
    have lift {v : Fin n} (q : Reach (under G {t}) a v) (ne : v ≠ t) : Reach J a v := by
      induction q with
      | refl => exact .refl
      | @tail u v _ e ih =>
        have nt : u ≠ t := by simpa using (mem_sdiff.mp e).2
        exact (ih nt).tail (by simpa [J,bar,ne] using e)
    exact lift p (ne_of_mem_of_not_mem hj ht)
  by_contra ne
  obtain ⟨M,x,d,h⟩ := binary_copy J a
  let u := Function.update (x 0) a (x 1 a)
  have eq := anti3 hs sub 2 M (x 0) u (fun _ h => Function.update_of_ne h _ _)
  have rep (w) : ratio3 M A B t a w = marg (M.doJoint {a} w) A w := by
    have split (W : Model J (fun _ => Fin 2)) (z) :
        marg W.joint (insert t A) z = marg W.joint A z * W.cpt t z (z t) := by
      have rel := sepIsolated jt (by simp [J,bar]) ht
      have m := markov ac W rel z
      rw [cond,cond,union_empty,union_empty,union_comm,singleton_union,marg_empty,
        ← W.doJoint_empty z,W.sum_doJoint ac,div_one,W.doJoint_empty,div_eq_iff (positive_margin _ _ _).ne'] at m
      rw [m]
      congr 1
      have hh : ∀ i ∈ ({t} : Finset (Fin n)), J i ⊆ {t} := by
        intro i h; rw [mem_singleton.mp h]; simp [J,bar]
      unfold Model.joint
      rw [ancestral ac W.cpt W.local_ W.norm hh _ Subset.rfl]
      simp [off_empty]
    have d := split M w
    have e : marg (M.doJoint {a} w) (insert t A) w = marg (M.doJoint {a} w) A w * M.cpt t w (w t) := by
      let L (i : Fin n) (z : Fin n → Fin 2) (v : Fin 2) :=
        if i = a then (if v = w a then (1:ℝ) else 0) else M.cpt i z v
      have hl (i z z') (h : ∀ j ∈ J i, z j = z' j) : L i z = L i z' := by
        funext v; simp [L,M.local_ i z z' h]
      have hn (i z) : ∑ v, L i z v = 1 := by by_cases ne : i = a <;> simp [L,ne,M.norm]
      have h : M.doJoint {a} w = fun z => ∏ i, L i z (z i) := by
        funext z
        rw [Model.doJoint,← erase_eq,← mul_prod_erase _ _ (mem_univ a)]
        have he : ∏ i ∈ univ.erase a, L i z (z i) = ∏ i ∈ univ.erase a, M.cpt i z (z i) :=
          prod_congr rfl (fun i hi => ite_eq_right (ne_of_mem_erase hi))
        simp only [he,L,ite_eq_left rfl,mem_singleton,forall_eq]
        split_ifs <;> simp
      rw [h]
      let U := ancestors J A
      have cu (i) (hi : i ∈ U) : J i ⊆ U := paClosed _ _ hi
      have nt : t ∉ U := by
        intro b
        obtain ⟨i,hi,q⟩ := anc_iff_reaches.mp b
        exact ht ((reach_from_sink jt q).symm ▸ hi)
      have ct (i) (hi : i ∈ insert t U) : J i ⊆ insert t U := by
        rcases mem_insert.mp hi with rfl|hi
        · simp [J,bar]
        exact (cu i hi).trans (subset_insert _ _)
      rw [ancestral ac L hl hn ct _ (insert_subset_insert _ (ancSelf _ _)),ancestral ac L hl hn cu _ (ancSelf _ _)]
      have ee : insert t U \ insert t A = U \ A := by ext j; by_cases je : j = t <;> simp [je,nt]
      rw [ee,sum_mul]
      apply sum_congr rfl; intro z hz0; rw [prod_insert nt, show L t z (z t) = M.cpt t w (w t) by
        have hz : z t = w t := by simp only [off,mem_filter] at hz0; exact hz0.2 t (by simp [nt])
        simp [L, Ne.symm (ne_of_mem_of_not_mem _ha ht),hz,M.local_ t z w (by simp [J,bar])],mul_comm]
    rw [ratio3,sepAdjusted ac tb ht ab.symm (sepIsolated jt (by simp [J,bar]) tb).symm M w,show cond M.joint A ∅ w = marg M.joint A w by rw [cond,union_empty,marg_empty,← M.doJoint_empty w,M.sum_doJoint ac,div_one,M.doJoint_empty],d,e,mul_div_mul_right _ _ (M.pos _ _ _).ne',mul_div_cancel₀ _ (positive_margin _ _ _).ne']
  rw [rep,rep,M.doJoint_congr {a} (x0 := u) (x0' := x 1) (by simp [u])] at eq
  have low : (15/16 : ℝ) < marg (M.doJoint {a} (x 0)) A (x 0) := by
    refine (h 0).trans_le ?_
    rw [marg_eq_agree]
    exact single_le_sum (fun w _ => M.doJoint_nonneg _ _ _) (mem_agree.mpr fun _ _ => rfl)
  have high := marginal_lt_of_outside _ (M.doJoint_nonneg {a} (x 1)) (M.sum_doJoint ac _ _)
    A u (x 1) (fun g => d j path ((g _ hj).trans (Function.update_of_ne (Ne.symm ne) _ _)).symm) (h 1)
  linarith

end SilentCase
section
variable {n : ℕ} {G : Graph (Fin n)} {t y a b : Fin n} {A B : Finset (Fin n)}
    {R : Fin 4 → Finset (Fin n)}

theorem noSourceStable (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ A) (st : Stable3 G A B t a) (nt : ¬ Reach G a t) :
    a ∉ ancestors G ((insert t A).erase a) := by
  intro h
  obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp h
  obtain ⟨ne,hj⟩ := mem_erase.mp hj
  rcases mem_insert.mp hj with rfl|hj
  · exact nt p
  exact ne (sink3 hg ta ab ha tb st hj (reach_under_of_no_through {t} p (by
    rintro i hi ⟨u,_⟩
    obtain rfl := mem_singleton.mp hi
    exact nt u))).symm

theorem adjPos (M : Model G (fun _ => Fin m)) (A B : Finset (Fin n)) (t : Fin n) (x : Vec n m) :
    0 < adjusted M B A t x := by
  have p (X Y) (w : Vec n m) : 0 < cond M.joint X Y w :=
    div_pos (positive_margin M _ _) (positive_margin M _ _)
  exact sum_pos (fun z _ => mul_pos (p _ _ _) (sum_pos (fun _ _ => mul_pos (p _ _ _) (p _ _ _))
    ⟨z,by simp [off]⟩)) ⟨x,by simp [off]⟩

theorem stableIndep (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (hb : b ∈ B) (st : Stable3 G B A t b)
    (nt : ¬ Reach G b t) (ind : DSep G {t} A ∅) : DSep G {t} {b} (B \ {b}) := by
  have no := noSourceStable hg tb ta ab.symm hb st nt
  have bt := ne_of_mem_of_not_mem hb tb
  let D := (insert t B).erase b
  have bd : b ∉ D := notMem_erase _ _
  have td : t ∈ D := mem_erase.mpr ⟨bt.symm,mem_insert_self _ _⟩
  have eq : B \ {b} = D.erase t := by unfold D; ext; simp; grind
  rw [eq]
  apply DSep.symm
  let z := Binary.nil (Fin n)
  let u := Function.update z t 1
  refine Binary.distinguish hg bd td (z := u) (by simp [u]) ?_
  intro M
  let W := adjusted M B A t
  let C := cond M.joint {b} D
  let F' := ratio3 M B A t b
  have ident (x : Vec n 2) : F' x * C x = W x := by
    unfold F' C W
    rw [ratio3,do_sink hg M no,cond,singleton_union,
      show insert b D = insert t B by unfold D; rw [insert_erase (mem_insert_of_mem hb)]]
    rw [mul_assoc,div_mul_div_cancel₀ (massPos M _ _),div_self (massPos M _ _),mul_one]
  have fix (w : Vec n 2) (v : Fin 2) : W (Function.update w t v) = W w := by
    unfold W
    rw [sepAdjusted hg ta tb ab ind,sepAdjusted hg ta tb ab ind]
    exact const_cond M.joint tb (notMem_empty t) _ _
  have totalW (w : Vec n 2) : ∑ v, W (Function.update w b v) = F' w := by
    have s : ∑ v, C (Function.update w b v) = 1 :=
      sum_cond_one M.joint bd w (positive_margin M _ _)
    rw [← mul_one (F' w),← s,mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [← ident,show F' (Function.update w b v) = F' w from
      (st 2 M w _ (fun _ h => Function.update_of_ne h _ _)).symm]
  have eu : F' u = F' z := by
    rw [← totalW,← totalW]
    exact sum_congr rfl fun v _ => by rw [show u = Function.update z t 1 from rfl,Function.update_comm bt.symm,fix]
  have nn : F' z ≠ 0 := left_ne_zero_of_mul ((ident z).symm ▸ (adjPos M A B t z).ne' :
    F' z * C z ≠ 0)
  change C z = C u
  apply mul_left_cancel₀ nn
  rw [ident,← eu,ident,show u = Function.update z t 1 from rfl,fix]

end
end Outcome

namespace Outcome
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
theorem back_prop (G : Graph (Fin n)) (S : Finset (Fin n))
    (P : Fin n → Prop) (hs : ∀ i ∈ S, P i)
    (he : ∀ i, P i → ∀ j ∈ G i, P j) : ∀ i ∈ ancestors G S, P i := by
  intro i hi
  obtain ⟨k,hk,h⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  exact Relation.ReflTransGen.head_induction_on h (hs k hk) (fun e _ ih => he _ ih _ e)

/- Vary one conditional probability table along a line. After multiplying
out the denominators the model identities hold as polynomial identities.
The determinant tests below distinguish the denominator for one assignment
from those for other assignments. All sampling arguments use positive
models. Normal tables with zeros enter only through polynomial identities. -/
namespace Pole
variable {n m : ℕ} {G : Graph (Fin n)} {t y a d : Fin n} {A B J X Z : Finset (Fin n)}
    {R : Fin 4 → Finset (Fin n)}
abbrev Tables (n m : ℕ) := Fin n → (Fin n → Fin m) → Fin m → ℝ

def LocalTables (G : Graph (Fin n)) (P : Tables n m) : Prop :=
  ∀ i w w', (∀ j ∈ G i, w j = w' j) → P i w = P i w'

noncomputable def law (P : Tables n m) (w : Fin n → Fin m) : ℝ := ∏ i, P i w (w i)

-- Polynomial inequalities which can be witnessed separately can also
-- be witnessed simultaneously, including by strictly positive tables.
def Normal (G : Graph (Fin n)) (P : Tables n m) : Prop :=
  LocalTables G P ∧ (∀ i z v, 0 ≤ P i z v) ∧ ∀ i z, ∑ v, P i z v = 1

noncomputable def segment (P Q : Tables n m) (s : ℝ) : Tables n m :=
  fun i z v => (1-s) * P i z v + s * Q i z v

def Algebraic (f : Tables n m → ℝ) :=
  ∀ P Q, Pol (fun s => f (segment P Q s))

theorem alg_margin (S : Finset (Fin n)) (x : Vec n m) :
    Algebraic (fun P => marg (law P) S x) := by
  intro P Q
  apply pol_sum _ (fun w s => law (segment P Q s) w)
  intro w
  apply pol_prod _ (fun i s => segment P Q s i w (w i))
  intro i
  refine ⟨1,fun _ => ⟨_,deg_const 0 (Q i w (w i) - P i w (w i)),?_⟩⟩
  intro s; unfold segment; ring

theorem alg_mul {f g : Tables n m → ℝ} (hf : Algebraic f) (hg : Algebraic g) :
    Algebraic (fun P => f P * g P) :=
  fun _ _ => pol_mul (hf _ _) (hg _ _)

theorem alg_sub {f g : Tables n m → ℝ} (hf : Algebraic f) (hg : Algebraic g) :
    Algebraic (fun P => f P - g P) := by
  intro P Q
  simpa only [neg_one_mul,sub_eq_add_neg] using
    pol_add (hf P Q) (pol_mul (show Pol (fun _ => -1) from ⟨0,deg_const 0 _⟩) (hg P Q))

theorem pol_zero {f : ℝ → ℝ} (h : Pol f)
    (zero : ∀ x, 0 < x → x < 1 → f x = 0) : ∀ x, f x = 0 := by
  obtain ⟨k,h⟩ := h
  exact fun x => congrFun (deg_eq h (deg_const k 0) zero_lt_one zero) x

theorem pol_cancel {f g : ℝ → ℝ} (hf : Pol f) (hg : Pol g)
    (h : ∀ x, f x * g x = 0) (h₀ : f 0 ≠ 0) : ∀ x, g x = 0 := by
  obtain ⟨k,hk⟩ := hg
  suffices aux : ∀ (k : ℕ) (g : ℝ → ℝ), Degree k g →
      (∀ x, f x * g x = 0) → ∀ x, g x = 0 from aux k g hk h
  intro l
  induction l with
  | zero =>
    intro g d z x
    rw [d x 0]
    exact (mul_eq_zero.mp (z 0)).resolve_left h₀
  | succ l ih =>
    intro g d z x
    obtain ⟨p,hp,e⟩ := d 0
    have gz := (mul_eq_zero.mp (z 0)).resolve_left h₀
    have eq (y) : g y = y * p y := by simpa [gz] using e y
    have pp : ∀ y, f y * p y = 0 := by
      apply pol_zero (pol_mul hf ⟨l,hp⟩)
      intro y hy _
      apply mul_left_cancel₀ hy.ne'
      rw [mul_left_comm,← eq,z,mul_zero]
    rw [eq, ih p hp pp, mul_zero]

theorem algebraic_exists (hm : 0 < m) {ι : Type} (S : Finset ι)
    (f : ι → Tables n m → ℝ) (hf : ∀ i, Algebraic (f i))
    (wit : ∀ i ∈ S, ∃ P, Normal G P ∧ f i P ≠ 0) :
    ∃ M : Model G (fun _ => Fin m), ∀ i ∈ S, f i M.cpt ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    let M : Model G (fun _ => Fin m) := {
      cpt := fun _ _ _ => 1 / m
      local_ := by intros; rfl
      pos := by intros; exact one_div_pos.mpr hp
      norm := by intros; simp [hp.ne']
    }
    exact ⟨M,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨M,ok⟩ := ih (fun j hj => wit j (mem_insert_of_mem hj))
    obtain ⟨Q,⟨lq,pq,nq⟩,nzQ⟩ := wit i (mem_insert_self _ _)
    let F (s : ℝ) := ∏ j ∈ S, f j (segment M.cpt Q s)
    let g (s : ℝ) := f i (segment M.cpt Q s)
    have pf : Pol F := pol_prod _ _ (fun j => hf j M.cpt Q)
    have pg : Pol g := hf _ M.cpt Q
    have nz : F 0 ≠ 0 := by
      have e : segment M.cpt Q 0 = M.cpt := by funext i w v; simp [segment]
      unfold F; rw [e]
      exact prod_ne_zero_iff.mpr ok
    have ng : g 1 ≠ 0 := by
      have e : segment M.cpt Q 1 = Q := by funext i w v; simp [segment]
      unfold g; rw [e]; exact nzQ
    by_contra h
    apply ng
    refine pol_cancel pf pg (pol_zero (pol_mul pf pg) ?_) nz 1
    intro s hs he
    let W : Model G (fun _ => Fin m) := {
      cpt := segment M.cpt Q s
      local_ := by intro i w z e; funext v; simp only [segment,M.local_ i w z e,lq i w z e]
      pos := fun j w v => add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr he) (M.pos _ _ _)) (mul_nonneg hs.le (pq _ _ _))
      norm := by
        intro j w
        simp only [segment,sum_add_distrib,← mul_sum,M.norm,nq]
        ring
    }
    by_contra hn
    apply h
    refine ⟨W,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact right_ne_zero_of_mul hn
    exact prod_ne_zero_iff.mp (show F s ≠ 0 from left_ne_zero_of_mul hn) _ hj

theorem normal_law {P : Tables n m} (hn : Normal G P)
    {x : Vec n m} (hx : 0 < law P x) (S : Finset (Fin n)) :
    0 < marg (law P) S x :=
  marg_pos (fun w => prod_nonneg fun i _ => hn.2.1 i w _) S hx

theorem distinct_color (hm : 3 ≤ m) (x y : Fin m) :
    ∃ d : Fin m, d ≠ x ∧ d ≠ y := by
  by_contra hn
  have su : univ ⊆ ({x,y} : Finset (Fin m)) := by
    intro d _
    by_cases h : d = x
    · simp [h]
    exact mem_insert_of_mem (mem_singleton.mpr (by_contra fun e => hn ⟨d,h,e⟩))
  have h := (card_le_card su).trans (card_insert_le x {y})
  simp only [card_univ,Fintype.card_fin,card_singleton] at h
  omega

theorem single_pole {ι : Type} [DecidableEq ι] (S : Finset ι)
    (f g : ι → ℝ → ℝ) (hf : ∀ i, Pol (f i)) (hg : ∀ i, Pol (g i))
    (hn : ∀ i ∈ S, ∀ z, 0 < z → z < 1 → g i z ≠ 0)
    (h : ∀ z, 0 < z → z < 1 → ∑ i ∈ S, f i z / g i z = 0)
    (i : ι) (hi : i ∈ S) (b : ℝ) (hb : g i b = 0)
    (he : ∀ j ∈ S.erase i, g j b ≠ 0) : f i b = 0 := by
  let F (z : ℝ) := ∑ j ∈ S, f j z * ∏ k ∈ S.erase j, g k z
  have hp : Pol F := pol_sum S (fun j x => f j x * ∏ k ∈ S.erase j, g k x)
    (fun j => pol_mul (hf j) (pol_prod _ _ hg))
  have hh : F b = 0 := by
    refine pol_zero hp ?_ b
    intro z hz hz'
    have q := congrArg (· * (∏ j ∈ S, g j z)) (h z hz hz')
    rw [sum_mul,zero_mul] at q
    refine Eq.trans (sum_congr rfl ?_) q
    intro j hj
    rw [← mul_prod_erase _ _ hj, ← mul_assoc, div_mul_cancel₀ _ (hn j hj z hz hz')]
  unfold F at hh
  rw [sum_eq_single_of_mem i hi] at hh
  · exact (mul_eq_zero.mp hh).resolve_right (prod_ne_zero_iff.mpr he)
  intro j _ ne
  rw [prod_eq_zero (mem_erase.mpr ⟨ne.symm,hi⟩) hb,mul_zero]

noncomputable def skipLaw (a : Fin n) (Q : Tables n m) (w : Vec n m) :=
  ∏ i ∈ univ.erase a, Q i w (w i)

theorem skip_eq (M : Model G (fun _ => Fin m)) (ha : a ∈ A) (w : Vec n m) :
    marg (skipLaw a M.cpt) A w = marg (M.doJoint {a} w) A w := by
  rw [marg_eq_agree,marg_eq_agree]
  apply sum_congr rfl
  intro z hz
  have e := mem_agree.mp hz a ha
  simp [skipLaw, Model.doJoint,e,← erase_eq]

theorem skip_alg (a : Fin n) (S : Finset (Fin n)) (x : Vec n m) :
    Algebraic (fun P => marg (skipLaw a P) S x) := by
  intro P Q
  apply pol_sum _ (fun w s => skipLaw a (segment P Q s) w)
  intro w
  apply pol_prod _ (fun i s => segment P Q s i w (w i))
  intro i
  refine ⟨1,fun _ => ⟨_,deg_const 0 (Q i w (w i) - P i w (w i)),?_⟩⟩
  intro s; unfold segment; ring

def Safe (K : Graph (Fin n)) (d : Fin n) (X Z : Finset (Fin n)) : Prop :=
  ∃ P : Fin n → Prop, (∀ i ∈ X, P i) ∧
    (∀ c ∈ ancestors K (X ∪ Z), ∀ i ∈ insert c (K c), i ∉ Z →
      ∀ j ∈ insert c (K c), j ∉ Z → (P i ↔ P j)) ∧
    (d ∈ ancestors K (X ∪ Z) → ∀ i ∈ insert d (K d), i ∉ Z → ¬ P i)

def Twin (d : Fin n) (P Q : Tables n m) :=
    ∀ i, i ≠ d → P i = Q i

theorem pairedSupport {j : Fin n} (h : ¬ Safe G j X Z)
    (x u d : Vec n m) (dv : ∀ i, d i ≠ x i ∧ d i ≠ u i)
    (dif : ∀ i ∉ Z, x i ≠ u i) :
    ∃ P Q : Tables n m, Normal G P ∧ Normal G Q ∧ Twin j P Q ∧
      0 < law P x ∧ 0 < law Q u ∧
      (j ∉ Z → ∀ w, Q j w (x j) = 0) ∧
      ∀ w, (∀ i ∈ X, w i = x i) →
        (∀ i ∈ Z, w i = x i ∨ w i = u i) →
        marg (law Q) (X ∪ Z) w = 0 := by
  classical
  let ok (b : Bool) (i : Fin n) (w : Vec n m) (v : Fin m) :=
    v = d i ∨ ((b = true ∨ i ≠ j) ∧ v = x i ∧ ∀ j ∈ G i, w j = x j) ∨
      (v = u i ∧ ∀ j ∈ G i, w j = u j)
  let f (b : Bool) (i w v) : ℝ := if ok b i w v then 1 else 0
  let c (b : Bool) (i w) := ∑ v, f b i w v
  let P (b : Bool) : Tables n m := fun i w v => f b i w v / c b i w
  have nn (b i w v) : 0 ≤ f b i w v := by unfold f; split <;> simp
  have cp (b i w) : 0 < c b i w := by
    apply lt_of_lt_of_le _ (single_le_sum (f := f b i w) (fun _ _ => nn _ _ _ _) (mem_univ (d i)))
    simp [f,ok]
  have norm (b) : Normal G (P b) := by
    refine ⟨?_,fun i w v => div_nonneg (nn _ _ _ _) (cp _ _ _).le,?_⟩
    · intro i w z he
      have e : f b i w = f b i z := by
        funext v
        have eq (s : Vec n m) : (∀ j ∈ G i, w j = s j) ↔ (∀ j ∈ G i, z j = s j) :=
          forall₂_congr fun j hj => by rw [he j hj]
        simp only [f,ok,eq]
      funext v
      simp only [P,c,e]
    · intro i z
      simp only [P,← sum_div]
      exact div_self (cp _ _ _).ne'
  have pos (b w) (h : ∀ i, ok b i w (w i)) : 0 < law (P b) w :=
    prod_pos fun i _ => div_pos (by simp [f,h]) (cp _ _ _)
  refine ⟨P true,P false,norm _,norm _,?_,pos _ x (fun i => Or.inr (Or.inl ⟨Or.inl rfl,rfl,fun _ _ => rfl⟩)),
    pos _ u (fun i => Or.inr (Or.inr ⟨rfl,fun _ _ => rfl⟩)),?_,?_⟩
  · intro i ne
    funext z v
    simp [P,c,f,ok,ne]
  · intro hj w; simp [P,f,ok,(dv j).1.symm,dif j hj]
  intro w hx hz
  rw [marg_eq_agree]
  refine sum_eq_zero fun v hv => ?_
  have vw := mem_agree.mp hv
  have xx (i) (hi : i ∈ X) := (vw i (mem_union_left _ hi)).trans (hx i hi)
  by_contra hn
  have fits (i) : ok false i v (v i) := by
    by_contra he
    exact hn (prod_eq_zero (mem_univ i) (by simp [P,f,he]))
  have nd : ∀ i ∈ ancestors G (X ∪ Z), v i ≠ d i := by
    apply back_prop
    · intro i hi
      rcases mem_union.mp hi with h|h
      · rw [xx i h]; exact (dv i).1.symm
      rw [vw i (mem_union_right _ h)]
      exact (hz i h).elim (fun e => e.symm ▸ (dv i).1.symm) (fun e => e.symm ▸ (dv i).2.symm)
    intro i hi j hj
    rcases (fits i).resolve_left hi with h|h
    · rw [h.2.2 _ hj]; exact (dv j).1.symm
    rw [h.2 _ hj]; exact (dv j).2.symm
  apply h
  refine ⟨(fun i => i ∈ X ∨ (i ∉ Z ∧ v i = x i)), fun i hi => .inl hi, ?_, ?_⟩
  case refine_2 =>
    intro hj i hi ni pi
    have e := (fits j).resolve_left (nd j hj)
    have z := e.resolve_left (by simp)
    have u' : v i = u i := (mem_insert.mp hi).elim (fun e => e.symm ▸ z.1) (z.2 i)
    exact dif i ni ((pi.elim (xx i) And.right).symm.trans u')
  intro c hc i hi ni j hj nj
  have step (k) (_hk : k ∈ insert c (G c)) (nk : k ∉ Z) :
      (k ∈ X ∨ (k ∉ Z ∧ v k = x k)) ↔ v k = x k :=
    ⟨fun e => e.elim (xx k) And.right,fun e => Or.inr ⟨nk,e⟩⟩
  dsimp only
  rw [step i hi ni,step j hj nj]
  have all (s : Vec n m) (h : v c = s c ∧ ∀ j ∈ G c, v j = s j) :
      ∀ k ∈ insert c (G c), v k = s k := by
    intro k hk
    rcases mem_insert.mp hk with rfl|e
    · exact h.1
    exact h.2 k e
  rcases (fits c).resolve_left (nd _ hc) with h|h
  · exact iff_of_true (all _ h.2 _ hi) (all _ h.2 _ hj)
  rw [all _ h _ hi,all _ h _ hj]
  exact iff_of_false (dif i ni).symm (dif j nj).symm

def DuoAlg (f : Tables n m → Tables n m → ℝ) :=
  ∀ P Q U V, Pol (fun s => f (segment P U s) (segment Q V s))

theorem duoLeft (S : Finset (Fin n)) (x : Vec n m) :
    DuoAlg (fun P _ => marg (law P) S x) := fun _ _ _ _ => alg_margin _ _ _ _
theorem duoRight (S : Finset (Fin n)) (x : Vec n m) :
    DuoAlg (fun _ Q => marg (law Q) S x) := fun _ _ _ _ => alg_margin _ _ _ _
theorem duoMul {f g : Tables n m → Tables n m → ℝ} (hf : DuoAlg f) (hg : DuoAlg g) :
    DuoAlg (fun P Q => f P Q * g P Q) := fun _ _ _ _ => pol_mul (hf _ _ _ _) (hg _ _ _ _)
theorem duoSub {f g : Tables n m → Tables n m → ℝ} (hf : DuoAlg f) (hg : DuoAlg g) :
    DuoAlg (fun P Q => f P Q - g P Q) := by
  intro P Q U V
  simpa only [neg_one_mul,sub_eq_add_neg] using
    pol_add (hf P Q U V) (pol_mul (show Pol (fun _ => -1) from ⟨0,deg_const 0 _⟩) (hg P Q U V))

theorem duoExists (hm : 0 < m) {ι : Type} (S : Finset ι)
    (f : ι → Tables n m → Tables n m → ℝ) (hf : ∀ i, DuoAlg (f i))
    (wit : ∀ i ∈ S, ∃ P Q, Normal G P ∧ Normal G Q ∧ Twin d P Q ∧ f i P Q ≠ 0) :
    ∃ M N : Model G (fun _ => Fin m), Twin d M.cpt N.cpt ∧ ∀ i ∈ S, f i M.cpt N.cpt ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨M,_⟩ := algebraic_exists (G := G) hm (∅ : Finset ℕ) (fun _ => fun P => marg (law P) ∅ (fun _ => ⟨0,hm⟩))
      (fun _ => alg_margin _ _) (by simp)
    exact ⟨M,M,fun _ _ => rfl,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨M,N,twin,ok⟩ := ih (fun j hj => wit j (mem_insert_of_mem hj))
    obtain ⟨U,V,nu,nv,pair,nzQ⟩ := wit i (mem_insert_self _ _)
    let F (s : ℝ) := ∏ j ∈ S, f j (segment M.cpt U s) (segment N.cpt V s)
    let g (s : ℝ) := f i (segment M.cpt U s) (segment N.cpt V s)
    have pf : Pol F := pol_prod _ _ (fun j => hf j _ _ _ _)
    have pg : Pol g := hf _ _ _ _ _
    have nz : F 0 ≠ 0 := by
      have e (P Q : Tables n m) : segment P Q 0 = P := by funext i w v; simp [segment]
      unfold F; rw [e,e]
      exact prod_ne_zero_iff.mpr ok
    have ng : g 1 ≠ 0 := by
      have e (P Q : Tables n m) : segment P Q 1 = Q := by funext i w v; simp [segment]
      unfold g; rw [e,e]; exact nzQ
    by_contra h
    apply ng
    refine pol_cancel pf pg (pol_zero (pol_mul pf pg) ?_) nz 1
    intro s hs he
    let W (L : Model G (fun _ => Fin m)) (Q : Tables n m) (nq : Normal G Q) : Model G (fun _ => Fin m) := {
      cpt := segment L.cpt Q s
      local_ := by intro i w z e; funext v; simp only [segment,L.local_ i w z e,nq.1 i w z e]
      pos := fun j w v => add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr he) (L.pos _ _ _)) (mul_nonneg hs.le (nq.2.1 _ _ _))
      norm := by
        intro j w
        simp only [segment,sum_add_distrib,← mul_sum,L.norm,nq.2.2]
        ring
    }
    by_contra hn
    apply h
    refine ⟨W M U nu,W N V nv,?_,?_⟩
    · intro k ne; funext w v; simp only [W,segment,pair k ne,twin k ne]
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact right_ne_zero_of_mul hn
    exact prod_ne_zero_iff.mp (show F s ≠ 0 from left_ne_zero_of_mul hn) _ hj

theorem duoForce (hm : 0 < m) {ι : Type} (S : Finset ι)
    (f : ι → Tables n m → Tables n m → ℝ) (hf : ∀ i, DuoAlg (f i))
    (wit : ∀ i ∈ S, ∃ P Q, Normal G P ∧ Normal G Q ∧ Twin d P Q ∧ f i P Q ≠ 0)
    (g : Tables n m → Tables n m → ℝ) (hg : DuoAlg g)
    (h : ∀ M N : Model G (fun _ => Fin m), Twin d M.cpt N.cpt →
      (∀ i ∈ S, f i M.cpt N.cpt ≠ 0) → g M.cpt N.cpt = 0)
    (P Q : Tables n m) (pn : Normal G P) (qn : Normal G Q) (pq : Twin d P Q) : g P Q = 0 := by
  classical
  by_contra hn
  let F : Option ι → Tables n m → Tables n m → ℝ := fun i => i.elim g f
  obtain ⟨M,N,tw,e⟩ := duoExists (G := G) (d := d) hm (insert none (S.image some)) F
    (by intro i; cases i; exact hg; exact hf _) (by
      intro i hi
      rcases mem_insert.mp hi with rfl|h
      · exact ⟨P,Q,pn,qn,pq,hn⟩
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact wit j hj)
  exact e none (mem_insert_self _ _) (h M N tw fun i hi => e (some i)
    (mem_insert_of_mem (mem_image_of_mem _ hi)))
theorem distinguishD (hm : 3 ≤ m) 
    (red : ∀ i ∈ B, ¬ Safe G d {i} (B \ {i}))
    (x z : Vec n m) (hz : z ∈ (off B x).erase x) :
    ∃ P Q, Normal G P ∧ Normal G Q ∧ Twin d P Q ∧
      marg (law P) B x * marg (law Q) B z -
      marg (law P) B z * marg (law Q) B x ≠ 0 := by
  classical
  obtain ⟨ne,hz⟩ := mem_erase.mp hz
  simp only [off,mem_filter,mem_univ,true_and] at hz
  obtain ⟨i,hi,ei⟩ : ∃ i ∈ B, x i ≠ z i := by
    by_contra hn
    apply ne
    funext i
    by_cases h : i ∈ B
    · exact Eq.symm (by_contra fun e => hn ⟨i,h,e⟩)
    exact hz i h
  let u : Vec n m := fun j => if j ∈ B then z j else
    (distinct_color hm (x j) (x j)).choose
  let v : Vec n m := fun j => (distinct_color hm (x j) (u j)).choose
  have hu (j) (hj : j ∈ B) : u j = z j := ite_eq_left hj
  have dif (j) (hj : j ∉ (B \ {i})) : x j ≠ u j := by
    by_cases h : j ∈ B
    · have e : j = i := by simp at h hj; tauto
      subst j; rw [hu _ h]; exact ei
    unfold u; rw [ite_eq_right h]
    exact (distinct_color hm _ _).choose_spec.1.symm
  obtain ⟨P,Q,pn,qn,pq,px,pu,_,zero⟩ := pairedSupport (red i hi) x u v
    (fun _ => (distinct_color hm _ _).choose_spec) dif
  have h := zero x (fun _ _ => rfl) (fun _ _ => .inl rfl)
  rw [singleton_union,← erase_eq,insert_erase hi] at h
  refine ⟨P,Q,pn,qn,pq,?_⟩
  rw [h,mul_zero,sub_zero,marg_congr (law Q) B (z := z) (z' := u)
    (fun j hj => (hu _ hj).symm)]
  exact (mul_pos (normal_law pn px _) (normal_law qn pu _)).ne'

noncomputable def det (B : Finset (Fin n)) (x : Vec n m) (P Q : Tables n m)
    (f : Tables n m → ℝ) :=
  f P * marg (law Q) B x - f Q * marg (law P) B x

theorem mixedSkip (M N : Model G (fun _ => Fin m)) (tw : Twin t M.cpt N.cpt)
    (ta : t ≠ a) (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 1) :
    skipLaw a (mixedTable M N t s hs he).cpt =
      fun z => blend s (skipLaw a M.cpt z) (skipLaw a N.cpt z) := by
  funext z
  let L := mixedTable M N t s hs he
  let rest (K : Model G (fun _ => Fin m)) := ∏ i ∈ (univ.erase a).erase t, K.cpt i z (z i)
  have e (K : Model G (fun _ => Fin m)) :
      skipLaw a K.cpt z = K.cpt t z (z t) * rest K :=
    (mul_prod_erase _ (fun i => K.cpt i z (z i)) (mem_erase.mpr ⟨ta,mem_univ _⟩)).symm
  have hm : rest L = rest M := prod_congr rfl fun i hi => by simp [L,mixedTable,ne_of_mem_erase hi]
  have hn' : rest N = rest M := prod_congr rfl fun i hi => by rw [tw i (ne_of_mem_erase hi)]
  change skipLaw a L.cpt z = _
  rw [e L,e M,e N,hm,hn']
  simp only [L,mixedTable,ite_true,blend]
  ring

theorem double_table {k : ℕ} {P : Tables n m} {Q : Tables n k}
    {L : Tables n m} {R : Tables n k}
    (np : Normal G P) (nq : Normal G Q) (nl : Normal G L) (nr : Normal G R)
    (a : Fin n) (pl : Twin d P L) (qr : Twin d Q R) :
    ∃ W U : Tables n (Fintype.card (Fin m × Fin k)), Normal G W ∧ Normal G U ∧ Twin d W U ∧
      (∀ S x z, marg (law W) S (zipV x z) = marg (law P) S x * marg (law Q) S z) ∧
      (∀ S x z, marg (skipLaw a W) S (zipV x z) = marg (skipLaw a P) S x * marg (skipLaw a Q) S z) ∧
      (∀ S x z, marg (skipLaw a U) S (zipV x z) = marg (skipLaw a L) S x * marg (skipLaw a R) S z) ∧
      (∀ S x z, marg (law U) S (zipV x z) = marg (law L) S x * marg (law R) S z) := by
  let W (P : Tables n m) (Q : Tables n k) (i : Fin n) (z : Fin n → Zip m k) (v : Zip m k) :=
    P i (fstV z) ((zipVal m k).symm v).1 * Q i (sndV z) ((zipVal m k).symm v).2
  have both (P : Tables n m) (Q : Tables n k) (np : Normal G P) (nq : Normal G Q) :
      Normal G (W P Q) ∧ ∀ S x z, marg (law (W P Q)) S (zipV x z) = marg (law P) S x * marg (law Q) S z := by
    refine ⟨⟨?_,fun _ _ _ => mul_nonneg (np.2.1 _ _ _) (nq.2.1 _ _ _),?_⟩,?_⟩
    · intro i z w e
      funext v
      unfold W
      rw [np.1 i (fstV z) (fstV w) (by intro j hj; simp [fstV,e _ hj]),
        nq.1 i (sndV z) (sndV w) (by intro j hj; simp [sndV,e _ hj])]
    · intro i z
      unfold W
      rw [zipOne,np.2.2,nq.2.2,mul_one]
    intro S x z
    have eq : law (W P Q) = fun w => law P (fstV w) * law Q (sndV w) := by
      funext w
      simp only [law,W,prod_mul_distrib,fstV,sndV]
    rw [eq,zipSum,fz,sz]
  
  have sk (P : Tables n m) (Q : Tables n k) (S x z) :
      marg (skipLaw a (W P Q)) S (zipV x z) = marg (skipLaw a P) S x * marg (skipLaw a Q) S z := by
    have eq : skipLaw a (W P Q) = fun w => skipLaw a P (fstV w) * skipLaw a Q (sndV w) := by
      funext w
      simp only [skipLaw,W,prod_mul_distrib,fstV,sndV]
    rw [eq,zipSum,fz,sz]
  refine ⟨_,_,(both P Q np nq).1,(both L R nl nr).1,?_,(both P Q np nq).2,sk P Q,sk L R,(both L R nl nr).2⟩
  intro i ne; funext z v; simp [W,pl i ne,qr i ne]

end Pole
namespace Pole
variable {n m : ℕ} {G : Graph (Fin n)} {t y a d : Fin n} {A B J X Z V S U : Finset (Fin n)}
    {R : Fin 4 → Finset (Fin n)}

/- The comparison in Balance changes a single coordinate of B. S and U
allow both the marginal identity for W and the identity obtained by
omitting the local factor of that coordinate from the joint law. -/
def Balance (G : Graph (Fin n)) (A B S U : Finset (Fin n)) (t a : Fin n) :=
  ∀ (m : ℕ) (M : Model G (fun _ => Fin m)) (x u : Vec n m),
    (∀ i, i ≠ a → u i = x i) →
    adjusted M B A t x * marg (skipLaw a M.cpt) U x * marg M.joint S u =
    adjusted M B A t u * marg (skipLaw a M.cpt) U u * marg M.joint S x

theorem flat (hg : Acyclic G) (ht : t ∉ A) (M : Model G (fun _ => Fin m))
    (B : Finset (Fin n)) (x : Vec n m) :
    adjusted M B A t x * marg M.joint {t} x =
    ∑ z ∈ off (insert t A) x, marg M.joint (insert t A) (Function.update z t (x t)) * marg M.joint {t} z *
      marg M.joint (B ∪ insert t A) z / marg M.joint (insert t A) z := by
  rw [adjusted,sum_off_insert ht,sum_mul]
  refine sum_congr rfl fun z hz => ?_
  rw [inner_sum,mul_sum,sum_mul]
  refine sum_congr rfl fun v _ => ?_
  have h (w) : marg M.joint ∅ w = 1 := by rw [marg_empty,← M.doJoint_empty w,M.sum_doJoint hg]
  have e := memOff3 hz t ht
  have eq : marg M.joint {t} z = marg M.joint {t} x := marg_congr _ _ (by simpa using e)
  simp only [cond,h,union_empty,div_one,Function.update_idem,← e,Function.update_eq_self,
    union_comm A {t},singleton_union]
  rw [← eq, mul_right_comm, div_mul_cancel₀ _ (massPos _ _ _)]
  ring

noncomputable def residue (A B S U : Finset (Fin n)) (t a : Fin n) (j : Fin m)
    (x u : Vec n m) (P Q : Tables n m) :=
  let V := insert t A
  let D := det V x P Q
  D (fun R => marg (law R) V (Function.update x t j)) * D (fun R => marg (law R) {t} x) *
    D (fun R => marg (law R) (B ∪ V) x) * D (fun R => marg (skipLaw a R) U (Function.update x t j)) *
    D (fun R => marg (law R) S (Function.update u t j))

theorem resAlg (A B S U : Finset (Fin n)) (t a : Fin n) (j : Fin m) (x u : Vec n m) :
    DuoAlg (residue A B S U t a j x u) := by
  have h (f : Tables n m → ℝ) (hf : Algebraic f) : DuoAlg (fun P Q => det (insert t A) x P Q f) :=
    duoSub (duoMul (show DuoAlg (fun P _ => f P) from fun _ _ _ _ => hf _ _) (duoRight _ _))
      (duoMul (show DuoAlg (fun _ Q => f Q) from fun _ _ _ _ => hf _ _) (duoLeft _ _))
  exact duoMul (duoMul (duoMul (duoMul (h _ (alg_margin _ _)) (h _ (alg_margin _ _)))
    (h _ (alg_margin _ _))) (h _ (skip_alg _ _ _))) (h _ (alg_margin _ _))
theorem activeWitness (h : ¬ Safe G t X Z) (hm : 3 ≤ m) (x : Vec n m) :
    ∃ P Q, Normal G P ∧ Normal G Q ∧ Twin t P Q ∧
      marg (law P) (X ∪ Z) x * marg (law Q) Z x -
      marg (law Q) (X ∪ Z) x * marg (law P) Z x ≠ 0 := by
  let u : Vec n m := fun i => if i ∈ Z then x i else (distinct_color hm (x i) (x i)).choose
  let v : Vec n m := fun i => (distinct_color hm (x i) (u i)).choose
  obtain ⟨P,Q,np,nq,tw,px,qu,_,q⟩ := pairedSupport h x u v
    (fun i => (distinct_color hm _ _).choose_spec)
    (fun i hi => by unfold u; rw [ite_eq_right hi]; exact (distinct_color hm _ _).choose_spec.1.symm)
  refine ⟨P,Q,np,nq,tw,?_⟩
  rw [q x (fun _ _ => rfl) (fun _ _ => Or.inl rfl),zero_mul,sub_zero,
    marg_congr (law Q) Z (z := x) (z' := u) (fun i hi => (ite_eq_left hi).symm)]
  exact (mul_pos (normal_law np px _) (normal_law nq qu _)).ne'

theorem detAlg (V : Finset (Fin n)) (x : Vec n m)
    (f : Tables n m → ℝ) (hf : Algebraic f) : DuoAlg (fun P Q => det V x P Q f) :=
    duoSub (duoMul (show DuoAlg (fun P _ => f P) from fun _ _ _ _ => hf _ _) (duoRight _ _))
      (duoMul (show DuoAlg (fun _ Q => f Q) from fun _ _ _ _ => hf _ _) (duoLeft _ _))

theorem rowIso (da : d ≠ a) (hg : Acyclic G) (ht : t ∉ A) (at' : a ≠ t) (na : a ∉ A)
    (st : Balance G A B S U t a) (M N : Model G (fun _ => Fin m)) (tw : Twin d M.cpt N.cpt)
    (j : Fin m) (x u : Vec n m) (e : ∀ i, i ≠ a → u i = x i)
    (neq : marg M.joint (insert t A) x ≠ marg N.joint (insert t A) x)
    (dist : ∀ z ∈ (off (insert t A) x).erase x,
      marg M.joint (insert t A) x * marg N.joint (insert t A) z -
      marg M.joint (insert t A) z * marg N.joint (insert t A) x ≠ 0) :
    residue A B S U t a j x u M.cpt N.cpt = residue A B S U t a j u x M.cpt N.cpt := by
  classical
  let V := insert t A
  let p := marg M.joint
  let l := marg N.joint
  let v (z : Vec n m) := Function.update z a (u a)
  let r (S z s) := blend s (p S z) (l S z)
  let k (z : Vec n m) (s : ℝ) := blend s (marg (skipLaw a M.cpt) U z)
    (marg (skipLaw a N.cpt) U z)
  let den (z : Vec n m) := r V z
  let f (z w i : Vec n m) (s : ℝ) :=
    r V (Function.update z t j) s * r {t} z s * r (B ∪ V) z s * k (Function.update w t j) s * r S (Function.update i t j) s
  let g (z : Vec n m) (s : ℝ) := f z x u s - f (v z) u x s
  have av : a ∉ V := by simp [V,at',na]
  have vx : v x = u := by
    funext i
    by_cases h : i = a
    · simp [v,h]
    exact (Function.update_of_ne h _ _).trans (e i h).symm
  have step (s) (ps : 0 < s) (ls : s < 1) :
      (∑ z ∈ off V x, g z s / den z s) = 0 := by
    let W := mixedTable M N d s ps.le ls.le
    have eq (S z) : marg W.joint S z = r S z s := by rw [mixedLaw M N d _ _ _ tw,margBlend]
    have ks (z) : marg (skipLaw a W.cpt) U z = k z s := by
      rw [mixedSkip M N tw da,margBlend]
    have q := st m W (Function.update x t j) (Function.update u t j) (by
      intro i hi; by_cases it : i = t
      · simp [it]
      simp [Function.update_of_ne it,e i hi])
    have zt : marg W.joint {t} (Function.update x t j) =
        marg W.joint {t} (Function.update u t j) := marg_congr _ _ (by simp)
    have q := congrArg (· * marg W.joint {t} (Function.update x t j)) q
    rw [mul_right_comm _ (marg _ S _), mul_right_comm (adjusted _ _ _ _ _) (marg _ U _), flat hg ht,
      mul_right_comm _ (marg _ S _), mul_right_comm (adjusted _ _ _ _ _) (marg _ U _), zt, flat hg ht] at q
    simp only [Function.update_self] at q
    have offe (z : Vec n m) : off V (Function.update z t j) = off V z := by
      ext w; simp only [off,mem_filter]; refine and_congr_right fun _ => forall₂_congr fun i hi => ?_
      rw [Function.update_of_ne (show i ≠ t by rintro rfl; exact hi (mem_insert_self _ _))]
    simp only [← show V = insert t A from rfl,offe,← vx] at q
    unfold v at q
    rw [offUpdate av] at q
    simp only [sum_mul,eq,ks] at q
    simp only [show Function.update x a (u a) = u from vx] at q
    rw [← sub_eq_zero,← sum_sub_distrib] at q
    refine Eq.trans ?_ q
    apply sum_congr rfl
    intro z hz
    have dv : r V (Function.update z a (u a)) s = den z s := by
      rw [← eq,marg_congr W.joint V (z' := z) (fun i hi => Function.update_of_ne
        (ne_of_mem_of_not_mem hi av) _ _),eq]
    dsimp only [g,f,v]
    change _ = _ - _ / r V (Function.update z a (u a)) s * _ * _
    rw [dv]
    unfold den V
    ring
  have lin (r w : ℝ) : Pol (fun z => blend z r w) := by
    refine ⟨1,fun _ => ⟨_,deg_const 0 (w-r),?_⟩⟩
    intro z; unfold blend; ring
  have df (z w j) : Pol (f z w j) :=
    pol_mul (pol_mul (pol_mul (pol_mul (lin _ _) (lin _ _)) (lin _ _)) (lin _ _)) (lin _ _)
  have gp (z) : Pol (g z) := by
    have neg := pol_mul (show Pol (fun _ => (-1:ℝ)) from ⟨0,deg_const 0 _⟩) (df (v z) u x)
    simpa only [g,sub_eq_add_neg,neg_one_mul] using pol_add (df z x u) neg
  let c := l V x - p V x
  have cn : c ≠ 0 := sub_ne_zero.mpr neq.symm
  let b := -p V x / c
  have scale (i j : ℝ) : blend b i j * c = i * l V x - j * p V x := by
    rw [blend,add_mul,mul_right_comm (1-_) i,mul_right_comm b j,sub_mul,
      one_mul,show b*c = -p V x from div_mul_cancel₀ _ cn]
    unfold c; ring
  have db : den x b = 0 := by
    apply mul_right_cancel₀ cn
    unfold den r; rw [zero_mul,scale,mul_comm (l V x),sub_self]
  have ne (z) (hz : z ∈ (off V x).erase x) : den z b ≠ 0 := by
    intro zero
    apply dist z hz
    change p V x * l V z - p V z * l V x = 0
    have eq := scale (p V z) (l V z)
    rw [show blend b (p V z) (l V z) = 0 from zero,zero_mul] at eq
    linarith
  have zero := single_pole _ g den gp (fun _ => lin _ _)
    (fun z _ s ps ls => (add_pos (mul_pos (sub_pos.mpr ls) (positive_margin M _ _))
      (mul_pos ps (positive_margin N _ _))).ne') step x (by simp [off]) b db ne
  unfold g at zero
  rw [vx,sub_eq_zero] at zero
  have de (w : Vec n m) (he : ∀ i ∈ V, w i = x i) (F : Tables n m → ℝ) :
      det V w M.cpt N.cpt F = blend b (F M.cpt) (F N.cpt) * c := by
    rw [scale]
    unfold det
    rw [marg_congr _ _ he,marg_congr (law M.cpt) _ he]
    rfl
  have ue : ∀ i ∈ V, u i = x i := fun i hi => e _ (ne_of_mem_of_not_mem hi av)
  unfold residue
  simp only [show insert t A = V from rfl,de x (fun _ _ => rfl),de u ue]
  change r V (Function.update x t j) b * c * (r {t} x b * c) * (r (B ∪ V) x b * c) * (k (Function.update x t j) b * c) * (r S (Function.update u t j) b * c) =
    r V (Function.update u t j) b * c * (r {t} u b * c) * (r (B ∪ V) u b * c) * (k (Function.update u t j) b * c) * (r S (Function.update x t j) b * c)
  unfold f at zero
  linarith only [congrArg (· * c^5) zero]

theorem rowForce (da : d ≠ a) (dt : d ∈ insert t A) (hg : Acyclic G) (ht : t ∉ A) (at' : a ≠ t) (na : a ∉ A)
    (st : Balance G A B S U t a)
    (rd : ∀ i ∈ insert t A, ¬ Safe G d {i} (insert t A \ {i}))
    (hm : 3 ≤ m) (j : Fin m) (x u : Vec n m) (e : ∀ i, i ≠ a → u i = x i)
    (P Q : Tables n m) (np : Normal G P) (nq : Normal G Q) (tw : Twin d P Q) :
    residue A B S U t a j x u P Q = residue A B S U t a j u x P Q := by
  let V := insert t A
  let f (z : Vec n m) (P Q : Tables n m) :=
    if z = x then marg (law P) V x - marg (law Q) V x
    else marg (law P) V x * marg (law Q) V z - marg (law P) V z * marg (law Q) V x
  apply sub_eq_zero.mp
  apply duoForce (G := G) (d := d) (by omega : 0 < m) (off V x) f _ _
    (fun P Q => residue A B S U t a j x u P Q - residue A B S U t a j u x P Q)
    (duoSub (resAlg A B S U t a j x u) (resAlg A B S U t a j u x)) _ P Q np nq tw
  · intro z
    unfold f
    by_cases hz : z = x
    · simp only [ite_eq_left hz]
      exact duoSub (duoLeft _ _) (duoRight _ _)
    simp only [ite_eq_right hz]
    exact duoSub (duoMul (duoLeft _ _) (duoRight _ _)) (duoMul (duoLeft _ _) (duoRight _ _))
  · intro z hz
    by_cases ne : z = x
    · subst z
      let u : Vec n m := fun i => (distinct_color hm (x i) (x i)).choose
      let v : Vec n m := fun i => (distinct_color hm (x i) (u i)).choose
      obtain ⟨L,N,nl,nn,ln,px,_,zero,_⟩ := pairedSupport (rd d dt) x u v
        (fun i => (distinct_color hm _ _).choose_spec) (fun i _ => (distinct_color hm _ _).choose_spec.1.symm)
      refine ⟨L,N,nl,nn,ln,?_⟩
      have zn : marg (law N) V x = 0 := by
        rw [marg_eq_agree]
        exact sum_eq_zero fun w hw => prod_eq_zero (mem_univ d)
          ((congrArg (N d w) (mem_agree.mp hw _ dt)).trans (zero (by simp) w))
      simp only [f,ite_true,zn,sub_zero]
      exact (normal_law nl px V).ne'
    simp only [f,ite_eq_right ne]
    exact distinguishD hm rd x z (mem_erase.mpr ⟨ne,hz⟩)
  intro M N mn h
  refine sub_eq_zero.mpr (rowIso da hg ht at' na st M N mn j x u e ?_ ?_)
  · have g := h x (by simp [off])
    simp only [f,ite_true,ne_eq,sub_eq_zero] at g
    exact g
  intro z hz
  have g := h z (mem_of_mem_erase hz)
  simp only [f,ite_eq_right (ne_of_mem_erase hz)] at g
  exact g

theorem witness (ht : t ∉ A) (hd : d ∈ insert t A)
    (ds : d = t ∨ (d ∉ S ∧ d ∉ U))
    (rd : ∀ i ∈ insert t A, ¬ Safe G d {i} (insert t A \ {i}))
    (ha : d = t → ¬ Safe G t A {t}) (hb : ¬ Safe G d B (insert t A)) :
    ∃ P Q, Normal G P ∧ Normal G Q ∧ Twin d P Q ∧
      residue A B S U t a (1 : Fin 4) (fun _ => 0) (fun _ => 0) P Q ≠ 0 := by
  let x : Vec n 4 := fun _ => 0
  let u := Function.update x t (1 : Fin 4)
  let V := insert t A
  let F (i : Fin 5) (P : Tables n 4) := match i with
    | 0 => marg (law P) V u
    | 1 => marg (law P) {t} x
    | 2 => marg (law P) (B ∪ V) x
    | 3 => marg (skipLaw a P) U u
    | 4 => marg (law P) S u
  have alg (i) : Algebraic (F i) := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl|rfl
    · exact alg_margin _ _
    · exact alg_margin _ _
    · exact alg_margin _ _
    · exact skip_alg _ _ _
    · exact alg_margin _ _
  let f (i : Fin 5) (P Q : Tables n 4) := det V x P Q (F i)
  have wit (i) : ∃ P Q, Normal G P ∧ Normal G Q ∧ Twin d P Q ∧ f i P Q ≠ 0 := by
    let L (v : Fin 4) : Tables n 4 := fun i _ j =>
      if i = d then (if j = v then 1 else 0) else 1 / 4
    have norm (v) : Normal G (L v) := by
      refine ⟨fun _ _ _ _ => rfl,?_,?_⟩
      · intros; unfold L; split_ifs <;> norm_num
      · intro i w; by_cases h : i = d <;> norm_num [L,h]
    let P := L 0
    let Q := L 1
    have np := norm 0
    have nq := norm 1
    have pq : Twin d P Q := by intro i hi; funext w j; simp [P,Q,L,hi]
    have px : 0 < law P x := by
      apply prod_pos; intro i _; simp [P,L,x]; split_ifs <;> norm_num
    have qt (w) : Q d w (x d) = 0 := by simp [Q,L,x]
    have q0 : marg (law Q) V x = 0 := by
      rw [marg_eq_agree]
      exact sum_eq_zero fun w hw => prod_eq_zero (mem_univ d)
        ((congrArg (Q d w) (mem_agree.mp hw _ hd)).trans (qt w))
    have easy (i) (e : 0 < F i Q) : ∃ L N, Normal G L ∧ Normal G N ∧ Twin d L N ∧ f i L N ≠ 0 := by
      refine ⟨P,Q,np,nq,pq,?_⟩
      simp only [f,det,q0,mul_zero,zero_sub,neg_ne_zero]
      exact (mul_pos e (normal_law np px V)).ne'
    have pos (z : Vec n 4) (h : z d = 1) (i) : 0 < Q i z (z i) := by
      by_cases id : i = d <;> norm_num [Q,L,id,h]
    have up (S : Finset (Fin n)) (cond : d = t ∨ d ∉ S) :
        marg (law Q) S u = marg (law Q) S (Function.update u d 1) := by
      rcases cond with rfl|nc
      · simp [u]
      exact marg_congr _ _ (fun i hi => (Function.update_of_ne (ne_of_mem_of_not_mem hi nc) _ _).symm)
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl|rfl
    · obtain ⟨M,N,nm,nn,tw,e⟩ := distinguishD (by decide) rd x u (by
        refine mem_erase.mpr ⟨fun h => ?_, by simp only [off,mem_filter,mem_univ,true_and]; exact (fun i hi =>
          Function.update_of_ne (show i ≠ t by rintro rfl; exact hi (mem_insert_self _ _)) _ _)⟩
        have hh := congrFun h t
        simp [u,x] at hh)
      refine ⟨M,N,nm,nn,tw,?_⟩
      change marg (law M) V u * marg (law N) V x - marg (law N) V u * marg (law M) V x ≠ 0
      unfold V; exact fun r => e (by linarith)
    · by_cases dt : d = t
      · subst d
        obtain ⟨L,N,nl,nn,tw,e⟩ := activeWitness (ha rfl) (by decide) x
        rw [union_comm,singleton_union] at e
        refine ⟨L,N,nl,nn,tw,?_⟩
        change marg (law L) {t} x * marg (law N) V x - marg (law N) {t} x * marg (law L) V x ≠ 0
        unfold V; exact fun r => e (by linarith)
      refine easy 1 ?_
      change 0 < marg (law Q) {t} x
      rw [marg_congr (law Q) {t} (z' := Function.update x d 1) (by simp [Ne.symm dt])]
      exact normal_law nq (prod_pos fun i _ => pos _ (Function.update_self _ _ _) i) _
    · exact activeWitness hb (by decide) x
    · refine easy 3 ?_
      change 0 < marg (skipLaw a Q) U u
      have eq : marg (skipLaw a Q) U u = marg (skipLaw a Q) U (Function.update u d 1) := by
        rcases ds with rfl|nc
        · simp [u]
        exact marg_congr _ _ (fun i hi => (Function.update_of_ne (ne_of_mem_of_not_mem hi nc.2) _ _).symm)
      rw [eq]
      exact marg_pos (fun w => prod_nonneg fun i _ => nq.2.1 i w _)
        _ (prod_pos fun i _ => pos _ (Function.update_self _ _ _) i)
    · refine easy 4 ?_
      change 0 < marg (law Q) S u
      rw [up S (ds.imp_right And.left)]
      exact normal_law nq (prod_pos fun i _ => pos _ (Function.update_self _ _ _) i) _
  obtain ⟨M,N,tw,e⟩ := duoExists (G := G) (d := d) (by decide : 0 < 4) univ f
    (fun i => detAlg V x _ (alg i)) (fun i _ => wit i)
  exact ⟨M.cpt,N.cpt,⟨M.local_,fun _ _ _ => (M.pos _ _ _).le,M.norm⟩,
    ⟨N.local_,fun _ _ _ => (N.pos _ _ _).le,N.norm⟩,tw,
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (e 0 (mem_univ _)) (e 1 (mem_univ _)))
      (e 2 (mem_univ _))) (e 3 (mem_univ _))) (e 4 (mem_univ _))⟩

theorem regroupFactors (a b c d e f g h i j k : ℝ) :
    a*(f*k)*(b*(g*k))*(c*(h*k))*(d*(i*k))*(e*(j*k)) =
      h*i*j*(a*b*c*d*e*(f*g*k^5)) := by ring
theorem pointwise (hd : d ∈ insert t A) (ds : d = t ∨ (d ∉ S ∧ d ∉ U)) (hg : Acyclic G) (ht : t ∉ A) (at' : a ≠ t) (na : a ∉ A)
    (st : Balance G A B S U t a)
    (rd : ∀ i ∈ insert t A, ¬ Safe G d {i} (insert t A \ {i}))
    (ha : d = t → ¬ Safe G t A {t}) (hb : ¬ Safe G d B (insert t A))
    (M : Model G (fun _ => Fin m)) (x u : Vec n m) (e : ∀ i, i ≠ a → u i = x i)
    (j : Fin m) :
    marg M.joint (B ∪ insert t A) x * marg (skipLaw a M.cpt) U (Function.update x t j) *
      marg M.joint S (Function.update u t j) =
    marg M.joint (B ∪ insert t A) u * marg (skipLaw a M.cpt) U (Function.update u t j) *
      marg M.joint S (Function.update x t j) := by
  obtain ⟨P,Q,np,nq,tw,nz⟩ := witness (a := a) ht hd ds rd ha hb
  have nm : Normal G M.cpt := ⟨M.local_,fun _ _ _ => (M.pos _ _ _).le,M.norm⟩
  obtain ⟨L,N,nl,nn,ln,lp,ls,ns,nq'⟩ := double_table np nm nq nm a tw (fun _ _ => rfl)
  let z : Vec n 4 := fun _ => 0
  let V := insert t A
  let b := zipVal 4 m (1,j)
  have size : 3 ≤ Fintype.card (Fin 4 × Fin m) := by have := j.isLt; simp; omega
  have q := rowForce (show d ≠ a from ne_of_mem_of_not_mem hd (by simp [at',na])) hd hg ht at' na st rd size b (zipV z x) (zipV z u)
    (fun i hi => by simp [zipV,e i hi]) L N nl nn ln
  let C := residue A B S U t a 1 z z P Q *
    (marg M.joint V (Function.update x t j) * marg M.joint {t} x * (marg M.joint V x)^5)
  have cp : C ≠ 0 := mul_ne_zero nz
    (mul_ne_zero (mul_ne_zero (massPos M _ _) (massPos M _ _)) (pow_ne_zero _ (massPos M _ _)))
  have up (w : Vec n m) : Function.update (zipV z w) t b =
      zipV (Function.update z t 1) (Function.update w t j) := by
    funext i
    by_cases it : i = t <;> simp [it,zipV,b]
  have fac (p q k d l h : ℝ) : p*k*(q*h)-d*k*(l*h) = (p*q-d*l)*(k*h) := by ring
  have expand (w w' : Vec n m) (hw : ∀ i, i ≠ a → w i = x i) :
      residue A B S U t a b (zipV z w) (zipV z w') L N =
      marg M.joint (B ∪ V) w * marg (skipLaw a M.cpt) U (Function.update w t j) *
        marg M.joint S (Function.update w' t j) * C := by
    have same (X : Finset (Fin n)) (h : a ∉ X) :
        marg (law M.cpt) X w = marg M.joint X x :=
      marg_congr _ _ fun i hi => hw i (ne_of_mem_of_not_mem hi h)
    have upd : marg (law M.cpt) (insert t A) (Function.update w t j) =
        marg (law M.cpt) (insert t A) (Function.update x t j) := by
      apply marg_congr
      intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · simp
      simp [ne_of_mem_of_not_mem hi ht, hw i (ne_of_mem_of_not_mem hi na)]
    unfold C
    simp only [residue,det,up,lp,ls,ns,nq',fac,upd,same {t} (by simp [at']),
      same (insert t A) (by simp [na,at'])]
    change _ = marg (law M.cpt) (B ∪ insert t A) w * _ *
      marg (law M.cpt) S (Function.update w' t j) * _
    unfold V
    exact regroupFactors _ _ _ _ _ _ _ _ _ _ _
  rw [expand _ _ (fun _ _ => rfl),expand _ _ e] at q
  exact mul_right_cancel₀ cp q

theorem conclude (hd : d ∈ insert t A) (ds : d = t ∨ (d ∉ S ∧ d ∉ U)) (hg : Acyclic G) (ht : t ∉ A) (at' : a ≠ t) (na : a ∉ A)
    (ab : Disjoint A B) (tb : t ∉ B) (ba : a ∈ B) (ss : S ⊆ insert t B) (us : U ⊆ insert t B)
    (st : Balance G A B S U t a)
    (rd : ∀ i ∈ insert t A, ¬ Safe G d {i} (insert t A \ {i}))
    (ha : d = t → ¬ Safe G t A {t}) (hb : ¬ Safe G d B (insert t A)) :
    DSep G (insert t A) {a} (B \ {a}) := by
  apply sepOne hg
  intro i hi l hl
  have := mem_singleton.mp hl; subst l
  rw [← erase_eq]
  have dis := disjoint_insert_left.mpr ⟨tb,ab⟩
  let x := Binary.nil (Fin n)
  let u := Function.update x a 1
  refine Binary.distinguish hg (disjoint_left.mp dis hi) ba (z := u) (by simp [u]) ?_
  intro M
  let L (z w : Vec n 2) := marg (skipLaw a M.cpt) U (Function.update z t 0) *
      marg M.joint S (Function.update w t 0)
  have pos (z w) : 0 < L z w :=
    mul_pos (marg_pos (fun _ => prod_nonneg fun _ _ => (M.pos _ _ _).le) _
      (prod_pos fun _ _ => M.pos _ _ _)) (positive_margin M _ _)
  have reduce (D E : Finset (Fin n)) (dv : D ⊆ insert t A) (de : Disjoint D E)
      (eq : D ∪ E = B ∪ insert t A) :
      marg M.joint E x * L x u = marg M.joint E u * L u x := by
    have ad : a ∉ D := fun h => disjoint_left.mp dis (dv h) ba
    rw [← sumMargSet _ de,← sumMargSet M.joint de u,eq,show u = Function.update x a 1 from rfl,
      offUpdate ad,sum_mul,sum_mul]
    refine sum_congr rfl fun z hz => ?_
    let w := Function.update z a 1
    have e (b) (h : b ∈ insert t B) : Function.update z t 0 b = Function.update x t 0 b ∧
        Function.update w t 0 b = Function.update u t 0 b := by
      rcases mem_insert.mp h with rfl|h
      · simp
      have be := memOff3 hz b (fun hb => disjoint_left.mp dis (dv hb) h)
      constructor
      · simp [be,ne_of_mem_of_not_mem h tb]
      by_cases aa : b = a <;> simp [w,u,aa,be,ne_of_mem_of_not_mem h tb,at']
    have k := pointwise hd ds hg ht at' na st rd ha hb M z w (fun _ h => Function.update_of_ne h _ _) 0
    rw [marg_congr _ U (z := Function.update z t 0) (fun _ h => (e _ (us h)).1),
      marg_congr _ U (z := Function.update w t 0) (fun _ h => (e _ (us h)).2),
      marg_congr _ S (z := Function.update w t 0) (fun _ h => (e _ (ss h)).2),
      marg_congr _ S (z := Function.update z t 0) (fun _ h => (e _ (ss h)).1),
      mul_assoc,mul_assoc (marg _ _ w)] at k
    exact k
  have p := reduce (insert t A) B Subset.rfl dis (union_comm _ _)
  have q := reduce ((insert t A).erase i) (insert i B) (erase_subset _ _)
    (disjoint_insert_right.mpr ⟨notMem_erase _ _,dis.mono_left (erase_subset _ _)⟩)
    (by rw [union_insert,← insert_union,insert_erase hi,union_comm])
  rw [cond,cond,singleton_union,div_eq_div_iff (massPos _ _ _) (massPos _ _ _)]
  apply mul_right_cancel₀ (pos x u).ne'
  rw [mul_right_comm,q,mul_assoc _ (marg _ B x),p]
  ring

end Pole

end Outcome

namespace Outcome
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Adjustment
open SetTools.Binary
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι} {X Y Z L : Finset ι}

theorem ofSep (h : DSep G X Y Z) :
    Painting G (ancestors G (X ∪ Y ∪ Z)) X Y Z := by
  let A := ancestors G (X ∪ Y ∪ Z)
  let R := (addNeighbours G A Z)^[Fintype.card ι] (X \ Z)
  have hR : X \ Z ⊆ R :=
    subset_iterate_finset (addNeighbours G A Z) (fun _ => subset_union_left) _ _
  have hd : Disjoint R (Y \ Z) := h.1
  have hcl : addNeighbours G A Z R = R :=
    iterate_finset_fixed _ (fun _ => subset_union_left) _
  refine ⟨fun i => i ∈ R,fun i hi he => hR (mem_sdiff.mpr ⟨hi,he⟩),
    fun j hj he u => disjoint_left.mp hd u (mem_sdiff.mpr ⟨hj,he⟩),?_⟩
  intro k hk i hi j hj a b
  have step (u) (hu : u ∈ insert k (G k)) (v) (hv : v ∈ insert k (G k))
      (hne : v ∉ Z) (hru : u ∈ R) : v ∈ R := by
    by_cases e : u = v
    · exact e ▸ hru
    rw [← hcl]
    have hs : insert k (G k) ⊆ A := insert_subset hk (paClosed G _ hk)
    refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hne,u,hru,hs hu,hs hv,?_⟩)
    rcases mem_insert.mp hu with rfl|hu <;> rcases mem_insert.mp hv with rfl|hv
    · exfalso
      exact False.elim (by contradiction)
    · exact .inl hv
    · exact .inr (.inl hu)
    · exact .inr (.inr ⟨_,hk,hu,hv⟩)
  exact ⟨step i hi j hj b,step j hj i hi a⟩

theorem ancMon (h : X ⊆ ancestors G Y) : ancestors G X ⊆ ancestors G Y := by
  intro i hi
  obtain ⟨j,hj,hij⟩ := anc_iff_reaches.mp hi
  obtain ⟨k,hk,hjk⟩ := anc_iff_reaches.mp (h hj)
  exact anc_iff_reaches.mpr ⟨k,hk,hij.trans hjk⟩

end
end Adjustment
end Outcome

namespace Outcome
section Term
variable {n : ℕ} {G : Graph (Fin n)} {t y b a : Fin n}
  {R : Fin 4 → Finset (Fin n)} {A B S : Finset (Fin n)}

theorem needs_A (hr : Binding R t y) (red : Terminal G R) (ha : a ∈ R 2) :
    ¬ DSep G {t} {a} (R 2 \ {a}) ∧ ¬ DSep G (R 3) {a} (insert t (R 2 \ {a})) := by
  have nn := red 0 a ha
  simp only [D,Matrix.cons_val_zero,GraphCond.or,Crit.sets,Crit.HoldsSets,Mut.graphSets,
      roleUnion,List.toFinset_cons,List.toFinset_nil,biUnion_insert,biUnion_empty,
      union_empty,bar_empty,under_empty] at nn
  change ¬ (DSep G (R 3) {a} (R 0 ∪ (R 2 \ {a})) ∨ DSep G (R 0) {a} (R 2 \ {a})) at nn
  rw [hr.treatment,singleton_union] at nn
  exact (not_or.mp nn).symm

theorem under_anc (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (hb : b ∈ B) (st : Stable3 G B A t b)
    (p : Reaches G b t) : Reaches (under G (B \ {b})) b t := by
  apply reach_under_of_no_through _ p
  rintro j hj ⟨bj,jt⟩
  obtain ⟨jb,ne⟩ := mem_sdiff.mp hj
  apply ne
  apply mem_singleton.mpr
  symm
  apply sink3 hg tb ab.symm hb ta st jb
  apply reach_under_of_no_through _ bj
  rintro i hi ⟨_,tj⟩
  obtain rfl := mem_singleton.mp hi
  exact reaches_asymm_of_ne hg jt (ne_of_mem_of_not_mem jb tb).symm tj

end Term
end Outcome

namespace Outcome
set_option maxHeartbeats 1800000
section Touching
open Pole Adjustment SetTools.Binary
variable {n m : ℕ} {G K : Graph (Fin n)} {d t a b j i y : Fin n}
    {I V X Z A B U S : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
theorem fromSafe (ht : t ∉ A) (tb : t ∉ B)
    (h : Safe G t B (insert t A)) : DSep (under G {t}) {t} B A := by
  obtain ⟨P,pb,cl,nt⟩ := h
  have al : t ∈ ancestors G (B ∪ insert t A) := ancSelf _ _ (by simp)
  let Q (i) := i = t ∨ ¬ P i
  refine sep_coloring Q (fun i hi => Or.inl (mem_singleton.mp hi)) ?_ ?_
  · intro i hi f
    exact f.elim (ne_of_mem_of_not_mem hi tb) (fun e => e (pb i hi))
  intro c hc i hi ni j hj nj
  have cu : c ∈ ancestors G (B ∪ insert t A) := by
    rw [union_comm {t} B,union_assoc,singleton_union] at hc
    obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp hc
    exact anc_iff_reaches.mpr ⟨v,hv,reaches_sub (sub_under _ _) p⟩
  by_cases ct : c = t
  · subst c
    have g (i) (hi : i ∈ insert t (under G {t} t)) (ni : i ∉ A) : Q i := by
      rcases mem_insert.mp hi with rfl|e
      · exact Or.inl rfl
      exact Or.inr (nt al i (mem_insert_of_mem (mem_sdiff.mp e).1)
        (by simp [ni,show i ≠ t by simpa using (mem_sdiff.mp e).2]))
    exact iff_of_true (g _ hi ni) (g _ hj nj)
  have aux (i) (h : i ∈ insert c (under G {t} c)) :
      i ∈ insert c (G c) ∧ i ≠ t := by
    rcases mem_insert.mp h with rfl|h
    · exact ⟨mem_insert_self _ _,ct⟩
    exact ⟨mem_insert_of_mem (mem_sdiff.mp h).1,by simpa using (mem_sdiff.mp h).2⟩
  obtain ⟨ic,it⟩ := aux _ hi
  obtain ⟨jc,jt⟩ := aux _ hj
  simpa [Q,it,jt] using not_congr (cl c cu i ic (by simp [it,ni]) j jc (by simp [jt,nj]))

def Sees (G : Graph (Fin n)) (V : Finset (Fin n)) (d i : Fin n) :=
  ¬ Safe G d {i} (V \ {i})

theorem familySees (hd : d ∈ ancestors G V) (hi : i ∈ V) (e : i ∈ insert d (G d)) :
    Sees G V d i := by
  rintro ⟨P,pi,_,neg⟩
  rw [singleton_union,← erase_eq,insert_erase hi] at neg
  exact neg hd _ e (by simp) (pi _ (mem_singleton_self _))

theorem shareSees {c k : Fin n} (hi : i ∈ V)
    (dc : d ∈ ancestors G V) (cc : c ∈ ancestors G V)
    (kd : k ∈ insert d (G d)) (kc : k ∈ insert c (G c)) (kv : k ∉ V)
    (h : Sees G V d i) : Sees G V c i := by
  rintro ⟨P,pi,cl,neg⟩
  apply h
  refine ⟨P,pi,cl,?_⟩
  rw [singleton_union,← erase_eq,insert_erase hi] at neg cl ⊢
  intro _ j hj nj p
  have nk : k ∉ V.erase i := fun e => kv (mem_of_mem_erase e)
  exact neg cc _ kc nk ((cl d dc _ kd nk _ hj nj).mpr p)

theorem safeTip (hg : Acyclic G) (va : a ∈ V)
    (tip : ∀ c ∈ ancestors G ({a} ∪ B ∪ (V \ {a})), a ∉ G c)
    (h : Safe G a B V) (ab : a ∉ B) : DSep G {a} B (V \ {a}) := by
  apply uncutTreatment hg _ (fromSafe (by simp) ab (by rwa [← erase_eq,insert_erase va]))
  intro f
  obtain ⟨i,hi,r⟩ := anc_iff_reaches.mp f
  rcases r.cases_head with e|⟨k,hk,r⟩
  · subst i; simp [ab] at hi
  exact tip k (anc_iff_reaches.mpr ⟨i,by simp at hi ⊢; tauto,r⟩) hk
theorem allHit (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (hb : b ∈ B) (ss : S ⊆ insert t B) (us : U ⊆ insert t B)
    (st : Balance G A B S U t b) (hd : d ∈ insert t A) (aa : a ∈ A)
    (dt : Sees G (insert t A) d t) (da : Sees G (insert t A) d a)
    (db : ¬ Safe G d B (insert t A))
    (all : ∀ i ∈ insert t A, Sees G (insert t A) d i) :
    DSep G (insert t A) {b} (B \ {b}) := by
  have bt := ne_of_mem_of_not_mem hb tb
  have ba := disjoint_right.mp ab hb
  rcases mem_insert.mp hd with rfl|hd
  · refine conclude (mem_insert_self _ _) (.inl rfl) hg ta bt ba ab tb hb ss us st all (fun _ => ?_) db
    rintro ⟨P,pa,cl,neg⟩
    apply da
    have sub : {d} ⊆ insert d A \ {a} := by simp [(ne_of_mem_of_not_mem aa ta).symm]
    have eq : {a} ∪ (insert d A \ {a}) = insert d A := by
      rw [singleton_union,← erase_eq,insert_erase (mem_insert_of_mem aa)]
    rw [union_comm,singleton_union] at cl neg
    refine ⟨P,by simpa using pa _ aa,?_,?_⟩
    · rw [eq]
      exact fun c hc j hj nj k hk nk => cl c hc j hj (fun e => nj (sub e)) k hk (fun e => nk (sub e))
    rw [eq]
    exact fun h j hj nj => neg h j hj (fun e => nj (sub e))

  have dn : d ∉ insert t B := by simp [ne_of_mem_of_not_mem hd ta,disjoint_left.mp ab hd]
  exact conclude (mem_insert_of_mem hd) (.inr ⟨fun e => dn (ss e),fun e => dn (us e)⟩)
    hg ta bt ba ab tb hb ss us st all (fun e => (dn (by simp [e])).elim) db

theorem blind (h : I ⊆ V) (no : ∀ j ∈ I, ¬ Sees G V d j) :
    Safe G d I (V \ I) := by
  classical
  have p (j) (hj : j ∈ I) : Safe G d {j} (V \ {j}) := Classical.byContradiction (no j hj)
  unfold Safe at p
  choose P pos cl nd using p
  let Q (k) := k ∈ I ∨ (k ∉ V ∧ ∃ j, ∃ hj : j ∈ I, P j hj k)
  have eq : I ∪ (V \ I) = V := union_sdiff_of_subset h
  refine ⟨Q,fun j hj => .inl hj,?_,?_⟩ <;> rw [eq]
  · intro c hc j hj nj k hk nk
    have step (j) (hj : j ∈ insert c (G c)) (k) (hk : k ∈ insert c (G c)) (nk : k ∉ V \ I)
        (w : Q j) : Q k := by
      by_cases ki : k ∈ I
      · exact .inl ki
      have kv : k ∉ V := fun e => nk (mem_sdiff.mpr ⟨e,ki⟩)
      refine .inr ⟨kv,?_⟩
      rcases w with ji|⟨jv,u,hu,r⟩
      · have f := cl j ji
        rw [singleton_union,← erase_eq,insert_erase (h ji)] at f
        exact ⟨_,ji,(f _ hc _ hj (by simp) _ hk (by simp [kv])).mp (pos _ ji _ (mem_singleton_self _))⟩
      have f := cl u hu
      rw [singleton_union,← erase_eq,insert_erase (h hu)] at f
      exact ⟨_,hu,(f _ hc _ hj (by simp [jv]) _ hk (by simp [kv])).mp r⟩
    exact ⟨step j hj k hk nk,step k hk j hj nj⟩
  intro hd j hj _ q
  rcases q with ji|⟨jv,u,hu,r⟩
  · exact no j ji (familySees hd (h ji) hj)
  have f := nd u hu
  rw [singleton_union,← erase_eq,insert_erase (h hu)] at f
  exact f hd _ hj (by simp [jv]) r

def Clean (G : Graph (Fin n)) (D : Finset (Fin n)) (P : Fin n → Prop) (c : Fin n) :=
  ∀ j ∈ insert c (G c), j ∉ D → ¬ P j

theorem preserve (_iv : I ⊆ V) (_iz : I ⊆ Z) (dv : d ∈ V \ I)
    (sz : Z ⊆ V) (vs : V ⊆ X ∪ Z) {P : Fin n → Prop} (pi : ∀ j ∈ I, P j)
    (cl : ∀ c ∈ ancestors G V, ∀ j ∈ insert c (G c), j ∉ V \ I →
      ∀ k ∈ insert c (G c), k ∉ V \ I → (P j ↔ P k))
    (nd : Clean G (V \ I) P d)
    (keep : ∀ c, Clean G (V \ I) P c → K c = G c)
    (outside : ∀ c, c ∉ ancestors G V → ∀ j ∈ G c, j ∉ V → j ∈ K c)
    (bad : ¬ Safe G d X Z) : ¬ Safe K d X (Z \ I) := by
  rintro ⟨Q,qx,cq,nq⟩
  let L := ancestors K (X ∪ (Z \ I))
  let H := ancestors G V
  have clean (c) (hc : c ∈ H) (n : c ∉ V \ I) (np : ¬ P c) : Clean G (V \ I) P c :=
    fun j hj nj p => np ((cl _ hc _ hj nj _ (mem_insert_self _ _) n).mp p)
  have seed (c) (h : c ∈ V \ I) : c ∈ L :=
    ancSelf _ _ ((mem_union.mp (vs (mem_sdiff.mp h).1)).elim (fun e => mem_union_left _ e)
      (fun e => mem_union_right _ (mem_sdiff.mpr ⟨e,(mem_sdiff.mp h).2⟩)))
  have inc : ∀ c ∈ H, c ∈ L ∨ (c ∉ V \ I ∧ P c) := by
    intro c hc
    obtain ⟨i,hi,r⟩ := anc_iff_reaches.mp hc
    clear hc
    induction r using Relation.ReflTransGen.head_induction_on with
    | refl =>
      by_cases e : i ∈ I
      · exact .inr ⟨by simp [e],pi _ e⟩
      exact .inl (seed _ (mem_sdiff.mpr ⟨hi,e⟩))
    | @head j c e r ih =>
      by_cases jv : j ∈ V \ I
      · exact .inl (seed _ jv)
      by_cases pj : P j
      · exact .inr ⟨jv,pj⟩
      have ch : c ∈ H := anc_iff_reaches.mpr ⟨i,hi,r⟩
      have ok : Clean G (V \ I) P c :=
        fun k hk nk p => pj ((cl c ch _ hk nk _ (mem_insert_of_mem e) jv).mp p)
      exact .inl (paClosed K _ (ih.resolve_right (fun w => ok _ (mem_insert_self _ _) w.1 w.2))
        (by rwa [keep _ ok]))
  have extra : ∀ c ∈ ancestors G (X ∪ Z), c ∉ H → c ∈ L ∧ Q c := by
    apply back_prop
    · intro c hc nc
      have f := (mem_union.mp hc).resolve_right fun hz => nc (ancSelf _ _ (sz hz))
      exact ⟨ancSelf _ _ (mem_union_left _ f),qx _ f⟩
    intro c hc j hj jh
    have ch : c ∉ H := fun e => jh (paClosed _ _ e hj)
    obtain ⟨l,q⟩ := hc ch
    have jv : j ∉ V := fun e => jh (ancSelf _ _ e)
    have je := outside c ch _ hj jv
    exact ⟨paClosed K _ l je,(cq c l _ (mem_insert_self _ _) (fun e => ch (ancSelf _ _ (sz (mem_sdiff.mp e).1)))
        _ (mem_insert_of_mem je) (fun e => jv (sz (mem_sdiff.mp e).1))).mp q⟩
  apply bad
  refine ⟨fun j => Q j ∨ (j ∉ V ∧ P j),fun j h => .inl (qx _ h),?_,?_⟩
  · intro c hc j hj nj k hk nk
    have step (j) (hj : j ∈ insert c (G c)) (nj : j ∉ Z) (k) (hk : k ∈ insert c (G c))
        (nk : k ∉ Z) (w : Q j ∨ (j ∉ V ∧ P j)) : Q k ∨ (k ∉ V ∧ P k) := by
      by_cases kv : k ∈ V
      · exact .inl (qx _ ((mem_union.mp (vs kv)).resolve_right nk))
      have nkv : k ∉ V \ I := fun f => kv (mem_sdiff.mp f).1
      by_cases ch : c ∈ H
      · by_cases pk : P k
        · exact .inr ⟨kv,pk⟩
        have ok : Clean G (V \ I) P c :=
          fun i hi ni p => pk ((cl _ ch _ hi ni _ hk nkv).mp p)
        have l := (inc c ch).resolve_right (fun f => ok c (mem_insert_self _ _) f.1 f.2)
        have eq := keep c ok
        have q := w.resolve_right (fun f => ok _ hj (by simp [f.1]) f.2)
        rw [← eq] at hj hk
        exact .inl ((cq _ l _ hj (fun e => nj (mem_sdiff.mp e).1)
            _ hk (fun e => nk (mem_sdiff.mp e).1)).mp q)
      obtain ⟨l,q⟩ := extra _ hc ch
      have kc : k ∈ insert c (K c) := by
        rw [mem_insert] at hk ⊢; exact hk.imp_right (fun e => outside _ ch _ e kv)
      exact .inl ((cq _ l _ (mem_insert_self _ _) (fun e => ch (ancSelf _ _ (sz (mem_sdiff.mp e).1)))
        _ kc (fun e => nk (mem_sdiff.mp e).1)).mp q)
    exact ⟨step j hj nj k hk nk,step k hk nk j hj nj⟩
  intro _ j hj nj e
  rcases e with q|⟨v,p⟩
  · exact nq (seed _ dv) _ (by rwa [keep _ nd]) (fun e => nj (mem_sdiff.mp e).1) q
  exact nd j hj (fun f => v (mem_sdiff.mp f).1) p

theorem collapseAux (hg : Acyclic G) (M : Model G (fun _ => Fin m))
    {W T : Finset (Fin n)} (hwt : Disjoint W T)
    (hwa : Disjoint W A) (hwb : Disjoint W B) (hta : Disjoint T A)
    (h : DSep G T W A) (x : Vec n m) :
    (∑ z ∈ off (W ∪ A) x, cond M.joint (W ∪ A) T z * avg M.joint T (W ∪ A) B z) =
      ∑ z ∈ off A x, cond M.joint A T z * avg M.joint T A B z := by
  have he (z : Vec n m) :
      cond M.joint (W ∪ A) T z * avg M.joint T (W ∪ A) B z =
        cond M.joint A T z *
          ∑ q ∈ off T z, cond M.joint W A q *
            (cond M.joint B (W ∪ (T ∪ A)) q * cond M.joint T ∅ q) := by
    rw [condChain M, union_comm A T, markov hg M h.symm, mul_assoc]
    congr 1
    unfold avg
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [union_left_comm T W A, cond_const M.joint hwt.symm hta hq]

  rw [union_comm W A,sum_off_union hwa.symm]
  refine sum_congr rfl fun q _ => ?_
  simp_rw [union_comm A W,he]
  have ca (z : Vec n m) (hz : z ∈ off W q) :
      cond M.joint A T z = cond M.joint A T q := cond_const M.joint hwa hwt hz
  rw [sum_congr rfl (fun z hz => congrArg (· * ∑ u ∈ off T z, cond M.joint W A u *
      (cond M.joint B (W ∪ (T ∪ A)) u * cond M.joint T ∅ u)) (ca z hz)),← mul_sum,
      ← sum_off_union hwt,union_comm W T,sum_off_union hwt.symm]
  have ht (z : Vec n m) :
      (∑ u ∈ off W z, cond M.joint W A u *
        (cond M.joint B (W ∪ (T ∪ A)) u * cond M.joint T ∅ u)) =
          cond M.joint B (T ∪ A) z * cond M.joint T ∅ z := by
    have ee (u : Vec n m) (hu : u ∈ off W z) :
        cond M.joint W A u *
          (cond M.joint B (W ∪ (T ∪ A)) u * cond M.joint T ∅ u) =
        (cond M.joint W (T ∪ A) u * cond M.joint B (W ∪ (T ∪ A)) u) *
          cond M.joint T ∅ z := by
      rw [markov hg M h.symm,
        cond_const M.joint hwt (disjoint_empty_right W) hu]
      ring
    rw [Finset.sum_congr rfl ee, ← Finset.sum_mul,
      ← cond_total_sets M hwb (disjoint_union_right.mpr ⟨hwt, hwa⟩)]
  simp only [ht]
  unfold avg
  ring
theorem collapse (hg : Acyclic G) (ta : t ∉ A) (ab : Disjoint A B)
    (ia : I ⊆ A) (e : DSep G I {t} (A \ I))
    (M : Model G (fun _ => Fin m)) (x : Vec n m) :
    adjusted M B A t x = adjusted M B (A \ I) t x := by

  have eq := collapseAux hg M (disjoint_singleton_right.mpr (show t ∉ I from fun h => ta (ia h)))
    sdiff_disjoint.symm (ab.mono_left ia) (disjoint_singleton_left.mpr (show t ∉ A \ I from
      fun h => ta (mem_sdiff.mp h).1)) e.symm x
  rw [union_sdiff_of_subset ia] at eq
  simpa only [adjusted,avg,inner,singleton_union] using eq

theorem cutTogether (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (hb : b ∈ B) (ss : S ⊆ insert t B) (us : U ⊆ insert t B)
    (st : Balance G A B S U t b) (hd : d ∈ insert t A) (aa : a ∈ A)
    (dt : Sees G (insert t A) d t) (da : Sees G (insert t A) d a)
    (db : ¬ Safe G d B (insert t A)) :
    d = t → DSep G {a} {b} (insert t (B \ {b})) ∧
      DSep (under G {t}) {t} {b} (B \ {b}) := by
  classical
  let V := insert t A
  let I := A.filter fun i => ¬ Sees G V d i
  let H := A \ I
  have ia : I ⊆ A := filter_subset _ _
  have ti : t ∉ I := fun h => ta (ia h)
  have ai : a ∉ I := fun h => (mem_filter.mp h).2 da
  have di : d ∉ I := fun h => (mem_filter.mp h).2 (familySees (ancSelf _ _ hd) hd (mem_insert_self _ _))
  have iv : I ⊆ V := ia.trans (subset_insert _ _)
  have dv : d ∈ V \ I := mem_sdiff.mpr ⟨hd,di⟩
  have eq : V \ I = insert t H := by ext; simp [V,H]; grind
  obtain ⟨P,pi,cl,nd⟩ := blind iv (d := d) (fun i hi => (mem_filter.mp hi).2)
  rw [union_sdiff_of_subset iv] at cl nd
  let C := Clean G (V \ I) P
  have dc : C d := nd (ancSelf G V hd)
  let K : Graph (Fin n) := fun c => if C c then G c else if c = t then ∅ else G c \ {t}
  have kp (c) (hc : C c) : K c = G c := ite_eq_left hc
  have sub : K.Sub G := by
    intro c; unfold K; split
    · exact Subset.rfl
    split
    · exact empty_subset _
    exact sdiff_subset
  have sub' : (under (bar G {t}) {t}).Sub K := by
    intro c
    by_cases ct : c = t
    · simp [under,bar,ct]
    simp only [under,bar,mem_singleton,ite_eq_right ct,K]
    split
    · exact sdiff_subset
    exact Subset.rfl
  have outside (c) (nc : c ∉ ancestors G V) (j) (hj : j ∈ G c) (nj : j ∉ V) : j ∈ K c := by
    have ct : c ≠ t := (ne_of_mem_of_not_mem (ancSelf _ V (mem_insert_self _ _)) nc).symm
    have jt : j ≠ t := (ne_of_mem_of_not_mem (mem_insert_self t A) nj).symm
    simp only [K,ite_eq_right ct]; split <;> simp [hj,jt]
  have sep : DSep K I {t} H := by
    refine sep_coloring (fun i => i ≠ t ∧ P i)
      (fun i hi => ⟨ne_of_mem_of_not_mem hi ti,pi _ hi⟩) (by simp) ?_
    intro c hc i hi ni j hj nj
    have ch : c ∈ ancestors G V := by
      obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp hc
      exact anc_iff_reaches.mpr ⟨v,by simp at hv; simp [V]; grind,reaches_sub sub p⟩
    have cg : insert c (K c) ⊆ insert c (G c) := insert_subset_insert _ (sub c)
    have step (i) (hi : i ∈ insert c (K c)) (ni : i ∉ H) (j) (hj : j ∈ insert c (K c))
        (nj : j ∉ H) (w : i ≠ t ∧ P i) : j ≠ t ∧ P j := by
      have vi : i ∉ V \ I := by rw [eq]; simp [ni,w.1]
      have bad : ¬ C c := fun e => e i (cg hi) vi w.2
      have jt : j ≠ t := by
        rintro rfl
        by_cases cj : c = j
        · subst c; simp [K,bad,w.1] at hi
        simp [K,bad,cj,Ne.symm cj] at hj
      exact ⟨jt,(cl _ ch _ (cg hi) vi _ (cg hj) (by rw [eq]; simp [nj,jt])).mp w.2⟩
    exact ⟨step _ hi ni _ hj nj,step _ hj nj _ hi ni⟩
  have ac := acyclic_subgraph hg sub
  have m : Balance K H B S U t b := by
    intro k M x u e
    have q := st k (M.lift sub) x u e
    change adjusted M B A t x * _ * _ = adjusted M B A t u * _ * _ at q
    rw [collapse ac ta ab ia sep,collapse ac ta ab ia sep] at q
    exact q
  have all (i) (hi : i ∈ insert t H) : Sees K (insert t H) d i := by
    rw [← eq] at hi ⊢
    obtain ⟨v,f⟩ := mem_sdiff.mp hi
    have s : Sees G V d i := by
      rcases mem_insert.mp v with rfl|v
      · exact dt
      exact Classical.byContradiction fun e => f (mem_filter.mpr ⟨v,e⟩)
    have q := preserve iv (show I ⊆ V \ {i} from fun _ h =>
      mem_sdiff.mpr ⟨iv h,by simpa using ne_of_mem_of_not_mem h f⟩) dv sdiff_subset
      (by rw [singleton_union,← erase_eq,insert_erase v]) pi cl dc kp outside s
    unfold Sees
    rwa [show (V \ I) \ {i} = (V \ {i}) \ I by ext; simp; tauto]
  have stay : ¬ Safe K d B (insert t H) := by
    rw [← eq]
    exact preserve iv iv dv Subset.rfl subset_union_right pi cl dc kp outside db
  have ah : a ∈ H := mem_sdiff.mpr ⟨aa,ai⟩
  have g := allHit ac (fun h => ta (mem_sdiff.mp h).1) tb (ab.mono_left sdiff_subset) hb ss us m
    (eq ▸ dv) ah (all _ (mem_insert_self _ _)) (all _ (mem_insert_of_mem ah)) stay all
  · intro dt'
    have ct : C t := dt' ▸ dc
    have sb : (under G {t}).Sub K := by
      intro c
      by_cases e : c = t
      · subst c; rw [kp _ ct]; exact sdiff_subset
      simp only [K,ite_eq_right e,under]
      split
      · exact sdiff_subset
      exact Subset.rfl
    have f : DSep (under G {t}) (insert t H) {b} (B \ {b}) := by
      apply transferSep g
      have l (W) : ancestors (under G {t}) W ⊆ ancestors K W := by
        intro i hi
        obtain ⟨j,hj,r⟩ := anc_iff_reaches.mp hi
        exact anc_iff_reaches.mpr ⟨_,hj,reaches_sub sb r⟩
      rintro i j _ _ ⟨u,v,w⟩
      refine ⟨l _ u,l _ v,?_⟩
      rcases w with w|w|⟨k,hk,hi,hj⟩
      · exact .inl (sb _ w)
      · exact .inr (.inl (sb _ w))
      · exact .inr (.inr ⟨k,l _ hk,sb _ hi,sb _ hj⟩)
    refine ⟨?_,sep_subset f (by simp) Subset.rfl⟩
    have atn := ne_of_mem_of_not_mem aa ta
    have e := (sepMove (sep_subset f.symm Subset.rfl (insert_subset (mem_insert_of_mem ah) (by simp) : insert a {t} ⊆ insert t H)) (mem_insert_self _ _)).symm
    rw [erase_insert (by simp [atn]),singleton_union] at e
    apply uncutCond (mem_insert_self _ _)
    exact e

def Touch (G : Graph (Fin n)) (A B : Finset (Fin n)) (t a : Fin n) :=
  ∃ d ∈ ancestors G (insert t A),
    Sees G (insert t A) d t ∧ Sees G (insert t A) d a ∧ ¬ Safe G d B (insert t A)

theorem stableBalance (hb : b ∈ B) (st : Stable3 G B A t b) :
    Balance G A B (insert t B) (insert t B) t b := by
  intro m M x u g
  have q := st m M x u g
  rw [ratio3,ratio3,← mul_div_assoc,← mul_div_assoc,div_eq_div_iff (massPos M _ _) (massPos M _ _)] at q
  rw [skip_eq M (mem_insert_of_mem hb),skip_eq M (mem_insert_of_mem hb)]
  exact q

end Touching
end Outcome

namespace Outcome
section Wide
open Pole Adjustment SetTools.Binary
variable {n m : ℕ} {G : Graph (Fin n)} {t y a b d i : Fin n}
    {A B V L W X Y Z : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
theorem tipGeneral (hg : Acyclic G) (ta : t ∉ A) (ab : Disjoint A B)
    (red : ∀ j ∈ A, ¬ DSep G {t} {j} (A \ {j}) ∧ ¬ DSep G B {j} (insert t (A \ {j}))) (cover : ∀ a ∈ A, Touch G A B t a → a ∈ L) :
    A ⊆ ancestors G (insert t L ∪ B) := by
  classical
  let H := ancestors G (insert t L ∪ B)
  intro i hi
  by_contra bad
  obtain ⟨rk,le⟩ := hg
  have hg : Acyclic G := ⟨rk,le⟩
  obtain ⟨a,ha,mx⟩ := (A \ H).exists_max_image rk ⟨i,mem_sdiff.mpr ⟨hi,bad⟩⟩
  obtain ⟨aa,an⟩ := mem_sdiff.mp ha
  have tip (c) (hc : c ∈ ancestors G ({t} ∪ B ∪ A)) (e : a ∈ G c) : False := by
    obtain ⟨j,hj,r⟩ := anc_iff_reaches.mp hc
    have nj : j ∉ H := fun u => an (ancMon (singleton_subset_iff.mpr u)
      (anc_iff_reaches.mpr ⟨j,mem_singleton_self _,r.head e⟩))
    have ja := (mem_union.mp hj).resolve_left (fun u => nj (ancSelf _ _ (by simp at u ⊢; tauto)))
    exact ((le c a e).trans_le (rank_le_reaches le r)).not_ge (mx j (mem_sdiff.mpr ⟨ja,nj⟩))
  have av : a ∈ insert t A := mem_insert_of_mem aa
  have sa := ancSelf G _ av
  have at' := ne_of_mem_of_not_mem aa ta
  apply an
  apply ancSelf
  apply mem_union_left
  apply mem_insert_of_mem
  apply cover a aa
  refine ⟨a,sa,?_,familySees sa av (mem_insert_self _ _),?_⟩
  · intro h
    unfold Safe at h
    rw [show insert t A \ {t} = A by ext; simp; grind] at h
    apply (red a aa).1
    apply DSep.symm
    refine safeTip hg aa (fun c hc => tip c (ancMon ?_ hc)) h (by simp [at'])
    refine Subset.trans ?_ (ancSelf _ _)
    intro i hi; simp at hi ⊢; grind
  intro h
  apply (red a aa).2
  apply DSep.symm
  rw [show insert t (A \ {a}) = insert t A \ {a} by ext; simp; grind]
  refine safeTip hg av (fun c hc => tip c (ancMon ?_ hc)) h (disjoint_left.mp ab aa)
  refine Subset.trans ?_ (ancSelf _ _)
  intro i hi; simp at hi ⊢; grind

end Wide
end Outcome

/- In the case b reaches T, combine the given model with a binary
model in which b changes the treatment mechanism. -/

namespace Outcome
section Root

variable {n m : ℕ} {G : Graph (Fin n)} {t y a : Fin n} {A B : Finset (Fin n)}
    {R : Fin 4 → Finset (Fin n)}

noncomputable def tilted (M : Model G (fun _ => Fin m)) (t : Fin n) (u : Fin m) :
    Model G (fun _ => Fin m) where
  cpt i z v := if i = t then (M.cpt i z v + if v = u then 1 else 0) / 2 else M.cpt i z v
  local_ i z w eq := by rw [M.local_ i z w eq]
  pos i z v := by
    split
    · exact div_pos (add_pos_of_pos_of_nonneg (M.pos _ _ _) (by split <;> norm_num)) (by norm_num)
    exact M.pos _ _ _
  norm i z := by
    by_cases h : i = t
    · simp [h,← sum_div,sum_add_distrib,M.norm]
    simp [h,M.norm]

theorem rootMass (hg : Acyclic G) (ht : G t = ∅) (M : Model G (fun _ => Fin m))
    (z : Vec n m) : marg M.joint {t} z = M.cpt t z (z t) := by
  have e := M.sum_doJoint hg {t} z
  rw [← mul_one (M.cpt _ _ _),← e,mul_sum,marg,sum_filter]
  refine sum_congr rfl fun w _ => ?_
  unfold Model.doJoint
  split
  · next h =>
    rw [Model.joint,← mul_prod_erase _ _ (mem_univ t),← erase_eq,M.local_ t w z (by simp [ht]),
      h _ (mem_singleton_self _)]
  simp

theorem tiltJoint (M : Model G (fun _ => Fin m)) (u : Fin m) (z : Vec n m) :
    (tilted M t u).joint z = ((M.cpt t z (z t) + if z t = u then 1 else 0) / 2) *
      ∏ i ∈ univ.erase t, M.cpt i z (z i) := by
  rw [Model.joint,← mul_prod_erase _ _ (mem_univ t)]
  simp only [tilted,ite_true]
  exact congrArg _ (prod_congr rfl fun i hi => ite_eq_right (ne_of_mem_erase hi))

theorem tiltKeep (ht : G t = ∅) (M : Model G (fun _ => Fin m)) (u : Fin m)
    (ta : t ∈ A) (B : Finset (Fin n)) (z : Vec n m) :
    cond (tilted M t u).joint B A z = cond M.joint B A z := by
  let f := M.cpt t z (z t)
  let g := (f + if z t = u then 1 else 0) / 2
  have s (S : Finset (Fin n)) (h : t ∈ S) :
      marg (tilted M t u).joint S z * f = marg M.joint S z * g := by
    rw [marg_eq_agree,marg_eq_agree,sum_mul,sum_mul]
    refine sum_congr rfl fun w hw => ?_
    rw [tiltJoint,Model.joint,← mul_prod_erase _ _ (mem_univ t),M.local_ t w z (by simp [ht]),
      mem_agree.mp hw _ h]
    unfold g f; ring
  rw [cond,cond,div_eq_div_iff (massPos _ _ _) (massPos _ _ _)]
  apply mul_right_cancel₀ (show f ≠ 0 from (M.pos _ _ _).ne')
  rw [mul_right_comm,s _ (mem_union_right _ ta),mul_assoc (marg M.joint _ _) (marg (tilted M t u).joint _ _),s _ ta]; ring

theorem tiltInner (hg : Acyclic G) (ht : G t = ∅) (M : Model G (fun _ => Fin m))
    (u : Fin m) (tA B : Finset (Fin n)) (z : Vec n m) :
    inner (tilted M t u).joint t tA B z =
      (inner M.joint t tA B z + cond M.joint B (insert t tA) (Function.update z t u)) / 2 := by
  have e (L : Model G (fun _ => Fin m)) (w : Vec n m) :
      cond L.joint {t} ∅ w = L.cpt t w (w t) := by
    rw [cond,union_empty,marg_empty,← L.doJoint_empty w,L.sum_doJoint hg,div_one,L.doJoint_empty,rootMass hg ht]
  simp only [inner_sum,tiltKeep ht M u (mem_insert_self t tA),e,Function.update_self]
  simp only [tilted,ite_true,mul_div_assoc',mul_add,mul_ite,mul_one,mul_zero,← sum_div,sum_add_distrib,
    sum_ite_eq',mem_univ,ite_true]

end Root

/- Suppose a stable coordinate b of B reaches T. Pair the given model
with a binary model carrying a signal from b to T. At T the signal
chooses between two treatment distributions. The paired comparison
changes only the signal coordinate of b, so the factors belonging to
the original value of b cancel. -/
namespace Signal
open Pole
variable {n m : ℕ} {G : Graph (Fin n)} {t b : Fin n} {A B V S : Finset (Fin n)}
abbrev Law (G : Graph (Fin n)) (t : Fin n) (m : ℕ) := Model (bar G {t}) (fun _ => Fin m)

noncomputable def pair (P : Fin 2 → Law G t m) (L : Law G b 2) :
    Model G (fun _ => Zip m 2) where
  cpt i z v :=
    let p := (zipVal m 2).symm v
    (P (if i = t then p.2 else 0)).cpt i (fstV z) p.1 * L.cpt i (sndV z) p.2
  local_ i z w h := by
    funext v
    dsimp only
    rw [Model.local_ _ i (fstV z) (fstV w) (by
        intro j hj; simp [fstV,h j (Front.barSub _ _ _ hj)]),
      L.local_ i (sndV z) (sndV w) (by intro j hj; simp [sndV,h j (Front.barSub _ _ _ hj)])]
  pos _ _ _ := mul_pos (Model.pos _ _ _ _) (L.pos _ _ _)
  norm i z := by
    rw [← Equiv.sum_comp (zipVal m 2)]
    simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type]
    rw [sum_comm]
    simp only [← sum_mul]
    refine (sum_congr rfl ?_).trans (L.norm i (sndV z))
    intro j _
    rw [(P _).norm,one_mul]

theorem pairJoint (P : Fin 2 → Law G t m) (L : Law G b 2)
    (tw : ∀ r, Twin t (P 0).cpt (P r).cpt)
    (w : Fin n → Zip m 2) :
    (pair P L).joint w = (P (sndV w t)).joint (fstV w) * L.joint (sndV w) := by
  rw [Model.joint,Model.joint,Model.joint,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases e : i = t
  · subst i; simp [pair,fstV,sndV]
  simp only [pair,ite_eq_right e,tw (sndV w t) i e]
  rfl

theorem pairSkip (P : Fin 2 → Law G t m) (L : Law G b 2)
    (tw : ∀ r, Twin t (P 0).cpt (P r).cpt)
    (w : Fin n → Zip m 2) :
    skipLaw b (pair P L).cpt w = skipLaw b (P (sndV w t)).cpt (fstV w) * skipLaw b L.cpt (sndV w) := by
  rw [skipLaw,skipLaw,skipLaw,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases e : i = t
  · subst i; simp [pair,fstV,sndV]
  simp only [pair,ite_eq_right e,tw (sndV w t) i e]
  rfl

theorem zipMark (Q : (Fin n → Zip m 2) → ℝ) (R : Fin 2 → Vec n m → ℝ)
    (L : Vec n 2 → ℝ) (e : ∀ w, Q w = R (sndV w t) (fstV w) * L (sndV w))
    (ts : t ∈ S) (x : Vec n m) (z : Vec n 2) :
    marg Q S (zipV x z) = marg (R (z t)) S x * marg L S z := by
  have q := zipSum (zipV x z) S (R (z t)) L
  rw [fz,sz] at q
  rw [← q,marg_eq_agree,marg_eq_agree]
  refine sum_congr rfl fun w hw => ?_
  have k : sndV w t = z t := by simp [sndV,mem_agree.mp hw _ ts,zipV]
  rw [e,k]

theorem marked (P : Fin 2 → Law G t m) (L : Law G b 2)
    (tw : ∀ r, Twin t (P 0).cpt (P r).cpt)
    (ts : t ∈ S) (x : Vec n m) (z : Vec n 2) :
    marg (pair P L).joint S (zipV x z) =
      marg (P (z t)).joint S x * marg L.joint S z :=
  zipMark _ (fun r => (P r).joint) _ (pairJoint P L tw) ts x z

noncomputable def input (L : Law G b 2) (z : Vec n 2) :=
  L.cpt b z (z b)

theorem rootSkip (L : Law G b 2) (bs : b ∈ S) (z : Vec n 2) :
    marg L.joint S z = input L z * marg (skipLaw b L.cpt) S z := by
  rw [marg_eq_agree,marg_eq_agree,mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [Model.joint,← mul_prod_erase _ _ (mem_univ b),mem_agree.mp hw _ bs,
    L.local_ b w z (by simp [bar])]
  rfl

theorem markRatio (P : Fin 2 → Law G t m) (L : Law G b 2)
    (tw : ∀ r, Twin t (P 0).cpt (P r).cpt)
    (st : Stable3 G B A t b) (hb : b ∈ B) (bt : b ≠ t)
    (x : Vec n m) (z u : Vec n 2) (e : ∀ i, i ≠ b → u i = z i) :
    adjusted (pair P L) B A t (zipV x z) * input L u =
      adjusted (pair P L) B A t (zipV x u) * input L z := by
  let M := pair P L
  let V := insert t B
  have bv : b ∈ V := mem_insert_of_mem hb
  have tv : t ∈ V := mem_insert_self _ _
  have q := st _ M (zipV x z) (zipV x u) (fun i h => by simp [zipV,e _ h])
  have fac (w : Vec n 2) (ew : w t = z t) :
      ratio3 M B A t b (zipV x w) =
        adjusted M B A t (zipV x w) / input L w *
        (marg (skipLaw b (P (z t)).cpt) V x / marg (P (z t)).joint V x) := by
    have p : 0 < marg (skipLaw b L.cpt) V w :=
      marg_pos (fun _ => prod_nonneg fun _ _ => (L.pos _ _ _).le) _ (prod_pos fun _ _ => L.pos _ _ _)
    have f := zipMark _ (fun r => skipLaw b (P r).cpt) _ (pairSkip P L tw) tv x w
    rw [ratio3,← skip_eq M bv,f,marked P L tw tv,ew,rootSkip L bv w,
      ← mul_assoc (marg (P _).joint _ _),mul_div_mul_right _ _ p.ne']
    rw [div_mul_div_comm, mul_comm (input L w),← mul_div_assoc]
  rw [fac z rfl,fac u (e _ bt.symm)] at q
  have p : 0 < marg (skipLaw b (P (z t)).cpt) V x :=
    marg_pos (fun _ => prod_nonneg fun _ _ => ((P _).pos _ _ _).le) _ (prod_pos fun _ _ => (P _).pos _ _ _)
  exact (div_eq_div_iff (L.pos _ _ _).ne' (L.pos _ _ _).ne').mp
    (mul_right_cancel₀ (div_pos p (positive_margin _ _ _)).ne' q)

theorem splitZip (V : Finset (Fin n)) (x : Vec n m) (z : Vec n 2)
    (f : (Fin n → Zip m 2) → ℝ) :
    ∑ w ∈ off V (zipV x z), f w =
      ∑ q ∈ off V z, ∑ p ∈ off V x, f (zipV p q) := by
  rw [sum_comm,← sum_product']
  symm
  apply sum_nbij' (fun z => zipV z.1 z.2) (fun w => (fstV w,sndV w))
  · rintro ⟨u,v⟩ h
    obtain ⟨hu,hv⟩ := mem_product.mp h; dsimp only at hu hv
    exact intoOff fun i hi => by simp only [zipV,memOff3 hu i hi,memOff3 hv i hi]
  · intro w h
    refine mem_product.mpr ⟨intoOff ?_,intoOff ?_⟩ <;>
      intro i hi <;> simp [fstV,sndV,memOff3 h i hi,zipV]
  · rintro ⟨u,v⟩ _
    simp [fz,sz]
  · intro w _
    funext i; simp [zipV,fstV,sndV]
  · rintro ⟨u,v⟩ _
    rfl

end Signal
end Outcome

namespace Outcome
section Towards
open Pole Adjustment
variable {n m : ℕ} {G K : Graph (Fin n)} {t y a b : Fin n}
    {A B S : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

theorem adjusted_cond (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (h : DSep G {t} B A) (M : Model G (fun _ => Fin m)) (x : Vec n m) :
    adjusted M B A t x = cond M.joint B {t} x := by
  have e := total M ab (disjoint_singleton_right.mpr ta) x
  rw [union_comm A {t},singleton_union] at e
  rw [adjusted,← e]
  refine sum_congr rfl fun z _ => ?_
  congr 1
  have one := weights_one M (disjoint_empty_right ({t} : Finset _)) z
  rw [← singleton_union,markov hg M h.symm]
  rw [inner,← mul_one (cond M.joint B A z),← one,mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [← singleton_union,markov hg M h.symm,cond_const M.joint
    (disjoint_singleton_left.mpr tb) (disjoint_singleton_left.mpr ta) hu]

theorem reach_contradiction (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (hb : b ∈ B) (st : Stable3 G B A t b)
    (p : Reaches G b t) (h : DSep G {t} B A) : False := by
  have bt := ne_of_mem_of_not_mem hb tb
  obtain ⟨M,x,d,f⟩ := binary_copy G b
  let u := Function.update (x 0) b (x 1 b)
  have eq := st 2 M (x 0) u (fun _ h => Function.update_of_ne h _ _)
  let V := insert t B
  have e (w) : ratio3 M B A t b w = marg (M.doJoint {b} w) V w / marg M.joint {t} w := by
    rw [ratio3,adjusted_cond hg ta tb ab h,cond,union_comm,singleton_union]
    unfold V
    rw [mul_comm, div_mul_div_cancel₀ (massPos _ _ _)]
  rw [e,e,M.doJoint_congr {b} (x0 := u) (x0' := x 1) (by simp [u]),
    marg_congr M.joint {t} (z := u) (z' := x 0) (by simp [u,bt.symm])] at eq
  have eq' := (div_eq_div_iff (massPos M _ _) (massPos M _ _)).mp eq
  have eq' := mul_right_cancel₀ (massPos M _ _ ) eq'
  have low : (15/16 : ℝ) < marg (M.doJoint {b} (x 0)) V (x 0) := by
    refine (f 0).trans_le ?_
    rw [marg_eq_agree]
    exact single_le_sum (fun w _ => M.doJoint_nonneg _ _ _) (mem_agree.mpr fun _ _ => rfl)
  have high := marginal_lt_of_outside _ (M.doJoint_nonneg {b} (x 1)) (M.sum_doJoint hg _ _)
    V u (x 1) (fun g => d t p ((g _ (mem_insert_self _ _)).trans (Function.update_of_ne bt.symm _ _)).symm) (f 1)
  linarith

theorem stable_incoming (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (hb : b ∈ B) (st : Stable3 G B A t b) :
    DSep (under G {t}) {t} A ∅ ∨ DSep (under G {t}) {t} B A ∨
    DSep (under G {t}) {t} {b} (B \ {b}) := by
  by_cases h : ∃ a ∈ A, Sees G (insert t A) t a
  · obtain ⟨a,ha,sa⟩ := h
    right
    by_cases g : Safe G t B (insert t A)
    · exact .inl (fromSafe ta tb g)
    exact .inr ((cutTogether hg ta tb ab hb Subset.rfl Subset.rfl (stableBalance hb st)
      (mem_insert_self _ _) ha (familySees (ancSelf _ _ (by simp)) (mem_insert_self _ _)
        (mem_insert_self _ _)) sa g rfl).2)
  left
  have e := blind (G := G) (d := t) (subset_insert t A) (fun i hi s => h ⟨i,hi,s⟩)
  rw [show insert t A \ A = {t} by ext; simp; grind] at e
  exact fromSafe (notMem_empty _) ta e

theorem upstream_ind (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (hb : b ∈ B) (st : Stable3 G B A t b)
    (p : Reaches G b t) : DSep (under G {t}) {t} A ∅ := by
  rcases stable_incoming hg ta tb ab hb st with h|h|h
  · exact h
  · exact (reach_contradiction (acyclic_subgraph hg (sub_under _ _)) ta tb ab hb
      (anti3 st (sub_under _ _)) (under_into_t G hg t b p) h).elim
  exfalso
  obtain ⟨P,pt,pb,cl⟩ := ofSep h
  let K := under G {t}
  have pos : ∀ j, Reaches K b j → Reaches K j t → ¬ P j := by
    intro j h
    induction h with
    | refl => exact fun _ => pb _ (mem_singleton_self _) (by simp)
    | @tail i j h e ih =>
      intro jt pj
      have safe (i) (r : Reaches K b i) : i ∉ B \ {b} := by
        intro q
        obtain ⟨ib,ne⟩ := mem_sdiff.mp q
        exact ne (mem_singleton.mpr (sink3 hg tb ab.symm hb ta st ib r).symm)
      have hc : j ∈ ancestors K ({t} ∪ {b} ∪ (B \ {b})) := anc_iff_reaches.mpr ⟨t,by simp,jt⟩
      exact ih (jt.head e)
        ((cl j hc i (mem_insert_of_mem e) j (mem_insert_self _ _) (safe _ h) (safe _ (h.tail e))).mpr pj)
  exact pos t (under_into_t G hg t b p) .refl (pt _ (mem_singleton_self _) (fun h => tb (mem_sdiff.mp h).1))

end Towards
end Outcome

namespace Outcome
namespace Signal
open Pole
variable {n m : ℕ} {G : Graph (Fin n)} {t b : Fin n} {A B V S : Finset (Fin n)}

theorem markCond (P : Fin 2 → Law G t m) (L : Law G b 2)
    (tw : ∀ r, Twin t (P 0).cpt (P r).cpt)
    (ts : t ∈ S) (x : Vec n m) (z : Vec n 2) :
    cond (pair P L).joint V S (zipV x z) =
      cond (P (z t)).joint V S x * cond L.joint V S z := by
  rw [cond,marked P L tw ts,marked P L tw (mem_union_right _ ts),mul_div_mul_comm]
  rfl

theorem markInner (hg : Acyclic G) (P : Fin 2 → Law G t m) (L : Law G b 2)
    (tw : ∀ r, Twin t (P 0).cpt (P r).cpt)
    (x : Vec n m) (z : Vec n 2) :
    inner (pair P L).joint t A B (zipV x z) =
      ∑ i, inner (P i).joint t A B x *
        (cond L.joint B (insert t A) (Function.update z t i) *
        marg L.joint {t} (Function.update z t i)) := by
  have e {m} {J : Graph (Fin n)} (ac : Acyclic J) (M : Model J (fun _ => Fin m)) (w) :
      cond M.joint {t} ∅ w = marg M.joint {t} w := by
    rw [cond,union_empty,marg_empty,← M.doJoint_empty w,M.sum_doJoint ac,div_one,M.doJoint_empty]
  rw [inner_sum,← Equiv.sum_comp (zipVal m 2),Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [show Function.update (zipV x z) t (zipVal m 2 (j,i)) =
      zipV (Function.update x t j) (Function.update z t i) by
        funext u; by_cases ut : u = t <;> simp [zipV,ut],
    markCond P L tw (mem_insert_self _ _),e hg,marked P L tw (mem_singleton_self _),
    Function.update_self,e (acyclic_subgraph hg (Front.barSub _ _)) (P i)]
  ring

theorem pairW (hg : Acyclic G) (P : Fin 2 → Law G t m) (L : Law G b 2)
    (tw : ∀ r, Twin t (P 0).cpt (P r).cpt)
    (eq : ∀ i j w, cond (P i).joint A {t} w = cond (P j).joint A {t} w)
    (ind : ∀ w i, cond L.joint A {t} w = cond L.joint A {t} (Function.update w t i))
    (ta : t ∉ A) (ab : Disjoint A B) (x : Vec n m) (z : Vec n 2) :
    adjusted (pair P L) B A t (zipV x z) =
      ∑ i, adjusted (P i) B A t x * marg L.joint (insert t B) (Function.update z t i) := by
  rw [adjusted,splitZip]
  have co (i) : marg L.joint (insert t B) (Function.update z t i) =
      ∑ w ∈ off A z, cond L.joint A {t} w *
        (cond L.joint B (insert t A) (Function.update w t i) *
         marg L.joint {t} (Function.update w t i)) := by
    have e := total L ab (disjoint_singleton_right.mpr ta) (Function.update z t i)
    rw [offUpdate ta,union_comm A {t},singleton_union] at e
    conv_rhs at e => rw [cond,union_comm,singleton_union]
    rw [← (eq_div_iff (massPos _ _ _)).mp e,sum_mul]
    refine sum_congr rfl fun w _ => ?_
    rw [ind w i,mul_assoc,marg_congr L.joint {t} (z := Function.update z t i)
      (z' := Function.update w t i) (by simp)]
  simp only [adjusted,co,mul_sum,markCond P L tw (mem_singleton_self _),markInner hg P L tw]
  rw [sum_comm (s := (univ : Finset (Fin 2)))]
  refine sum_congr rfl fun w _ => ?_
  simp only [sum_mul]
  rw [sum_comm (s := (univ : Finset (Fin 2)))]
  refine sum_congr rfl fun p _ => sum_congr rfl fun i _ => ?_
  rw [eq (w t) i]
  ring

end Signal
end Outcome

namespace Outcome
namespace Signal
open Pole
variable {n m : ℕ} {G : Graph (Fin n)} {t b : Fin n} {A B V S : Finset (Fin n)}

theorem detector (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (hb : b ∈ B) (st : Stable3 G B A t b) (p : Reaches G b t) :
    ∃ (L : Law G b 2) (z u : Vec n 2),
      (∀ i, i ≠ b → u i = z i) ∧
      (∀ w i, cond L.joint A {t} w = cond L.joint A {t} (Function.update w t i)) ∧
      marg L.joint (insert t B) z * input L u ≠ marg L.joint (insert t B) u * input L z := by
  have bt := ne_of_mem_of_not_mem hb tb
  let K := bar (under G {t}) {b}
  have sub : K.Sub (bar G {b}) := by
    intro i
    by_cases e : i = b
    · simp [K,bar,e]
    simpa [K,bar,e] using sub_under G {t} i
  have ac := acyclic_subgraph hg (sub_under G {t})
  have r : Reaches K b t := bar_reaches_from ac (under_into_t G hg t b p)
  obtain ⟨M,x,d,f⟩ := binary_copy K b
  let L := M.lift sub
  let z := x 0
  let u := Function.update z b (x 1 b)
  refine ⟨L,z,u,fun _ hi => Function.update_of_ne hi _ _,?_,?_⟩
  · intro w i
    have h := upstream_ind hg ta tb ab hb st p
    let N := M.lift (Front.barSub (under G {t}) {b})
    have h' (v) : cond L.joint A {t} v = cond L.joint A ∅ v := by
      have q := markov ac N h.symm v
      rw [union_empty] at q
      exact q
    rw [h',h',const_cond _ ta (notMem_empty _)]
  let V := insert t B
  have bv : b ∈ V := mem_insert_of_mem hb
  intro h
  rw [rootSkip L bv,rootSkip L bv,skip_eq L bv,skip_eq L bv] at h
  have pq (w) : 0 < input L w := L.pos _ _ _
  rw [mul_right_comm,mul_right_comm (input L u),mul_comm (input L u) (input L z)] at h
  have e := mul_left_cancel₀ (mul_pos (pq z) (pq u)).ne' h
  change marg (M.doJoint {b} z) V z = marg (M.doJoint {b} u) V u at e
  rw [M.doJoint_congr {b} (x0 := u) (x0' := x 1) (by simp [u])] at e
  have low : (15/16 : ℝ) < marg (M.doJoint {b} z) V z := by
    refine (f 0).trans_le ?_
    rw [marg_eq_agree]
    exact single_le_sum (fun w _ => M.doJoint_nonneg _ _ _) (mem_agree.mpr fun _ _ => rfl)
  have high := marginal_lt_of_outside _ (M.doJoint_nonneg {b} (x 1))
    (M.sum_doJoint (acyclic_subgraph ac (Front.barSub _ _)) _ _) V u (x 1)
    (fun g => d t r ((g _ (mem_insert_self _ _)).trans (Function.update_of_ne bt.symm _ _)).symm) (f 1)
  linarith only [low,e,high]

/-- A stable ancestor of the treatment forces the adjusted law of B
to be its conditional law in the graph with incoming edges to T removed. -/
theorem rootExact (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (hb : b ∈ B) (st : Stable3 G B A t b) (p : Reaches G b t)
    (M : Law G t m) (x : Vec n m) :
    adjusted M B A t x = cond M.joint B {t} x := by
  have bt := ne_of_mem_of_not_mem hb tb
  obtain ⟨L,z,u,e,ind,nz⟩ := detector hg ta tb ab hb st p
  have root : bar G {t} t = ∅ := by simp [bar]
  have ac := acyclic_subgraph hg (Front.barSub G {t})
  let N := tilted M t (x t)
  let P (i : Fin 2) := if i = z t then N else M
  have tw (r) : Twin t (P 0).cpt (P r).cpt := by
    intro i hi; funext w v; unfold P; split_ifs <;> simp [N,tilted,hi]
  have c (i w) : cond (P i).joint A {t} w = cond M.joint A {t} w := by
    unfold P; split
    · exact tiltKeep root M _ (mem_singleton_self _) A _
    rfl
  have val (w : Vec n 2) (h : w t = z t) :
      adjusted (pair P L) B A t (zipV x w) - adjusted (pair (fun _ => M) L) B A t (zipV x w) =
      (adjusted N B A t x - adjusted M B A t x) * marg L.joint (insert t B) w := by
    rw [pairW hg P L tw (fun i j v => (c i v).trans (c j v).symm) ind ta ab,
      pairW hg (fun _ => M) L (fun _ _ _ => rfl) (fun _ _ _ => rfl) ind ta ab,← sum_sub_distrib]
    rw [sum_eq_single (z t)]
    · rw [show Function.update w t (z t) = w from by rw [← h,Function.update_eq_self]]
      simp [P,sub_mul]
    · intro i _ ne; simp [P,ne]
    · simp
  have k := congrArg₂ (· - ·) (markRatio P L tw st hb bt x z u e)
    (markRatio (fun _ => M) L (fun _ _ _ => rfl) st hb bt x z u e)
  rw [← sub_mul,← sub_mul,val z rfl,val u (e t bt.symm),mul_assoc,mul_assoc _ _ (input L z)] at k
  have same : adjusted N B A t x = adjusted M B A t x := by
    by_contra ne
    exact nz (mul_left_cancel₀ (sub_ne_zero.mpr ne) k)
  have result : adjusted N B A t x = (adjusted M B A t x + cond M.joint B {t} x) / 2 := by
    have q := total M ab (disjoint_singleton_right.mpr ta) x
    rw [union_comm A {t},singleton_union] at q
    rw [adjusted,← q,adjusted,← sum_add_distrib,sum_div]
    refine sum_congr rfl fun w hw => ?_
    unfold N
    rw [tiltKeep root M _ (mem_singleton_self t),tiltInner ac root,
      ← memOff3 hw t ta,Function.update_eq_self]
    ring
  linarith only [result,same]
end Signal
end Outcome

namespace Outcome
section BarCase
open SetTools.Binary SetTools.Lines
variable {n : ℕ} {G : Graph (Fin n)} {t y a b : Fin n}
    {A B S : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

theorem rootExactBinary (hg : Acyclic G) (h : G t = ∅) (M : Net G) (x : Vec n 2) :
    marg (M.doJoint {t} x) B x = cond M.joint B {t} x := by
  have eq (S : Finset (Fin n)) : marg M.joint (insert t S) x =
      M.cpt t x (x t) * marg (M.doJoint {t} x) S x := by
    unfold marg
    rw [mul_sum]
    simp only [sum_filter, mem_insert, forall_eq_or_imp]
    refine sum_congr rfl fun w _ => ?_
    by_cases hs : ∀ i ∈ S, w i = x i
    · by_cases ht : w t = x t
      · have e := M.local_ t w x (by simp [h])
        simp only [ht,true_and,ite_true,Model.doJoint,mem_singleton,forall_eq,
          ← erase_eq,decomp M t w,e]
      · simp [ht,Model.doJoint]
    · simp [hs]
  have e := eq ∅
  rw [insert_empty_eq,marg_empty,M.sum_doJoint hg,mul_one] at e
  rw [cond,union_comm,singleton_union,eq,e,mul_div_cancel_left₀ _ (M.pos _ _ _).ne']

open Front in
theorem upstream_step (hg : Acyclic G) (hr : Binding R t y)
    (hb : b ∈ R 3) (st : Stable3 G (R 3) (R 2) t b) (p : Reaches G b t) :
    H_1 n G R := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  apply second_step hr (upstream_ind hg ta tb ab hb st p)
  have ac := acyclic_subgraph hg (Front.barSub G {t})
  have g a (ha : a ∈ R 3) : Good (bar G {t}) t a (R 2) := by
    apply frontGood ta tb ab ha
    intro M x
    rw [rootExactBinary ac (by simp [bar])]
    exact Signal.rootExact hg ta tb ab hb st p M x
  apply sepOne ac
  intro i hi a ha
  obtain rfl := mem_singleton.mp hi
  let J := under (bar G {i}) (R 2)
  have hs : J.Sub (bar G {i}) := underSub _ _
  have sink : Sinks J (R 2) := fun _ hi _ e => (mem_sdiff.mp e).2 hi
  exact restore _ Subset.rfl (rootSep (acyclic_subgraph ac hs) (by simp [under,bar])
    (ne_of_mem_of_not_mem ha tb).symm ta (disjoint_right.mp ab ha) sink (subGood hs (g a ha)))

end BarCase
end Outcome

/- For b that does not reach T, the adjusted weights have the
observational conditional distribution of b given T and the rest of B.
We first vary families outside the ancestors of T and A. -/

namespace Outcome
section Outer
open Pole Adjustment
variable {n : ℕ} {G : Graph (Fin n)} {t y a b d : Fin n}
    {A B S : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

theorem stableFactor (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (hb : b ∈ B) (st : Stable3 G B A t b) (nt : ¬ Reaches G b t)
    {m : ℕ} (M : Model G (fun _ => Fin m)) (x : Vec n m) :
    ∃ c : ℝ, ∀ w ∈ off {b} x,
      adjusted M B A t w = c * marg M.joint (insert t B) w := by
  let V := insert t B
  have out := noSourceStable hg tb ta ab.symm hb st nt
  refine ⟨ratio3 M B A t b x / marg M.joint (V.erase b) x,?_⟩
  intro w hw
  have h := st m M x w (fun i hi => memOff3 hw i (by simp [hi]))
  rw [h, ratio3, do_sink hg M out,
    marg_congr M.joint (V.erase b) (z := w) (z' := x)
      (fun i hi => memOff3 hw _ (by simp [ne_of_mem_erase hi]))]
  unfold V
  rw [div_mul_eq_mul_div,mul_assoc,div_mul_cancel₀ _ (massPos _ _ _),
    mul_div_cancel_right₀ _ (massPos _ _ _)]

noncomputable def tailWeight (M : Model G (fun _ => Fin 3))
    (A B : Finset (Fin n)) (t : Fin n) (x : Vec n 3) :=
  ∑ z ∈ off A x, cond M.joint A {t} z *
    ∑ i ∈ univ.erase (x t), cond M.joint B (insert t A) (Function.update z t i) *
      cond M.joint {t} ∅ (Function.update z t i)

theorem tailPos (M : Model G (fun _ => Fin 3)) (A B t) (x : Vec n 3) :
    0 < tailWeight M A B t x := by
  have p (X Y) w : 0 < cond M.joint X Y w :=
    div_pos (positive_margin M _ _) (positive_margin M _ _)
  obtain ⟨j,hj⟩ := distinct_color (by decide) (x t) (x t)
  exact sum_pos (fun z _ => mul_pos (p _ _ _) (sum_pos (fun _ _ => mul_pos (p _ _ _) (p _ _ _))
    ⟨j,mem_erase.mpr ⟨hj.1,mem_univ _⟩⟩)) ⟨x,by simp [off]⟩

theorem decomposeWeight (hg : Acyclic G) (ta : t ∉ A) (ab : Disjoint A B)
    (M : Model G (fun _ => Fin 3)) (x : Vec n 3) :
    adjusted M B A t x = marg M.joint (insert t B) x + tailWeight M A B t x := by
  have h := total M ab (disjoint_singleton_right.mpr ta) x
  rw [union_comm A {t},singleton_union] at h
  have he : marg M.joint (insert t B) x =
      cond M.joint B {t} x * cond M.joint {t} ∅ x := by
    rw [cond,cond,union_empty,marg_empty,← M.doJoint_empty x,M.sum_doJoint hg,M.doJoint_empty,div_one,
      union_comm,singleton_union,div_mul_cancel₀ _ (massPos _ _ _)]
  rw [he,← h,sum_mul,adjusted,tailWeight,← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  rw [inner_sum,← add_sum_erase _ _ (mem_univ (x t)),← memOff3 hz t ta,
    Function.update_eq_self,mul_add,mul_assoc,
    cond_const M.joint (disjoint_singleton_right.mpr ta) (disjoint_empty_right _) hz]

noncomputable def switchAt (M N : Model G (fun _ => Fin 3)) (td : t ∈ G d) (j : Fin 3) :
    Model G (fun _ => Fin 3) where
  cpt i z := if i = d ∧ z t = j then N.cpt i z else M.cpt i z
  local_ i z w e := by
    by_cases id : i = d
    · subst i; simp [e t td,M.local_ d z w e,N.local_ d z w e]
    simp [id,M.local_ i z w e]
  pos i z v := by split; exact N.pos _ _ _; exact M.pos _ _ _
  norm i z := by split; exact N.norm _ _; exact M.norm _ _

theorem switchMass (M N : Model G (fun _ => Fin 3)) (td : t ∈ G d)
    (tw : Twin d M.cpt N.cpt) (j : Fin 3) (ts : t ∈ S) (z : Vec n 3) :
    marg (switchAt M N td j).joint S z =
      if z t = j then marg N.joint S z else marg M.joint S z := by
  simp only [marg_eq_agree]
  split <;> rename_i h <;> apply sum_congr rfl <;> intro w hw <;>
    unfold Model.joint <;> apply prod_congr rfl <;> intro i _
  · by_cases id : i = d
    · simp [switchAt,id,mem_agree.mp hw t ts,h]
    simp [switchAt,id,tw i id]
  simp [switchAt,mem_agree.mp hw t ts,h]

theorem switchTail (hg : Acyclic G) (_ta : t ∉ A) (td : t ∈ G d)
    (out : d ∉ ancestors G (insert t A))
    (M N : Model G (fun _ => Fin 3)) (tw : Twin d M.cpt N.cpt)
    (x : Vec n 3) (B : Finset (Fin n)) :
    tailWeight (switchAt M N td (x t)) A B t x = tailWeight M A B t x := by
  let Q := switchAt M N td (x t)
  have same (S) (s : S ⊆ insert t A) (z : Vec n 3) : marg Q.joint S z = marg M.joint S z := by
    let W := ancestors G (insert t A)
    have hc : ∀ i ∈ W, G i ⊆ W := fun _ hi _ hj => ancestors_parent_closed _ _ hi hj
    have sub : S ⊆ W := s.trans (ancSelf _ _)
    unfold Model.joint
    rw [ancestral hg Q.cpt Q.local_ Q.norm hc _ sub,ancestral hg M.cpt M.local_ M.norm hc _ sub]
    refine sum_congr rfl fun w _ => prod_congr rfl fun i hi => ?_
    simp [Q,switchAt,ne_of_mem_of_not_mem hi out]
  unfold tailWeight
  apply sum_congr rfl
  intro z _
  have c : cond Q.joint A {t} z = cond M.joint A {t} z := by
    rw [cond,union_comm,singleton_union,same _ Subset.rfl,same _ (by simp),cond,union_comm,singleton_union]
  rw [c]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have ht := ne_of_mem_erase hi
  unfold Q at same
  simp only [cond,switchMass M N td tw (x t) (mem_union_right B (mem_insert_self t A)),
    switchMass M N td tw (x t) (mem_insert_self t A),Function.update_self,ite_eq_right ht,
    union_empty,switchMass M N td tw (x t) (mem_singleton_self _),same ∅ (empty_subset _)]

theorem outerSafe (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (hb : b ∈ B) (st : Stable3 G B A t b) (nt : ¬ Reaches G b t)
    (td : t ∈ G d) (out : d ∉ ancestors G (insert t A)) :
    Safe G d {b} (insert t (B \ {b})) := by
  by_contra bad
  let D := insert t (B \ {b})
  let S := insert t B
  let x : Vec n 3 := fun _ => 0
  let f (_ : Unit) (P Q : Tables n 3) :=
    marg (law P) ({b} ∪ D) x * marg (law Q) D x -
    marg (law Q) ({b} ∪ D) x * marg (law P) D x
  obtain ⟨M,N,tw,nz⟩ := duoExists (G := G) (d := d) (by decide : 0 < 3) univ f
    (fun _ => duoSub (duoMul (duoLeft _ _) (duoRight _ _)) (duoMul (duoRight _ _) (duoLeft _ _)))
    (fun _ _ => activeWitness bad (by decide) x)
  let Q := switchAt M N td (x t)
  obtain ⟨c,fc⟩ := stableFactor hg ta tb ab hb st nt M x
  obtain ⟨v,fv⟩ := stableFactor hg ta tb ab hb st nt Q x
  have rel (w) (hw : w ∈ off {b} x) :
      (c-1) * marg M.joint S w = (v-1) * marg N.joint S w := by
    have e := fc w hw
    have g := fv w hw
    rw [decomposeWeight hg ta ab] at e g
    have wt := memOff3 hw t (by simp [(ne_of_mem_of_not_mem hb tb).symm])
    unfold Q at g
    have u := switchTail hg ta td out M N tw w B
    rw [wt] at u
    rw [u,switchMass M N td tw (x t) (mem_insert_self _ _),ite_eq_left wt] at g
    unfold S
    linarith only [e,g]
  have hx : x ∈ off {b} x := by simp [off]
  have cp : c-1 ≠ 0 := by
    intro q
    have e := fc x hx
    rw [decomposeWeight hg ta ab] at e
    rw [sub_eq_zero.mp q,one_mul] at e
    exact (tailPos M A B t x).ne' (add_left_cancel (e.trans (add_zero _).symm))
  have bt := ne_of_mem_of_not_mem hb tb
  have dis : Disjoint {b} D := by simp [D,bt]
  have eq : {b} ∪ D = S := by
    unfold D S; rw [union_insert,singleton_union,← erase_eq,insert_erase hb]
  have h := sum_congr rfl rel
  rw [← mul_sum,← mul_sum,← eq,sumMargSet _ dis,sumMargSet _ dis] at h
  apply nz () (mem_univ _)
  change marg M.joint ({b} ∪ D) x * marg N.joint D x -
    marg N.joint ({b} ∪ D) x * marg M.joint D x = 0
  rw [sub_eq_zero,eq]
  apply mul_left_cancel₀ cp
  rw [← mul_assoc,rel x hx,mul_left_comm (c-1),h]
  ring

end Outer
end Outcome

namespace Outcome
section Partition
open Pole Adjustment
variable {n : ℕ} {G : Graph (Fin n)} {t y a b d : Fin n}
    {A B S : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

def BaseSide (G : Graph (Fin n)) (t : Fin n) (A B : Finset (Fin n)) (P : Fin n → Prop) :=
  P t ∧ (∀ i ∈ B, ¬ P i) ∧
    ∀ c ∈ ancestors G (insert t (A ∪ B)), ∀ i ∈ insert c (G c), ∀ j ∈ insert c (G c),
      i ∉ A → j ∉ A → t ∉ G c ∨ (i ≠ t ∧ j ≠ t) → (P i ↔ P j)

theorem baseSide (ta : t ∉ A) (ab : Disjoint A B)
    (e : DSep (under G {t}) {t} B A) : ∃ P, BaseSide G t A B P := by
  obtain ⟨P,pt,pb,cl⟩ := ofSep e
  rw [union_assoc,union_comm B A,singleton_union] at cl
  refine ⟨P,pt _ (mem_singleton_self _) ta,fun i hi => pb _ hi (disjoint_right.mp ab hi),?_⟩
  intro c hc i hi j hj ni nj he
  have mem (k) (hk : k ∈ insert c (G c)) (h : t ∉ G c ∨ k ≠ t) :
      k ∈ insert c (under G {t} c) := by
    rcases mem_insert.mp hk with h'|h'
    · exact mem_insert.mpr (.inl h')
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨h',by
      simp only [mem_singleton]
      exact h.elim (fun f => ne_of_mem_of_not_mem h' f) id⟩)
  exact cl c (ancCut (.inl (mem_insert_self _ _)) hc)
    i (mem _ hi (he.imp_right And.left)) j (mem _ hj (he.imp_right And.right)) ni nj

end Partition
end Outcome

/- To test the remaining children of T, attach a binary coordinate
to the treatment. Its value selects which of two conditional tables is
used by the chosen child. This yields the identity Tag.Invariant. -/

namespace Outcome
namespace Tag
open Pole
variable {n m : ℕ} {G : Graph (Fin n)} {t b d : Fin n} {A B V S : Finset (Fin n)}
abbrev Law (G : Graph (Fin n)) (m : ℕ) := Model G (fun _ => Fin m)

noncomputable def pair (td : t ∈ G d) (P : Fin 2 → Law G m) (L : Law G 2) :
    Model G (fun _ => Zip m 2) where
  cpt i z v :=
    let p := (zipVal m 2).symm v
    (P (if i = d then sndV z t else 0)).cpt i (fstV z) p.1 * L.cpt i (sndV z) p.2
  local_ i z w h := by
    have e : (if i = d then sndV z t else 0) = (if i = d then sndV w t else 0) := by
      by_cases eq : i = d
      · subst i; simp [sndV,h t td]
      simp [eq]
    funext v
    dsimp only
    rw [e,Model.local_ _ i (fstV z) (fstV w) (by intro j hj; simp [fstV,h j hj]),
      L.local_ i (sndV z) (sndV w) (by intro j hj; simp [sndV,h j hj])]
  pos _ _ _ := mul_pos (Model.pos _ _ _ _) (L.pos _ _ _)
  norm i z := by
    rw [zipOne,(P _).norm,L.norm,mul_one]

theorem pairJoint (td : t ∈ G d) (P : Fin 2 → Law G m) (L : Law G 2)
    (tw : ∀ r, Twin d (P 0).cpt (P r).cpt)
    (w : Fin n → Zip m 2) :
    (pair td P L).joint w = (P (sndV w t)).joint (fstV w) * L.joint (sndV w) := by
  rw [Model.joint,Model.joint,Model.joint,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases e : i = d
  · subst i; simp [pair,fstV,sndV]
  simp only [pair,ite_eq_right e,tw (sndV w t) i e]
  rfl

theorem marked (td : t ∈ G d) (P : Fin 2 → Law G m) (L : Law G 2)
    (tw : ∀ r, Twin d (P 0).cpt (P r).cpt)
    (ts : t ∈ S) (x : Vec n m) (z : Vec n 2) :
    marg (pair td P L).joint S (zipV x z) =
      marg (P (z t)).joint S x * marg L.joint S z :=
  Signal.zipMark _ (fun r => (P r).joint) _ (pairJoint td P L tw) ts x z

theorem markCond (td : t ∈ G d) (P : Fin 2 → Law G m) (L : Law G 2)
    (tw : ∀ r, Twin d (P 0).cpt (P r).cpt)
    (ts : t ∈ S) (x : Vec n m) (z : Vec n 2) :
    cond (pair td P L).joint V S (zipV x z) =
      cond (P (z t)).joint V S x * cond L.joint V S z := by
  rw [cond,marked td P L tw ts,marked td P L tw (mem_union_right _ ts),mul_div_mul_comm]
  rfl

theorem markInner (hg : Acyclic G) (td : t ∈ G d) (P : Fin 2 → Law G m) (L : Law G 2)
    (tw : ∀ r, Twin d (P 0).cpt (P r).cpt)
    (x : Vec n m) (z : Vec n 2) :
    inner (pair td P L).joint t A B (zipV x z) =
      ∑ i, inner (P i).joint t A B x *
        (cond L.joint B (insert t A) (Function.update z t i) *
        marg L.joint {t} (Function.update z t i)) := by
  have e {m} {J : Graph (Fin n)} (ac : Acyclic J) (M : Model J (fun _ => Fin m)) (w) :
      cond M.joint {t} ∅ w = marg M.joint {t} w := by
    rw [cond,union_empty,marg_empty,← M.doJoint_empty w,M.sum_doJoint ac,div_one,M.doJoint_empty]
  rw [inner_sum,← Equiv.sum_comp (zipVal m 2),Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [show Function.update (zipV x z) t (zipVal m 2 (j,i)) =
      zipV (Function.update x t j) (Function.update z t i) by
        funext u; by_cases ut : u = t <;> simp [zipV,ut],
    markCond td P L tw (mem_insert_self _ _),e hg,marked td P L tw (mem_singleton_self _),
    Function.update_self,e hg (P i)]
  ring

noncomputable def cross (M N : Law G m) (B A : Finset (Fin n)) (t : Fin n) (x : Vec n m) :=
  ∑ z ∈ off A x, cond M.joint A {t} z * inner N.joint t A B z

theorem pairW (hg : Acyclic G) (td : t ∈ G d) (P : Fin 2 → Law G m) (L : Law G 2)
    (tw : ∀ r, Twin d (P 0).cpt (P r).cpt)
    (ind : ∀ w i, cond L.joint A {t} w = cond L.joint A {t} (Function.update w t i))
    (ta : t ∉ A) (ab : Disjoint A B) (x : Vec n m) (z : Vec n 2) :
    adjusted (pair td P L) B A t (zipV x z) =
      ∑ i, cross (P (z t)) (P i) B A t x * marg L.joint (insert t B) (Function.update z t i) := by
  rw [adjusted,Signal.splitZip]
  have co (i) : marg L.joint (insert t B) (Function.update z t i) =
      ∑ w ∈ off A z, cond L.joint A {t} w *
        (cond L.joint B (insert t A) (Function.update w t i) *
         marg L.joint {t} (Function.update w t i)) := by
    have e := total L ab (disjoint_singleton_right.mpr ta) (Function.update z t i)
    rw [offUpdate ta,union_comm A {t},singleton_union] at e
    conv_rhs at e => rw [cond,union_comm,singleton_union]
    rw [← (eq_div_iff (massPos _ _ _)).mp e,sum_mul]
    refine sum_congr rfl fun w hw => ?_
    rw [ind w i,mul_assoc,marg_congr L.joint {t} (z := Function.update z t i)
      (z' := Function.update w t i) (by simp)]
  simp only [cross,co,mul_sum,markCond td P L tw (mem_singleton_self _),markInner hg td P L tw]
  rw [sum_comm (s := (univ : Finset (Fin 2)))]
  refine sum_congr rfl fun w hw => ?_
  simp only [sum_mul]
  rw [sum_comm (s := (univ : Finset (Fin 2)))]
  refine sum_congr rfl fun p _ => sum_congr rfl fun i _ => ?_
  rw [memOff3 ‹w ∈ off A z› t ta]
  ring

end Tag

end Outcome

namespace Outcome
namespace Tag
open Pole
variable {n m : ℕ} {G : Graph (Fin n)} {t b d : Fin n} {A B V S : Finset (Fin n)}

theorem crossFactor (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (hb : b ∈ B) (st : Stable3 G B A t b) (nt : ¬ Reaches G b t)
    (td : t ∈ G d) (M N : Law G m) (tw : Twin d M.cpt N.cpt) (x : Vec n m) :
    ∃ c : ℝ, ∀ w ∈ off {b} x, cross M N B A t w = c * marg M.joint (insert t B) w := by
  let J : Graph (Fin n) := fun _ => ∅
  have s : J.Sub G := fun _ => empty_subset _
  let L := (Binary.fair J).lift s
  let z : Vec n 2 := fun _ => 0
  let P : Fin 2 → Law G m := fun i => if i = 0 then M else N
  have twins (i) : Twin d (P 0).cpt (P i).cpt := by
    intro k h; by_cases q : i = 0 <;> simp [P,q,tw k h]
  have ind (w i) : cond L.joint A {t} w = cond L.joint A {t} (Function.update w t i) := by
    have e (w) : cond L.joint A {t} w = cond L.joint A ∅ w := by
      have f := markov (acyclic_subgraph hg s) (Binary.fair J)
        (sepIsolated (t := t) (by simp [J]) rfl ta) w
      rw [union_empty] at f
      exact f
    rw [e,e,const_cond _ ta (notMem_empty _)]
  obtain ⟨a,h⟩ := stableFactor hg ta tb ab hb st nt (pair td P L) (zipV x z)
  obtain ⟨c,g⟩ := stableFactor hg ta tb ab hb st nt M x
  let S := insert t B
  let r := marg L.joint S (Function.update z t 1)
  refine ⟨(a-c)*marg L.joint S z/r,?_⟩
  intro w hw
  have q := h (zipV w z) (intoOff (fun i hi => by simp [zipV,memOff3 hw i hi]))
  rw [pairW hg td P L twins ind ta ab,marked td P L twins (mem_insert_self t B),Fin.sum_univ_two] at q
  have h0 : Function.update z t 0 = z := Function.update_eq_self t z
  rw [h0] at q
  change adjusted M B A t w * marg L.joint S z + cross M N B A t w * r =
    a * (marg M.joint S w * marg L.joint S z) at q
  rw [g w hw] at q
  rw [div_mul_eq_mul_div,eq_div_iff (show r ≠ 0 from massPos L _ _)]
  unfold S at *
  linarith only [q]

noncomputable def switchAt (M N : Model G (fun _ => Fin m)) (td : t ∈ G d) (j : Fin m) :
    Model G (fun _ => Fin m) where
  cpt i z := if i = d ∧ z t = j then N.cpt i z else M.cpt i z
  local_ i z w e := by
    by_cases id : i = d
    · subst i; simp [e t td,M.local_ d z w e,N.local_ d z w e]
    simp [id,M.local_ i z w e]
  pos i z v := by split; exact N.pos _ _ _; exact M.pos _ _ _
  norm i z := by split; exact N.norm _ _; exact M.norm _ _

theorem switchMass (M N : Model G (fun _ => Fin m)) (td : t ∈ G d)
    (tw : Twin d M.cpt N.cpt) (j : Fin m) (ts : t ∈ S) (z : Vec n m) :
    marg (switchAt M N td j).joint S z =
      if z t = j then marg N.joint S z else marg M.joint S z := by
  simp only [marg_eq_agree]
  split <;> rename_i h <;> apply sum_congr rfl <;> intro w hw <;>
    unfold Model.joint <;> apply prod_congr rfl <;> intro i _
  · by_cases id : i = d
    · simp [switchAt,id,mem_agree.mp hw t ts,h]
    simp [switchAt,id,tw i id]
  simp [switchAt,mem_agree.mp hw t ts,h]

noncomputable def mixW (M N : Law G m) (t : Fin n) (A B : Finset (Fin n)) (x : Vec n m) :=
  ∑ z ∈ off A x, marg M.joint (insert t A) z * cond N.joint B (insert t A) z

theorem switchIdentity (hg : Acyclic G) (ta : t ∉ A) (ab : Disjoint A B)
    (td : t ∈ G d) (M N : Law G m) (tw : Twin d M.cpt N.cpt) (x : Vec n m) :
    cross M (switchAt M N td (x t)) B A t x - adjusted M B A t x =
    mixW M N t A B x - marg M.joint (insert t B) x := by
  let Q := switchAt M N td (x t)
  have qt (w) : marg Q.joint {t} w = marg M.joint {t} w := by
    rw [switchMass M N td tw (x t) (mem_singleton_self _)]
    split
    · have eq := marginalAnc hg N (fun i hi => paClosed G {t} hi) (ancSelf G {t}) w
      rw [eq,marginalAnc hg M (fun i hi => paClosed G {t} hi) (ancSelf G {t})]
      refine sum_congr rfl fun z _ => prod_congr rfl fun i hi => ?_
      have ne : i ≠ d := by
        rintro rfl
        obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp hi
        obtain rfl := mem_singleton.mp hj
        exact mem_parent_no_reverse hg td p
      rw [tw i ne]
    rfl
  have qt' (w) : cond Q.joint {t} ∅ w = marg M.joint {t} w := by
    rw [cond,union_empty,qt,marg_empty,← Q.doJoint_empty w,Q.sum_doJoint hg,div_one]
  have mt (w) : cond M.joint {t} ∅ w = marg M.joint {t} w := by
    rw [cond,union_empty,marg_empty,← M.doJoint_empty w,M.sum_doJoint hg,div_one,M.doJoint_empty]
  have h := sumMargSet M.joint (disjoint_insert_right.mpr ⟨ta,ab⟩) x
  rw [union_insert,union_comm A B,← union_insert] at h
  rw [cross,adjusted,mixW,← h,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun z hz => ?_
  have tz := memOff3 hz t ta
  rw [← mul_sub,inner_sum,inner_sum,← sum_sub_distrib,sum_eq_single (x t)]
  · rw [show Function.update z t (x t) = z by rw [← tz,Function.update_eq_self],qt',mt]
    have e : cond Q.joint B (insert t A) z = cond N.joint B (insert t A) z := by
      unfold Q
      rw [cond,switchMass M N td tw (x t) (mem_union_right _ (mem_insert_self _ _)),
        switchMass M N td tw (x t) (mem_insert_self _ _),ite_eq_left tz,ite_eq_left tz,cond]
    have f : cond M.joint A {t} z * marg M.joint {t} z = marg M.joint (insert t A) z := by
      rw [cond,union_comm,singleton_union,div_mul_cancel₀ _ (massPos _ _ _)]
    have g : marg M.joint (insert t A) z * cond M.joint B (insert t A) z =
        marg M.joint (B ∪ insert t A) z := by rw [cond,mul_div_cancel₀ _ (massPos _ _ _)]
    rw [e,← sub_mul,← mul_assoc,mul_right_comm,f,mul_sub,g]
  · intro i _ ne
    rw [qt',mt]
    simp only [cond,switchMass M N td tw (x t) (mem_union_right B (mem_insert_self t A)),
      switchMass M N td tw (x t) (mem_insert_self t A),Function.update_self,ite_eq_right ne,sub_self]
  simp

def Invariant (G : Graph (Fin n)) (d t b : Fin n) (A B : Finset (Fin n)) :=
  ∀ m (M N : Law G m), Twin d M.cpt N.cpt → ∀ (x u : Vec n m), (∀ i, i ≠ b → u i = x i) →
    mixW M N t A B x * marg M.joint (insert t B) u =
    mixW M N t A B u * marg M.joint (insert t B) x

theorem invariant (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (hb : b ∈ B) (st : Stable3 G B A t b) (nt : ¬ Reaches G b t)
    (td : t ∈ G d) : Invariant G d t b A B := by
  intro m M N tw x u e
  let Q := switchAt M N td (x t)
  have tq : Twin d M.cpt Q.cpt := by intro i hi; funext w v; simp [Q,switchAt,hi]
  obtain ⟨c,h⟩ := crossFactor hg ta tb ab hb st nt td M Q tq x
  obtain ⟨r,g⟩ := stableFactor hg ta tb ab hb st nt M x
  have f (w) (hw : w ∈ off {b} x) : mixW M N t A B w =
      (c-r+1)*marg M.joint (insert t B) w := by
    have k := switchIdentity (B := B) hg ta ab td M N tw w
    rw [memOff3 hw t (by simp [(ne_of_mem_of_not_mem hb tb).symm]),h w hw,g w hw] at k
    linarith only [k]
  rw [f x (by simp [off]),f u (by simpa [off] using e)]
  ring
end Tag
end Outcome

/- A family that cannot see some of A leaves those conditional
weights fixed. After summing them out, the remaining denominators can
be distinguished and tested separately. -/

namespace Outcome
namespace Tag
open Pole
variable {n m : ℕ} {G : Graph (Fin n)} {t b d : Fin n}
    {A B V S I X Y Z : Finset (Fin n)}

theorem safeCond (hg : Acyclic G) (h : Safe G d X Z) (M N : Law G m)
    (tw : Twin d M.cpt N.cpt) (x : Vec n m) :
    cond M.joint X Z x = cond N.joint X Z x := by
  classical
  obtain ⟨P,px,cl,neg⟩ := h
  let A := ancestors G (X ∪ Z)
  have pa : ∀ i ∈ A, G i ⊆ A := fun _ => paClosed _ _
  let mix (u v : Vec n m) := fun i => if P i then u i else v i
  let sw (p : Vec n m × Vec n m) := (mix p.1 p.2, mix p.2 p.1)
  have inv (p) : sw (sw p) = p := by
    apply Prod.ext <;> funext i <;> by_cases hi : P i <;> simp [sw,mix,hi]
  have he {S} {u : Vec n m} (hu : u ∈ off (A \ S) x) (i) (hi : i ∉ A ∨ i ∈ S) :
      u i = x i := memOff3 hu i (by simp only [mem_sdiff]; tauto)
  have sub : X ∪ Z ⊆ A := ancSelf _ _
  have zz : Z ⊆ A := subset_union_right.trans sub
  have mem (u v) (hu : u ∈ off (A \ (X ∪ Z)) x) (hv : v ∈ off (A \ Z) x) :
      mix u v ∈ off (A \ (X ∪ Z)) x ∧ mix v u ∈ off (A \ Z) x := by
    constructor
    · apply intoOff
      intro i hi
      simp only [mem_sdiff,mem_union] at hi
      unfold mix
      split
      · apply he hu; simp only [mem_union]; tauto
      next n =>
        exact he hv _ (by by_cases h : i ∈ X; exact (n (px i h)).elim; tauto)
    apply intoOff
    intro i hi
    simp only [mem_sdiff] at hi
    unfold mix; split
    · apply he hv; tauto
    apply he hu; simp only [mem_union]; tauto
  rw [cond,cond,div_eq_div_iff (massPos _ _ _) (massPos _ _ _),
    marginalAnc hg M pa sub,marginalAnc hg N pa sub,marginalAnc hg M pa zz,marginalAnc hg N pa zz,
    sum_mul_sum,sum_mul_sum,← sum_product',← sum_product']
  refine sum_nbij' sw sw (fun ⟨u,v⟩ hp => mem_product.mpr (mem u v (mem_product.mp hp).1 (mem_product.mp hp).2))
    (fun ⟨u,v⟩ hp => mem_product.mpr (mem u v (mem_product.mp hp).1 (mem_product.mp hp).2))
    (fun p _ => inv p) (fun p _ => inv p) ?_
  rintro ⟨u,v⟩ hp
  obtain ⟨hu,hv⟩ := mem_product.mp hp
  have hz (i) (hi : i ∈ Z) : u i = v i :=
    (he hu i (Or.inr (mem_union_right _ hi))).trans (he hv i (Or.inr hi)).symm
  dsimp only [sw]
  rw [← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  have eq (L : Law G m) (a b c : Vec n m) (e : ∀ j ∈ insert i (G i), mix a b j = c j) :
      L.cpt i (mix a b) (mix a b i) = L.cpt i c (c i) := by
    rw [e i (mem_insert_self _ _),L.local_ i _ c (fun j hj => e j (mem_insert_of_mem hj))]
  by_cases hl : ∃ j ∈ insert i (G i), P j ∧ j ∉ Z
  · obtain ⟨j,hj,hjr,jn⟩ := hl
    have id : i ≠ d := by rintro rfl; exact neg hi _ hj jn hjr
    have reach (k) (hk : k ∈ insert i (G i)) (hkz : k ∉ Z) : P k :=
      (cl _ hi _ hj jn _ hk hkz).mp hjr
    rw [eq N u v u,eq M v u v,tw i id] <;> intro k hk <;> by_cases h : k ∈ Z
    all_goals first | simp [mix,hz _ h] | simp [mix,reach k hk h]
  · rw [eq N u v v,eq M v u u,mul_comm] <;> intro k hk <;> by_cases h : k ∈ Z
    all_goals first | simp [mix,hz _ h] | simp [mix,show ¬ P k from fun h' => hl ⟨k,hk,h',h⟩]

theorem condSafe (h : ∀ (M N : Law G 3), Twin d M.cpt N.cpt →
    ∀ x, cond M.joint X Z x = cond N.joint X Z x) : Safe G d X Z := by
  by_contra bad
  let x : Vec n 3 := fun _ => 0
  let f (_ : Unit) (P Q : Tables n 3) :=
    marg (law P) (X ∪ Z) x * marg (law Q) Z x -
    marg (law Q) (X ∪ Z) x * marg (law P) Z x
  obtain ⟨M,N,tw,nz⟩ := duoExists (G := G) (d := d) (by decide : 0 < 3) univ f
    (fun _ => duoSub (duoMul (duoLeft _ _) (duoRight _ _)) (duoMul (duoRight _ _) (duoLeft _ _)))
    (fun _ _ => activeWitness bad (by decide) x)
  apply nz () (mem_univ _)
  exact sub_eq_zero.mpr ((div_eq_div_iff (massPos _ _ _) (massPos _ _ _)).mp (h M N tw x))

theorem mixDrop (hg : Acyclic G) (ab : Disjoint A B) (ia : I ⊆ A) (ta : t ∉ A)
    (h : Safe G d I (insert t (A \ I))) (M N : Law G m) (tw : Twin d M.cpt N.cpt)
    (x : Vec n m) : mixW M N t A B x = mixW M N t (A \ I) B x := by
  let H := A \ I
  have ha : H ∪ I = A := by rw [union_comm]; exact union_sdiff_of_subset ia
  have dis : Disjoint H I := sdiff_disjoint
  have ti := fun e => ta (ia e)
  have di : Disjoint I (insert t H) := disjoint_insert_right.mpr ⟨ti,dis.symm⟩
  have e : I ∪ insert t H = insert t A := by rw [union_comm,insert_union,ha]
  rw [mixW,mixW,← ha,sum_off_union dis,ha]
  refine sum_congr rfl fun z _ => ?_
  have r := total N (ab.mono_left ia) di z
  rw [e] at r
  rw [← r,mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [← safeCond hg h M N tw,← mul_assoc]
  conv_rhs => lhs; rhs; rw [cond]
  rw [e,marg_congr M.joint (insert t H) (fixed_off di hw),mul_div_cancel₀ _ (massPos _ _ _)]

end Tag
end Outcome

namespace Outcome
namespace Tag
open Pole
variable {n m : ℕ} {G : Graph (Fin n)} {t b d : Fin n}
    {A B V S I X Y Z : Finset (Fin n)}

noncomputable def diff (V B S : Finset (Fin n)) (x u : Vec n m) (P Q : Tables n m) :=
  (marg (law P) (B ∪ V) x * marg (law Q) V x -
   marg (law Q) (B ∪ V) x * marg (law P) V x) * marg (law P) S u

theorem diffAlg (V B S : Finset (Fin n)) (x u : Vec n m) :
    DuoAlg (diff V B S x u) :=
  duoMul (duoSub (duoMul (duoLeft _ _) (duoRight _ _))
    (duoMul (duoRight _ _) (duoLeft _ _))) (duoLeft _ _)

theorem row (bt : b ≠ t) (ba : b ∉ A)
    (st : Invariant G d t b A B) (M N : Law G m) (tw : Twin d M.cpt N.cpt)
    (x u : Vec n m) (e : ∀ i, i ≠ b → u i = x i)
    (neq : marg M.joint (insert t A) x ≠ marg N.joint (insert t A) x)
    (dist : ∀ z ∈ (off A x).erase x,
      marg M.joint (insert t A) x * marg N.joint (insert t A) z -
      marg M.joint (insert t A) z * marg N.joint (insert t A) x ≠ 0) :
    diff (insert t A) B (insert t B) x u M.cpt N.cpt =
      diff (insert t A) B (insert t B) u x M.cpt N.cpt := by
  let V := insert t A
  let S := insert t B
  let p := marg M.joint
  let l := marg N.joint
  let v (z : Vec n m) := Function.update z b (u b)
  let r (S z s) := blend s (p S z) (l S z)
  let den (z : Vec n m) := r V z
  let g (z : Vec n m) (s : ℝ) :=
    p V z * (r (B ∪ V) z s * p S u - r (B ∪ V) (v z) s * p S x)
  have bv : b ∉ V := by simp [V,bt,ba]
  have vx : v x = u := by
    funext i
    by_cases h : i = b
    · simp [v,h]
    exact (Function.update_of_ne h _ _).trans (e i h).symm
  have pv (F : Vec n m → ℝ) z : marg F V (v z) = marg F V z :=
    marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi bv) _ _
  have step (s) (ps : 0 < s) (ls : s < 1) : (∑ z ∈ off A x, g z s / den z s) = 0 := by
    let W := mixedTable M N d s ps.le ls.le
    have eq (T z) : marg W.joint T z = r T z s := by rw [mixedLaw M N d _ _ _ tw,margBlend]
    have mt : Twin d M.cpt W.cpt := by
      intro i hi; funext w v; simp [W,mixedTable,hi]
    have q := st m M W mt x u e
    rw [mixW,mixW,show off A u = off A (v x) from congrArg _ vx.symm] at q
    unfold v at q
    rw [offUpdate ba,sum_mul,sum_mul,← sub_eq_zero,← sum_sub_distrib] at q
    refine Eq.trans ?_ q
    refine sum_congr rfl fun z _ => ?_
    change _ = _ - marg M.joint V (v z) * cond W.joint B V (v z) * _
    rw [cond,cond,pv,pv]
    simp only [eq,g,den,p,V,S]
    ring
  have lin (r w : ℝ) : Pol (fun z => blend z r w) := by
    refine ⟨1,fun _ => ⟨_,deg_const 0 (w-r),?_⟩⟩
    intro z; unfold blend; ring
  have cst (a : ℝ) : Pol (fun _ => a) := ⟨0,deg_const 0 _⟩
  have gp (z) : Pol (g z) := by
    have h := pol_add (pol_mul (lin (p (B ∪ V) z) (l (B ∪ V) z)) (cst (p S u)))
      (pol_mul (lin (p (B ∪ V) (v z)) (l (B ∪ V) (v z))) (cst (-p S x)))
    simpa only [g,r,sub_eq_add_neg,mul_neg] using pol_mul (cst (p V z)) h
  let c := l V x - p V x
  have cn : c ≠ 0 := sub_ne_zero.mpr neq.symm
  let a := -p V x / c
  have scale (i j : ℝ) : blend a i j * c = i * l V x - j * p V x := by
    rw [blend,add_mul,mul_right_comm (1-_) i,mul_right_comm a j,sub_mul,
      one_mul,show a*c = -p V x from div_mul_cancel₀ _ cn]
    unfold c; ring
  have dz : den x a = 0 := by
    apply mul_right_cancel₀ cn
    unfold den r; rw [zero_mul,scale,mul_comm (l V x),sub_self]
  have ne (z) (hz : z ∈ (off A x).erase x) : den z a ≠ 0 := by
    intro zero
    apply dist z hz
    change p V x * l V z - p V z * l V x = 0
    have eq := scale (p V z) (l V z)
    rw [show blend a (p V z) (l V z) = 0 from zero,zero_mul] at eq
    linarith
  have zero := single_pole _ g den gp (fun _ => lin _ _)
    (fun z _ s ps ls => (add_pos (mul_pos (sub_pos.mpr ls) (positive_margin M _ _))
      (mul_pos ps (positive_margin N _ _))).ne') step x (by simp [off]) a dz ne
  unfold g at zero
  rw [vx] at zero
  have z := congrArg (· * c) (sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (massPos M V x)))
  unfold r at z
  rw [mul_right_comm,mul_right_comm _ (p S x),scale,scale] at z
  have eq (F : Vec n m → ℝ) : marg F V u = marg F V x := vx ▸ pv F x
  change (p (B ∪ V) x * l V x - l (B ∪ V) x * p V x) * p S u =
    (p (B ∪ V) u * l V u - l (B ∪ V) u * p V u) * p S x
  rw [show l V u = l V x from eq _,show p V u = p V x from eq _]
  exact z

theorem force (bt : b ≠ t) (ba : b ∉ A)
    (st : Invariant G d t b A B)
    (rd : ∀ i ∈ insert t A, ¬ Safe G d {i} (insert t A \ {i}))
    (hm : 3 ≤ m) (x u : Vec n m) (e : ∀ i, i ≠ b → u i = x i)
    (P Q : Tables n m) (np : Normal G P) (nq : Normal G Q) (tw : Twin d P Q) :
    diff (insert t A) B (insert t B) x u P Q = diff (insert t A) B (insert t B) u x P Q := by
  let V := insert t A
  let f (z : Vec n m) (P Q : Tables n m) :=
    if z = x then marg (law P) V x - marg (law Q) V x
    else marg (law P) V x * marg (law Q) V z - marg (law P) V z * marg (law Q) V x
  apply sub_eq_zero.mp
  apply duoForce (G := G) (d := d) (by omega : 0 < m) (off V x) f _ _
    (fun P Q => diff V B (insert t B) x u P Q - diff V B (insert t B) u x P Q)
    (duoSub (diffAlg _ _ _ _ _) (diffAlg _ _ _ _ _)) _ P Q np nq tw
  · intro z
    unfold f
    by_cases hz : z = x
    · simp only [ite_eq_left hz]
      exact duoSub (duoLeft _ _) (duoRight _ _)
    simp only [ite_eq_right hz]
    exact duoSub (duoMul (duoLeft _ _) (duoRight _ _)) (duoMul (duoLeft _ _) (duoRight _ _))
  · intro z hz
    by_cases ne : z = x
    · subst z
      let u : Vec n m := fun i => (distinct_color hm (x i) (x i)).choose
      let v : Vec n m := fun i => (distinct_color hm (x i) (u i)).choose
      obtain ⟨L,N,nl,nn,ln,px,_,_,zero⟩ := pairedSupport (rd t (mem_insert_self _ _)) x u v
        (fun i => (distinct_color hm _ _).choose_spec) (fun i _ => (distinct_color hm _ _).choose_spec.1.symm)
      refine ⟨L,N,nl,nn,ln,?_⟩
      have zn := zero x (fun _ _ => rfl) (fun _ _ => .inl rfl)
      rw [singleton_union,← erase_eq,insert_erase (mem_insert_self _ _)] at zn
      simp only [f,V,ite_true,zn,sub_zero]
      exact (normal_law nl px V).ne'
    simp only [f,ite_eq_right ne]
    exact distinguishD hm rd x z (mem_erase.mpr ⟨ne,hz⟩)
  intro M N mn h
  refine sub_eq_zero.mpr (row bt ba st M N mn x u e ?_ ?_)
  · have g := h x (by simp [off])
    simp only [f,ite_true,ne_eq,sub_eq_zero] at g
    exact g
  intro z hz
  have g := h z (intoOff fun i hi => memOff3 (mem_of_mem_erase hz) i (fun h => hi (mem_insert_of_mem h)))
  simp only [f,ite_eq_right (ne_of_mem_erase hz)] at g
  exact g

end Tag
end Outcome

namespace Outcome
namespace Tag
open Pole
variable {n m : ℕ} {G : Graph (Fin n)} {t b d : Fin n}
    {A B V S I X Y Z : Finset (Fin n)}

theorem activePoint (bt : b ≠ t) (ba : b ∉ A)
    (st : Invariant G d t b A B)
    (rd : ∀ i ∈ insert t A, ¬ Safe G d {i} (insert t A \ {i}))
    (db : ¬ Safe G d B (insert t A))
    (M : Law G m) (x u : Vec n m) (e : ∀ i, i ≠ b → u i = x i) :
    marg M.joint (B ∪ insert t A) x * marg M.joint (insert t B) u =
    marg M.joint (B ∪ insert t A) u * marg M.joint (insert t B) x := by
  let V := insert t A
  let S := insert t B
  let a : Vec n 3 := fun _ => 0
  have h : ¬ ∀ (M N : Law G 3), Twin d M.cpt N.cpt →
      ∀ x, cond M.joint B V x = cond N.joint B V x := fun g => db (condSafe g)
  push Not at h
  obtain ⟨P,Q,pq,z,ne⟩ := h
  rw [cond,cond,← sub_ne_zero] at ne
  have nd : marg P.joint (B ∪ V) z * marg Q.joint V z - marg Q.joint (B ∪ V) z * marg P.joint V z ≠ 0 :=
    sub_ne_zero.mpr fun g => ne (sub_eq_zero.mpr ((div_eq_div_iff (massPos _ _ _) (massPos _ _ _)).mpr g))
  have norm {k} (L : Law G k) : Normal G L.cpt := ⟨L.local_,fun _ _ _ => (L.pos _ _ _).le,L.norm⟩
  obtain ⟨L,N,nl,nn,ln,lp,_,_,nq⟩ := double_table (norm P) (norm M) (norm Q) (norm M) b pq (fun _ _ => rfl)
  have size : 3 ≤ Fintype.card (Fin 3 × Fin m) := by have := (x t).isLt; simp; omega
  have q := force bt ba st rd size (zipV z x) (zipV z u) (by
    intro i hi; simp [zipV,e i hi]) L N nl nn ln
  have ev : marg (law M.cpt) V u = marg (law M.cpt) V x :=
    marg_congr _ _ fun i hi => e _ (ne_of_mem_of_not_mem hi (by simp [V,bt,ba]))
  have fac (a b c d e f h j : ℝ) :
      (a*b*(c*d)-e*b*(f*d))*(h*j) = (a*c-e*f)*(h*d)*(b*j) := by ring
  unfold diff at q
  simp only [lp,nq,show insert t A = V from rfl,ev,fac] at q
  exact mul_left_cancel₀ (mul_ne_zero nd (mul_ne_zero (massPos P S z) (massPos M V x))) q

theorem activeSep (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (hb : b ∈ B)
    (st : Invariant G d t b A B)
    (rd : ∀ i ∈ insert t A, ¬ Safe G d {i} (insert t A \ {i}))
    (db : ¬ Safe G d B (insert t A)) :
    DSep G A {b} (insert t (B \ {b})) := by
  have bt := ne_of_mem_of_not_mem hb tb
  have ba := disjoint_right.mp ab hb
  have dis : Disjoint A (insert t B) := disjoint_insert_right.mpr ⟨ta,ab⟩
  apply sepOne hg
  intro i hi j hj
  obtain rfl := mem_singleton.mp hj
  rw [show insert t (B \ {j}) = (insert t B).erase j by ext; simp; grind]
  let x := Binary.nil (Fin n)
  let u := Function.update x j 1
  refine Binary.distinguish hg (disjoint_left.mp dis hi) (mem_insert_of_mem hb) (z := u) (by simp [u]) ?_
  intro M
  have sd := disjoint_insert_right.mpr ⟨notMem_erase i A,dis.mono_left (erase_subset _ _)⟩
  rw [cond,cond,singleton_union,div_eq_div_iff (massPos _ _ _) (massPos _ _ _),
    ← sumMargSet _ sd,← sumMargSet M.joint sd u,show u = Function.update x j 1 from rfl,
    offUpdate (show j ∉ A.erase i from fun h => ba (mem_of_mem_erase h)),sum_mul,sum_mul]
  refine sum_congr rfl fun w hw => ?_
  have rel := activePoint bt ba st rd db M w (Function.update w j 1) (fun _ h => Function.update_of_ne h _ _)
  have wx := fixed_off (dis.mono_left (erase_subset i A)) hw
  have eq : A.erase i ∪ insert i (insert t B) = B ∪ insert t A := by
    rw [union_insert,← insert_union,insert_erase hi,union_insert,union_comm A B,← union_insert]
  rw [marg_congr _ _ wx, marg_congr M.joint (insert t B) (z := Function.update w j 1)
    (z' := Function.update x j 1) (by
      intro k hk; by_cases kj : k = j <;> simp [kj,wx k hk])] at rel
  rw [eq]
  exact rel

theorem activeSafe (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B) (hb : b ∈ B)
    (st : Invariant G d t b A B)
    (rd : ∀ i ∈ insert t A, ¬ Safe G d {i} (insert t A \ {i}))
    (db : ¬ Safe G d B (insert t A)) :
    Safe G d {b} (insert t (B \ {b})) := by
  have bt := ne_of_mem_of_not_mem hb tb
  have ba := disjoint_right.mp ab hb
  let V := insert t A
  let S := insert t B
  let Z := insert t (B \ {b})
  apply condSafe
  intro M N tw x
  have norm (L : Law G 3) : Normal G L.cpt := ⟨L.local_,fun _ _ _ => (L.pos _ _ _).le,L.norm⟩
  have f (w u : Vec n 3) (e : ∀ i, i ≠ b → u i = w i) :
      marg N.joint (B ∪ V) w * marg M.joint S u =
        marg N.joint (B ∪ V) u * marg M.joint S w := by
    have k := force bt ba st rd (by decide) w u e M.cpt N.cpt (norm M) (norm N) tw
    change (marg M.joint (B ∪ V) w * marg N.joint V w - marg N.joint (B ∪ V) w * marg M.joint V w) * marg M.joint S u =
      (marg M.joint (B ∪ V) u * marg N.joint V u - marg N.joint (B ∪ V) u * marg M.joint V u) * marg M.joint S w at k
    have r : ∀ i ∈ V, u i = w i := fun i hi => e _ (ne_of_mem_of_not_mem hi (by simp [V,bt,ba]))
    rw [marg_congr M.joint V r,marg_congr N.joint V r] at k
    apply mul_left_cancel₀ (massPos M V w)
    have l : marg M.joint (B ∪ V) w * marg M.joint S u =
        marg M.joint (B ∪ V) u * marg M.joint S w := activePoint bt ba st rd db M w u e
    linarith only [k,congrArg (· * marg N.joint V w) l]
  have dis : Disjoint A S := disjoint_insert_right.mpr ⟨ta,ab⟩
  have g (i : Fin 3) : marg N.joint S x * marg M.joint S (Function.update x b i) =
      marg N.joint S (Function.update x b i) * marg M.joint S x := by
    rw [← sumMargSet _ dis,← sumMargSet N.joint dis (Function.update x b i),offUpdate ba,sum_mul,sum_mul]
    refine sum_congr rfl fun w hw => ?_
    have h := f w (Function.update w b i) (fun _ e => Function.update_of_ne e _ _)
    have wx := fixed_off dis hw
    rw [marg_congr _ _ wx, marg_congr M.joint S (z := Function.update w b i)
      (z' := Function.update x b i) (by intro k hk; by_cases kj : k = b <;> simp [kj,wx k hk])] at h
    rw [show A ∪ S = B ∪ V by unfold S V; rw [union_insert,union_comm A B,← union_insert]]
    exact h
  have bz : b ∉ Z := by simp [Z,bt]
  have eq : insert b Z = S := by unfold Z S; rw [insert_comm,← erase_eq,insert_erase hb]
  rw [cond,cond,singleton_union,eq,div_eq_div_iff (massPos _ _ _) (massPos _ _ _),
    ← sum_marg_insert N.joint bz,← sum_marg_insert M.joint bz,eq,mul_sum,mul_sum]
  exact sum_congr rfl (fun i _ => by rw [g,mul_comm])

end Tag
end Outcome

namespace Outcome
namespace Tag
open Pole Adjustment
variable {n m : ℕ} {G : Graph (Fin n)} {t b d : Fin n}
    {A B V S I X Y Z : Finset (Fin n)}

theorem onOneSide {P : Fin n → Prop}
    (h : ∀ i ∈ X, P i)
    (cl : ∀ c ∈ ancestors G (X ∪ Z), ∀ i ∈ insert c (G c), i ∉ Z →
      ∀ j ∈ insert c (G c), j ∉ Z → (P i ↔ P j))
    (u : d ∈ ancestors G (X ∪ Z)) (v : d ∉ ancestors G (Y ∪ Z)) : P d ∧ d ∉ Z := by
  obtain ⟨i,hi,r⟩ := anc_iff_reaches.mp u
  induction r using Relation.ReflTransGen.head_induction_on with
  | refl =>
    have nz : i ∉ Z := fun e => v (ancSelf _ _ (mem_union_right _ e))
    exact ⟨h _ ((mem_union.mp hi).resolve_right nz),nz⟩
  | @head j c e r ih =>
    obtain ⟨p,nc⟩ := ih (anc_iff_reaches.mpr ⟨_,hi,r⟩) (fun g => v (paClosed _ _ g e))
    have nj : j ∉ Z := fun f => v (ancSelf _ _ (mem_union_right _ f))
    exact ⟨(cl c (anc_iff_reaches.mpr ⟨_,hi,r⟩) _ (mem_insert_of_mem e) nj _
      (mem_insert_self _ _) nc).mpr p,nj⟩

theorem safeExtend (a : Safe G d X Z) (b : Safe G d Y Z) : Safe G d X (Y ∪ Z) := by
  obtain ⟨P,px,pc,pd⟩ := a
  obtain ⟨Q,qy,qc,qd⟩ := b
  let L := ancestors G (X ∪ Z)
  let K := ancestors G (Y ∪ Z)
  let R (i) := (i ∈ L ∧ P i) ∨ (i ∈ K ∧ Q i)
  have parts (c) (hc : c ∈ ancestors G (X ∪ (Y ∪ Z))) : c ∈ L ∨ c ∈ K := by
    obtain ⟨i,hi,r⟩ := anc_iff_reaches.mp hc
    rcases mem_union.mp hi with hi|hi
    · exact .inl (anc_iff_reaches.mpr ⟨_,mem_union_left _ hi,r⟩)
    exact .inr (anc_iff_reaches.mpr ⟨_,hi,r⟩)
  refine ⟨R,fun i hi => .inl ⟨ancSelf _ _ (mem_union_left _ hi),px _ hi⟩,?_,?_⟩
  · intro c hc i hi ni j hj nj
    have f (i) (hi : i ∈ insert c (G c)) (ni : i ∉ Y ∪ Z)
        (j) (hj : j ∈ insert c (G c)) (nj : j ∉ Y ∪ Z) (pi : R i) : R j := by
      have iz := fun e => ni (mem_union_right _ e)
      have jz := fun e => nj (mem_union_right _ e)
      have lp (l : c ∈ L) (p : P i) : R j := .inl ⟨insert_subset l (paClosed _ _ l) hj,
        (pc c l i hi iz j hj jz).mp p⟩
      have kq (k : c ∈ K) (q : Q i) : R j := .inr ⟨insert_subset k (paClosed _ _ k) hj,
        (qc c k i hi iz j hj jz).mp q⟩
      by_cases l : c ∈ L
      · by_cases k : c ∈ K
        · exact pi.elim (fun p => lp l p.2) (fun q => kq k q.2)
        obtain ⟨p,n⟩ := onOneSide px pc l k
        exact lp l ((pc _ l _ (mem_insert_self _ _) n _ hi iz).mp p)
      have k := (parts _ hc).resolve_left l
      obtain ⟨q,n⟩ := onOneSide qy qc k l
      exact kq k ((qc _ k _ (mem_insert_self _ _) n _ hi iz).mp q)
    exact ⟨f _ hi ni _ hj nj,f _ hj nj _ hi ni⟩
  intro hd i hi ni r
  have n := fun e => ni (mem_union_right _ e)
  rcases r with ⟨_,p⟩|⟨_,q⟩
  · by_cases l : d ∈ L
    · exact pd l _ hi n p
    have k := (parts _ hd).resolve_left l
    obtain ⟨q,v⟩ := onOneSide qy qc k l
    exact qd k d (mem_insert_self _ _) v q
  by_cases k : d ∈ K
  · exact qd k _ hi n q
  have l := (parts _ hd).resolve_right k
  obtain ⟨p,v⟩ := onOneSide px pc l k
  exact pd l d (mem_insert_self _ _) v p

theorem child (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (hb : b ∈ B) (st : Stable3 G B A t b) (nt : ¬ Reaches G b t)
    (td : t ∈ G d) (dv : d ∈ ancestors G (insert t A))
    (db : ¬ Safe G d B (insert t A)) :
    Safe G d {b} (insert t (B \ {b})) ∧
    ∀ i ∈ A, Sees G (insert t A) d i → DSep G {i} {b} (insert t (B \ {b})) := by
  classical
  let V := insert t A
  let I := A.filter fun i => ¬ Sees G V d i
  let H := A \ I
  have ia : I ⊆ A := filter_subset _ _
  have iv : I ⊆ V := ia.trans (subset_insert _ _)
  have eq : V \ I = insert t H := by ext; simp [V,H]; grind
  have sf := blind iv (d := d) (fun i hi => (mem_filter.mp hi).2)
  rw [eq] at sf
  have he : I ∪ insert t H = V := by rw [← eq,union_sdiff_of_subset iv]
  have fresh : ¬ Safe G d B (insert t H) := by
    intro h; have r := safeExtend h sf; rw [he] at r; exact db r
  have inv : Invariant G d t b H B := by
    intro k M N tw x u e
    have v := invariant hg ta tb ab hb st nt td k M N tw x u e
    rwa [mixDrop hg ab ia ta sf M N tw,mixDrop hg ab ia ta sf M N tw] at v
  have rd (i) (hi : i ∈ insert t H) : Sees G (insert t H) d i := by
    rw [← eq] at hi ⊢
    obtain ⟨v,n⟩ := mem_sdiff.mp hi
    have g : Sees G V d i := by
      rcases mem_insert.mp v with rfl|v
      · exact familySees dv (mem_insert_self _ _) (mem_insert_of_mem td)
      exact by_contra fun h => n (mem_filter.mpr ⟨v,h⟩)
    intro bad
    apply g
    let Z := (V \ I) \ {i}
    have sj : {i} ∪ Z = insert t H := by
      unfold Z; rw [singleton_union,← erase_eq,insert_erase (mem_sdiff.mpr ⟨v,n⟩),eq]
    have joint : Safe G d (I ∪ {i}) Z := by
      apply condSafe
      intro M N tw w
      rw [condChain M,condChain N,sj,safeCond hg bad M N tw,safeCond hg sf M N tw]
    obtain ⟨P,pi,cl,neg⟩ := joint
    have jv : (I ∪ {i}) ∪ Z = V := by rw [union_assoc,sj,he]
    rw [jv] at cl neg
    have sub : Z ⊆ V.erase i := by unfold Z; rw [erase_eq]; exact sdiff_subset_sdiff sdiff_subset Subset.rfl
    refine ⟨P,fun _ h => pi _ (mem_union_right _ h),?_,?_⟩ <;>
      rw [singleton_union,← erase_eq,insert_erase v]
    · exact fun c hc j hj nj k hk nk => cl c hc _ hj (fun h => nj (sub h)) _ hk (fun h => nk (sub h))
    exact fun hd j hj nj => neg hd _ hj (fun h => nj (sub h))
  have th : t ∉ H := fun h => ta (mem_sdiff.mp h).1
  have dis : Disjoint H B := ab.mono_left sdiff_subset
  refine ⟨activeSafe th tb dis hb inv rd fresh,?_⟩
  exact fun i hi s => sep_subset (activeSep hg th tb dis hb inv rd fresh)
    (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hi,fun h => (mem_filter.mp h).2 s⟩)) Subset.rfl

end Tag
end Outcome

namespace Outcome
section Contact
open Pole Adjustment
variable {n : ℕ} {G : Graph (Fin n)} {t y a b c d i k : Fin n}
    {A B V S : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

theorem safeIncoming (hg : Acyclic G) (ta : t ∉ A) (ab : Disjoint A B)
    (e : DSep (under G {t}) {t} B A) : Safe G t B (insert t A) := by
  obtain ⟨P,pt,pb,cl⟩ := baseSide ta ab e
  refine ⟨fun i => ¬ P i,pb,?_,?_⟩
  · rw [union_insert,union_comm B]
    intro c hc i hi ni j hj nj
    simp only [mem_insert,not_or] at ni nj
    exact not_congr (cl c hc _ hi _ hj ni.2 nj.2 (.inr ⟨ni.1,nj.1⟩))
  intro _ i hi ni
  by_cases self : t ∈ G t
  · exact (mem_parent_no_reverse hg self .refl).elim
  exact not_not.mpr ((cl t (ancSelf _ _ (mem_insert_self _ _)) _ (mem_insert_self _ _)
    _ hi ta (fun h => ni (mem_insert_of_mem h)) (.inl self)).mp pt)

theorem shareActive (_hd : d ∈ ancestors G V) (hc : c ∈ ancestors G V)
    (kd : k ∈ insert d (G d)) (kc : k ∈ insert c (G c)) (kv : k ∉ V)
    (h : ¬ Safe G d B V) : ¬ Safe G c B V := by
  rintro ⟨P,pb,cl,neg⟩
  have sub : ancestors G V ⊆ ancestors G (B ∪ V) :=
    ancMon (fun _ h => ancSelf _ _ (mem_union_right _ h))
  apply h
  exact ⟨P,pb,cl,fun e j hj nj f => neg (sub hc) k kc kv ((cl d e _ hj nj _ kd kv).mp f)⟩

theorem locate (ht : t ∈ V) (ha : a ∈ V) (hd : d ∈ ancestors G V)
    (dt : Sees G V d t) (da : Sees G V d a) (db : ¬ Safe G d B V) :
    ∃ c ∈ ancestors G V, t ∈ insert c (G c) ∧ Sees G V c a ∧ ¬ Safe G c B V := by
  by_contra bad
  let H (c) := Sees G V c a ∧ ¬ Safe G c B V
  let P (j) := ∃ c ∈ ancestors G V, j ∈ insert c (G c) ∧ H c
  have test (c) (hc : c ∈ ancestors G V) (j) (hj : j ∈ insert c (G c))
      (nj : j ∉ V.erase t) : P j ↔ H c := by
    refine ⟨?_,fun h => ⟨_,hc,hj,h⟩⟩
    rintro ⟨i,hi,ji,g,e⟩
    have ne : j ≠ t := by rintro rfl; exact bad ⟨i,hi,ji,g,e⟩
    have no : j ∉ V := fun h => nj (mem_erase.mpr ⟨ne,h⟩)
    exact ⟨shareSees ha hi hc ji hj no g,shareActive hi hc ji hj no e⟩
  apply dt
  refine ⟨fun i => ¬ P i,?_,?_,?_⟩
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    rintro ⟨c,hc,ic,g,e⟩
    exact bad ⟨c,hc,ic,g,e⟩
  · rw [singleton_union,← erase_eq,insert_erase ht]
    exact fun c hc i hi ni j hj nj => not_congr ((test c hc i hi ni).trans (test c hc j hj nj).symm)
  exact fun _ j hj _ => not_not.mpr ⟨_,hd,hj,da,db⟩

theorem rowControl (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (hb : b ∈ B) (st : Stable3 G B A t b) (nt : ¬ Reaches G b t)
    (td : t ∈ insert d (G d)) (db : ¬ Safe G d B (insert t A)) :
    Safe G d {b} (insert t (B \ {b})) ∧
    (d ∈ ancestors G (insert t A) → ∀ i ∈ A, Sees G (insert t A) d i →
      DSep G {i} {b} (insert t (B \ {b}))) := by
  rcases mem_insert.mp td with rfl|td
  · constructor
    · apply safeIncoming hg (fun h => tb (mem_sdiff.mp h).1) (by simp)
      rcases stable_incoming hg ta tb ab hb st with h|h|h
      · exact stableIndep (acyclic_subgraph hg (sub_under _ _)) ta tb ab hb
          (anti3 st (sub_under _ _)) (fun k => nt (reaches_sub (sub_under _ _) k)) h
      · exact (db (safeIncoming hg ta ab h)).elim
      exact h
    intro hd i hi si
    exact (cutTogether hg ta tb ab hb Subset.rfl Subset.rfl (stableBalance hb st)
      (mem_insert_self _ _) hi (familySees hd (mem_insert_self _ _) (mem_insert_self _ _)) si db rfl).1
  by_cases dv : d ∈ ancestors G (insert t A)
  · obtain ⟨s,f⟩ := Tag.child hg ta tb ab hb st nt td dv db
    exact ⟨s,fun _ => f⟩
  exact ⟨outerSafe hg ta tb ab hb st nt td dv,fun h => (dv h).elim⟩

theorem touchSep (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (hb : b ∈ B) (st : Stable3 G B A t b) (nt : ¬ Reaches G b t)
    (ha : a ∈ A) (h : Touch G A B t a) :
    DSep G {a} {b} (insert t (B \ {b})) := by
  obtain ⟨d,hd,dt,da,db⟩ := h
  obtain ⟨c,hc,tc,ca,cb⟩ := locate (mem_insert_self _ _) (mem_insert_of_mem ha) hd dt da db
  exact (rowControl hg ta tb ab hb st nt tc cb).2 hc a ha ca

end Contact
end Outcome

/- The separations give a part S of A, specified by the predicate Q.
First remove maximal variables outside the ancestors of T and A. For
variables inside that ancestor set, a family connecting them to T
must be separated from S. This completes the emptying witness. -/

namespace Outcome
namespace Partition
open Pole Adjustment
variable {n : ℕ} {G : Graph (Fin n)} {t y a b c d i k : Fin n}
    {A B V S : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {P Q : Fin n → Prop}

def Side (G : Graph (Fin n)) (t b : Fin n) (A B : Finset (Fin n)) (Q : Fin n → Prop) :=
  Q b ∧ (∀ c ∈ ancestors G (insert t (A ∪ B)), ∀ i ∈ insert c (G c), i ∉ insert t (B \ {b}) →
    ∀ j ∈ insert c (G c), j ∉ insert t (B \ {b}) → (Q i ↔ Q j)) ∧
  (∀ c ∈ ancestors G (insert t (A ∪ B)), t ∈ insert c (G c) → ¬ Safe G c B (insert t A) →
    ∀ i ∈ insert c (G c), i ∉ insert t (B \ {b}) → ¬ Q i) ∧
  ∀ i ∈ A, Touch G A B t i → ¬ Q i

theorem side (hg : Acyclic G) (hr : Binding R t y) (red : Terminal G R)
    (hb : b ∈ R 3) (st : Stable3 G (R 3) (R 2) t b) (nt : ¬ Reaches G b t) :
    ∃ Q, Side G t b (R 2) (R 3) Q := by
  classical
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  let A := R 2
  let B := R 3
  let Z := insert t (B \ {b})
  let X := A.filter (Touch G A B t)
  let L := ancestors G (insert t (A ∪ B))
  let K := ancestors G ({b} ∪ Z)
  have bz : b ∉ Z := by simp [Z,ne_of_mem_of_not_mem hb tb]
  have xa : X ⊆ A := filter_subset _ _
  have nx (i) (hi : i ∈ X) : i ∉ Z := by
    have m := xa hi
    have ib : i ∉ B := disjoint_left.mp ab m
    simp [Z,ne_of_mem_of_not_mem m ta,ib]
  have cover (i) (hi : i ∈ A) (h : Touch G A B t i) : i ∈ X := mem_filter.mpr ⟨hi,h⟩
  have inc := tipGeneral hg ta ab (fun _ h => needs_A hr red h) cover
  have sep : DSep G {b} X Z := by
    apply sepOne hg
    intro j hj i hi
    obtain rfl := mem_singleton.mp hj
    exact (touchSep hg ta tb ab hb st nt (xa hi) (mem_filter.mp hi).2).symm
  have eq : {b} ∪ X ∪ Z = insert t X ∪ B := by
    unfold Z; ext i; simp; grind
  obtain ⟨F,fb,fx,cl⟩ := ofSep sep
  rw [eq] at cl
  have sub : L ⊆ ancestors G (insert t X ∪ B) := by
    exact ancMon (insert_subset (ancSelf _ _ (by simp))
      (union_subset inc (fun _ h => ancSelf _ _ (mem_union_right _ h))))
  have fk : ∀ c ∈ ancestors G (insert t X ∪ B), c ∈ ancestors G (insert t X ∪ B) ∧ (c ∉ K → ¬ F c) := by
    apply back_prop
    · intro c hc; refine ⟨ancSelf _ _ hc,?_⟩; intro no
      have x : c ∈ X := by
        by_contra e
        apply no
        apply ancSelf
        rw [← eq] at hc
        simp at hc ⊢; tauto
      exact fx c x (nx c x)
    rintro c ⟨hc,ih⟩ j hj; refine ⟨paClosed _ _ hc hj,?_⟩; intro nj f
    have nc : c ∉ K := fun h => nj (paClosed _ _ h hj)
    have nz (i) (h : i ∉ K) : i ∉ Z := fun e => h (ancSelf _ _ (mem_union_right _ e))
    exact ih nc ((cl c hc _ (mem_insert_of_mem hj) _ (mem_insert_self _ _) (nz _ nj) (nz _ nc)).mp f)
  let H (P : Fin n → Prop) := P b ∧
    ∀ c ∈ K, ∀ i ∈ insert c (G c), i ∉ Z → ∀ j ∈ insert c (G c), j ∉ Z → (P i ↔ P j)
  let Q (i) := F i ∧ ∀ P, H P → P i
  have old (c) (hc : c ∈ L) (i) (hi : i ∈ insert c (G c)) (ni : i ∉ Z) (f : F i) : c ∈ K := by
    by_contra e
    have cz : c ∉ Z := fun h => e (ancSelf _ _ (mem_union_right _ h))
    exact (fk _ (sub hc)).2 e ((cl _ (sub hc) _ hi _ (mem_insert_self _ _) ni cz).mp f)
  refine ⟨Q,⟨fb b (mem_singleton_self _) bz,fun P h => h.1⟩,?_,?_,?_⟩
  · intro c hc i hi ni j hj nj
    have f := cl c (sub hc) i hi j hj ni nj
    exact ⟨fun h => ⟨f.mp h.1,fun P hp =>
      (hp.2 c (old _ hc i hi ni h.1) _ hi ni _ hj nj).mp (h.2 P hp)⟩,
      fun h => ⟨f.mpr h.1,fun P hp =>
      (hp.2 c (old _ hc j hj nj h.1) _ hi ni _ hj nj).mpr (h.2 P hp)⟩⟩
  · intro c hc tc bad i hi ni h
    obtain ⟨P,ph,pc,pd⟩ := (rowControl hg ta tb ab hb st nt tc bad).1
    exact pd (old c hc i hi ni h.1) i hi ni (h.2 _ ⟨ph _ (mem_singleton_self _),pc⟩)
  exact fun i hi hit h => fx _ (cover _ hi hit) (nx _ (cover _ hi hit)) h.1

def Live (G : Graph (Fin n)) (t : Fin n) (A B : Finset (Fin n)) (P : Fin n → Prop) :=
  (∀ i ∈ B, P i) ∧
  (∀ c ∈ ancestors G (insert t (A ∪ B)), ∀ i ∈ insert c (G c), i ∉ insert t A →
    ∀ j ∈ insert c (G c), j ∉ insert t A → (P i ↔ P j)) ∧
  ∀ c ∈ ancestors G (insert t (A ∪ B)), ∀ i ∈ insert c (G c), i ∉ insert t A →
      P i → ¬ Safe G c B (insert t A)

theorem live (G : Graph (Fin n)) (t : Fin n) (A B : Finset (Fin n)) :
    ∃ P, Live G t A B P := by
  let H (P : Fin n → Prop) := (∀ i ∈ B, P i) ∧
    ∀ c ∈ ancestors G (B ∪ insert t A), ∀ i ∈ insert c (G c), i ∉ insert t A →
      ∀ j ∈ insert c (G c), j ∉ insert t A → (P i ↔ P j)
  refine ⟨fun i => ∀ P, H P → P i,fun i hi _ h => h.1 _ hi,?_,?_⟩
  · rw [← union_comm B A,← union_insert]
    exact fun c hc i hi ni j hj nj =>
      ⟨fun h P p => (p.2 _ hc _ hi ni _ hj nj).mp (h P p),
        fun h P p => (p.2 _ hc _ hi ni _ hj nj).mpr (h P p)⟩
  rw [← union_comm B A,← union_insert]
  rintro c hc i hi ni h ⟨P,pb,pc,pd⟩
  exact pd hc i hi ni (h P ⟨pb,pc⟩)

def Both (t : Fin n) (A : Finset (Fin n)) (P Q : Fin n → Prop) (i : Fin n) : Prop :=
  i ≠ t ∧ i ∉ A ∧ P i ∧ Q i

theorem together (p : Live G t A B P) (q : Side G t b A B Q)
    {c i j} (hc : c ∈ ancestors G (insert t (A ∪ B))) (hi : i ∈ insert c (G c)) (ni : i ∉ B \ {b})
    (hj : j ∈ insert c (G c)) (nj : j ∉ B \ {b}) (ja : j ∈ A → ¬ Q j)
    (h : Both t A P Q i) : Both t A P Q j := by
  have iv : i ∉ insert t (B \ {b}) := by simp only [mem_insert]; exact not_or.mpr ⟨h.1,ni⟩
  have ia : i ∉ insert t A := by simp only [mem_insert]; exact not_or.mpr ⟨h.1,h.2.1⟩
  have jt : j ≠ t := by
    rintro rfl
    exact q.2.2.1 _ hc hj (p.2.2 c hc i hi ia h.2.2.1) _ hi iv h.2.2.2
  have jq := (q.2.1 _ hc _ hi iv _ hj (by simp only [mem_insert]; exact not_or.mpr ⟨jt,nj⟩)).mp h.2.2.2
  have n : j ∉ A := fun e => ja e jq
  exact ⟨jt,n,(p.2.1 _ hc _ hi ia _ hj (by simp [jt,n])).mp h.2.2.1,jq⟩

theorem splitSep (_ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B) (hb : b ∈ B)
    (p : Live G t A B P) (q : Side G t b A B Q)
    (sa : S ⊆ A) (sq : ∀ i ∈ A, i ∈ S ↔ Q i) :
    DSep G {b} ((A \ S) ∪ {t}) ((B \ {b}) ∪ S) ∧
      DSep G S (A \ S) ((B \ {b}) ∪ {t}) := by
  constructor
  · apply sep_coloring (Both t A P Q)
    · intro i hi; obtain rfl := mem_singleton.mp hi
      exact ⟨ne_of_mem_of_not_mem hb tb,disjoint_right.mp ab hb,p.1 _ hb,q.1⟩
    · intro i hi h
      rcases mem_union.mp hi with hi|hi
      · exact h.2.1 (mem_sdiff.mp hi).1
      exact h.1 (mem_singleton.mp hi)
    intro c hc i hi ni j hj nj
    have hc' : c ∈ ancestors G (insert t (A ∪ B)) := by
      apply ancMon _ hc
      apply Subset.trans _ (ancSelf _ _)
      intro x hx
      simp at hx ⊢
      grind
    have f (k) (h : k ∉ (B \ {b}) ∪ S) :
        k ∉ B \ {b} ∧ (k ∈ A → ¬ Q k) :=
      ⟨fun k' => h (mem_union_left _ k'),fun a r => h (mem_union_right _ ((sq _ a).mpr r))⟩
    exact ⟨together p q hc' hi (f _ ni).1 hj (f _ nj).1 (f _ nj).2,
      together p q hc' hj (f _ nj).1 hi (f _ ni).1 (f _ ni).2⟩
  apply sep_coloring Q
  · exact fun i hi => (sq _ (sa hi)).mp hi
  · exact fun i hi h => (mem_sdiff.mp hi).2 ((sq _ (mem_sdiff.mp hi).1).mpr h)
  intro c hc i hi ni j hj nj
  rw [union_comm S,sdiff_union_of_subset sa,union_comm (B \ {b}),singleton_union] at hc
  rw [union_comm (B \ {b}),singleton_union] at ni nj
  apply q.2.1 c _ _ hi ni _ hj nj
  apply ancMon _ hc
  apply Subset.trans _ (ancSelf _ _)
  intro x hx; simp at hx ⊢; grind

variable {C' : Finset (Fin n)} {e : Fin n}
theorem leafRule (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B) (p : Live G t A B P) (q : Side G t b A B Q)
    (sa : S ⊆ A) (sq : ∀ i ∈ A, i ∈ S ↔ Q i) (cb : C' ⊆ B \ {b})
    (he : e ∈ C')
    (bound : ∀ i ∈ ancestors G (insert t (A ∪ C')), i ∈ B \ {b} → i ∈ C')
    (tip : ∀ c ∈ ancestors G (insert t (A ∪ C')), e ∉ G c) :
    DSep G {e} {t} (A ∪ (C' \ {e})) ∨
      DSep G {e} S ((A \ S) ∪ ((C' \ {e}) ∪ {t})) := by
  let L := ancestors G (insert t (A ∪ C'))
  have big : L ⊆ ancestors G (insert t (A ∪ B)) :=
    ancMon ((insert_subset_insert _ (union_subset_union Subset.rfl (cb.trans sdiff_subset))).trans (ancSelf _ _))
  have eq (c) (hc : c ∈ L) (i) (hi : i ∈ insert c (G c)) (ni : i ∉ C' \ {e}) :
      (i = e ∧ c = e) ∨ (i ≠ e ∧ i ∉ B \ {b}) := by
    by_cases f : i = e
    · subst i
      exact .inl ⟨rfl,((mem_insert.mp hi).resolve_right (tip _ hc)).symm⟩
    have il : i ∈ L := (mem_insert.mp hi).elim (fun h => h.symm ▸ hc)
      (fun k => ancestors_parent_closed _ _ hc k)
    exact .inr ⟨f,fun h => ni (mem_sdiff.mpr ⟨bound _ il h,by simp [f]⟩)⟩
  by_cases hit : ∃ k ∈ insert e (G e), k ∉ insert t (B \ {b}) ∧ Q k
  · left
    obtain ⟨k,hk,nk,qk⟩ := hit
    apply sep_coloring (fun i => i = e ∨ Both t A P Q i)
    · exact fun _ h => .inl (mem_singleton.mp h)
    · intro i hi; obtain rfl := mem_singleton.mp hi
      exact fun f => f.elim (ne_of_mem_of_not_mem ((mem_sdiff.mp (cb he)).1) tb).symm
        (fun g => g.1 rfl)
    intro c hc i hi ni j hj nj
    have l : c ∈ L := by
      apply ancMon _ hc
      apply Subset.trans _ (ancSelf _ _)
      intro x hx; simp at hx ⊢; grind
    have step (i) (hi : i ∈ insert c (G c)) (ni : i ∉ A ∪ (C' \ {e}))
        (j) (hj : j ∈ insert c (G c)) (nj : j ∉ A ∪ (C' \ {e}))
        (u : i = e ∨ Both t A P Q i) : j = e ∨ Both t A P Q j := by
      obtain ⟨ia,ic⟩ := not_or.mp (mt mem_union.mpr ni)
      obtain ⟨ja,jc⟩ := not_or.mp (mt mem_union.mpr nj)
      rcases eq _ l j hj jc with v|⟨_,jb⟩
      · exact .inl v.1
      right
      rcases eq _ l i hi ic with ⟨ie,ce⟩|⟨ne,ib⟩
      · subst c
        have eb := (mem_sdiff.mp (cb he)).1
        have ea := disjoint_right.mp ab eb
        have et := ne_of_mem_of_not_mem eb tb
        have ev : e ∉ insert t A := by simp [ea,et]
        have jt : j ≠ t := by
          rintro rfl
          exact q.2.2.1 _ (big l) hj (p.2.2 _ (big l) _ (mem_insert_self _ _) ev (p.1 _ eb)) _ hk nk qk
        have jq := (q.2.1 _ (big l) _ hk nk _ hj (by simp only [mem_insert]; exact not_or.mpr ⟨jt,jb⟩)).mp qk
        exact ⟨jt,ja,(p.2.1 _ (big l) _ (mem_insert_self _ _) ev _ hj (by simp [jt,ja])).mp (p.1 _ eb),jq⟩
      exact together p q (big l) hi ib hj jb (fun a => (ja a).elim) (u.resolve_left ne)
    exact ⟨step _ hi ni _ hj nj,step _ hj nj _ hi ni⟩
  right
  apply sep_coloring (fun i => i = e ∨ ¬ Q i)
  · exact fun _ h => .inl (mem_singleton.mp h)
  · intro i hi
    exact fun f => f.elim (ne_of_mem_of_not_mem hi (fun h => disjoint_left.mp ab (sa h)
      (mem_sdiff.mp (cb he)).1)) (fun g => g ((sq _ (sa hi)).mp hi))
  intro c hc i hi ni j hj nj
  have l : c ∈ L := by
    apply ancMon _ hc
    apply Subset.trans _ (ancSelf _ _)
    intro x hx; simp at hx ⊢; grind
  have step (i) (hi : i ∈ insert c (G c)) (ni : i ∉ (A \ S) ∪ ((C' \ {e}) ∪ {t}))
      (j) (hj : j ∈ insert c (G c)) (nj : j ∉ (A \ S) ∪ ((C' \ {e}) ∪ {t}))
      (u : i = e ∨ ¬ Q i) : j = e ∨ ¬ Q j := by
    simp only [mem_union,mem_singleton,not_or] at ni nj
    rcases eq _ l j hj nj.2.1 with v|⟨_,jb⟩
    · exact .inl v.1
    have jn : j ∉ insert t (B \ {b}) := by simp only [mem_insert]; exact not_or.mpr ⟨nj.2.2,jb⟩
    right
    rcases eq _ l i hi ni.2.1 with ⟨ie,ce⟩|⟨ne,ib⟩
    · subst c; exact fun h => hit ⟨j,hj,jn,h⟩
    exact fun h => u.resolve_left ne ((q.2.1 _ (big l) _ hi
      (by simp only [mem_insert]; exact not_or.mpr ⟨ni.2.2,ib⟩) _ hj jn).mpr h)
  exact ⟨step _ hi ni _ hj nj,step _ hj nj _ hi ni⟩

end Partition
end Outcome

namespace Outcome
namespace Partition
open Pole Adjustment
variable {n : ℕ} {G : Graph (Fin n)} {t y a b c d i k e : Fin n}
    {A B V S W Z : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {P Q : Fin n → Prop}

theorem hitFamily (et : e ≠ t) (h : ¬ DSep G {e} {t} W) :
    ∃ c ∈ ancestors G ({e} ∪ insert t W), t ∈ insert c (G c) ∧ ¬ Safe G c {e} (insert t W) := by
  by_contra bad
  let Z := insert t W
  let L := ancestors G ({e} ∪ Z)
  let H (P : Fin n → Prop) := (∀ j ∈ ({e} : Finset _), P j) ∧
    ∀ c ∈ L, ∀ i ∈ insert c (G c), i ∉ Z →
      ∀ j ∈ insert c (G c), j ∉ Z → (P i ↔ P j)
  let F (i) := i ≠ t ∧ ∀ P, H P → P i
  apply h
  apply sep_coloring F
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact ⟨et,fun _ p => p.1 _ (mem_singleton_self _)⟩
  · exact fun _ hi u => u.1 (mem_singleton.mp hi)
  rw [union_assoc,singleton_union]
  intro c hc i hi ni j hj nj
  have step (i) (hi : i ∈ insert c (G c)) (ni : i ∉ W)
      (j) (hj : j ∈ insert c (G c)) (nj : j ∉ W) (f : F i) : F j := by
    have iz : i ∉ Z := by simp [Z,f.1,ni]
    have jt : j ≠ t := by
      rintro rfl
      apply bad
      refine ⟨c,hc,hj,?_⟩
      rintro ⟨P,pe,cl,g⟩
      exact g hc i hi iz (f.2 P ⟨pe,cl⟩)
    exact ⟨jt,fun P p => (p.2 _ hc i hi iz j hj (by simp [Z,jt,nj])).mp (f.2 P p)⟩
  exact ⟨step _ hi ni _ hj nj,step _ hj nj _ hi ni⟩

theorem coreRule (tb : t ∉ B) (q : Side G t b A B Q)
    (sa : S ⊆ A) (sq : ∀ i ∈ A, i ∈ S ↔ Q i)
    (cb : W ⊆ B \ {b}) (he : e ∈ W) (anc : W ⊆ ancestors G (insert t A)) :
    DSep G {e} {t} (A ∪ (W \ {e})) ∨
      DSep G {e} S ((A \ S) ∪ ((W \ {e}) ∪ {t})) := by
  let V := insert t A
  let Z := insert t (A ∪ (W \ {e}))
  have eb := (mem_sdiff.mp (cb he)).1
  by_cases h : DSep G {e} {t} (A ∪ (W \ {e}))
  · exact .inl h
  right
  obtain ⟨c,hc,tc,bad⟩ := hitFamily (ne_of_mem_of_not_mem eb tb) h
  have vz : V ⊆ Z := insert_subset_insert _ subset_union_left
  have sub : ancestors G ({e} ∪ Z) ⊆ ancestors G V :=
    ancMon (union_subset (singleton_subset_iff.mpr (anc he))
      (insert_subset (ancSelf _ _ (mem_insert_self _ _))
        (union_subset ((subset_insert _ _).trans (ancSelf _ _)) (sdiff_subset.trans anc))))
  have cv := sub hc
  have act : ¬ Safe G c B V := by
    rintro ⟨P,pb,cl,neg⟩
    have big : ancestors G V ⊆ ancestors G (B ∪ V) := ancMon (subset_union_right.trans (ancSelf _ _))
    apply bad
    refine ⟨P,by simpa using pb _ eb,?_,?_⟩
    · exact fun j hj i hi ni k hk nk =>
        cl _ (big (sub hj)) i hi (fun g => ni (vz g)) k hk (fun g => nk (vz g))
    exact fun _ i hi ni => neg (big cv) _ hi (fun g => ni (vz g))
  have sv := sa.trans (subset_insert t A)
  have blindS : Safe G c S (V \ S) := by
    apply blind sv
    intro i hi see
    exact q.2.2.2 i (sa hi) ⟨c,cv,familySees cv (mem_insert_self _ _) tc,see,act⟩
      ((sq _ (sa hi)).mp hi)
  obtain ⟨P,ps,cl,neg⟩ := blindS
  rw [union_sdiff_of_subset sv] at cl neg
  have pe : ¬ P e := by
    intro u
    apply bad
    refine ⟨P,by simpa using u,?_,?_⟩
    · exact fun j hj i hi ni k hk nk => cl _ (sub hj) i hi
        (fun g => ni (vz (mem_sdiff.mp g).1)) k hk (fun g => nk (vz (mem_sdiff.mp g).1))
    exact fun _ i hi ni => neg cv _ hi (fun g => ni (vz (mem_sdiff.mp g).1))
  apply DSep.symm
  apply sep_coloring P ps (by simpa using pe)
  intro j hj i hi ni k hk nk
  have jv : j ∈ ancestors G V := by
    apply sub
    apply ancMon _ hj
    refine Subset.trans ?_ (ancSelf _ _)
    intro w hw; simp [Z] at hw ⊢; grind
  exact cl j jv i hi (by unfold V; simp at ni ⊢; grind)
    k hk (by unfold V; simp at nk ⊢; grind)

theorem coreEmpty (tb : t ∉ B) (q : Side G t b A B Q)
    (sa : S ⊆ A) (sq : ∀ i ∈ A, i ∈ S ↔ Q i)
    {U : Fin 6 → Finset (Fin n)} (ut : U 0 = {t}) (ua : U 2 = A \ S) (us : U 5 = S)
    (cb : U 3 ⊆ B \ {b}) (anc : U 3 ⊆ ancestors G (insert t A)) :
    Emptied emptyRule 1 n G U := by
  induction hm : (U 3).card using Nat.strong_induction_on generalizing U with
  | ind m ih =>
    rcases (U 3).eq_empty_or_nonempty with h|⟨e,he⟩
    · exact .done _ h
    refine Emptied.step U e he ?_ ?_
    · simp only [emptyRule,Crit.HoldsSets,Mut.graphSets,roleUnion,List.toFinset_cons,List.toFinset_nil,
        biUnion_insert,biUnion_empty,union_empty,bar_empty,under_empty]
      change DSep G {e} (U 0) (U 2 ∪ ((U 3 \ {e}) ∪ U 5)) ∨
        DSep G {e} (U 5) (U 2 ∪ ((U 3 \ {e}) ∪ U 0))
      rw [ut,ua,us,union_comm (U 3 \ {e}) S,← union_assoc,sdiff_union_of_subset sa]
      exact coreRule tb q sa sq cb he anc
    refine ih (U 3 \ {e}).card ?_ (U := remove U 1 e) ut ua us (sdiff_subset.trans cb)
      (sdiff_subset.trans anc) rfl
    rw [← erase_eq,← hm]; exact card_erase_lt_of_mem he

end Partition
end Outcome

namespace Outcome
namespace Partition
open Pole Adjustment
variable {n : ℕ} {G : Graph (Fin n)} {t y a b d e : Fin n}
    {A B S C' : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {P Q : Fin n → Prop}

/-- Remove maximal variables outside the ancestors of T and A.
Once only ancestors remain, apply the two alternatives of coreRule. -/
theorem peel (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (p : Live G t A B P) (q : Side G t b A B Q)
    (sa : S ⊆ A) (sq : ∀ i ∈ A, i ∈ S ↔ Q i)
    {U : Fin 6 → Finset (Fin n)} (ut : U 0 = {t}) (ua : U 2 = A \ S) (us : U 5 = S)
    (cb : U 3 ⊆ B \ {b})
    (bound : ∀ i ∈ ancestors G (insert t (A ∪ U 3)), i ∈ B \ {b} → i ∈ U 3) :
    Emptied emptyRule 1 n G U := by
  classical
  induction hm : (U 3).card using Nat.strong_induction_on generalizing U with
  | ind m ih =>
    rcases (U 3).eq_empty_or_nonempty with h|ne
    · exact .done _ h
    have step (v) (hv : v ∈ U 3)
        (e : DSep G {v} {t} (A ∪ (U 3 \ {v})) ∨
          DSep G {v} S ((A \ S) ∪ ((U 3 \ {v}) ∪ {t})))
        (next : Emptied emptyRule 1 n G (remove U 1 v)) :
        Emptied emptyRule 1 n G U := by
      refine Emptied.step U v hv ?_ next
      simp only [emptyRule,Crit.HoldsSets,Mut.graphSets,roleUnion,List.toFinset_cons,List.toFinset_nil,
        biUnion_insert,biUnion_empty,union_empty,bar_empty,under_empty]
      change DSep G {v} (U 0) (U 2 ∪ ((U 3 \ {v}) ∪ U 5)) ∨
        DSep G {v} (U 5) (U 2 ∪ ((U 3 \ {v}) ∪ U 0))
      rw [ut,ua,us,union_comm (U 3 \ {v}) S,← union_assoc,sdiff_union_of_subset sa]
      exact e
    let V := insert t A
    by_cases all : U 3 ⊆ ancestors G V
    · exact coreEmpty tb q sa sq ut ua us cb all
    obtain ⟨v,hv,nv⟩ := not_subset.mp all
    obtain ⟨rk,le⟩ := hg
    obtain ⟨w,hw,mx⟩ := (U 3 \ ancestors G V).exists_max_image rk
      ⟨v,mem_sdiff.mpr ⟨hv,nv⟩⟩
    obtain ⟨hw,nw⟩ := mem_sdiff.mp hw
    have tip (c) (hc : c ∈ ancestors G (insert t (A ∪ U 3))) (wc : w ∈ G c) : False := by
      obtain ⟨j,hj,z⟩ := anc_iff_reaches.mp hc
      have cmp := (le _ _ wc).trans_le (rank_le_reaches le z)
      have nj : j ∉ ancestors G V := fun h => nw (ancMon (singleton_subset_iff.mpr h)
        (anc_iff_reaches.mpr ⟨_,mem_singleton_self _,z.head wc⟩))
      have jv : j ∉ V := fun h => nj (ancSelf _ _ h)
      have ju : j ∈ U 3 := by simp [V] at jv hj; tauto
      exact cmp.not_ge (mx _ (mem_sdiff.mpr ⟨ju,nj⟩))
    apply step w hw (leafRule ta tb ab p q sa sq cb hw bound tip)
    refine ih (U 3 \ {w}).card ?_ (U := remove U 1 w) ut ua us
      (Subset.trans sdiff_subset cb) ?_ rfl
    · rw [← erase_eq,← hm]; exact card_erase_lt_of_mem hw
    change ∀ i ∈ ancestors G (insert t (A ∪ (U 3 \ {w}))), i ∈ B \ {b} → i ∈ U 3 \ {w}
    intro i hi ib
    have sub : ancestors G (insert t (A ∪ (U 3 \ {w}))) ⊆ ancestors G (insert t (A ∪ U 3)) :=
      ancMon ((insert_subset_insert _ (union_subset_union Subset.rfl sdiff_subset)).trans (ancSelf _ _))
    refine mem_sdiff.mpr ⟨bound _ (sub hi) ib,?_⟩
    intro eq
    obtain rfl := mem_singleton.mp eq
    obtain ⟨j,hj,hij⟩ := anc_iff_reaches.mp hi
    rcases hij.cases_head with rfl|⟨k,ik,kj⟩
    · have jb := (mem_sdiff.mp (cb hw)).1
      simp [ne_of_mem_of_not_mem jb tb,disjoint_right.mp ab jb] at hj
    exact tip k (sub (anc_iff_reaches.mpr ⟨_,hj,kj⟩)) ik

/-- For a stable coordinate that cannot reach T, the coloring Q
determines the part of A needed for a permitted removal from B. -/
theorem impossible (hg : Acyclic G) (hr : Binding R t y) (red : Terminal G R)
    (hb : b ∈ R 3) (st : Stable3 G (R 3) (R 2) t b) (nt : ¬ Reaches G b t) : False := by
  classical
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  obtain ⟨P,p⟩ := live G t (R 2) (R 3)
  obtain ⟨Q,q⟩ := side hg hr red hb st nt
  let S := (R 2).filter Q
  have sa : S ⊆ R 2 := filter_subset _ _
  have sq : ∀ i ∈ R 2, i ∈ S ↔ Q i := fun i hi => by simp [S,hi]
  apply red 1 b hb
  right
  refine ⟨S,sa,?_,?_⟩
  · simp only [Crit.HoldsSets,Mut.graphSets,roleUnion,List.toFinset_cons,List.toFinset_nil,
      biUnion_insert,biUnion_empty,union_empty,bar_empty,under_empty]
    change DSep G {b} ((R 2 \ S) ∪ R 0) ((R 3 \ {b}) ∪ S) ∧
      DSep G S (R 2 \ S) ((R 3 \ {b}) ∪ R 0)
    rw [hr.treatment]
    exact splitSep ta tb ab hb p q sa sq
  exact peel hg ta tb ab p q sa sq hr.treatment rfl rfl Subset.rfl (fun _ _ h => h)

end Partition

theorem terminal_step {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y : Fin n} (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Terminal G R)
    (ne : (R 3).Nonempty) : W_1.HoldsSets G R ∧ H_1 n G R := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  rcases terminal_cases hg hr hv red ne with good|⟨b,hb,st,back⟩
  · exact good
  have p : Reaches G b t := by_contra (Partition.impossible hg hr red hb st)
  exact ⟨by_contra (fun h => back h (under_anc hg ta tb ab hb st p)),upstream_step hg hr hb st p⟩

end Outcome

theorem necessary : Formula.SetNecessary F H := by
  apply necessary_of_terminal_step
  intro n G hg R t y hr hv red ne
  exact Outcome.terminal_step hg hr hv red ne

end IdTheory.Discovered.Shape25

example : IdTheory.Formula.SetNecessary IdTheory.Discovered.Shape25.F IdTheory.Discovered.Shape25.H :=
  IdTheory.Discovered.Shape25.necessary

example : IdTheory.Formula.SetNecessaryMixed IdTheory.Discovered.Shape25.F IdTheory.Discovered.Shape25.H :=
  IdTheory.Formula.SetNecessary.mixed IdTheory.Discovered.Shape25.necessary

#print axioms IdTheory.Discovered.Shape25.necessary
