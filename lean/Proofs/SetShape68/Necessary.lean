import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetNecessity
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace IdTheory.Discovered.Shape68

open IdTheory Finset

/-- The shape: (sum_{a} P(a) ((sum_{b} P(b | a) P(t | a, y) P(y | b))) / ((sum_{b, y} P(b | a) P(t | a, y) P(y | b)))). -/
def F : Formula (Fin 4) := (.sum {2} (.mul (.prob 2 ∅) (.div (.sum {3} (.mul (.prob 3 {2}) (.mul (.prob 0 {1, 2}) (.prob 1 {3})))) (.sum {1, 3} (.mul (.prob 3 {2}) (.mul (.prob 0 {1, 2}) (.prob 1 {3})))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {A} in G)) ∨ (({A} ⊥ {Y} | {B} in G) ∧ ((¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G[under T])) ∨ (({A} ⊥ {Y} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])))) ∨ (({T} ⊥ {A} | {Y} in G) ∧ (({A} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {B} | {} in G)) ∧ ({T} ⊥ {Y} | {} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [1] [2])) (.or (.and (.dsep ⟨[], []⟩ [2] [1] [3]) (.or (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [0] [1] [2])) (.and (.dsep ⟨[], []⟩ [2] [1] [0]) (.dsep ⟨[], [0]⟩ [0] [1] [])))) (.and (.dsep ⟨[], []⟩ [0] [2] [1]) (.and (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [1] [3] [])) (.dsep ⟨[], [0]⟩ [0] [1] [])))))

/-- When a variable `C` may be removed, from A: (({T} ⊥ {C} | {A, Y} in G) ∧ ({B} ⊥ {C} | {A} in G)); from B: (({Y} ⊥ {C} | {B} in G) ∨ ({A} ⊥ {C} | {B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.and (.dsep ⟨[], []⟩ [0] [4] [2, 1]) (.dsep ⟨[], []⟩ [3] [4] [2])), (.or (.dsep ⟨[], []⟩ [1] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [3]))]

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b, t): ({Y} ⊥ {A} | {B} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [2] [3])

/-- Its criterion: ((({Y} ⊥ {A, B} | {T} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (({Y} ⊥ {B} | {T, A} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({Y} ⊥ {T} | {A} in G[under T])) ∨ (({Y} ⊥ {A} | {T, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {B} in G[under T])) ∨ (({A} ⊥ {B} | {} in G) ∧ ¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {A, B} in G[under T]))). -/
def C_1 : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [2, 3] [0]) (.dsep ⟨[], [0]⟩ [1] [0] [])) (.or (.and (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [1] [0] [2]))) (.or (.and (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [3]))) (.and (.dsep ⟨[], []⟩ [2] [3] []) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3])))))))

/-- Its removals: (({T, B} ⊥ {C} | {A} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({T, A} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0, 3] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_1_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: (¬(T ∈ An(Y) in G) ∧ ¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_1_1 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3))))

/-- Its removals: (({Y} ⊥ {C} | {A, B} in G) ∨ ({B} ⊥ {C} | {A} in G)); (({Y} ⊥ {C} | {A, B} in G) ∨ ({A} ⊥ {C} | {B} in G)). -/
def D_1_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [3] [4] [2])), (.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [2] [4] [3]))]

/-- A step to the effect: P(y | a, b, do(t)) averaged: ({T} ⊥ {Y} | {A, B} in G[under T]). -/
def W_1_2 : Crit 4 := (.dsep ⟨[], [0]⟩ [0] [1] [2, 3])

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_1_2 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3)))

/-- Its removals: ((({C} ⊥ {B} | {A} in G[bar T]) ∧ (¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])); ((({C} ⊥ {A} | {B} in G[bar T]) ∧ (¬(T ∈ An(B) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])). -/
def D_1_2 : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[0], []⟩ [4] [3] [2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2, 3])), (.or (.and (.dsep ⟨[0], []⟩ [4] [2] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2, 3]))]

/-- After removals, the criterion or one of the steps holds. -/
def H_1 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_1.sets
    (GraphCond.or (GraphCond.viaWhole W_1_1 ![[0], [1], [2], [3]] (C_1_1.pruned D_1_1))
    (GraphCond.viaWhole W_1_2 ![[0], [1], [2], [3]] (C_1_2.pruned D_1_2)))) D_1

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.viaWhole W_1 ![[0], [1], [2], []] H_1)) D
/-!
The proof uses the outer base case of H directly. Here is the division
into cases.

* Without a directed path to Y, a three-valued witness forces separation
  of T and Y given A.
* With a causal path, reserve a fourth value along the path. Passing to
  the limit from strictly positive models lets us vary Y under treatment
  while keeping the observational law fixed. Two choices of its distribution
  imply an identity separately at each assignment of A.
* If Y cannot reach A avoiding B, this identity forces W_1. The mixture
  over B then equals the outcome conditional given A, so we apply the
  set necessity theorem for Shape 13 with its last set empty.
* Otherwise the identity rules out shared ancestors of Y and B and
  implies the two remaining separations of the last branch of C.

The evaluation lemmas are adapted from the set sufficiency proof. We use
the proved Markov property. The namespace Adj contains the set necessity
proof for Shape 13.
-/

set_option maxHeartbeats 2000000
private def F_1 : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 ∅) (.mul (.prob 3 ∅) (.prob 1 {0, 2, 3}))))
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

variable (hG : Acyclic G)

include hG in
private theorem markov {Y Z K : Finset ι} (_hyz : Disjoint Y Z)
    (_hyk : Disjoint Y K) (_hzk : Disjoint Z K) (hs : DSep G Y Z K)
    (z : ∀ i, V i) :
    cond M.joint Y (Z ∪ K) z = cond M.joint Y K z := by
  exact SetTools.markov hG M hs z
private noncomputable def average (T Y A B : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint A ∅ z *
    (cond M.joint B ∅ z * cond M.joint Y (T ∪ (A ∪ B)) z)

private theorem average_swap (T Y A B : Finset ι) (x : ∀ i, V i) :
    average M T Y A B x = average M T Y B A x := by
  unfold average
  rw [union_comm A B]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem average_empty (T Y B : Finset ι) (x : ∀ i, V i) :
    average M T Y ∅ B x =
      ∑ z ∈ off B x, cond M.joint B ∅ z * cond M.joint Y (T ∪ B) z := by
  have e (z : ∀ i, V i) : cond M.joint ∅ ∅ z = 1 := by
    rw [cond, empty_union, div_self (joint_pos M _ _).ne']
  simp only [average, empty_union, e, one_mul]
end
section

variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (hG : Acyclic G)
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

private theorem eval_average (R : Fin 4 → Finset (Fin n)) (x : ∀ i, V i) :
    (F_1.bindSets R).eval M.joint x = average M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F_1, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion, biUnion_empty,
    average, off]

end

/- Shape 68. Separate the mixture over B from the factor for T.
   Normalization over Y is performed separately at each value of A. -/
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B S K : Finset ι}

private def mix (Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off B x, cond M.joint B A z * cond M.joint Y B z

private def score (T Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  cond M.joint T (Y ∪ A) x * mix M Y A B x

private def normalizeY (Y : Finset ι) (f : (∀ j, V j) → ℝ) (x : ∀ j, V j) : ℝ :=
  f x / ∑ z ∈ off Y x, f z

private def value (T Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off A x, cond M.joint A ∅ z * normalizeY Y (score M T Y A B) z

private theorem fixed_cond {x z : ∀ j, V j} (hz : z ∈ off S x)
    (hsy : Disjoint S Y) (hsk : Disjoint S K) :
    cond M.joint Y K z = cond M.joint Y K x :=
  cond_congr _ _ _ (agree_off hz (disjoint_union_right.mpr ⟨hsy, hsk⟩))

private theorem sum_b (hbt : Disjoint B T) (hby : Disjoint B Y)
    (hba : Disjoint B A) (x : ∀ j, V j) :
    ∑ z ∈ off B x, cond M.joint B A z *
      (cond M.joint T (Y ∪ A) z * cond M.joint Y B z) = score M T Y A B x := by
  unfold score mix
  rw [Finset.mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [fixed_cond M hz hbt (disjoint_union_right.mpr ⟨hby, hba⟩), mul_left_comm]

private theorem eval_sum_off (P : (∀ j, V j) → ℝ) (U : Finset ι)
    (f : SetFormula ι) (x : ∀ j, V j) :
    (SetFormula.sum U f).eval P x = ∑ z ∈ off U x, f.eval P z := rfl

private theorem eval_shape {n : ℕ} {G : Graph (Fin n)}
    {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (M : Model G V) {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
    (hR : Binding (k := 2) R t y) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = value M (R 0) (R 1) (R 2) (R 3) x := by
  have hbt := hR.disjoint 3 0 (by decide)
  have hby := hR.disjoint 3 1 (by decide)
  have hba := hR.disjoint 3 2 (by decide)
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    eval_sum_off, SetFormula.eval_mul, SetFormula.eval_prob, SetFormula.eval_div,
    value, normalizeY]
  refine sum_congr rfl fun z _ => ?_
  rw [union_comm (R 1) (R 3), split_sum hby]
  simp only [sum_b M hbt hby hba]

private theorem flip_sums (h : Disjoint A B) (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off A x, ∑ w ∈ off B z, f w =
      ∑ z ∈ off B x, ∑ w ∈ off A z, f w := by
  rw [← split_sum h.symm, union_comm, split_sum h]

private theorem total_marg (h : Disjoint A B) (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond M.joint A ∅ z * cond M.joint B A z =
      cond M.joint B ∅ x := by
  simpa only [union_empty] using
    total_set M.joint h (K := ∅) (by simp) x (fun z _ => joint_pos M _ z)

private theorem avg_ignore (hsa : Disjoint S A) (hsy : Disjoint S Y)
    (hsk : Disjoint S K) (x : ∀ j, V j) :
    ∑ z ∈ off S x, cond M.joint S A z * cond M.joint Y K z =
      cond M.joint Y K x := by
  calc
    _ = ∑ z ∈ off S x, cond M.joint S A z * cond M.joint Y K x :=
      sum_congr rfl fun z hz => by rw [fixed_cond M hz hsy hsk]
    _ = _ := by rw [← Finset.sum_mul, normalized M hsa, one_mul]

private theorem mix_sum (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hba : Disjoint B A) (x : ∀ j, V j) :
    ∑ z ∈ off Y x, mix M Y A B z = 1 := by
  unfold mix
  rw [flip_sums hyb]
  refine Eq.trans ?_ (normalized M hba x)
  refine sum_congr rfl fun z _ => ?_
  calc
    _ = ∑ w ∈ off Y z, cond M.joint B A z * cond M.joint Y B w :=
      sum_congr rfl fun w hw => by rw [fixed_cond M hw hyb hya]
    _ = _ := by rw [← Finset.mul_sum, normalized M hyb, mul_one]

/-- Averaging over A first gives the marginal of B, hence that of Y. -/
private theorem avg_mix (hab : Disjoint A B) (hay : Disjoint A Y)
    (hby : Disjoint B Y) (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond M.joint A ∅ z * mix M Y A B z = cond M.joint Y ∅ x := by
  calc
    _ = ∑ z ∈ off A x, ∑ w ∈ off B z,
          (cond M.joint A ∅ w * cond M.joint B A w) * cond M.joint Y B w := by
      refine sum_congr rfl fun z _ => ?_
      rw [mix, Finset.mul_sum]
      exact sum_congr rfl fun w hw => by
        rw [fixed_cond M hw hab.symm (by simp : Disjoint B (∅ : Finset ι)), mul_assoc]
    _ = ∑ z ∈ off B x, cond M.joint B ∅ z * cond M.joint Y B z := by
      rw [flip_sums hab]
      refine sum_congr rfl fun z _ => ?_
      rw [← total_marg M hab z, Finset.sum_mul]
      exact sum_congr rfl fun w hw => by rw [fixed_cond M hw hay hab]
    _ = _ := total_marg M hby x

private theorem normalize_factor {f g : (∀ j, V j) → ℝ}
    (hyt : Disjoint Y T) (hyk : Disjoint Y K)
    (hf : ∀ z, f z = cond M.joint T K z * g z)
    (hg : ∀ z, ∑ w ∈ off Y z, g w = 1) :
    normalizeY Y f = g := by
  funext x
  have hp : 0 < cond M.joint T K x := div_pos (joint_pos M _ _) (joint_pos M _ _)
  have den : ∑ z ∈ off Y x, f z = cond M.joint T K x := by
    calc
      _ = ∑ z ∈ off Y x, cond M.joint T K x * g z :=
        sum_congr rfl fun z hz => by rw [hf, fixed_cond M hz hyt hyk]
      _ = _ := by rw [← Finset.mul_sum, hg, mul_one]
  rw [normalizeY, den, hf, mul_div_cancel_left₀ _ hp.ne']

private theorem normalize_bayes {f : (∀ j, V j) → ℝ}
    (hyt : Disjoint Y T) (hyk : Disjoint Y K)
    (hf : ∀ z, f z = cond M.joint T (Y ∪ K) z * cond M.joint Y K z) :
    normalizeY Y f = cond M.joint Y (T ∪ K) := by
  apply normalize_factor M hyt hyk
  · intro z
    rw [hf, mul_comm, ← chain M.joint T Y K z (joint_pos M _ _),
      ← chain M.joint Y T K z (joint_pos M _ _), union_comm T Y]
  · exact normalized M (disjoint_union_right.mpr ⟨hyt, hyk⟩)

variable (hG : Acyclic G)

section Rules
include hG

private theorem mix_cond (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hab : Disjoint A B) (hs : DSep G Y A B) :
    mix M Y A B = cond M.joint Y A := by
  funext x
  refine Eq.trans ?_ (total_set M.joint hyb.symm hab.symm x (fun z _ => joint_pos M _ z))
  unfold mix
  exact sum_congr rfl fun z _ => by rw [union_comm B A, markov M hG hya hyb hab hs]

/-- This reduction is shared by the second branch of C and the step W_1. -/
private theorem value_adjust (hyt : Disjoint Y T) (hya : Disjoint Y A)
    (hyb : Disjoint Y B) (hab : Disjoint A B) (hs : DSep G Y A B)
    (x : ∀ j, V j) :
    value M T Y A B x =
      ∑ z ∈ off A x, cond M.joint A ∅ z * cond M.joint Y (T ∪ A) z := by
  have e : normalizeY Y (score M T Y A B) = cond M.joint Y (T ∪ A) := by
    apply normalize_bayes M hyt hya
    intro z
    rw [score, mix_cond M hG hya hyb hab hs]
  rw [value, e]

end Rules

/- Removing variables. Agreement on the arguments of a summand is
   preserved when the same coordinates are varied on both sides. -/
private theorem sum_agree (U : Finset ι) {x w : ∀ j, V j}
    (he : ∀ i ∈ K, x i = w i) (f : (∀ j, V j) → ℝ)
    (hf : ∀ z u, (∀ i ∈ K, z i = u i) → f z = f u) :
    ∑ z ∈ off U x, f z = ∑ z ∈ off U w, f z := by
  induction U using Finset.induction_on generalizing f with
  | empty =>
    rw [off_empty, off_empty, sum_singleton, sum_singleton]
    exact hf x w he
  | @insert i U hi ih =>
    rw [sum_off_insert hi, sum_off_insert hi]
    refine ih _ (fun z u h => sum_congr rfl fun v _ => hf _ _ ?_)
    intro j hj
    by_cases hji : j = i
    · subst j
      simp
    · rw [Function.update_of_ne hji, Function.update_of_ne hji, h j hj]

end

private theorem reduce_via {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y : Fin n} (hG : Acyclic G) (hR : Binding R t y) (hw : W_1.HoldsSets G R)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hn : Formula.SetNecessary F_1 H_1) : H n G R := by
  apply GraphCond.Pruned.base
  refine Or.inr ⟨hw,?_⟩
  let P := regroup ![[0], [1], [2], []] R
  have same (i : Fin 4) (hi : i ≠ 3) : P i = R i := by
    have roles : ∀ j : Fin 4, j ≠ 3 →
        (![[0], [1], [2], []] : Fin 4 → List (Fin 4)) j = [j] := by decide
    simp only [P, regroup, roles i hi, roleUnion, List.toFinset_cons, List.toFinset_nil,
      biUnion_insert, biUnion_empty, union_empty]
  have last : P 3 = ∅ := by
    change roleUnion R [] = ∅
    simp [roleUnion]
  have sub (i : Fin 4) : P i ⊆ R i := by
    by_cases hi : i = 3
    · subst i
      rw [last]
      exact empty_subset _
    · rw [same i hi]
  have hp : Binding (k := 2) P t y := by
    refine ⟨(same 0 (by decide)).trans hR.treatment, (same 1 (by decide)).trans hR.outcome, ?_⟩
    exact fun i j hij => disjoint_of_subset_left (sub i)
      (disjoint_of_subset_right (sub j) (hR.disjoint i j hij))
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  apply hn n G hG P t y hp
  intro card M x
  rw [← hv card M x]
  symm
  rw [eval_shape M hR, eval_average M P, same 0 (by decide), same 1 (by decide),
    same 2 (by decide), last, average_swap, average_empty]
  exact value_adjust M hG (hR.disjoint 1 0 (by decide))
    (hR.disjoint 1 2 (by decide)) (hR.disjoint 1 3 (by decide))
    (hR.disjoint 2 3 (by decide)) hw x


namespace Adj
/-- The shape: (sum_{a, b} P(a) P(b) P(y | a, b, t)). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 ∅) (.mul (.prob 3 ∅) (.prob 1 {0, 2, 3}))))

/-- The criterion: ((({Y} ⊥ {A, B} | {T} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (({Y} ⊥ {B} | {T, A} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({Y} ⊥ {T} | {A} in G[under T])) ∨ (({Y} ⊥ {A} | {T, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {B} in G[under T])) ∨ (({A} ⊥ {B} | {} in G) ∧ ¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {A, B} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [2, 3] [0]) (.dsep ⟨[], [0]⟩ [1] [0] [])) (.or (.and (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [1] [0] [2]))) (.or (.and (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [3]))) (.and (.dsep ⟨[], []⟩ [2] [3] []) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3])))))))

/-- When a variable `C` may be removed, from A: (({T, B} ⊥ {C} | {A} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); from B: (({T, A} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0, 3] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: (¬(T ∈ An(Y) in G) ∧ ¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_1 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3))))

/-- Its removals: (({Y} ⊥ {C} | {A, B} in G) ∨ ({B} ⊥ {C} | {A} in G)); (({Y} ⊥ {C} | {A, B} in G) ∨ ({A} ⊥ {C} | {B} in G)). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [3] [4] [2])), (.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [2] [4] [3]))]

/-- A step to the effect: P(y | a, b, do(t)) averaged: ({T} ⊥ {Y} | {A, B} in G[under T]). -/
def W_2 : Crit 4 := (.dsep ⟨[], [0]⟩ [0] [1] [2, 3])

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_2 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3)))

/-- Its removals: ((({C} ⊥ {B} | {A} in G[bar T]) ∧ (¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])); ((({C} ⊥ {A} | {B} in G[bar T]) ∧ (¬(T ∈ An(B) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])). -/
def D_2 : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[0], []⟩ [4] [3] [2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2, 3])), (.or (.and (.dsep ⟨[0], []⟩ [4] [2] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2, 3]))]

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1))
    (GraphCond.viaWhole W_2 ![[0], [1], [2], [3]] (C_2.pruned D_2)))) D
/-!
We first delete variables using D. For a reduced binding we prove W_2,
and prove that no remaining variable descends from the treatment.
In the graph with incoming treatment edges deleted, a second reduction
then empties both sets. Its steps give exactly the required D_2 steps.

The auxiliary arguments about ancestral margins, connected families,
interpolation and product tests are adapted from the set proofs for
shapes 06 and 12. Here the two resampling laws are both marginal.
-/

set_option maxHeartbeats 1600000
section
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

private theorem reach_rank_strict {n : ℕ} {G : Graph (Fin n)} {rank : Fin n → ℕ}
    (hRank : ∀ i, ∀ j ∈ G i, rank j < rank i)
    {s v : Fin n} (p : Reach G s v) (hsv : s ≠ v) : rank s < rank v := by
  cases p with
  | refl => exact (hsv rfl).elim
  | tail p he => exact (reach_rank hRank p).trans_lt (hRank _ _ he)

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

private theorem reach_under_of_rank {n : ℕ} {G : Graph (Fin n)}
    {rank : Fin n → ℕ} (hRank : ∀ i, ∀ j ∈ G i, rank j < rank i)
    (S : Finset (Fin n)) {s v : Fin n} (p : Reach G s v)
    (hS : ∀ u ∈ S, rank v ≤ rank u ∨ rank u < rank s) :
    Reach (under G S) s v := by
  induction p with
  | refl => exact .refl
  | @tail i j p he ih =>
    have h := hRank j i he
    have hi : i ∉ S := by
      intro hi
      rcases hS i hi with hji | his
      · exact (not_lt_of_ge hji) h
      · exact (not_lt_of_ge (reach_rank hRank p)) his
    refine (ih (fun u hu => (hS u hu).imp_left (fun hju => h.le.trans hju))).tail ?_
    exact mem_sdiff.mpr ⟨he, hi⟩

private theorem reach_under_of_no_through {n : ℕ} {G : Graph (Fin n)}
    (S : Finset (Fin n)) {s v : Fin n} (p : Reach G s v)
    (hS : ∀ u ∈ S, ¬ (Reach G s u ∧ Reach G u v)) :
    Reach (under G S) s v := by
  rcases reach_under_or_through S p with ph | ⟨u, hu, hs, hv⟩
  · exact ph
  · exact (hS u hu ⟨hs, hv⟩).elim

private theorem reach_from_sink {n : ℕ} {G : Graph (Fin n)} {s v : Fin n}
    (hs : ∀ i, s ∉ G i) (p : Reach G s v) : s = v := by
  rcases p.cases_head with h | ⟨i, hi, _⟩
  · exact h
  · exact (hs i hi).elim

private theorem reach_mono {n : ℕ} {G H : Graph (Fin n)} (h : G.Sub H)
    {s v : Fin n} (p : Reach G s v) : Reach H s v :=
  Relation.ReflTransGen.mono (fun _ j hj => h j hj) s v p

private theorem sum_drop_nonancestors {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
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

section Sets

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)}

private theorem joint_pos (M : Model G (fun i => Fin (card i)))
    (x : ∀ j, Fin (card j)) : 0 < M.joint x :=
  prod_pos (fun i _ => M.pos i x (x i))

private theorem positive_margin (M : Model G (fun i => Fin (card i)))
    (S : Finset (Fin n)) (x : ∀ j, Fin (card j)) : 0 < marg M.joint S x :=
  marg_pos (fun w => (joint_pos M w).le) S (joint_pos M x)

private theorem ancestral (hG : Acyclic G)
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

private theorem off_sub {S Z : Finset (Fin n)} {x z : ∀ j, Fin (card j)} :
    z ∈ off (S \ Z) x ↔ (∀ i ∉ S, z i = x i) ∧ (∀ i ∈ Z, z i = x i) := by
  simp only [off, mem_filter, mem_univ, true_and, mem_sdiff, not_and_or, not_not,
    or_imp, forall_and]

-- Sum away all factors outside the ancestral set. To cross-multiply the
-- conditional probabilities, interchange the X component between two
-- assignments that agree on Z. Each family of parents together with its
-- child is a clique, so the product of their two factors is preserved.
private theorem globalMarkov (hG : Acyclic G)
    (M : Model G (fun i => Fin (card i))) {X Y Z : Finset (Fin n)}
    (hd : DSep G X Y Z) (x : ∀ j, Fin (card j)) :
    cond M.joint X (Y ∪ Z) x = cond M.joint X Z x := by
  classical
  let S := ancestors G (X ∪ Y ∪ Z)
  let L := addNeighbours G S Z
  let R := L^[n] (X \ Z)
  have hs : X ∪ Y ∪ Z ⊆ S := seed_mem_ancestors _ _
  have hc : ∀ i ∈ S, G i ⊆ S := fun i hi j hj => ancestors_parent_closed G _ hi hj
  have hr : L R = R := inflate_iterate_fixed L (fun _ => subset_union_left) _
  have hx : X \ Z ⊆ R := by
    have hh (k : ℕ) : X \ Z ⊆ L^[k] (X \ Z) := by
      induction k with
      | zero => exact Subset.rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans subset_union_left
    exact hh n
  have hy : Disjoint R (Y \ Z) := by simpa only [DSepDir, Fintype.card_fin] using hd.1
  have closed {i j : Fin n} (hi : i ∈ R) (hj : j ∉ Z) (he : moralAdj G S i j) :
      j ∈ R := by
    rw [← hr]
    simp only [L, addNeighbours, mem_union, mem_filter, mem_univ, true_and]
    exact Or.inr ⟨hj, i, hi, he⟩
  have cell (i : Fin n) (hi : i ∈ S) :
      (∀ j ∈ insert i (G i), j ∉ Z → j ∈ R) ∨
      (∀ j ∈ insert i (G i), j ∉ Z → j ∉ R) := by
    by_cases hh : ∃ j ∈ insert i (G i), j ∉ Z ∧ j ∈ R
    · obtain ⟨j, hj, _, hjr⟩ := hh
      left
      intro k hk hkz
      by_cases he : j = k
      · exact he ▸ hjr
      apply closed hjr hkz
      have hu : insert i (G i) ⊆ S := insert_subset hi (hc i hi)
      refine ⟨hu hj, hu hk, ?_⟩
      rcases mem_insert.mp hj with rfl | hj <;> rcases mem_insert.mp hk with rfl | hk
      · exact (he rfl).elim
      · exact Or.inl hk
      · exact Or.inr (Or.inl hj)
      · exact Or.inr (Or.inr ⟨i, hi, hj, hk⟩)
    · exact Or.inr fun j hj hjz hjr => hh ⟨j, hj, hjz, hjr⟩
  have hm := fun U hu => ancestral hG M.cpt M.local_ M.norm hc U hu x
  unfold cond
  apply (div_eq_div_iff (positive_margin M _ _).ne' (positive_margin M _ _).ne').2
  rw [mul_comm (marg M.joint (X ∪ Z) x)]
  unfold Model.joint
  rw [hm _ (by rw [← union_assoc]; exact hs), hm Z (subset_union_right.trans hs),
      hm (Y ∪ Z) (by rw [union_assoc] at hs; exact subset_union_right.trans hs),
      hm (X ∪ Z) (union_subset_union (subset_union_left (s₁ := X) (s₂ := Y)) (Subset.refl Z) |>.trans hs),
      sum_mul_sum, sum_mul_sum, ← sum_product', ← sum_product']
  let mix (u v : ∀ i, Fin (card i)) (i : Fin n) := if i ∈ R then v i else u i
  let swap (p : (∀ i, Fin (card i)) × (∀ i, Fin (card i))) :=
    (mix p.1 p.2, mix p.2 p.1)
  have hinv (p : (∀ i, Fin (card i)) × (∀ i, Fin (card i))) : swap (swap p) = p := by
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ R <;> simp [swap, mix, hi]
  have same {u v : ∀ i, Fin (card i)} {i : Fin n}
      (h : u i = x i) (g : v i = x i) : mix u v i = x i := by simp [mix, h, g]
  have forX {u v : ∀ i, Fin (card i)} (hu : ∀ i ∈ Z, u i = x i)
      (hv : ∀ i ∈ X, v i = x i) (i : Fin n) (hi : i ∈ X) : mix u v i = x i := by
    by_cases hz : i ∈ Z
    · exact same (hu i hz) (hv i hi)
    · simp [mix, hx (mem_sdiff.mpr ⟨hi, hz⟩), hv i hi]
  have forY {u v : ∀ i, Fin (card i)} (hu : ∀ i ∈ Y, u i = x i)
      (hv : ∀ i ∈ Z, v i = x i) (i : Fin n) (hi : i ∈ Y) : mix u v i = x i := by
    by_cases hz : i ∈ Z
    · exact same (hu i hi) (hv i hz)
    · have h : i ∉ R := fun hr => disjoint_left.mp hy hr (mem_sdiff.mpr ⟨hi, hz⟩)
      simp [mix, h, hu i hi]
  refine Finset.sum_nbij' swap swap ?_ ?_ (fun p _ => hinv p) (fun p _ => hinv p) ?_
  · rintro ⟨u,v⟩ h
    simp only [mem_product, off_sub, mem_union, or_imp, forall_and, swap] at h ⊢
    obtain ⟨⟨hu,hux,huy,huz⟩,hv,hvz⟩ := h
    exact ⟨⟨fun i hi => same (hu i hi) (hv i hi), forY huy hvz,
      fun i hi => same (huz i hi) (hvz i hi)⟩, fun i hi => same (hv i hi) (hu i hi),
      forX hvz hux, fun i hi => same (hvz i hi) (huz i hi)⟩
  · rintro ⟨u,v⟩ h
    simp only [mem_product, off_sub, mem_union, or_imp, forall_and, swap] at h ⊢
    obtain ⟨⟨hu,huy,huz⟩,hv,hvx,hvz⟩ := h
    exact ⟨⟨fun i hi => same (hu i hi) (hv i hi), forX huz hvx, forY huy hvz,
      fun i hi => same (huz i hi) (hvz i hi)⟩, fun i hi => same (hv i hi) (hu i hi),
      fun i hi => same (hvz i hi) (huz i hi)⟩
  · rintro ⟨u,v⟩ h
    simp only [mem_product, off_sub, mem_union, or_imp, forall_and, swap] at h ⊢
    obtain ⟨⟨_,_,_,huz⟩,_,hvz⟩ := h
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    have loc (u v : ∀ j, Fin (card j)) (huv : ∀ j ∈ insert i (G i), u j = v j) :
        M.cpt i u (u i) = M.cpt i v (v i) := by
      rw [M.local_ i u v (fun j hj => huv j (mem_insert_of_mem hj)), huv i (mem_insert_self _ _)]
    rcases cell i hi with hi | hi
    · rw [mul_comm]
      congr 1 <;> apply loc <;> intro j hj <;> by_cases hz : j ∈ Z
      all_goals first | simp [mix, huz j hz, hvz j hz] | simp [mix, hi j hj hz]
    · congr 1 <;> apply loc <;> intro j hj <;> by_cases hz : j ∈ Z
      all_goals first | simp [mix, huz j hz, hvz j hz] | simp [mix, hi j hj hz]

private noncomputable def score (P : (∀ i, Fin (card i)) → ℝ) (t y : Fin n)
    (A B : Finset (Fin n)) (x : ∀ i, Fin (card i)) : ℝ :=
  ∑ z ∈ off (A ∪ B) x,
    cond P A ∅ z * (cond P B ∅ z * cond P {y} (insert t (A ∪ B)) z)

private theorem eval_score {R : Fin 4 → Finset (Fin n)} (hr : Binding R t y)
    (P : (∀ i, Fin (card i)) → ℝ) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval P x = score P t y (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion,
    hr.treatment, hr.outcome, score, ← insert_eq]
  unfold off
  apply sum_congr _ (fun _ _ => rfl)
  ext
  simp only [mem_filter]

private theorem sum_cond_added (P : (∀ i, Fin (card i)) → ℝ)
    (S H : Finset (Fin n)) {v : Fin n} (hv : v ∉ S) (hh : v ∉ H)
    (x : ∀ i, Fin (card i)) :
    ∑ u, cond P (insert v S) H (Function.update x v u) = cond P S H x := by
  have he (u : Fin (card v)) : marg P H (Function.update x v u) = marg P H x :=
    marg_congr _ _ fun i hi => Function.update_of_ne (by rintro rfl; exact hh hi) _ _
  simp only [cond, insert_union, he, ← sum_div]
  rw [sum_marg_insert P (by simp [hv,hh])]

private theorem chain (M : Model G (fun i => Fin (card i))) (S H : Finset (Fin n))
    (v : Fin n) (x : ∀ i, Fin (card i)) :
    cond M.joint (insert v S) H x =
      cond M.joint {v} (S ∪ H) x * cond M.joint S H x := by
  simp only [cond, ← insert_eq, insert_union]
  rw [div_mul_div_cancel₀ (positive_margin M _ x).ne']

private theorem tot (M : Model G (fun i => Fin (card i))) (S H : Finset (Fin n))
    {v : Fin n} (hs : v ∉ S) (hh : v ∉ H) (x : ∀ i, Fin (card i)) :
    ∑ u, cond M.joint S (insert v H) (Function.update x v u) *
      cond M.joint {v} H (Function.update x v u) = cond M.joint S H x := by
  rw [← sum_cond_added M.joint S H hs hh x]
  apply sum_congr rfl
  intro u _
  simp only [cond, ← insert_eq, insert_union, union_insert]
  rw [div_mul_div_cancel₀ (positive_margin M _ _).ne']

private theorem const_cond (P : (∀ i, Fin (card i)) → ℝ)
    {S H : Finset (Fin n)} {v : Fin n} (hs : v ∉ S) (hh : v ∉ H)
    (x : ∀ i, Fin (card i)) (u : Fin (card v)) :
    cond P S H (Function.update x v u) = cond P S H x :=
  cond_congr _ _ _ fun i hi => Function.update_of_ne
    (fun e : i = v => (show v ∉ S ∪ H by simp [hs,hh]) (e ▸ hi)) _ _

private theorem delA (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hd : DSep G (insert t B) {v} A ∨ DSep G {y} {v} (insert t (A ∪ B)))
    (x : ∀ i, Fin (card i)) :
    score M.joint t y (insert v A) B x = score M.joint t y A B x := by
  have hyv : v ∉ ({y} : Finset (Fin n)) := by simp [hy]

  have vt : v ∉ (∅ : Finset (Fin n)) := notMem_empty _
  have vn : v ∉ insert t (A ∪ B) := by simp [ht,ha,hb]
  unfold score
  rw [insert_union, sum_off_insert (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  simp only [const_cond M.joint hb (notMem_empty v), insert_comm t v]
  rcases hd with hd | hd
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {v} (A ∪ ∅) w = cond M.joint {v} (insert t (A ∪ B)) w := by
      simpa [union_comm,union_left_comm,union_assoc] using (globalMarkov hG M hd.symm w).symm
    simp only [chain M A ∅ v, he, const_cond M.joint ha vt]
    rw [← tot M {y} (insert t (A ∪ B)) hyv vn z, mul_sum, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {y} (insert v (insert t (A ∪ B))) w =
        cond M.joint {y} (insert t (A ∪ B)) w := globalMarkov hG M hd w
    simp only [he,const_cond M.joint hyv vn, ← sum_mul]
    rw [sum_cond_added _ _ _ ha vt]

private theorem delB (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hd : DSep G (insert t A) {v} B ∨ DSep G {y} {v} (insert t (A ∪ B)))
    (x : ∀ i, Fin (card i)) :
    score M.joint t y A (insert v B) x = score M.joint t y A B x := by
  have hyv : v ∉ ({y} : Finset (Fin n)) := by simp [hy]

  have vt : v ∉ (∅ : Finset (Fin n)) := notMem_empty _
  have vn : v ∉ insert t (A ∪ B) := by simp [ht,ha,hb]
  unfold score
  rw [union_insert, sum_off_insert (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  simp only [const_cond M.joint ha vt, insert_comm t v]
  rcases hd with hd | hd
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {v} (B ∪ ∅) w = cond M.joint {v} (insert t (A ∪ B)) w := by
      simpa [union_comm,union_left_comm,union_assoc] using (globalMarkov hG M hd.symm w).symm
    simp only [chain M B ∅ v, he, const_cond M.joint hb (notMem_empty v)]
    rw [← tot M {y} (insert t (A ∪ B)) hyv vn z, mul_sum, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {y} (insert v (insert t (A ∪ B))) w =
        cond M.joint {y} (insert t (A ∪ B)) w := globalMarkov hG M hd w
    simp only [he,const_cond M.joint hyv vn, ← sum_mul, ← mul_sum]
    rw [sum_cond_added _ _ _ hb (notMem_empty v)]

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

private theorem removed (hr : Binding R t y) (i : Fin 2) (v : Fin n) :
    Binding (remove R i v) t y := by
  have hsub (j : Fin 4) : remove R i v j ⊆ R j := by
    by_cases h : j = i.succ.succ
    · subst j
      simpa only [remove, Function.update_self] using
        (sdiff_subset : R i.succ.succ \ {v} ⊆ R i.succ.succ)
    · simp [remove, Function.update_of_ne h]
  refine ⟨?_,?_,fun j k hjk => (hr.disjoint j k hjk).mono (hsub j) (hsub k)⟩
  · rw [remove, Function.update_of_ne (by intro h; have he := congrArg Fin.val h; simp at he), hr.treatment]
  · rw [remove, Function.update_of_ne (by intro h; have he := congrArg Fin.val h; simp at he), hr.outcome]

private theorem dropA_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 0).HoldsSets G (isolateRole R 0 v) ↔
    DSep G (insert t (R 3)) {v} (R 2 \ {v}) ∨ DSep G {y} {v} (insert t ((R 2 \ {v}) ∪ R 3)) := by
  have h0 : isolateRole R 0 v 0 = {t} := by
    change remove R 0 v 0 = _
    exact (removed hr 0 v).treatment
  have h1 : isolateRole R 0 v 1 = {y} := (removed hr 0 v).outcome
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
    DSep G (insert t (R 2)) {v} (R 3 \ {v}) ∨ DSep G {y} {v} (insert t ((R 2) ∪ (R 3 \ {v}))) := by
  have h1 : isolateRole R 1 v 1 = {y} := (removed hr 1 v).outcome
  have h0 : isolateRole R 1 v 0 = {t} := (removed hr 1 v).treatment
  have h2 : isolateRole R 1 v 2 = R 2 := by
    change Function.update R 3 (R 3 \ {v}) 2 = _
    rw [Function.update_of_ne (by decide)]
  have h3 : isolateRole R 1 v 3 = R 3 \ {v} := by
    change Function.update R 3 (R 3 \ {v}) 3 = _
    rw [Function.update_self]
  have h4 : isolateRole R 1 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4]

-- Both alternatives for each of the two roles give equality for every
-- model, even when the set left after deleting the variable is empty.
theorem removal_preserves (hG : Acyclic G) (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v))
    (M : Model G (fun i => Fin (card i))) (x : ∀ j, Fin (card j)) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  rw [eval_score hr, eval_score (removed hr i v)]
  obtain ⟨_,hta,htb,hya,hyb,hab⟩ := apart hr
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change v ∈ R 2 at hv
    change score _ _ _ _ _ _ =
      score _ _ _ (Function.update R 2 (R 2 \ {v}) 2) (Function.update R 2 (R 2 \ {v}) 3) _
    rw [Function.update_self,Function.update_of_ne (by decide)]
    have hh := delA hG M (by simp : v ∉ R 2 \ {v}) (disjoint_left.mp hab hv)
      (ne_of_mem_of_not_mem hv hta) (ne_of_mem_of_not_mem hv hya) ((dropA_iff G hr v).mp hd) x
    rwa [← erase_eq, insert_erase hv, erase_eq] at hh
  · change v ∈ R 3 at hv
    change score _ _ _ _ _ _ =
      score _ _ _ (Function.update R 3 (R 3 \ {v}) 2) (Function.update R 3 (R 3 \ {v}) 3) _
    rw [Function.update_self,Function.update_of_ne (by decide)]
    have hh := delB hG M (disjoint_left.mp hab.symm hv) (by simp : v ∉ R 3 \ {v})
      (ne_of_mem_of_not_mem hv htb) (ne_of_mem_of_not_mem hv hyb) ((dropB_iff G hr v).mp hd) x
    rwa [← erase_eq, insert_erase hv, erase_eq] at hh

def Reduced (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) : Prop :=
  (∀ v ∈ A, ¬ DSep G (insert t B) {v} (A \ {v}) ∧ ¬ DSep G {y} {v} (insert t ((A \ {v}) ∪ B))) ∧
  (∀ v ∈ B, ¬ DSep G (insert t A) {v} (B \ {v}) ∧ ¬ DSep G {y} {v} (insert t (A ∪ (B \ {v}))))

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

private theorem agree_anti {n : ℕ} {card : Fin n → ℕ}
    {S D : Finset (Fin n)} (h : S ⊆ D) (z : ∀ i, Fin (card i)) :
    agree D z ⊆ agree S z :=
  fun _ hw => mem_agree.mpr (fun i hi => mem_agree.mp hw i (h hi))

section Obstacles

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

private theorem weight_sum (P : (∀ i, Fin (card i)) → ℝ) (hp : ∀ w, 0 < P w)
    (ha : t ∉ A) (hab : Disjoint A B) (z : ∀ i, Fin (card i)) :
    ∑ w ∈ off (A ∪ B) z, cond P A ∅ w * cond P B ∅ w = 1 := by
  classical
  have hpos (H : Finset (Fin n)) : 0 < marg P H z := marg_pos (fun w => (hp w).le) H (hp z)
  induction A using Finset.induction_on with
  | empty =>
    have he (w : ∀ i, Fin (card i)) : cond P ∅ ∅ w = 1 := by
      simp only [cond, empty_union]
      exact div_self (marg_pos (fun v => (hp v).le) _ (hp w)).ne'
    simp only [he, one_mul, empty_union]
    clear he hab
    induction B using Finset.induction_on with
    | empty => simp [off_empty, cond, (hpos ∅).ne']
    | @insert v B hv ih =>
      rw [sum_off_insert hv]
      simp only [sum_cond_added P B ∅ hv (notMem_empty _)]
      exact ih
  | @insert v A hv ih =>
    rw [disjoint_insert_left] at hab
    have hvt : v ≠ t := by rintro rfl; exact ha (mem_insert_self _ _)
    rw [insert_union, sum_off_insert (by simp [hv,hab.1])]
    simp only [const_cond P hab.1 (notMem_empty v), ← sum_mul,
      sum_cond_added P A ∅ hv (notMem_empty _)]
    exact ih (fun h => ha (mem_insert_of_mem h)) hab.2

private theorem sub_under (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ hi => (mem_sdiff.mp hi).1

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

end Obstacles

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
-- Testing the formula against any real function of the outcome.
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

private theorem weighted_valid (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ) (x : ∀ i, Fin (card i)) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => g (w y) * M.joint w) (insert t (R 2 ∪ R 3)) z / marg M.joint (insert t (R 2 ∪ R 3)) z))) =
      ∑ w, g (w y) * M.doJoint {t} x w := by
  classical
  obtain ⟨ty,_,_,ya,yb,_⟩ := apart hr
  have yu : y ∉ R 2 ∪ R 3 := by simp [ya,yb]
  have yn : y ∉ (insert t (R 2 ∪ R 3)) := by simp [yu, Ne.symm ty]
  have eq (v : Fin (card y)) :
      (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
        (cond M.joint (R 3) ∅ z *
          (marg M.joint (insert y (insert t (R 2 ∪ R 3))) (Function.update z y v) /
            marg M.joint (insert t (R 2 ∪ R 3)) z))) =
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
      rw [cm (R 2) _ (by simp [ya]),cm (R 3) _ (by simp [yb])]
      simp only [cond]
      rw [← insert_eq, marg_congr M.joint (insert t (R 2 ∪ R 3)) (z' := z)
        (z := Function.update z y v) (fun i hi => Function.update_of_ne
          (ne_of_mem_of_not_mem hi yn) _ _)]
  have e := congrArg (fun f : Fin (card y) → ℝ => ∑ v, g v * f v) (funext eq)
  rw [test_marginal _ _ _ (notMem_empty _) _,marg_empty] at e
  rw [← e]
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := off _ _)]
  apply sum_congr rfl
  intro z _
  rw [← test_marginal M.joint y g yn z, sum_div, mul_sum, mul_sum]
  apply sum_congr rfl
  intro v _
  ring

private theorem test_transfer (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ)
    (x : ∀ i, Fin (card i)) (H : Finset (Fin n))
    (L : (i : Fin n) → (∀ j, Fin (card j)) → Fin (card i) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w')
    (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0)
    (small : ∀ i w v, -1 ≤ L i w v)
    (D : Finset (Fin n))
    (hd : ∀ N : Model G (fun i => Fin (card i)),
      (∑ w, g (w y) * N.doJoint {t} x w) = ∑ w, g (w y) * N.doJoint D x w)
    (zero : ∀ S : Finset (Fin n), S ≠ H → ∀ z,
      marg (fun w => g (w y) * M.joint w * ∏ i ∈ S, L i w (w i)) (insert t (R 2 ∪ R 3)) z = 0)
    (target : ∀ S : Finset (Fin n), Disjoint S D → S ≠ H →
      ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ S, L i w (w i) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) (insert t (R 2 ∪ R 3)) z /
        marg M.joint (insert t (R 2 ∪ R 3)) z))) =
      if Disjoint H D then ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, L i w (w i) else 0 := by
  classical
  let f (w : ∀ i, Fin (card i)) (i : Fin n) := L i w (w i)
  let U := univ \ D
  let K (s : ℝ) (w : ∀ i, Fin (card i)) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : ∀ i, Fin (card i)) := M.joint w * ∏ i, K s w i
  let q (z : ∀ i, Fin (card i)) :=
    marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, f w i) (insert t (R 2 ∪ R 3)) z
  let goal := if Disjoint H D then ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, f w i else 0
  have expn (s : ℝ) (w : ∀ i, Fin (card i)) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : ∀ i, Fin (card i)) :
      marg (fun w => g (w y) * P s w) (insert t (R 2 ∪ R 3)) z = (1-s)^H.card * q z := by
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

    by_cases ht : Disjoint H D
    case neg =>
      rw [show goal = 0 by simp [goal, ht], mul_zero]
      apply sum_eq_zero
      intro J hJ
      have dj : Disjoint J D := disjoint_left.mpr fun _ hi =>
        (mem_sdiff.mp (mem_powerset.mp hJ hi)).2
      have h := congrArg ((1-s)^J.card * ·) (target J dj (by rintro rfl; contradiction))
      simp only [mul_sum,mul_zero] at h
      rw [← h]
      apply sum_congr rfl
      intro w _
      change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
      ring
    have sub : H ⊆ U := fun i hi => mem_sdiff.mpr ⟨mem_univ _,
      disjoint_left.mp ht hi⟩
    rw [sum_eq_single_of_mem H (mem_powerset.mpr sub)]
    · simp only [goal,ite_eq_left ht,mul_sum]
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
  let d : Finset (Fin n) := ∅
  let numer (z : ∀ i, Fin (card i)) (s : ℝ) :=
    marg (P s) (a ∪ d) z * (marg (P s) (b ∪ ∅) z * q z)
  let denom (z : ∀ i, Fin (card i)) (s : ℝ) :=
    marg (P s) d z * (marg (P s) ∅ z * marg (P s) (insert t (a ∪ b)) z)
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
      numer z s / denom z s = cond (P s) a d z *
        (cond (P s) b ∅ z * (q z / marg (P s) (insert t (a ∪ b)) z)) := by
    simp only [numer,denom,cond,div_mul_div_comm]
  have h : ∑ z ∈ off (a ∪ b) x, numer z 1 / denom z 1 = goal := by
    apply interpolate_sum _ numer denom (fun _ => goal)
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) ⟨0,deg_const _ _⟩))
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) (pol _ _)))
      ⟨0,deg_const 0 _⟩ _ zero_lt_one le_rfl
    · intro s hs hs'
      obtain ⟨N,e,he⟩ := ex s hs hs'.le
      have eq := weighted_valid hr hv N g x
      rw [hd,he,e] at eq
      apply mul_left_cancel₀ (pow_pos (sub_pos.mpr hs') H.card).ne'
      rw [← eq,mul_sum]
      apply sum_congr rfl
      intro z _
      rw [frac,signed]
      change _ = cond (P s) a d z * (cond (P s) b ∅ z * (_ / marg (P s) (insert t (a ∪ b)) z))
      ring
    · intro z s hs hs'
      obtain ⟨N,e,_⟩ := ex s hs hs'
      unfold denom
      rw [← e]
      exact mul_pos (positive_margin _ _ _) (mul_pos (positive_margin _ _ _) (positive_margin _ _ _))
  have ep : P 1 = M.joint := by funext w; simp [P,K]
  simp only [frac,ep] at h
  exact h

-- A set of marked tables, connected by arrows whose tails are outside
-- the conditioning set A. Each of these arrows will get an independent sign.
structure Network (G : Graph (Fin n)) (A : Finset (Fin n)) (t y : Fin n) where
  H : Finset (Fin n)
  E : Finset (Fin n × Fin n)
  start : y ∈ H
  edge : ∀ e ∈ E, e.1 ∈ H ∧ e.2 ∈ H ∧ e.1 ∉ A ∧ e.1 ∈ G e.2
  exit : ∀ i ∈ H, i ∉ A → i ≠ y → ∃ j, (i,j) ∈ E
  connected : ∀ S ⊆ H, y ∈ S → (∀ e ∈ E, e.1 ∈ S ↔ e.2 ∈ S) → S = H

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

private noncomputable def marked (N : Network G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (i : Fin n) (w : Scene n m) : ℝ :=
  if i ∈ N.H then K i (core ∘ w) *
    ((if i = y then tint (w y) y else 1) * signs N.E (tint ∘ w) i) else 0

private theorem marked_prod (N : Network G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (S : Finset (Fin n)) (hs : S ⊆ N.H)
    (w : Scene n m) :
    (∏ i ∈ S, marked N K i w) = (∏ i ∈ S, K i (core ∘ w)) *
    ((if y ∈ S then tint (w y) y else 1) * ∏ i ∈ S, signs N.E (tint ∘ w) i) := by
  unfold marked
  rw [prod_congr rfl (fun i hi => ite_eq_left (hs hi))]
  simp only [prod_mul_distrib,prod_ite_eq']

private theorem marked_all (N : Network G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (w : Scene n m) :
    tint (w y) y * (∏ i ∈ N.H, marked N K i w) = ∏ i ∈ N.H, K i (core ∘ w) := by
  have sq (a b : Fin n) : tint (w a) b * tint (w a) b = 1 := by
    unfold tint; split <;> norm_num
  rw [marked_prod N K _ Subset.rfl,ite_eq_left N.start, signs_prod]
  have eq : (∏ e ∈ N.E,
    ((if e.1 ∈ N.H then tint (w e.1) e.2 else 1) *
    (if e.2 ∈ N.H then tint (w e.1) e.2 else 1))) = 1 := by
    apply prod_eq_one
    intro e he
    rw [ite_eq_left (N.edge e he).1,ite_eq_left (N.edge e he).2.1,sq]
  simp only [Function.comp_apply,eq,mul_one]
  rw [mul_left_comm, sq, mul_one]

private theorem not_loop (hG : Acyclic G) (N : Network G A t y) (i : Fin n) :
    (i,i) ∉ N.E := by
  obtain ⟨r,hr⟩ := hG
  exact fun h => lt_irrefl _ (hr i i (N.edge _ h).2.2.2)

private theorem marked_zero (hG : Acyclic G) (hy : y ∉ A)
    (N : Network G A t y) (K : Fin n → (Fin n → Fin m) → ℝ)
    (S : Finset (Fin n)) (ne : S ≠ N.H)
    (D : Finset (Scene n m)) (P : Scene n m → ℝ)
    (hD : ∀ i ∉ A, i ∈ N.H → ∀ j w, w ∈ D → reverseBit w i j ∈ D)
    (hP : ∀ i ∉ A, i ∈ N.H → ∀ j w, P (reverseBit w i j) = P w) :
    ∑ w ∈ D, tint (w y) y * P w * ∏ i ∈ S, marked N K i w = 0 := by
  classical
  by_cases sub : S ⊆ N.H
  case neg =>
    obtain ⟨i,hi,ni⟩ := not_subset.mp sub
    exact sum_eq_zero fun w _ => by rw [prod_eq_zero hi (by simp [marked,ni]),mul_zero]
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
    have yy : (y,y) ≠ (i,j) := fun h => not_loop hG N y (h.symm ▸ e)
    rw [marked_prod _ _ _ sub,marked_prod N K S sub w, hP i ia it, r.2.1, r.2.2.2 _ _ yy,
      sign_cut (bit' := tint ∘ reverseBit w i j) (bit := tint ∘ w) S e cut r.2.2.1 r.2.2.2]
    ring
  · have yt := nt y N.start
    apply vanish D _ (fun w => reverseBit w y y) (fun w => (reverse_prop w y y).1) (hD y hy yt y)
    intro w
    have r := reverse_prop w y y
    rw [marked_prod _ _ _ sub,marked_prod N K S sub w, hP y hy yt, r.2.1, r.2.2.1,ite_eq_right ys]
    have eq (i : Fin n) : signs N.E (tint ∘ reverseBit w y y) i = signs N.E (tint ∘ w) i := by
      apply prod_congr rfl
      intro e he
      have h : (e.1,e.2) ≠ (y,y) := fun h => not_loop hG N y (h ▸ he)
      simp only [Function.comp_apply,r.2.2.2 _ _ h]
    simp only [eq,ys,ite_false]
    ring

private theorem marked_local (N : Network G A t y) {K : Fin n → (Fin n → Fin m) → ℝ}
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (i : Fin n) (w w' : Scene n m) (h : ∀ j ∈ insert i (G i), w j = w' j) :
    marked N K i w = marked N K i w' := by
  have s : signs N.E (tint ∘ w) i = signs N.E (tint ∘ w') i := by
    apply prod_congr rfl
    intro e he
    by_cases ei : i = e.1
    · rw [Function.comp_apply,Function.comp_apply,h e.1 (mem_insert.mpr (Or.inl ei.symm))]
    by_cases ej : i = e.2
    · subst i
      rw [Function.comp_apply,Function.comp_apply,h e.1 (mem_insert_of_mem (N.edge _ he).2.2.2)]
    simp [ei,ej]
  unfold marked
  rw [s,loc i (core ∘ w) (core ∘ w') (fun j hj => congrArg core (h j hj))]
  by_cases e : i = y
  · subst i; rw [h y (mem_insert_self _ _)]
  simp [e]

private theorem marked_bound (N : Network G A t y) {K : Fin n → (Fin n → Fin m) → ℝ}
    (bound : ∀ i w, |K i w| ≤ 1) (i : Fin n) (w : Scene n m) :
    -1 ≤ marked N K i w := by
  have abs (a b : Fin n) : |tint (w a) b| = 1 := by
    unfold tint; split <;> norm_num
  apply (abs_le.mp (show |marked N K i w| ≤ 1 from ?_)).1
  unfold marked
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

private theorem marked_norm (hG : Acyclic G) (N : Network G A t y)
    (M : Model G (fun _ => Fin m)) (K : Fin n → (Fin n → Fin m) → ℝ)
    (norm : ∀ i ∈ N.H, i ∈ A → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0)
    (i : Fin n) (w : Scene n m) :
    ∑ v, (wide M).cpt i w v * marked N K i (Function.update w i v) = 0 := by
  classical
  by_cases hi : i ∈ N.H
  case neg => simp [marked,hi]
  by_cases ha : i ∈ A ∧ i ≠ y
  · have sig (v) : signs N.E (tint ∘ Function.update w i v) i = signs N.E (tint ∘ w) i := by
      apply prod_congr rfl
      intro e he
      have ni : e.1 ≠ i := ne_of_mem_of_not_mem ha.1 (N.edge e he).2.2.1 |>.symm
      simp only [Function.comp_apply,Function.update_of_ne ni]
    simp only [marked,ite_eq_left hi,ite_eq_right ha.2,sig,wide,one_mul,core_update]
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
  change _ = -(_ * marked N K i z)
  simp only [marked,ite_eq_left hi,h.2.1]
  rcases hj with ⟨rfl,rfl⟩|⟨e,iy⟩
  · have sig : signs N.E (tint ∘ reverseBit z j j) j = signs N.E (tint ∘ z) j := by
      apply prod_congr rfl
      intro a he
      have ne : (a.1,a.2) ≠ (j,j) := fun h => not_loop hG N j (h ▸ he)
      simp only [Function.comp_apply,h.2.2.2 _ _ ne]
    rw [sig]; simp [h.2.2.1]
  · have ji : j ≠ i := fun e' => not_loop hG N i (e' ▸ e)
    have sig := sign_cut (bit' := tint ∘ reverseBit z i j) (bit := tint ∘ z) {i} e
      (by simp [ji]) h.2.2.1 h.2.2.2
    rw [prod_singleton,prod_singleton] at sig
    simp [iy,sig]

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

private theorem projected_adjust (M : Model G (fun _ => Fin m))
    (x : Scene n m) (ha : t ∉ A) (hab : Disjoint A B) (f : (Fin n → Fin m) → ℝ) :
    (∑ z ∈ off (A ∪ B) x, cond (wide M).joint A ∅ z *
      (cond (wide M).joint B ∅ z * f (core ∘ z))) =
    ∑ z ∈ off (A ∪ B) (core ∘ x), cond M.joint A ∅ z *
      (cond M.joint B ∅ z * f z) := by
  let r (S : Finset (Fin n)) := (tagSet S).card / (Fintype.card (Shade n) : ℝ)^n
  let c := (r (A ∪ ∅) / r ∅) * (r (B ∪ ∅) / r ∅) *
    (tagSet (A ∪ B)ᶜ).card
  have wc (z : Scene n m) (U V : Finset (Fin n)) :
      cond (wide M).joint U V z = r (U ∪ V) / r V * cond M.joint U V (core ∘ z) := by
    have e (S : Finset (Fin n)) : marg (wide M).joint S z = r S * marg M.joint S (core ∘ z) := by
      simpa only [mul_one] using wide_marg M S z (fun _ => 1)
    rw [cond,cond,e,e,div_mul_div_comm]
  have expand (g : (Fin n → Fin m) → ℝ) :
      (∑ z ∈ off (A ∪ B) x, cond (wide M).joint A ∅ z *
        (cond (wide M).joint B ∅ z * g (core ∘ z))) =
      c * ∑ z ∈ off (A ∪ B) (core ∘ x), cond M.joint A ∅ z *
        (cond M.joint B ∅ z * g z) := by
    unfold c
    rw [mul_assoc _ ((tagSet (A ∪ B)ᶜ).card : ℝ),← expand_off, mul_sum]
    apply sum_congr rfl
    intro z _
    rw [wc,wc]
    ring
  have one := expand (fun _ => 1)
  simp only [mul_one,weight_sum _ (joint_pos _) ha hab] at one
  rw [expand,← one,one_mul]

/-- A family of necessary moment identities, indexed by connected sets
of tables in the outcome component. K is arbitrary on internal nodes
and conditionally centered at the marked nodes in V. If the treatment
is marked, the corresponding term under intervention is zero. -/
theorem network_identity (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Network G (insert t (R 2 ∪ R 3)) t y)
    (M : Model G (fun _ => Fin m)) (x : Fin n → Fin m)
    (K : Fin n → (Fin n → Fin m) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (bound : ∀ i w, |K i w| ≤ 1)
    (norm : ∀ i ∈ N.H, i ∈ (insert t (R 2 ∪ R 3)) → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w) (insert t (R 2 ∪ R 3)) z /
        marg M.joint (insert t (R 2 ∪ R 3)) z))) =

      if t ∈ N.H then 0 else ∑ w, M.doJoint {t} x w * ∏ i ∈ N.H, K i w := by
  classical
  obtain ⟨ty,ta,_,ya',yb,ab⟩ := apart hr
  have ya : y ∉ (insert t (R 2 ∪ R 3)) := by simp [Ne.symm ty,ya',yb]
  let z : Scene n m := fun i => paint n m (x i,fun _ => false)
  have zx : core ∘ z = x := by funext i; simp [core,z]
  let L (i : Fin n) (w : Scene n m) (v : Colors n m) := marked N K i (Function.update w i v)
  let g (v : Colors n m) := tint v y
  have ll : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w' := by
    intro i w w' h
    funext v
    apply marked_local N loc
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
      marg (fun w => g (w y) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) (insert t (R 2 ∪ R 3)) v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]
    apply marked_zero hG ya N K S ne
    · intro i hi _ j w hw
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ j w
    exact prod_congr rfl (fun a _ => inv i j w a)

  let D : Finset (Fin n) := {t}
  have hd (W : Model G (fun _ => Colors n m)) :
      (∑ w, g (w y) * W.doJoint {t} z w) = ∑ w, g (w y) * W.doJoint D z w := rfl
  have target (S : Finset (Fin n)) (_ : Disjoint S D) (ne : S ≠ N.H) :
      ∑ w, g (w y) * (wide M).doJoint D z w * ∏ i ∈ S, L i w (w i) = 0 := by
    simp only [L,Function.update_eq_self]
    apply marked_zero hG ya N K S ne _ _ (fun _ _ _ _ _ _ => mem_univ _)
    intro i ni it j w
    have h : (∀ a ∈ D, reverseBit w i j a = z a) ↔ ∀ a ∈ D, w a = z a :=
      forall₂_congr fun a ha => by
        rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem ha (show i ∉ D from fun h => ni (mem_insert.mpr (Or.inl (mem_singleton.mp h)))))]
    simp only [Model.doJoint,h,inv]
    split <;> rfl
  have e := test_transfer hr hv (wide M) g z N.H L ll (marked_norm hG N M K norm)
    (fun i w v => marked_bound N bound i _) D hd zero target
  let k (w : Fin n → Fin m) := ∏ i ∈ N.H, K i w
  have e' (P : Scene n m → ℝ) (w : Scene n m) :
      g (w y) * P w * ∏ i ∈ N.H, L i w (w i) = P w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,mul_assoc]
    rw [mul_left_comm,marked_all]
  have ratio (u : Scene n m) :
      marg (fun w => (wide M).joint w * k (core ∘ w)) (insert t (R 2 ∪ R 3)) u / marg (wide M).joint (insert t (R 2 ∪ R 3)) u =
        marg (fun w => M.joint w * k w) (insert t (R 2 ∪ R 3)) (core ∘ u) / marg M.joint (insert t (R 2 ∪ R 3)) (core ∘ u) := by
    have h := wide_marg M (insert t (R 2 ∪ R 3)) u (fun _ => 1)
    simp only [mul_one] at h
    rw [wide_marg,h]
    apply mul_div_mul_left
    intro hz
    rw [hz,zero_mul] at h
    exact (positive_margin _ _ _).ne' h
  simp only [e',ratio,projected_do hG] at e
  rw [projected_adjust M z ta ab (fun v => marg (fun w => M.joint w * k w) (insert t (R 2 ∪ R 3)) v /
    marg M.joint (insert t (R 2 ∪ R 3)) v),zx] at e

  simpa only [D,disjoint_singleton_right,ite_not] using e
-- Products of tests permit a different coordinate to center each marked row.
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

private noncomputable def lhsV (H A B : Finset (Fin n)) (t : Fin n) (P : Test G) :=
  ∑ z ∈ off (A ∪ B) P.x, cond P.M.joint A ∅ z * (cond P.M.joint B ∅ z *
    (marg (fun w => P.M.joint w * ∏ i ∈ H, P.K i w) (insert t (A ∪ B)) z / marg P.M.joint (insert t (A ∪ B)) z))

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

private theorem pair_lhs (P Q : Test G) (H : Finset (Fin n)) :
    lhsV H A B t (pairTest P Q) = lhsV H A B t P * lhsV H A B t Q := by
  let f (U : Test G) (z : Vec n U.k) :=
    cond U.M.joint A ∅ z * (cond U.M.joint B ∅ z *
      (marg (fun w => U.M.joint w * ∏ i ∈ H, U.K i w) (insert t (A ∪ B)) z / marg U.M.joint (insert t (A ∪ B)) z))
  have e (U : Test G) : lhsV H A B t U = marg (f U) (A ∪ B)ᶜ U.x := by
    unfold lhsV marg off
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
      marg (fun z => (pairTest P Q).M.joint z * ∏ i ∈ H, (pairTest P Q).K i z) (insert t (A ∪ B)) w =
      marg (fun z => P.M.joint z * ∏ i ∈ H, P.K i z) (insert t (A ∪ B)) (fstV w) *
      marg (fun z => Q.M.joint z * ∏ i ∈ H, Q.K i z) (insert t (A ∪ B)) (sndV w) := by
    rw [← zipSum]
    refine congrArg (fun g => marg g (insert t (A ∪ B)) w) (funext fun z => ?_)

    rw [val]
    simp only [prod_mul_distrib]
    ring
  have eq : f (pairTest P Q) = fun z => f P (fstV z) * f Q (sndV z) := by
    funext z
    simp only [f,cond,mv,mk,← div_mul_div_comm]
    ring
  rw [e,e,e,eq,zipSum]
  simp [fz,sz]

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

private def Muted (G : Graph (Fin n)) (H A B : Finset (Fin n)) (t a : Fin n) :=
  ∀ P : Test G, Center P a → lhsV H A B t P = 0

/- Products of models let us impose each centering condition in a separate
coordinate. Unless some single marked row always gives zero, cancellation
of the product yields the identity for arbitrary tests. -/
private theorem tensor_reduction (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Network G (insert t (R 2 ∪ R 3)) t y)
    (hn : ∀ a ∈ N.H ∩ (insert t (R 2 ∪ R 3)), ¬ Muted G N.H (R 2) (R 3) t a)
    (P : Test G) :
    lhsV N.H (R 2) (R 3) t P =
      if t ∈ N.H then 0 else rhsV N.H {t} P := by
  let L := lhsV (G := G) N.H (R 2) (R 3) t
  let J := fun U : Test G => if t ∈ N.H then 0 else rhsV N.H {t} U
  have work (S : Finset (Fin n)) (hs : S ⊆ N.H ∩ (insert t (R 2 ∪ R 3))) :
      ∃ Q : Test G, L Q ≠ 0 ∧ ∀ a ∈ S, Center Q a := by
    induction S using Finset.induction_on with
    | empty =>
      let Q : Test G := ⟨P.k,P.M,P.x,fun _ _ => 1,by intros; rfl,by intros; simp⟩
      refine ⟨Q,?_,by simp⟩
      have eq : L Q = 1 := by
        have h (x) : marg P.M.joint (insert t (R 2 ∪ R 3)) x / marg P.M.joint (insert t (R 2 ∪ R 3)) x = 1 :=
          div_self (positive_margin _ _ _).ne'
        simp only [L,Q,lhsV,prod_const_one,mul_one,h]
        exact weight_sum _ (joint_pos _) (apart hr).2.1 (apart hr).2.2.2.2.2 P.x
      exact eq ▸ one_ne_zero
    | @insert a S _ ih =>
      obtain ⟨ha,hS⟩ := insert_subset_iff.mp hs
      obtain ⟨Q,hQ,cQ⟩ := ih hS
      obtain ⟨U,hu⟩ := not_forall.mp (hn a ha)
      obtain ⟨cu,nu⟩ := not_imp.mp hu
      refine ⟨pairTest U Q,?_,?_⟩
      · unfold L; rw [pair_lhs]; exact mul_ne_zero nu hQ
      intro i hi
      apply pair_center
      rcases mem_insert.mp hi with rfl | hi
      · exact Or.inl cu
      exact Or.inr (cQ _ hi)
  obtain ⟨Q,nq,cq⟩ := work _ Subset.rfl
  have ok (U : Test G) (c : ∀ a ∈ N.H ∩ (insert t (R 2 ∪ R 3)), Center U a) : L U = J U :=
    network_identity hG hr hv N U.M U.x U.K U.loc U.bd
      (fun i hi ha => c i (mem_inter.mpr ⟨hi,ha⟩))
  have e := ok (pairTest P Q) fun a ha => pair_center P Q a (Or.inr (cq a ha))
  have eq := ok Q cq
  unfold L J at e eq
  rw [pair_lhs] at e
  by_cases ht : t ∈ N.H
  · simp only [ite_eq_left ht] at eq
    exact (nq eq).elim
  simp only [ite_eq_right ht, pair_rhs] at e eq ⊢
  rw [← eq] at e
  exact mul_right_cancel₀ nq e


end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
private abbrev State (n : ℕ) := Fin n → Fin 4
private theorem back_prop (G : Graph (Fin n)) (S : Finset (Fin n))
    (P : Fin n → Prop) (hs : ∀ i ∈ S, P i)
    (he : ∀ i, P i → ∀ j ∈ G i, P j) : ∀ i ∈ ancestors G S, P i := by
  intro i hi
  obtain ⟨k,hk,h⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  exact Relation.ReflTransGen.head_induction_on h (hs k hk) (fun e _ ih => he _ ih _ e)

private abbrev Tables (n m : ℕ) := Fin n → (Fin n → Fin m) → Fin m → ℝ

private def LocalTables (G : Graph (Fin n)) (P : Tables n m) : Prop :=
  ∀ i w w', (∀ j ∈ G i, w j = w' j) → P i w = P i w'

private noncomputable def law (P : Tables n m) (w : Fin n → Fin m) : ℝ := ∏ i, P i w (w i)

private def Normal (G : Graph (Fin n)) (P : Tables n m) : Prop :=
  LocalTables G P ∧ (∀ i z v, 0 ≤ P i z v) ∧ ∀ i z, ∑ v, P i z v = 1

private noncomputable def segment (P Q : Tables n m) (s : ℝ) : Tables n m :=
  fun i z v => (1-s) * P i z v + s * Q i z v

private def Algebraic (f : Tables n m → ℝ) :=
  ∀ P Q, Pol (fun s => f (segment P Q s))

private theorem alg_margin (S : Finset (Fin n)) (x : Vec n m) :
    Algebraic (fun P => marg (law P) S x) := by
  intro P Q
  apply pol_sum _ (fun w s => law (segment P Q s) w)
  intro w
  apply pol_prod _ (fun i s => segment P Q s i w (w i))
  intro i
  refine ⟨1,fun _ => ⟨_,deg_const 0 (Q i w (w i) - P i w (w i)),?_⟩⟩
  intro s; unfold segment; ring

private theorem alg_mul {f g : Tables n m → ℝ} (hf : Algebraic f) (hg : Algebraic g) :
    Algebraic (fun P => f P * g P) :=
  fun _ _ => pol_mul (hf _ _) (hg _ _)

private theorem alg_sub {f g : Tables n m → ℝ} (hf : Algebraic f) (hg : Algebraic g) :
    Algebraic (fun P => f P - g P) := by
  intro P Q
  simpa only [neg_one_mul,sub_eq_add_neg] using
    pol_add (hf P Q) (pol_mul (show Pol (fun _ => -1) from ⟨0,deg_const 0 _⟩) (hg P Q))

private theorem pol_zero {f : ℝ → ℝ} (h : Pol f)
    (zero : ∀ x, 0 < x → x < 1 → f x = 0) : ∀ x, f x = 0 := by
  obtain ⟨k,h⟩ := h
  exact fun x => congrFun (deg_eq h (deg_const k 0) zero_lt_one zero) x

private theorem pol_cancel {f g : ℝ → ℝ} (hf : Pol f) (hg : Pol g)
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

private theorem algebraic_exists (hm : 0 < m) {ι : Type} (S : Finset ι)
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

private theorem colored_support {X Y Z : Finset (Fin n)} (yz : Disjoint Y Z) (h : ¬ DSep G X Y Z)
    (x u d : Vec n m) (dv : ∀ i, d i ≠ x i ∧ d i ≠ u i)
    (dif : ∀ i ∉ Z, x i ≠ u i) :
    ∃ P : Tables n m, Normal G P ∧
      0 < law P x ∧ 0 < law P u ∧
      ∀ w, (∀ i ∈ X, w i = x i) → (∀ i ∈ Y, w i = u i) →
        (∀ i ∈ Z, w i = x i ∨ w i = u i) →
        marg (law P) (X ∪ Y ∪ Z) w = 0 := by
  classical
  let ok (i : Fin n) (w : Vec n m) (v : Fin m) :=
    v = d i ∨ (v = x i ∧ ∀ j ∈ G i, w j = x j) ∨
      (v = u i ∧ ∀ j ∈ G i, w j = u j)
  let f (i w v) : ℝ := if ok i w v then 1 else 0
  let c (i w) := ∑ v, f i w v
  let P : Tables n m := fun i w v => f i w v / c i w
  have nn (i w v) : 0 ≤ f i w v := by unfold f; split <;> simp
  have cp (i w) : 0 < c i w := by
    apply lt_of_lt_of_le _ (single_le_sum (f := f i w) (fun _ _ => nn _ _ _) (mem_univ (d i)))
    simp [f,ok]
  have norm : Normal G P := by
    refine ⟨?_,fun i w v => div_nonneg (nn _ _ _) (cp _ _).le,?_⟩
    · intro i w z he
      have e : f i w = f i z := by
        funext v
        have eq (s : Vec n m) : (∀ j ∈ G i, w j = s j) ↔ (∀ j ∈ G i, z j = s j) :=
          forall₂_congr fun j hj => by rw [he j hj]
        simp only [f,ok,eq]
      funext v
      simp only [P,c,e]
    · intro i z
      simp only [P,← sum_div]
      exact div_self (cp _ _).ne'
  have pos (w) (h : ∀ i, ok i w (w i)) : 0 < law P w :=
    prod_pos fun i _ => div_pos (by simp [f,h]) (cp _ _)
  refine ⟨P,norm,pos x (fun i => Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)),
    pos u (fun i => Or.inr (Or.inr ⟨rfl,fun _ _ => rfl⟩)),?_⟩
  intro w hx hy hz
  rw [marg_eq_agree]
  refine sum_eq_zero fun v hv => ?_
  have vw := mem_agree.mp hv
  have xx (i) (hi : i ∈ X) := (vw i (mem_union_left _ (mem_union_left _ hi))).trans (hx i hi)
  have yy (i) (hi : i ∈ Y) := (vw i (mem_union_left _ (mem_union_right _ hi))).trans (hy i hi)
  by_contra hn
  have fits (i) : ok i v (v i) := by
    by_contra he
    exact hn (prod_eq_zero (mem_univ i) (by simp [P,f,he]))
  have nd : ∀ i ∈ ancestors G (X ∪ Y ∪ Z), v i ≠ d i := by
    apply back_prop
    · intro i hi
      rcases mem_union.mp hi with h|h
      · rcases mem_union.mp h with h|h
        · rw [xx i h]; exact (dv i).1.symm
        rw [yy i h]; exact (dv i).2.symm
      rw [vw i (mem_union_right _ h)]
      exact (hz i h).elim (fun e => e.symm ▸ (dv i).1.symm) (fun e => e.symm ▸ (dv i).2.symm)
    intro i hi j hj
    rcases (fits i).resolve_left hi with h|h
    · rw [h.2 _ hj]; exact (dv j).1.symm
    rw [h.2 _ hj]; exact (dv j).2.symm
  apply h
  apply sep_coloring (fun i => i ∈ X ∨ (i ∉ Z ∧ v i = x i))
  · exact fun i hi => Or.inl hi
  · intro i hi
    rintro (hx|⟨nz,e⟩)
    · exact dif i (disjoint_left.mp yz hi) ((xx i hx).symm.trans (yy i hi))
    exact dif i nz (e.symm.trans (yy i hi))
  intro c hc i hi ni j hj nj
  have step (k) (_hk : k ∈ insert c (G c)) (nk : k ∉ Z) :
      (k ∈ X ∨ (k ∉ Z ∧ v k = x k)) ↔ v k = x k :=
    ⟨fun e => e.elim (xx k) And.right,fun e => Or.inr ⟨nk,e⟩⟩
  rw [step i hi ni,step j hj nj]
  have all (s : Vec n m) (h : v c = s c ∧ ∀ j ∈ G c, v j = s j) :
      ∀ k ∈ insert c (G c), v k = s k := by
    intro k hk
    rcases mem_insert.mp hk with rfl|e
    · exact h.1
    exact h.2 k e
  rcases (fits c).resolve_left (nd _ hc) with h|h
  · exact iff_of_true (all _ h _ hi) (all _ h _ hj)
  rw [all _ h _ hi,all _ h _ hj]
  exact iff_of_false (dif i ni).symm (dif j nj).symm

private theorem normal_law {P : Tables n m} (hn : Normal G P)
    {x : Vec n m} (hx : 0 < law P x) (S : Finset (Fin n)) :
    0 < marg (law P) S x :=
  marg_pos (fun w => prod_nonneg fun i _ => hn.2.1 i w _) S hx

private theorem contrast {X Y Z : Finset (Fin n)}
    (xy : Disjoint X Y) (_xz : Disjoint X Z) (yz : Disjoint Y Z)
    (h : ¬ DSep G X Y Z) :
    ∃ (P : Tables n 4) (w : State n), Normal G P ∧
      0 < marg (law P) (X ∪ Z) w ∧
      0 < marg (law P) (Y ∪ Z) w ∧
      marg (law P) (X ∪ Y ∪ Z) w = 0 := by
  let x : State n := fun _ => 0
  let u : State n := fun i => if i ∈ Z then 0 else 1
  let d : State n := fun _ => 3
  obtain ⟨P,np,px,pu,zero⟩ := colored_support yz h x u d
    (by intro i; simp [x,u,d]; split <;> decide)
    (by intro i ni; simp only [x,u,ite_eq_right ni]; decide)
  let w : State n := fun i => if i ∈ Y then 1 else 0
  have hx (i) (hi : i ∈ X) : w i = x i := ite_eq_right (disjoint_left.mp xy hi)
  have hy (i) (hi : i ∈ Y) : w i = u i := by simp [w,u,hi,disjoint_left.mp yz hi]
  have hz (i) (hi : i ∈ Z) : w i = x i := ite_eq_right (disjoint_right.mp yz hi)
  refine ⟨P,w,np,?_,?_,zero w hx hy (fun _ hi => Or.inl (hz _ hi))⟩
  · rw [marg_congr (law P) _ (z := w) (z' := x)
      (fun i hi => (mem_union.mp hi).elim (hx i) (hz i))]
    exact normal_law np px _
  rw [marg_congr (law P) _ (z := w) (z' := u)
    (fun i hi => (mem_union.mp hi).elim (hy i) (fun h => by simp [w,u,h,disjoint_right.mp yz h]))]
  exact normal_law np pu _

private theorem sub_ac {J : Graph (Fin n)} (hG : Acyclic G) (s : J.Sub G) : Acyclic J := by
  obtain ⟨r,h⟩ := hG
  exact ⟨r, fun i j e => h i j (s _ e)⟩

private theorem completeSep {X Y Z : Finset (Fin n)}
    (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z)
    (h : ∀ (M : Model G (fun _ => Fin 4)) (w : State n),
      cond M.joint X (Y ∪ Z) w = cond M.joint X Z w) : DSep G X Y Z := by
  by_contra ne
  obtain ⟨P,w,pn,l,r,z⟩ := contrast xy xz yz ne
  let f (Q : Tables n 4) :=
    marg (law Q) (X ∪ Y ∪ Z) w * marg (law Q) Z w -
    marg (law Q) (X ∪ Z) w * marg (law Q) (Y ∪ Z) w
  have a : Algebraic f :=
    alg_sub (alg_mul (alg_margin _ _) (alg_margin _ _)) (alg_mul (alg_margin _ _) (alg_margin _ _))
  obtain ⟨M,hm⟩ := algebraic_exists (G := G) (by decide : 0 < 4) ({0} : Finset ℕ)
    (fun _ => f) (fun _ => a) (fun _ _ => ⟨P,pn,by
      simp only [f,z,zero_mul,zero_sub,neg_ne_zero]; exact (mul_pos l r).ne'⟩)
  apply hm 0 (mem_singleton_self _)
  have eq := h M w
  rw [cond,cond,← union_assoc,div_eq_div_iff (positive_margin _ _ _).ne'
    (positive_margin _ _ _).ne'] at eq
  exact sub_eq_zero.mpr eq

private theorem moral_region (G : Graph (Fin n)) {X Y Z : Finset (Fin n)}
    (hd : DSep G X Y Z) :
    ∃ P : Fin n → Prop, (∀ i ∈ X, i ∉ Z → P i) ∧ (∀ i ∈ Y, i ∉ Z → ¬ P i) ∧
    (∀ c ∈ ancestors G (X ∪ Y ∪ Z),
     ∀ i ∈ insert c (G c), i ∉ Z → ∀ j ∈ insert c (G c), j ∉ Z → P i → P j) := by
  let S := ancestors G (X ∪ Y ∪ Z)
  let L := addNeighbours G S Z
  let R := L^[n] (X \ Z)
  have hr : L R = R := inflate_iterate_fixed L (fun _ => subset_union_left) _
  have hx : X \ Z ⊆ R := by
    have hh (k : ℕ) : X \ Z ⊆ L^[k] (X \ Z) := by
      induction k with
      | zero => exact Subset.rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans subset_union_left
    exact hh n
  have hy : Disjoint R (Y \ Z) := by simpa only [DSepDir, Fintype.card_fin] using hd.1
  refine ⟨fun i => i ∈ R,fun i h hz => hx (mem_sdiff.mpr ⟨h,hz⟩),
    fun i hi hz hr => disjoint_left.mp hy hr (mem_sdiff.mpr ⟨hi,hz⟩),?_⟩
  intro c hc i hi _ j hj jz hir
  by_cases he : i = j
  · exact he ▸ hir
  rw [← hr]
  simp only [L, addNeighbours, mem_union, mem_filter, mem_univ, true_and]
  have hu : insert c (G c) ⊆ S :=
    insert_subset hc (fun _ e => ancestors_parent_closed G _ hc e)
  refine Or.inr ⟨jz,i,hir,hu hi,hu hj,?_⟩
  rcases mem_insert.mp hi with rfl | hi <;> rcases mem_insert.mp hj with rfl | hj
  · exact (he rfl).elim
  · exact Or.inl hj
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr ⟨c,hc,hi,hj⟩)

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}

private def scope (G : Graph (Fin n)) (H : Finset (Fin n)) :=
  H.biUnion fun c => insert c (G c)
private theorem in_scope {i : Fin n} : i ∈ scope G H ↔ ∃ c ∈ H, i ∈ insert c (G c) :=
  mem_biUnion
private theorem self_scope : H ⊆ scope G H :=
  fun i hi => in_scope.mpr ⟨i,hi,mem_insert_self _ _⟩


/- On a fixed treatment slice the density ratio is P(A) P(B) / P(T,A,B). -/
private noncomputable def bias (M : Model G (fun _ => Fin m)) (A B : Finset (Fin n))
    (t : Fin n) (w : Vec n m) :=
  marg M.joint A w * marg M.joint B w / marg M.joint (insert t (A ∪ B)) w

private theorem mass_identity (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (P : Test G) :
    lhsV H A B t P =
    marg (fun w => (P.M.joint w * ∏ i ∈ H, P.K i w) * bias P.M A B t w) {t} P.x := by
  classical
  have dis : Disjoint (A ∪ B) ({t} : Finset _) := by simp [ta,tb]
  have splitM (f : Vec n P.k → ℝ) (S : Finset (Fin n)) (hs : t ∉ S) :
      ∑ z ∈ off S P.x, marg f (insert t S) z = marg f {t} P.x := by
    induction S using Finset.induction_on with
    | empty => simp [off_empty]
    | @insert a S ha ih =>
      obtain ⟨e,nt⟩ := not_or.mp (mt mem_insert.mpr hs)
      rw [sum_off_insert ha,insert_comm t a]
      simp only [sum_marg_insert f (show a ∉ insert t S by simp [ha,Ne.symm e]), ih nt]
  rw [← splitM (fun w => (P.M.joint w * ∏ i ∈ H, P.K i w) * bias P.M A B t w) (A ∪ B) (by simp [ta,tb]),lhsV]
  apply sum_congr rfl
  intro z hz
  let V := insert t (A ∪ B)
  have eq (w : Vec n P.k) (hw : w ∈ agree V z) : bias P.M A B t w = bias P.M A B t z := by
    have e (S : Finset (Fin n)) (s : S ⊆ V) : marg P.M.joint S w = marg P.M.joint S z :=
      marg_congr _ _ fun _ hi => mem_agree.mp hw _ (s hi)
    rw [bias,bias,e A (subset_union_left.trans (subset_insert _ _)),
      e B (subset_union_right.trans (subset_insert _ _)), e V Subset.rfl]
  have norm : marg P.M.joint ∅ z = 1 := by
    rw [marg_empty,← P.M.doJoint_empty z,P.M.sum_doJoint hG]
  rw [marg_eq_agree (fun w => (P.M.joint w * ∏ i ∈ H, P.K i w) * bias P.M A B t w)]
  rw [sum_congr rfl (fun w hw => congrArg ((P.M.joint w * ∏ i ∈ H, P.K i w) * ·) (eq w hw)),
    ← sum_mul,← marg_eq_agree,cond,cond,union_empty,union_empty,norm,div_one,div_one]
  unfold V bias
  ring

private theorem sep_out {X Y Z : Finset (Fin n)}
    (sub : ∀ i j, j ∈ J i → i ∈ U ∧ j ∈ U)
    (u : X ⊆ U) (v : Disjoint Y U) : DSep J X Y Z := by
  refine sep_coloring (· ∈ U) (fun _ h => u h) (fun _ h => disjoint_left.mp v h) ?_
  intro c _ i hi _ j hj _
  have step (i) (hi : i ∈ insert c (J c)) : i ∈ U ↔ c ∈ U := by
    rcases mem_insert.mp hi with rfl|e
    · rfl
    exact iff_of_true (sub _ _ e).2 (sub _ _ e).1
  exact (step _ hi).trans (step _ hj).symm

private theorem bias_congr (hJ : Acyclic J) (M : Model J (fun _ => Fin m))
    (sub : ∀ i j, j ∈ J i → i ∈ U ∧ j ∈ U) (_tu : t ∈ U)
    (ab : Disjoint A B) (_tb : t ∉ B)
    {x z : Vec n m} (e : ∀ i ∈ U, x i = z i) : bias M A B t x = bias M A B t z := by
  let L := A
  have part (S : Finset (Fin n)) (w : Vec n m) :
      marg M.joint S w = marg M.joint (S ∩ U) w * marg M.joint (S \ U) w := by
    have ds : DSep J (S ∩ U) (S \ U) ∅ := sep_out sub inter_subset_right
      (disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2)
    have h := globalMarkov hJ M ds w
    have norm : marg M.joint ∅ w = 1 := by rw [marg_empty,← M.doJoint_empty w,M.sum_doJoint hJ]
    rw [cond,cond,union_empty,union_empty,norm,div_one,show S ∩ U ∪ S \ U = S by ext; simp] at h
    exact (div_eq_iff (positive_margin _ _ _).ne').mp h
  have red (w : Vec n m) : bias M A B t w =
      marg M.joint (L ∩ U) w * marg M.joint (B ∩ U) w / marg M.joint (insert t (L ∪ B) ∩ U) w := by
    have ds : DSep J (L \ U) (B \ U) ∅ := by
      apply sep_coloring (· ∈ L \ U) (fun _ h => h)
      · exact fun i hi hh => disjoint_left.mp ab
          (mem_sdiff.mp hh).1 (mem_sdiff.mp hi).1
      intro c _ i hi _ j hj _
      have step (i) (hi : i ∈ insert c (J c)) : i ∈ L \ U ↔ c ∈ L \ U := by
        rcases mem_insert.mp hi with rfl|h
        · rfl
        exact iff_of_false (fun h' => (mem_sdiff.mp h').2 (sub _ _ h).2)
          (fun h' => (mem_sdiff.mp h').2 (sub _ _ h).1)
      exact (step _ hi).trans (step _ hj).symm
    have h := globalMarkov hJ M ds w
    have norm : marg M.joint ∅ w = 1 := by rw [marg_empty,← M.doJoint_empty w,M.sum_doJoint hJ]
    rw [cond,cond,union_empty,union_empty,norm,div_one,← union_sdiff_distrib] at h
    change marg M.joint L w * marg M.joint B w / marg M.joint (insert t (A ∪ B)) w = _
    have seteq : insert t (L ∪ B) \ U = (L ∪ B) \ U := by
      ext i
      by_cases h : i = t
      · simp [h,_tu]
      simp [h]
    rw [part L,part B,part (insert t (L ∪ B)),seteq,(div_eq_iff (positive_margin _ _ _).ne').mp h,
      mul_mul_mul_comm, mul_div_mul_right _ _ (mul_pos (positive_margin _ _ _) (positive_margin _ _ _)).ne']
  have f (S : Finset (Fin n)) : marg M.joint (S ∩ U) x = marg M.joint (S ∩ U) z :=
    marg_congr _ _ fun _ h => e _ (mem_inter.mp h).2
  rw [red,red,f,f,f]

private theorem pos_bias (M : Model G (fun _ => Fin m)) (A B : Finset (Fin n))
    (t : Fin n) (x : Vec n m) : 0 < bias M A B t x :=
  div_pos (mul_pos (positive_margin _ _ _) (positive_margin _ _ _)) (positive_margin _ _ _)

/- Pin all variables in the marked families except a, then contrast two
values of a. The two coefficients make the test centered in the row of a. -/
private theorem pinned {M : Model G (fun _ => Fin m)} {x u : Vec n m}
    (hG : Acyclic G) (ha : a ∈ H) (e : ∀ i, i ≠ a → u i = x i) :
    ∃ P : Test G, Center P a ∧
      (∀ (A B : Finset (Fin n)) (t : Fin n), t ∉ A → t ∉ B →
       lhsV H A B t P =
        marg (fun w => M.joint w * bias M A B t w)
          (insert t (scope G H)) x * M.cpt a x (u a) -
        (if u t = x t then marg (fun w => M.joint w * bias M A B t w)
          (insert t (scope G H)) u * M.cpt a x (x a) else 0)) ∧
      (∀ t, u t = x t → rhsV H {t} P =
        marg (M.doJoint {t} x) (scope G H) x * M.cpt a x (u a) -
        marg (M.doJoint {t} x) (scope G H) u * M.cpt a x (x a)) := by
  classical
  let f (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ insert i (G i), j ≠ a → w j = x j then 1 else 0
  let p := M.cpt a x
  let d (v : Fin m) := (if v = x a then p (u a) else 0) - (if v = u a then p (x a) else 0)
  let K (i : Fin n) (w : Vec n m) := f i w * (if i = a then d (w a) else 1)
  have loc (i w z) (h : ∀ j ∈ insert i (G i), w j = z j) : K i w = K i z := by
    have eq : f i w = f i z := by
      unfold f
      congr 1
      exact propext (forall₂_congr fun j hj => by rw [h _ hj])
    by_cases hi : i = a
    · subst i; simp only [K,eq,h _ (mem_insert_self _ _)]
    simp [K,hi,eq]
  have bd (i w) : |K i w| ≤ 1 := by
    have pos (v) : 0 < p v := M.pos _ _ _
    have le (v) : p v ≤ 1 := (single_le_sum (f := p) (fun _ _ => (pos _).le)
      (mem_univ v)).trans_eq (M.norm _ _)
    have b (v) : |d v| ≤ 1 := by
      rw [abs_le]; unfold d
      split_ifs <;> constructor <;> linarith [pos (x a),pos (u a),le (x a),le (u a)]
    unfold K f; split_ifs <;> simp [b]
  let P : Test G := ⟨m,M,x,K,loc,bd⟩
  have cen : Center P a := by
    intro z
    change Vec n m at z
    change (∑ v, M.cpt a z v * K a (Function.update z a v)) = 0
    have fe (v : Fin m) : f a (Function.update z a v) = f a z := by
      unfold f; congr 1
      exact propext (forall₂_congr fun j hj => forall_congr' fun h => by rw [Function.update_of_ne h])
    simp only [K,fe,ite_true,Function.update_self]
    by_cases h : ∀ j ∈ insert a (G a), j ≠ a → z j = x j
    · obtain ⟨r,hr⟩ := hG
      have he : M.cpt a z = p := M.local_ _ _ _ fun j hj =>
        h j (mem_insert_of_mem hj) (ne_of_apply_ne r (hr _ _ hj).ne)
      simp [show f a z = 1 from ite_eq_left h,he,d,mul_sub,mul_ite,sum_sub_distrib]; ring
    simp [show f a z = 0 from ite_eq_right h]
  refine ⟨P,cen,?_,?_⟩
  all_goals
    have prodK (w : Vec n m) :
        (∏ i ∈ H, K i w) =
          (if ∀ i ∈ scope G H, w i = x i then p (u a) else 0) -
          (if ∀ i ∈ scope G H, w i = u i then p (x a) else 0) := by
      simp only [K,prod_mul_distrib,prod_ite_eq',ite_eq_left ha]
      by_cases h : ∀ j ∈ scope G H, j ≠ a → w j = x j
      · have one : (∏ i ∈ H, f i w) = 1 := prod_eq_one fun i hi =>
          ite_eq_left fun j hj => h _ (in_scope.mpr ⟨_,hi,hj⟩)
        have eq (z : Vec n m) (ez : ∀ i, i ≠ a → z i = x i) :
            (∀ i ∈ scope G H, w i = z i) ↔ w a = z a := by
          refine ⟨fun k => k a (self_scope ha),fun k i hi => ?_⟩
          by_cases ne : i = a
          · exact ne.symm ▸ k
          exact (h i hi ne).trans (ez i ne).symm
        simp only [one,one_mul,eq x (fun _ _ => rfl),eq u e,d]
      obtain ⟨j,hj,nj,dj⟩ : ∃ j ∈ scope G H, j ≠ a ∧ w j ≠ x j := by
        by_contra hh; exact h (fun j hj nj => by_contra fun d => hh ⟨j,hj,nj,d⟩)
      obtain ⟨i,hi,ji⟩ := in_scope.mp hj
      rw [prod_eq_zero hi (show f i w = 0 from ite_eq_right (fun g => dj (g j ji nj))),
        zero_mul,ite_eq_right (fun g => dj (g j hj)),
        ite_eq_right (fun g => dj ((g j hj).trans (e j nj))),sub_zero]
  · intro A B t ta tb
    rw [mass_identity hG ta tb]
    change marg (fun w => (M.joint w * ∏ i ∈ H, K i w) * bias M A B t w) {t} x = _
    by_cases et : u t = x t
    · simp only [marg,sum_filter,prodK,ite_eq_left et,sum_mul,← sum_sub_distrib]
      apply sum_congr rfl
      intro w _
      simp only [forall_mem_insert,mem_singleton,forall_eq,et,p]
      split_ifs <;> first | ring1 | tauto
    simp only [marg,sum_filter,prodK,ite_eq_right et,sum_mul,sub_zero]
    apply sum_congr rfl
    intro w _
    have ne (h : w t = x t) (g : ∀ i ∈ scope G H, w i = u i) : False := by
      have eq : t = a := by_contra fun n => et (e _ n)
      exact et ((g t (eq.symm ▸ self_scope ha)).symm.trans h)
    simp only [forall_mem_insert,mem_singleton,forall_eq,p]
    split_ifs <;> first | ring1 | tauto
  · intro t _
    change (∑ w, M.doJoint {t} x w * ∏ i ∈ H, K i w) = _
    simp only [prodK,marg,sum_filter,sum_mul,← sum_sub_distrib]
    apply sum_congr rfl; intro w _
    simp only [p]; split_ifs <;> ring

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}

private def Weak (G : Graph (Fin n)) (H A B : Finset (Fin n)) (t a : Fin n) :=
  ∀ P : Test G, Center P a → lhsV H A B t P = 0 ∨
    (t ∉ H ∧ lhsV H A B t P = rhsV H {t} P)

private theorem weak_exists (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Network G (insert t (R 2 ∪ R 3)) t y)
    (hne : (N.H ∩ insert t (R 2 ∪ R 3)).Nonempty) :
    ∃ a ∈ N.H ∩ insert t (R 2 ∪ R 3), Weak G N.H (R 2) (R 3) t a := by
  by_contra h
  obtain ⟨a,ha⟩ := hne
  apply h
  refine ⟨a,ha,fun P _ => ?_⟩
  rw [tensor_reduction hG hr hv N (fun i hi mu => h ⟨i,hi,fun P c => Or.inl (mu P c)⟩)]
  split <;> simp_all

private theorem weak_t (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ht : t ∈ H) (weak : Weak G H A B t t) : False := by
  let x : State n := fun _ => 0
  let u := Function.update x t 1
  let M : Model G (fun _ => Fin 4) := {
    cpt := fun _ _ _ => 1 / 4
    pos := by intros; norm_num
    local_ := by intros; rfl
    norm := by intros; norm_num
  }
  obtain ⟨P,c,l,_⟩ := pinned (M := M) (x := x) (u := u) hG ht
    (fun i hi => Function.update_of_ne hi _ _)
  have eq := l A B t ta tb
  have ne : u t ≠ x t := by simp [u,x]
  rw [(weak P c).resolve_right (fun h => h.1 ht),ite_eq_right ne,sub_zero] at eq
  exact (mul_pos (marg_pos (fun w => (mul_pos (joint_pos M w) (pos_bias M A B t w)).le) _
    (mul_pos (joint_pos M x) (pos_bias M A B t x))) (M.pos _ _ _)).ne eq

private theorem sink_prop (M : Model J (fun _ => Fin m))
    (sink : ∀ i, a ∉ J i) (ha : a ∈ U) (pa : J a ⊆ U)
    (D : Finset (Fin n)) (na : a ∉ D)
    {x u : Vec n m} (e : ∀ i, i ≠ a → u i = x i) :
    marg (M.doJoint D x) U x * M.cpt a x (u a) =
    marg (M.doJoint D x) U u * M.cpt a x (x a) := by
  classical
  let f (w : Vec n m) := Function.update w a (u a)
  let g (w : Vec n m) := Function.update w a (x a)
  rw [marg_eq_agree,marg_eq_agree,sum_mul,sum_mul]
  apply sum_nbij' f g
  · intro w hw
    apply mem_agree.mpr; intro i hi
    by_cases ia : i = a
    · simp [f,ia]
    rw [e i ia]; exact (Function.update_of_ne ia _ _).trans (mem_agree.mp hw _ hi)
  · intro w hw
    apply mem_agree.mpr; intro i hi
    by_cases ia : i = a
    · simp [g,ia]
    exact (Function.update_of_ne ia _ _).trans ((mem_agree.mp hw _ hi).trans (e _ ia))
  · intro w hw; simp only [f,g,Function.update_idem,← mem_agree.mp hw _ ha,Function.update_eq_self]
  · intro w hw; simp only [f,g,Function.update_idem,← mem_agree.mp hw _ ha,Function.update_eq_self]
  intro w hw
  have ec (i) : M.cpt i (f w) = M.cpt i w :=
    M.local_ _ _ _ fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj (sink i)) _ _
  have act : (∀ i ∈ D, f w i = x i) ↔ ∀ i ∈ D, w i = x i :=
    forall₂_congr fun i hi => by rw [show f w i = w i from Function.update_of_ne (ne_of_mem_of_not_mem hi na) _ _]
  simp only [Model.doJoint,act]
  split
  · have ah : a ∈ univ \ D := by simp [na]
    have pr : (∏ i ∈ (univ \ D).erase a, M.cpt i (f w) (f w i)) =
        ∏ i ∈ (univ \ D).erase a, M.cpt i w (w i) :=
      prod_congr rfl fun i hi => by rw [ec]; unfold f; rw [Function.update_of_ne (ne_of_mem_erase hi)]
    rw [← mul_prod_erase _ _ ah,← mul_prod_erase (univ \ D) (fun i => M.cpt i (f w) (f w i)) ah,
      pr,ec,M.local_ a w x (fun j hj => mem_agree.mp hw j (pa hj)),
      mem_agree.mp hw _ ha,show f w a = u a from Function.update_self _ _ _]
    ring
  simp

/- If a has no children in the subgraph, the contrast cancels under
intervention. The observational contrast therefore forces the change
of weight to be constant as a varies. -/
private theorem weak_bias (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ H) (at' : a ≠ t)
    (weak : Weak G H A B t a) (sub : J.Sub G)
    (inside : ∀ i j, j ∈ J i → i ∈ H) (sink : ∀ i, a ∉ J i)
    (M : Model J (fun _ => Fin m)) {x u : Vec n m} (e : ∀ i, i ≠ a → u i = x i) :
    bias M A B t x = bias M A B t u := by
  classical
  obtain ⟨P,c,l,r⟩ := pinned (M := M.lift sub) hG ha e
  let U := insert t (scope G H)
  have up : J a ⊆ scope G H := fun _ hj => in_scope.mpr ⟨_,ha,mem_insert_of_mem (sub a hj)⟩
  have et := e t at'.symm
  have hz : lhsV H A B t P = 0 := by
    rcases weak P c with h | ⟨_,h⟩
    · exact h
    rw [h,r _ et]
    exact sub_eq_zero.mpr (sink_prop M sink (self_scope ha) up {t} (by simp [at']) e)
  have q := l A B t ta tb
  rw [hz,ite_eq_left et,eq_comm,sub_eq_zero] at q
  have bb (w : Vec n m) :
      marg (fun v => M.joint v * bias M A B t v) U w = marg M.joint U w * bias M A B t w := by
    rw [marg_eq_agree,marg_eq_agree,sum_mul]
    apply sum_congr rfl; intro z hz
    congr 1
    apply bias_congr (sub_ac hG sub) M _ (mem_insert_self t (scope G H)) ab tb (mem_agree.mp hz)
    intro i j hj
    have hi := inside i j hj
    exact ⟨mem_insert_of_mem (self_scope hi),mem_insert_of_mem (in_scope.mpr ⟨_,hi,mem_insert_of_mem (sub _ hj)⟩)⟩
  have q' := sink_prop M sink (show a ∈ U from mem_insert_of_mem (self_scope ha))
    (up.trans (subset_insert _ _)) ∅ (notMem_empty _) e
  rw [M.doJoint_empty] at q'
  change marg (fun v => M.joint v * bias M A B t v) U x * M.cpt a x (u a) =
    marg (fun v => M.joint v * bias M A B t v) U u * M.cpt a x (x a) at q
  rw [bb,bb,mul_right_comm,mul_right_comm (marg M.joint U u),q'] at q
  exact mul_left_cancel₀ (mul_pos (positive_margin M _ _) (M.pos _ _ _)).ne' q

private theorem flat_sep {X Y : Finset (Fin n)} (ax : a ∈ X)
    (xy : Disjoint X Y)
    (eq : ∀ (M : Model J (fun _ => Fin 4)) (x u : State n), (∀ i, i ≠ a → u i = x i) →
      marg M.joint X x * marg M.joint Y x / marg M.joint (X ∪ Y) x =
      marg M.joint X u * marg M.joint Y u / marg M.joint (X ∪ Y) u) :
    DSep J Y {a} (X \ {a}) := by
  have ay := disjoint_left.mp xy ax
  apply DSep.symm
  apply completeSep (by simp [ay]) (by simp) (xy.symm.mono_right sdiff_subset)
  intro M w
  let p := marg M.joint
  have pos (S z) : 0 < p S z := positive_margin M _ _
  have e (v : Fin 4) :
      p X w * p (X ∪ Y) (Function.update w a v) =
      p (X ∪ Y) w * p X (Function.update w a v) := by
    have q := eq M w (Function.update w a v) (fun i ne => Function.update_of_ne ne _ _)
    rw [marg_congr M.joint Y (z := Function.update w a v) (z' := w)
        (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi ay) _ _),
      div_eq_div_iff (pos _ _).ne' (pos _ _).ne',mul_right_comm,mul_right_comm (marg _ _ (Function.update _ _ _))] at q
    rw [mul_comm (p (X ∪ Y) w)]
    exact mul_right_cancel₀ (pos _ _).ne' q
  have tot (S : Finset (Fin n)) (h : a ∈ S) :
      ∑ v, p S (Function.update w a v) = p (S \ {a}) w := by
    have q := sum_marg_insert M.joint (show a ∉ S.erase a by simp) w
    rw [insert_erase h,erase_eq] at q; exact q
  have q := sum_congr (s₁ := univ) rfl (fun v _ => e v)
  rw [← mul_sum,← mul_sum,tot X ax,tot _ (mem_union_left Y ax)] at q
  have e1 : Y ∪ (X \ {a}) = (X ∪ Y) \ {a} := by
    ext i
    have : i ∈ Y → i ≠ a := fun h => ne_of_mem_of_not_mem h ay
    simp only [mem_union,mem_sdiff,mem_singleton]; tauto
  rw [cond,cond,e1,singleton_union,singleton_union,← erase_eq,← erase_eq,insert_erase ax,
    insert_erase (mem_union_left Y ax),div_eq_div_iff (pos _ _).ne' (pos _ _).ne']
  simpa only [erase_eq] using q.symm


private theorem flat_block (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ H) (weak : Weak G H A B t a)
    (sub : J.Sub G) (inside : ∀ i j, j ∈ J i → i ∈ H) (sink : ∀ i, a ∉ J i)
    (aa : a ∈ A) : DSep J (insert t B) {a} (A \ {a}) := by
  have d := disjoint_insert_right.mpr ⟨ta,ab⟩
  apply flat_sep aa d
  intro M x u e
  have ne := ne_of_mem_of_not_mem aa ta
  have h := weak_bias hG ta tb ab ha ne weak sub inside sink M e
  have eu (S : Finset (Fin n)) (ns : a ∉ S) : marg M.joint S u = marg M.joint S x :=
    marg_congr _ _ (fun i hi => e i (ne_of_mem_of_not_mem hi ns))
  have nb := disjoint_left.mp ab aa
  rw [bias,bias,eu B nb, mul_div_right_comm, mul_div_right_comm (marg _ A u)] at h
  rw [union_insert,eu _ (disjoint_left.mp d aa),mul_div_right_comm,mul_div_right_comm (marg _ A u)]
  exact congrArg (· * marg M.joint (insert t B) x)
    (mul_right_cancel₀ (positive_margin M B x).ne' h)

private theorem weak_sep (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ H) (weak : Weak G H A B t a)
    (sub : J.Sub G) (inside : ∀ i j, j ∈ J i → i ∈ H) (sink : ∀ i, a ∉ J i) :
    (a ∈ A → DSep J (insert t B) {a} (A \ {a})) ∧
    (a ∈ B → DSep J (insert t A) {a} (B \ {a})) := by
  refine ⟨flat_block hG ta tb ab ha weak sub inside sink,?_⟩
  have sw : Weak G H B A t a := by
    intro P c
    have eq : lhsV H B A t P = lhsV H A B t P := by
      unfold lhsV
      rw [union_comm B A]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [eq]
    exact weak P c
  exact flat_block hG tb ta ab.symm ha sw sub inside sink
end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

/- These are the nodes that can reach Y without using an arrow out of
V. A tip is a variable in V with an arrow into this set. -/
private def canopy (G : Graph (Fin n)) (V : Finset (Fin n)) (y : Fin n) :=
  ancestors (under G V) {y}

private def Tip (G : Graph (Fin n)) (V : Finset (Fin n)) (y i : Fin n) :=
  i ∈ V ∧ ∃ c ∈ canopy G V y, i ∈ G c

private theorem hidden_top (ny : y ∉ V) (hi : i ∈ canopy G V y) : i ∉ V := by
  intro iv
  have p := (mem_ancestors_singleton_iff _ _ _).mp hi
  exact ny ((reach_from_sink (fun _ e => (mem_sdiff.mp e).2 iv) p) ▸ iv)

private theorem cut_anc (G : Graph (Fin n)) (V : Finset (Fin n)) :
    ancestors (under G V) V = ancestors G V := by
  apply Subset.antisymm
  · exact back_prop _ _ _ (fun _ h => seed_mem_ancestors _ _ h)
      (fun _ hi _ h => ancestors_parent_closed _ _ hi ((sub_under _ _) _ h))
  apply back_prop
  · exact fun _ h => seed_mem_ancestors _ _ h
  intro c hc i e
  by_cases h : i ∈ V
  · exact seed_mem_ancestors _ _ h
  exact ancestors_parent_closed _ _ hc (mem_sdiff.mpr ⟨e,h⟩)

/- Two families in the ancestors of V belong to the same component
when they are joined by arrows whose tails are outside V. We express
connectivity by propagation of arbitrary predicates. -/
private def Clan (G : Graph (Fin n)) (V : Finset (Fin n)) (h i : Fin n) :=
  ∀ P : Fin n → Prop, P h →
    (∀ c ∈ ancestors G V, ∀ p ∈ G c, p ∉ V → (P p ↔ P c)) → P i

private theorem clan_self : Clan G V h h := fun _ h _ => h
private theorem clan_edge (hc : j ∈ ancestors G V) (e : i ∈ G j) (ni : i ∉ V) :
    Clan G V h i ↔ Clan G V h j :=
  ⟨fun l P a b => (b _ hc _ e ni).mp (l P a b),fun l P a b => (b _ hc _ e ni).mpr (l P a b)⟩
private theorem clan_sub (hh : h ∈ ancestors G V) (l : Clan G V h i) :
    i ∈ ancestors G V :=
  l _ hh (fun _ hc _ hp _ => iff_of_true (ancestors_parent_closed _ _ hc hp) hc)

private noncomputable def band (G : Graph (Fin n)) (V : Finset (Fin n)) (h : Fin n) : Finset (Fin n) := by
  classical
  exact (univ : Finset (Fin n)).filter (Clan G V h)

private theorem in_band : i ∈ band G V h ↔ Clan G V h i := by
  classical
  simp [band]

private theorem band_child (hh : h ∈ ancestors G V) (hi : i ∈ band G V h)
    (ni : i ∉ V) : ∃ c ∈ band G V h, i ∈ G c := by
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp (clan_sub hh (in_band.mp hi))
  rcases p.cases_head with rfl|⟨c,e,q⟩
  · exact (ni hv).elim
  have hc := (mem_ancestors_iff_reaches _ _ _).mpr ⟨v,hv,q⟩
  exact ⟨c,in_band.mpr ((clan_edge hc e ni).mp (in_band.mp hi)),e⟩

private theorem build_net (G : Graph (Fin n)) (V H : Finset (Fin n)) (t y : Fin n)
    (start : y ∈ H) (out : ∀ i ∈ H, i ∉ V → i ≠ y → ∃ c ∈ H, i ∈ G c)
    (conn : ∀ P : Fin n → Prop, P y →
      (∀ c ∈ H, ∀ i ∈ G c, i ∉ V → i ∈ H → (P i ↔ P c)) → ∀ i ∈ H, P i) :
    ∃ N : Network G V t y, N.H = H := by
  let E := (univ : Finset (Fin n × Fin n)).filter fun e =>
    e.1 ∈ H ∧ e.2 ∈ H ∧ e.1 ∉ V ∧ e.1 ∈ G e.2
  refine ⟨⟨H,E,start,fun e he => (mem_filter.mp he).2,?_,?_⟩,rfl⟩
  · intro i hi ni ne
    obtain ⟨c,hc,e⟩ := out i hi ni ne
    exact ⟨c,mem_filter.mpr ⟨mem_univ _,hi,hc,ni,e⟩⟩
  intro S ss sy se
  exact Subset.antisymm ss (fun i hi => conn (· ∈ S) sy
    (fun c hc i e ni hi => se (i,c) (mem_filter.mpr ⟨mem_univ _,hi,hc,ni,e⟩)) i hi)

private theorem top_net (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
    (E : Finset (Fin n))
    (out : ∀ i ∈ E, i ∉ V → ∃ c ∈ E, i ∈ G c)
    (conn : ∀ P : Fin n → Prop, (∀ i ∈ canopy G V y, P i) →
      (∀ c ∈ E, ∀ i ∈ G c, i ∉ V → i ∈ E → (P i ↔ P c)) → ∀ i ∈ E, P i) :
    ∃ N : Network G V t y, N.H = canopy G V y ∪ E := by
  let L := canopy G V y
  apply build_net
  · exact mem_union_left _ (seed_mem_ancestors _ _ (mem_singleton_self _))
  · intro i hi ni ne
    rcases mem_union.mp hi with hi|hi
    · rcases ((mem_ancestors_singleton_iff _ _ _).mp hi).cases_head with e|⟨c,e,q⟩
      · exact (ne e).elim
      exact ⟨c,mem_union_left _ ((mem_ancestors_singleton_iff _ _ _).mpr q),(mem_sdiff.mp e).1⟩
    obtain ⟨c,hc,e⟩ := out _ hi ni
    exact ⟨c,mem_union_right _ hc,e⟩
  intro P py cl
  have top : ∀ i ∈ L, P i := by
    intro i hi
    have aux (i) (p : Reach (under G V) i y) : P i := by
      induction p using Relation.ReflTransGen.head_induction_on with
      | refl => exact py
      | head e q ih =>
        have hc := (mem_ancestors_singleton_iff _ _ _).mpr q
        exact (cl _ (mem_union_left _ hc) _ (mem_sdiff.mp e).1 (mem_sdiff.mp e).2
          (mem_union_left _ (ancestors_parent_closed _ _ hc e))).mpr ih
    exact aux _ ((mem_ancestors_singleton_iff _ _ _).mp hi)
  exact fun i hi => (mem_union.mp hi).elim (top i) (conn P top
    (fun _ hc _ e ni hi => cl _ (mem_union_right _ hc) _ e ni (mem_union_right _ hi)) i)

private theorem band_net (t : Fin n) (hh : h ∈ ancestors G V) (ht : h ∈ canopy G V y) :
    ∃ N : Network G V t y, N.H = canopy G V y ∪ band G V h := by
  apply top_net _ _ _ _ _ (fun _ => band_child hh)
  intro P top cl i hi
  refine (in_band.mp hi (fun j => Clan G V h j → P j) (fun _ => top h ht) ?_) (in_band.mp hi)
  -- restrict the propagation to this component
  intro c hc p e np
  by_cases b : Clan G V h c
  · have d := cl _ (in_band.mpr b) p e np (in_band.mpr ((clan_edge hc e np).mpr b))
    exact ⟨fun f _ => d.mp (f ((clan_edge hc e np).mpr b)),fun f _ => d.mpr (f b)⟩
  exact iff_of_true (fun k => (b ((clan_edge hc e np).mp k)).elim) (fun k => (b k).elim)

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

private theorem clan_ind (_hh : h ∈ ancestors G V) (P : Fin n → Prop)
    (cl : ∀ c ∈ band G V h, ∀ p ∈ G c, p ∉ V → (P p ↔ P c))
    (hi : i ∈ band G V h) (hj : j ∈ band G V h) : P i ↔ P j := by
  have eq (c) (_hc : i ∈ band G V h) (b : c ∈ band G V h) : P h ↔ P c := by
    refine in_band.mp b (fun k => Clan G V h k → (P h ↔ P k)) (fun _ => Iff.rfl) ?_ (in_band.mp b)
    intro d hd p e np
    have link : Clan G V h p ↔ Clan G V h d := clan_edge hd e np
    exact ⟨fun f l => (f (link.mpr l)).trans (cl _ (in_band.mpr l) _ e np),
      fun f l => (f (link.mp l)).trans (cl _ (in_band.mpr (link.mp l)) _ e np).symm⟩
  exact (eq _ hi hi).symm.trans (eq _ hi hj)

private theorem band_no {X Z : Finset (Fin n)} (hh : h ∈ ancestors G V)
    (ha : a ∈ band G V h) (av : a ∈ V) (az : a ∉ Z) (xz : Disjoint X Z)
    (ax : a ∉ X) (total : {a} ∪ X ∪ Z = V)
    (keep : ∀ c ∈ band G V h, ∀ p ∈ G c, p ≠ a → p ∈ J c)
    (sep : DSep J X {a} Z) : Disjoint (scope G (band G V h)) X := by
  have anc (c) (hc : c ∈ band G V h) : c ∈ ancestors J V := by
    have u := clan_sub hh (in_band.mp hc)
    rw [← cut_anc] at u
    obtain ⟨v,hv,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp u
    have step (k) (p : Reach (under G V) c k) (q : Reach (under G V) k v) :
        k ∈ band G V h ∧ Reach J c k := by
      induction p with
      | refl => exact ⟨hc,.refl⟩
      | @tail i j r e ih =>
        obtain ⟨hi,p⟩ := ih (q.head e)
        obtain ⟨g,n⟩ := mem_sdiff.mp e
        have aj := (mem_ancestors_iff_reaches G V j).mpr ⟨v,hv,reach_mono (sub_under _ _) q⟩
        have b := in_band.mpr ((clan_edge aj g n).mp (in_band.mp hi))
        exact ⟨b,p.tail (keep _ b _ g (ne_of_mem_of_not_mem av n).symm)⟩
    exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨v,hv,(step v r .refl).2⟩
  obtain ⟨P,pa,px,cl⟩ := moral_region _ sep.symm
  rw [total] at cl
  let Q (c : Fin n) := ∀ k ∈ insert c (J c), k ∉ Z → P k
  have edge (c) (hc : c ∈ band G V h) (p) (hp : p ∈ G c) (nv : p ∉ V) :
      Q p ↔ Q c := by
    have e := keep _ hc _ hp (ne_of_mem_of_not_mem av nv).symm
    have nz : p ∉ Z := fun h => nv (total ▸ mem_union_right _ h)
    exact ⟨fun f k hk nk => cl c (anc _ hc) _ (mem_insert_of_mem e) nz _ hk nk
        (f p (mem_insert_self _ _) nz),
      fun f k hk nk => cl p (ancestors_parent_closed _ _ (anc _ hc) e) _ (mem_insert_self _ _) nz
        _ hk nk (f p (mem_insert_of_mem e) nz)⟩
  have qa : Q a := fun k hk nk => cl _ (anc _ ha) a (mem_insert_self _ _) az _ hk nk
    (pa a (mem_singleton_self _) az)
  refine disjoint_left.mpr ?_
  intro i hi ix
  obtain ⟨c,hc,e⟩ := in_scope.mp hi
  apply px i ix (disjoint_left.mp xz ix)
  apply (clan_ind hh Q edge ha hc).mp qa i _ (disjoint_left.mp xz ix)
  exact mem_insert.mpr ((mem_insert.mp e).imp_right fun g =>
    keep _ hc _ g (ne_of_mem_of_not_mem ix ax))

/- A component touching the outcome region can meet only one
summed set and must avoid the treatment altogether. -/
private theorem band_pure (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (hh : h ∈ ancestors G V) (ht : h ∈ canopy G V y) :
    Disjoint (scope G (band G V h)) (insert t (R 3)) ∨
    Disjoint (scope G (band G V h)) (insert t (R 2)) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  obtain ⟨N,en⟩ := band_net t hh ht
  have non : (N.H ∩ V).Nonempty := by
    rw [← cut_anc] at hh
    obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hh
    have b (i) (r : Reach (under G V) h i) (q : Reach (under G V) i v) : Clan G V h i := by
      induction r with
      | refl => exact clan_self
      | tail _ e ih =>
        exact (clan_edge ((mem_ancestors_iff_reaches _ _ _).mpr
          ⟨v,hv,reach_mono (sub_under _ _) q⟩) (mem_sdiff.mp e).1 (mem_sdiff.mp e).2).mp (ih (q.head e))
    rw [en]
    exact ⟨v,mem_inter.mpr ⟨mem_union_right _ (in_band.mpr (b _ p .refl)),hv⟩⟩
  subst V
  obtain ⟨a,h1,weak⟩ := weak_exists hG hr hv N non
  obtain ⟨ah,av⟩ := mem_inter.mp h1
  have ne : a ≠ t := by rintro rfl; exact weak_t hG ta tb ah weak
  rw [en] at ah
  have ha := (mem_union.mp ah).resolve_left (fun h => hidden_top ny h av)
  let E := band G (insert t (R 2 ∪ R 3)) h
  let J : Graph (Fin n) := fun i => if i ∈ E then G i \ {a} else ∅
  have keep (i) (hi : i ∈ E) (p) (e : p ∈ G i) (n : p ≠ a) : p ∈ J i := by simp [J,hi,e,n]
  have s : J.Sub G := by intro i; unfold J; split; exact sdiff_subset; exact empty_subset _
  have d := weak_sep hG ta tb ab (by rw [en]; exact ah) weak s
    (by intro i j e; rw [en]; apply mem_union_right; by_contra ni; simp [J,show i ∉ E from ni] at e)
    (by intro i; unfold J; split <;> simp)
  rcases mem_union.mp ((mem_insert.mp av).resolve_left ne) with aa|bb
  · left
    have dj := disjoint_insert_left.mpr ⟨ta,ab.symm⟩
    refine band_no hh ha av (by simp) (dj.mono_right sdiff_subset) (disjoint_right.mp dj aa)
      ?_ keep (d.1 aa)
    ext i
    have : i = a → i ∈ R 2 := by rintro rfl; exact aa
    simp only [mem_union,mem_singleton,mem_insert,mem_sdiff]; tauto
  right
  have dj := disjoint_insert_left.mpr ⟨tb,ab⟩
  refine band_no hh ha av (by simp) (dj.mono_right sdiff_subset) (disjoint_right.mp dj bb)
    ?_ keep (d.2 bb)
  ext i
  have : i = a → i ∈ R 3 := by rintro rfl; exact bb
  simp only [mem_union,mem_singleton,mem_insert,mem_sdiff]; tauto

end

section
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
end
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}
private noncomputable def restricted (P : State n → ℝ) (X : Finset (Fin n)) (x w : State n) :=
  if ∀ i ∈ X, w i = x i then P w else 0

private noncomputable def probAt (P : State n → ℝ) (X : Finset (Fin n)) (x : State n)
    (S : Finset (Fin n)) (w : State n) :=
  marg (restricted P X x) S w / marg P S w

private theorem event_product (M : Model J (fun _ => Fin 4)) (x z : State n)
    (X Y S : Finset (Fin n)) (h : X ⊆ S ∨ Y ⊆ S) :
    probAt M.joint (X ∪ Y) x S z =
      probAt M.joint X x S z * probAt M.joint Y x S z := by
  have aux (L D : Finset (Fin n)) (sub : L ⊆ S) :
      probAt M.joint (L ∪ D) x S z = probAt M.joint L x S z * probAt M.joint D x S z := by
    have eq (D : Finset (Fin n)) : probAt M.joint (L ∪ D) x S z =
        if ∀ i ∈ L, z i = x i then probAt M.joint D x S z else 0 := by
      simp only [probAt,marg_eq_agree]
      split
      · next hl =>
          congr 1
          apply sum_congr rfl
          intro w hw
          have e : ∀ i ∈ L, w i = x i := fun i hi => (mem_agree.mp hw i (sub hi)).trans (hl _ hi)
          simp only [restricted,forall_mem_union]; split_ifs <;> tauto
      next hl =>
        apply div_eq_zero_iff.mpr
        left; apply sum_eq_zero; intro w hw
        simp only [restricted,forall_mem_union]
        exact ite_eq_right fun e => hl (fun i hi => (mem_agree.mp hw _ (sub hi)).symm.trans (e.1 _ hi))
    have e := eq ∅
    have z1 : probAt M.joint ∅ x S z = 1 := by
      rw [probAt,show restricted M.joint ∅ x = M.joint by funext w; simp [restricted],div_self (positive_margin M S z).ne']
    rw [union_empty,z1] at e
    rw [eq,e]; split <;> simp
  rcases h with h|h
  · exact aux X Y h
  rw [union_comm,mul_comm]; exact aux Y X h

private theorem event_less (hJ : Acyclic J) (M : Model J (fun _ => Fin 4))
    {X S D : Finset (Fin n)} (h : X ⊆ S ∨ (Disjoint X (D ∪ S) ∧ DSep J X D S))
    (x z : State n) :
    probAt M.joint X x (D ∪ S) z = probAt M.joint X x S z := by
  classical
  rcases h with h|⟨dj,ds⟩
  · have aux (T) (sub : X ⊆ T) :
        probAt M.joint X x T z = if ∀ i ∈ X, z i = x i then 1 else 0 := by

      have m : marg (restricted M.joint X x) T z =
          if ∀ i ∈ X, z i = x i then marg M.joint T z else 0 := by
        rw [marg_eq_agree,marg_eq_agree]; split
        · next he => exact sum_congr rfl fun w hw => ite_eq_left fun i hi =>
            (mem_agree.mp hw _ (sub hi)).trans (he i hi)
        next he =>
          apply sum_eq_zero; intro w hw; unfold restricted; apply ite_eq_right; intro g; apply he
          exact fun i hi => (mem_agree.mp hw _ (sub hi)).symm.trans (g _ hi)
      rw [probAt,m]; split <;> simp [(positive_margin M _ _).ne']
    rw [aux _ (h.trans subset_union_right),aux _ h]
  let u (i : Fin n) := if i ∈ X then x i else z i
  have eq (T : Finset (Fin n)) (sub : T ⊆ D ∪ S) :
      probAt M.joint X x T z = cond M.joint X T u := by
    have eu (i) (hi : i ∈ T) : u i = z i := ite_eq_right (disjoint_right.mp dj (sub hi))
    rw [probAt,cond,marg_congr M.joint T eu]
    congr 1
    simp only [marg,sum_filter,restricted,forall_mem_union]
    apply sum_congr rfl; intro w _
    have a : (∀ i ∈ X, w i = u i) ↔ ∀ i ∈ X, w i = x i :=
      forall₂_congr fun i hi => by simp [u,hi]
    have b : (∀ i ∈ T, w i = u i) ↔ ∀ i ∈ T, w i = z i :=
      forall₂_congr fun i hi => by rw [eu _ hi]
    simp only [a,b]; split_ifs <;> tauto
  rw [eq _ Subset.rfl,eq _ subset_union_right,globalMarkov hJ M ds]

/- Mark just the ancestors reached from Y without crossing V. The two
events can then be evaluated under intervention. If their conditional
probabilities use separate groups, summing with the two weights gives
a product of ordinary probabilities. -/
private theorem top_moment (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (sj : J.Sub G)
    (M : Model J (fun _ => Fin 4)) (x : State n)
    (X Y : Finset (Fin n)) (cov : X ∪ Y ⊆ scope G (canopy G V y))
    (one : X ⊆ V ∨ Y ⊆ V)
    (hx : X ⊆ R 2 ∨ (Disjoint X V ∧ DSep J X (insert t (R 3)) (R 2)))
    (hy : Y ⊆ R 3 ∨ (Disjoint Y V ∧ DSep J Y (insert t (R 2)) (R 3))) :
    marg (M.doJoint {t} x) (X ∪ Y) x =
      marg M.joint X x * marg M.joint Y x := by
  classical
  let H := canopy G V y
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  obtain ⟨N,en⟩ := top_net G V t y ∅ (by simp) (by simp)
  rw [union_empty] at en
  have avoid (i) (hi : i ∈ N.H) := hidden_top ny (show i ∈ canopy G V y from en ▸ hi)
  let K (i : Fin n) (w : State n) : ℝ :=
    if ∀ j ∈ X ∪ Y, j ∈ insert i (G i) → w j = x j then 1 else 0
  have loc (i w z) (h : ∀ j ∈ insert i (G i), w j = z j) : K i w = K i z := by
    unfold K; congr 1
    exact propext (forall₂_congr fun j _ => forall_congr' fun e => by rw [h _ e])
  let P : Test G := ⟨4,M.lift sj,x,K,loc,by intro i w; unfold K; split <;> simp⟩
  have pe (f : State n → ℝ) (w : State n) :
      f w * (∏ i ∈ N.H, K i w) = restricted f (X ∪ Y) x w := by
    unfold restricted
    split
    next h => rw [prod_eq_one (fun i _ => show K i w = 1 from ite_eq_left fun j hj _ => h j hj),mul_one]
    next h =>
      obtain ⟨i,hi,ne⟩ : ∃ i ∈ X ∪ Y, w i ≠ x i := by
        by_contra hn; exact h fun i hi => by_contra fun ne => hn ⟨i,hi,ne⟩
      obtain ⟨c,hc,e⟩ := in_scope.mp (cov hi)
      rw [prod_eq_zero (show c ∈ N.H by rw [en]; exact hc)
        (show K c w = 0 from ite_eq_right fun g => ne (g i hi e)),mul_zero]
  have et : t ∉ N.H := fun h => avoid _ h (by simp [ev])
  have test : (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z * probAt M.joint (X ∪ Y) x V z)) =
      marg (M.doJoint {t} x) (X ∪ Y) x := by
    subst V
    have k := tensor_reduction hG hr hv N
      (fun a ha => (avoid a (mem_inter.mp ha).1 (mem_inter.mp ha).2).elim) P
    rw [ite_eq_right et] at k
    have eq (f : State n → ℝ) : (fun w => f w * ∏ i ∈ N.H, K i w) =
        restricted f (X ∪ Y) x := funext (pe f)
    change (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z * (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w)
        (insert t (R 2 ∪ R 3)) z / _))) =
        ∑ w, M.doJoint {t} x w * ∏ i ∈ N.H, K i w at k
    rw [eq,eq] at k
    exact k.trans (by rw [marg,sum_filter]; apply sum_congr rfl; intro w _; unfold restricted; split_ifs <;> rfl)
  have ac := sub_ac hG sj

  have u : V = insert t (R 2) ∪ R 3 := by rw [ev,insert_union]
  have v : V = insert t (R 3) ∪ R 2 := by rw [ev,insert_union,union_comm (R 3)]
  have ex (z) : probAt M.joint X x V z = probAt M.joint X x (R 2) z := by
    rw [v]; apply event_less ac _ (D := insert t (R 3))
    rwa [← v]
  have ey (z) : probAt M.joint Y x V z = probAt M.joint Y x (R 3) z := by
    rw [u]; apply event_less ac _ (D := insert t (R 2))
    rwa [← u]
  have norm (z) : marg M.joint ∅ z = 1 := by rw [marg_empty,← M.doJoint_empty z,M.sum_doJoint ac]

  have pair (z) : cond M.joint (R 2) ∅ z * (cond M.joint (R 3) ∅ z *
      probAt M.joint (X ∪ Y) x V z) =
      marg (restricted M.joint X x) (R 2) z * marg (restricted M.joint Y x) (R 3) z := by
    rw [event_product _ _ _ _ _ _ one,ex,ey,probAt,probAt,cond,cond,union_empty,union_empty,norm,div_one,div_one]
    rw [mul_left_comm (marg M.joint (R 3) z),mul_div_cancel₀ _ (positive_margin _ _ _).ne',
      ← mul_assoc,mul_div_cancel₀ _ (positive_margin _ _ _).ne']
  have total (U S : Finset (Fin n)) :
      ∑ z ∈ off S x, marg (restricted M.joint U x) S z = marg M.joint U x := by
    simpa [marg_empty,restricted,marg,sum_filter] using
      sum_marg_set (restricted M.joint U x) (show Disjoint S ∅ by simp) x
  rw [← test,split_sum ab,← total X (R 2),← total Y (R 3),mul_sum]
  simp only [pair]
  apply sum_congr rfl
  intro z hz
  rw [sum_mul]
  have e (w : State n) (hw : w ∈ off (R 2) z) :
      marg (restricted M.joint Y x) (R 3) w = marg (restricted M.joint Y x) (R 3) z := by
    simp only [off,mem_filter] at hw
    exact marg_congr _ _ (fun i hi => hw.2 i (disjoint_right.mp ab hi))
  rw [sum_congr rfl (fun w hw => congrArg (marg (restricted M.joint X x) (R 2) w * ·) (e w hw))]
  have zs : ∑ w ∈ off (R 2) z, marg (restricted M.joint X x) (R 2) w = marg M.joint X x := by
    simpa [marg_empty,restricted,marg,sum_filter] using
      sum_marg_set (restricted M.joint X x) (show Disjoint (R 2) ∅ by simp) z
  rw [← sum_mul,← sum_mul,zs,total]
end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}
private theorem marg_no_source (hG : Acyclic G) (M : Model G (fun _ => Fin m))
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

private theorem action_sink (hJ : Acyclic J) (M : Model J (fun _ => Fin 4))
    (sink : ∀ i, t ∉ J i) (nt : t ∉ A) (x : State n) :
    marg (M.doJoint {t} x) A x = marg M.joint A x := by
  apply marg_no_source hJ
  intro h
  obtain ⟨j,hj,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
  exact nt ((reach_from_sink sink p).symm ▸ hj)

private theorem clash (hJ : Acyclic J) (h : ∀ (M : Model J (fun _ => Fin 4)) (x : State n),
    marg M.joint ({i} ∪ {j}) x = marg M.joint {i} x * marg M.joint {j} x)
    (ne : i ≠ j) (p : Reach J a i) (q : Reach J a j) : False := by
  have ds : DSep J {i} {j} ∅ := by
    apply completeSep (by simp [ne]) (by simp) (by simp)
    intro M x
    have norm : marg M.joint ∅ x = 1 := by rw [marg_empty,← M.doJoint_empty x,M.sum_doJoint hJ]
    rw [cond,cond,union_empty,union_empty,norm,div_one,h,mul_div_cancel_right₀ _ (positive_margin _ _ _).ne']
  obtain ⟨P,pi,pj,cl⟩ := moral_region J ds
  let S : Finset (Fin n) := {i} ∪ {j} ∪ ∅
  have aux (v) (hv : v ∈ S) (u) (r : Reach J u v) : P u ↔ P v := by
    induction r using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head e r ih =>
      have m := (mem_ancestors_iff_reaches _ S _).mpr ⟨v,hv,r⟩
      exact Iff.trans ⟨cl _ m _ (mem_insert_of_mem e) (notMem_empty _)
        _ (mem_insert_self _ _) (notMem_empty _),cl _ m _ (mem_insert_self _ _) (notMem_empty _)
        _ (mem_insert_of_mem e) (notMem_empty _)⟩ ih
  exact pj j (by simp) (by simp) ((aux j (by simp [S]) _ q).mp
    ((aux i (by simp [S]) _ p).mpr (pi i (by simp) (by simp))))

private theorem tip_scope (hi : Tip G V y i) : i ∈ scope G (canopy G V y) := by
  obtain ⟨_,c,hc,e⟩ := hi
  exact in_scope.mpr ⟨_,hc,mem_insert_of_mem e⟩

private theorem tip_pre (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (bt : Tip G V y i) (bi : i ∈ R 2 ∪ R 3) :
    ¬ Reach G t i := by
  intro p
  let J := bar G {t}
  have s : J.Sub G := by intro j; unfold J bar; split; exact empty_subset _; exact Subset.rfl
  obtain ⟨r,rank⟩ := id hG
  have p' : Reach J t i := by
    clear bt bi
    induction p with
    | refl => exact .refl
    | @tail v w q e ih =>
      have ne : w ≠ t := ne_of_apply_ne r ((reach_rank rank q).trans_lt (rank _ _ e)).ne'
      exact ih.tail (by simpa [J,bar,ne] using e)

  have nt : t ∉ R 2 ∪ R 3 := by simp [(apart hr).2.1,(apart hr).2.2.1]
  apply clash (sub_ac hG s) _ (ne_of_mem_of_not_mem bi nt) p' (Relation.ReflTransGen.refl)
  intro M x
  have norm : marg M.joint ∅ x = 1 := by
    rw [marg_empty,← M.doJoint_empty x,M.sum_doJoint (sub_ac hG s)]
  have obs : marg (M.doJoint {t} x) {i} x = marg M.joint {i} x := by
    rcases mem_union.mp bi with ai|bi
    · have e := top_moment hG hr hv ev s M x {i} ∅ (by simp [tip_scope bt])
        (Or.inr (empty_subset _)) (Or.inl (singleton_subset_iff.mpr ai)) (Or.inl (empty_subset _))
      simpa only [union_empty,norm,mul_one] using e
    have e := top_moment hG hr hv ev s M x ∅ {i} (by simp [tip_scope bt])
      (Or.inl (empty_subset _)) (Or.inl (empty_subset _)) (Or.inl (singleton_subset_iff.mpr bi))
    simpa only [empty_union,norm,one_mul] using e
  have fac (w : State n) :
      (if ∀ k ∈ ({i} ∪ {t} : Finset _), w k = x k then M.joint w else 0) =
      (if ∀ k ∈ ({i} : Finset _), w k = x k then M.doJoint {t} x w else 0) * M.cpt t x (x t) := by
    have e := M.local_ t w x (by simp [J,bar])
    by_cases h : w t = x t
    · simp only [Model.doJoint,Model.joint,← erase_eq,← mul_prod_erase univ _ (mem_univ t),
        forall_mem_union,mem_singleton,forall_eq,h,e,ite_true,and_true]
      split <;> simp [mul_comm]
    simp [Model.doJoint,h]
  have ft : marg M.joint {t} x = M.cpt t x (x t) := by
    have eq (w : State n) : (if ∀ j ∈ ({t} : Finset _), w j = x j then M.joint w else 0) =
        M.doJoint {t} x w * M.cpt t x (x t) := by
      by_cases e : w t = x t
      · have et := M.local_ t w x (by simp [J,bar])
        simp [Model.doJoint,e,Model.joint,← erase_eq,← mul_prod_erase univ _ (mem_univ t),et,mul_comm]
      simp [Model.doJoint,e]
    rw [marg,sum_filter]
    simp only [mem_singleton,forall_eq] at eq ⊢
    simp only [eq,← sum_mul,M.sum_doJoint (sub_ac hG s),one_mul]
  rw [ft,← obs]
  simp only [marg,sum_filter,sum_mul]
  exact sum_congr rfl fun w _ => fac w


private theorem into_root (root : G t = ∅) (p : Reach G i t) : i = t := by
  rcases p.cases_tail with rfl|⟨j,_,e⟩
  · rfl
  simp [root] at e

private theorem top_source (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3))
    (root : G t = ∅)
    (sj : J.Sub G) (sink : ∀ i, t ∉ J i)
    (si : i ∈ scope G (canopy G V y)) (it : i ≠ t)
    (hi : i ∈ R 2 ∨ (i ∉ V ∧ DSep J {i} (insert t (R 3)) (R 2)))
    (a : Fin n) (p : Reach J a i) :
    (¬ Reach J a t) ∧
    ∀ j ∈ scope G (canopy G V y), j ≠ t → i ≠ j →
      (j ∈ R 3 ∨ (j ∉ V ∧ DSep J {j} (insert t (R 2)) (R 3))) →
      (i ∈ V ∨ j ∈ V) → ¬ Reach J a j := by
  have ac := sub_ac hG sj
  have hx : ({i} : Finset _) ⊆ R 2 ∨
      (Disjoint {i} V ∧ DSep J {i} (insert t (R 3)) (R 2)) := by
    simpa [it] using hi
  constructor
  · intro q
    have e := into_root root (reach_mono sj q)
    subst a
    exact it (reach_from_sink sink p).symm
  intro j sj' jt ij hj one r
  apply clash ac _ ij p r
  intro M x
  have q := top_moment hG hr hv ev sj M x {i} {j} (union_subset (singleton_subset_iff.mpr si) (singleton_subset_iff.mpr sj'))
    (by simpa using one) hx (by simpa using hj)
  rwa [action_sink ac M sink (by simp [jt.symm,it.symm])] at q

/- Keep the part leading from h to the first member a of V, and make
a the only exit. Paths onwards from a avoiding arrows out of T survive. -/
private theorem isolate_path (hG : Acyclic G) (tv : t ∈ V) (_av : a ∈ V)
    (_nh : h ∉ V) (p : Reach (under G V) h a) :
    ∃ J : Graph (Fin n), J.Sub G ∧ (∀ i, t ∉ J i) ∧ Reach J h a ∧
      (∀ j, Reach (under G {t}) a j → Reach J a j) ∧
      ∀ X Z, X ⊆ V → a ∉ X → a ∈ Z → DSep J {h} X Z := by
  classical
  let L := ancestors (under G V) {a}
  let J : Graph (Fin n) := fun i =>
    if i ∈ L then under G V i else under G {t} i \ (L \ {a})
  have sub : J.Sub G := by
    intro i j e
    unfold J at e; split at e
    · exact (mem_sdiff.mp e).1
    exact (mem_sdiff.mp (mem_sdiff.mp e).1).1
  have la : a ∈ L := seed_mem_ancestors _ _ (mem_singleton_self _)
  have only (i) (il : i ∈ L) (iv : i ∈ V) : i = a :=
    reach_from_sink (fun _ e => (mem_sdiff.mp e).2 iv) ((mem_ancestors_singleton_iff _ _ _).mp il)
  refine ⟨J,sub,?_,?_,?_,?_⟩
  · intro i; unfold J; split <;> simp [under,tv]
  · clear _nh; induction p using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | head e q ih =>
      exact ih.head (by simpa only [J,L,ite_eq_left ((mem_ancestors_singleton_iff _ _ _).mpr q)] using e)
  · obtain ⟨r,rank⟩ := id hG
    intro j q
    have le (i) (hi : i ∈ L) : r i ≤ r a :=
      reach_rank rank (reach_mono (sub_under _ _) ((mem_ancestors_singleton_iff _ _ _).mp hi))
    induction q with
    | refl => exact .refl
    | @tail i j q e ih =>
      have gi := reach_mono (sub_under _ _) q
      have ni : i ∉ L \ {a} := by
        intro hi
        exact (not_lt_of_ge (le i (mem_sdiff.mp hi).1))
          (reach_rank_strict rank gi (by simpa [eq_comm] using (mem_sdiff.mp hi).2))
      have nj : j ∉ L := fun hi => (not_lt_of_ge (le _ hi))
        ((reach_rank rank gi).trans_lt (rank _ _ (mem_sdiff.mp e).1))
      exact ih.tail (by rw [show J j = _ from ite_eq_right nj]; exact mem_sdiff.mpr ⟨e,ni⟩)
  intro X Z xv ax az
  apply sep_coloring (· ∈ L)
  · simpa [L,mem_ancestors_singleton_iff] using p
  · exact fun i hi il => ax (only i il (xv hi) ▸ hi)
  intro c _ i hi ni j hj nj
  have edge (i) (hi : i ∈ insert c (J c)) (ni : i ∉ Z) : i ∈ L ↔ c ∈ L := by
    rcases mem_insert.mp hi with rfl|e
    · rfl
    unfold J at e; split at e
    next hc => exact iff_of_true (ancestors_parent_closed _ _ hc e) hc
    next hc => exact iff_of_false (fun h => (mem_sdiff.mp e).2
      (mem_sdiff.mpr ⟨h,by simp [ne_of_mem_of_not_mem az ni |>.symm]⟩)) hc
  exact (edge i hi ni).trans (edge j hj nj).symm

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

private theorem anc_piece (hc : i ∈ ancestors G (insert y V)) :
    i ∈ canopy G V y ∨ i ∈ ancestors G V := by
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  rcases mem_insert.mp hv with rfl|hv
  · rcases reach_under_or_through V p with q|⟨u,hu,q,_⟩
    · exact Or.inl ((mem_ancestors_singleton_iff _ _ _).mpr q)
    exact Or.inr ((mem_ancestors_iff_reaches _ _ _).mpr ⟨u,hu,q⟩)
  exact Or.inr ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,hv,p⟩)

private def Zone (G : Graph (Fin n)) (V : Finset (Fin n)) (y i : Fin n) :=
  i ∈ canopy G V y ∨
    ∃ h ∈ canopy G V y, h ∈ ancestors G V ∧ i ∈ band G V h

private theorem zone_edge (hc : j ∈ ancestors G (insert y V)) (e : i ∈ G j)
    (ni : i ∉ V) : Zone G V y i ↔ Zone G V y j := by
  have top (h : j ∈ canopy G V y) : i ∈ canopy G V y :=
    ancestors_parent_closed _ _ h (mem_sdiff.mpr ⟨e,ni⟩)
  rcases anc_piece hc with h|h
  · exact iff_of_true (Or.inl (top h)) (Or.inl h)
  constructor
  · rintro (hi|⟨v,hv,av,bi⟩)
    · exact Or.inr ⟨i,hi,ancestors_parent_closed _ _ h e,
        in_band.mpr ((clan_edge h e ni).mp clan_self)⟩
    exact Or.inr ⟨v,hv,av,in_band.mpr ((clan_edge h e ni).mp (in_band.mp bi))⟩
  rintro (hj|⟨v,hv,av,bj⟩)
  · exact Or.inl (top hj)
  exact Or.inr ⟨v,hv,av,in_band.mpr ((clan_edge h e ni).mpr (in_band.mp bj))⟩

/- Failure of the outcome removal test places each remaining variable
in a family connected to the outcome. -/
private theorem zone_cover (ny : y ∉ V) (ha : a ∈ V)
    (sep : ¬ DSep G {y} {a} (V \ {a})) :
    ∃ c, Zone G V y c ∧ a ∈ insert c (G c) := by
  by_contra hn
  apply sep
  apply sep_coloring (fun i => Zone G V y i ∧ i ∉ V)
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact ⟨Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _)),ny⟩
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact fun h => h.2 ha
  rw [union_assoc,singleton_union a,← erase_eq,insert_erase ha,singleton_union,erase_eq]
  intro c hc i hi ni j hj nj
  have aux (k) (hk : k ∈ insert c (G c)) (nk : k ∉ V \ {a}) :
      (Zone G V y k ∧ k ∉ V) ↔ Zone G V y c := by
    have f (z : Zone G V y c) : k ∉ V := by
      intro kv
      have e : k = a := by_contra fun ne => nk (mem_sdiff.mpr ⟨kv,by simp [ne]⟩)
      exact hn ⟨c,z,e ▸ hk⟩
    rcases mem_insert.mp hk with rfl|e
    · exact ⟨And.left,fun z => ⟨z,f z⟩⟩
    exact ⟨fun z => (zone_edge hc e z.2).mp z.1,fun z => ⟨(zone_edge hc e (f z)).mpr z,f z⟩⟩
  exact (aux _ hi ni).trans (aux _ hj nj).symm

private theorem red_y (hr : Binding R t y) (red : Reduced G t y (R 2) (R 3))
    (ev : V = insert t (R 2 ∪ R 3)) (ha : a ∈ V) (ne : a ≠ t) :
    ¬ DSep G {y} {a} (V \ {a}) := by
  have ab := (apart hr).2.2.2.2.2
  subst V
  rcases mem_union.mp ((mem_insert.mp ha).resolve_left ne) with aa|bb
  · have e : insert t (R 2 ∪ R 3) \ {a} = insert t (R 2 \ {a} ∪ R 3) := by
      ext i; simp only [mem_sdiff,mem_insert,mem_singleton,mem_union]
      have := disjoint_left.mp ab aa
      grind
    rw [e]; exact (red.1 a aa).2
  have e : insert t (R 2 ∪ R 3) \ {a} = insert t (R 2 ∪ R 3 \ {a}) := by
    ext i; simp only [mem_sdiff,mem_insert,mem_singleton,mem_union]
    have := disjoint_right.mp ab bb
    grind
  rw [e]; exact (red.2 a bb).2

private theorem sink_block {X : Finset (Fin n)}
    (_hh : h ∈ ancestors G V) (ha : a ∈ band G V h) (av : a ∈ V)
    (sink : ∀ c ∈ ancestors G V, a ∉ G c) (xv : X ⊆ V)
    (dis : Disjoint (scope G (band G V h)) X) :
    DSep G X {a} (V \ (insert a X)) := by
  apply DSep.symm
  apply sep_coloring (fun i => i ∈ band G V h ∧ (i = a ∨ i ∉ V))
  · intro i hi; obtain rfl := mem_singleton.mp hi; exact ⟨ha,Or.inl rfl⟩
  · exact fun i hi p => disjoint_left.mp dis (self_scope p.1) hi
  have e : {a} ∪ X ∪ (V \ insert a X) = V := by
    ext i
    have x : i ∈ X → i ∈ V := fun h => xv h
    have a' : i = a → i ∈ V := by rintro rfl; exact av
    simp only [mem_union,mem_insert,mem_sdiff,mem_singleton]; tauto
  rw [e]
  intro c hc i hi ni j hj nj
  have aux (k) (hk : k ∈ insert c (G c)) (nk : k ∉ V \ insert a X) :
      (k ∈ band G V h ∧ (k = a ∨ k ∉ V)) ↔ c ∈ band G V h := by
    by_cases kv : k ∈ V
    · have vv : k = a ∨ k ∈ X := mem_insert.mp (by_contra fun e => nk (mem_sdiff.mpr ⟨kv,e⟩))
      rcases vv with rfl|x
      · have eq := (mem_insert.mp hk).resolve_right (sink _ hc)
        rw [← eq]; simp
      exact iff_of_false (fun z => disjoint_left.mp dis (self_scope z.1) x)
        (fun z => disjoint_left.mp dis (in_scope.mpr ⟨_,z,hk⟩) x)
    simp only [kv,not_false_eq_true,or_true,and_true,in_band]
    rcases mem_insert.mp hk with rfl|e
    · rfl
    exact clan_edge hc e kv
  exact (aux _ hi ni).trans (aux _ hj nj).symm

private theorem terminal_tip (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    (ev : V = insert t (R 2 ∪ R 3)) (ha : a ∈ V) (ne : a ≠ t)
    (sink : ∀ c ∈ ancestors G V, a ∉ G c) : Tip G V y a := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  obtain ⟨c,hc,ac⟩ := zone_cover ny ha (red_y hr red ev ha ne)
  rcases hc with hc|⟨h,ht,hh,bc⟩
  · exact ⟨ha,c,hc,(mem_insert.mp ac).resolve_left (ne_of_mem_of_not_mem ha (hidden_top ny hc))⟩
  have eq := (mem_insert.mp ac).resolve_right (sink c (clan_sub hh (in_band.mp bc)))
  subst c
  have pure := band_pure hG hr hv ev hh ht
  have no (X) (xv : X ⊆ V) (d : Disjoint (scope G (band G V h)) X) :=
    sink_block hh bc ha sink xv d
  exfalso
  have aa := self_scope (G := G) bc
  subst V
  rcases mem_union.mp ((mem_insert.mp ha).resolve_left ne) with h2|h3
  · apply (red.1 a h2).1
    have e : insert t (R 2 ∪ R 3) \ insert a (insert t (R 3)) = R 2 \ {a} := by
      ext i; simp only [mem_sdiff,mem_union,mem_insert,mem_singleton]
      have d : i ∈ R 2 → i ∉ R 3 := fun q => disjoint_left.mp ab q
      grind
    rw [← e]
    exact no _ (insert_subset_insert _ subset_union_right)
      (pure.resolve_right (fun d => disjoint_left.mp d aa (mem_insert_of_mem h2)))
  apply (red.2 a h3).1
  have e : insert t (R 2 ∪ R 3) \ insert a (insert t (R 2)) = R 3 \ {a} := by
    ext i; simp only [mem_sdiff,mem_union,mem_insert,mem_singleton]
    have d : i ∈ R 2 → i ∉ R 3 := fun q => disjoint_left.mp ab q
    grind
  rw [← e]
  exact no _ (insert_subset_insert _ subset_union_left)
    (pure.resolve_left (fun d => disjoint_left.mp d aa (mem_insert_of_mem h3)))

private def Leads (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
    (A : Finset (Fin n)) (i : Fin n) :=
  ∃ v ∈ A, Tip G V y v ∧ Reach (under G {t}) i v

private def Other (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
    (B : Finset (Fin n)) (i : Fin n) :=
  Reach (under G {t}) i t ∨ Leads G V t y B i

/- In a reduced binding, a latest descendant in V is either T or has
an arrow into the ancestors of Y reached without crossing V. -/
private theorem routes (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    (ev : V = insert t (R 2 ∪ R 3)) (hi : i ∈ ancestors G V) :
    Leads G V t y (R 2) i ∨ Other G V t y (R 3) i := by
  classical
  obtain ⟨r,rank⟩ := id hG
  let D := V.filter (Reach G i)
  obtain ⟨k,hk,q⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  obtain ⟨v,hv',mx⟩ := D.exists_max_image r ⟨k,mem_filter.mpr ⟨hk,q⟩⟩
  obtain ⟨vv,p⟩ := mem_filter.mp hv'
  have sink (c) (hc : c ∈ ancestors G V) (e : v ∈ G c) : False := by
    obtain ⟨j,hj,f⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    exact (not_lt_of_ge (mx _ (mem_filter.mpr ⟨hj,(p.tail e).trans f⟩)))
      ((rank _ _ e).trans_le (reach_rank rank f))
  have tt (p : Reach G i t) : Other G V t y (R 3) i :=
    Or.inl (reach_under_of_rank rank _ p fun u hu => Or.inl (by rw [mem_singleton.mp hu]))
  by_cases ne : v = t
  · exact Or.inr (tt (ne ▸ p))
  have tip := terminal_tip hG hr hv red ev vv ne sink
  rcases reach_under_or_through {t} p with q|⟨u,hu,q,_⟩
  · rw [ev] at vv
    rcases mem_union.mp ((mem_insert.mp vv).resolve_left ne) with va|vb
    · exact Or.inl ⟨v,va,tip,q⟩
    exact Or.inr (Or.inr ⟨v,vb,tip,q⟩)
  exact Or.inr (tt (mem_singleton.mp hu ▸ q))

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}
/- Classify ancestors by whether they reach an A tip in the graph
with arrows out of T removed. The moment tests exclude reaching both
an A tip and either T or a B tip. The first member of V reached from
an internal outcome ancestor must respect the same classification. -/
private def PaintOK (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
    (A B : Finset (Fin n)) :=
  (∀ i, Leads G V t y A i → ¬ Other G V t y B i) ∧
  (∀ h ∈ canopy G V y, ∀ i ∈ V, Reach (under G V) h i →
    (i ∈ insert t A → ¬ Other G V t y B i) ∧
    (i ∈ B → ¬ Leads G V t y A i))

private theorem lead_edge (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    (ev : V = insert t (R 2 ∪ R 3))
    (ok : PaintOK G V t y (R 2) (R 3))
    (hj : j ∈ ancestors G V) (e : i ∈ G j) (nt : i ≠ t) :
    Leads G V t y (R 2) i ↔ Leads G V t y (R 2) j := by
  have e' : i ∈ under G {t} j := mem_sdiff.mpr ⟨e,by simp [nt]⟩
  constructor
  · intro hi
    apply (routes hG hr hv red ev hj).resolve_right
    rintro (p|⟨v,hv,tip,q⟩)
    · exact ok.1 _ hi (Or.inl (p.head e'))
    exact ok.1 _ hi (Or.inr ⟨_,hv,tip,q.head e'⟩)
  rintro ⟨v,hv,tip,q⟩
  exact ⟨_,hv,tip,q.head e'⟩

private theorem band_paint (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    (ev : V = insert t (R 2 ∪ R 3))
    (ok : PaintOK G V t y (R 2) (R 3))
    (hh : h ∈ ancestors G V) (ht : h ∈ canopy G V y)
    (si : i ∈ scope G (band G V h)) (iv : i ∈ V) (nt : i ≠ t) :
    Leads G V t y (R 2) i ↔ i ∈ R 2 := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have tv : t ∈ V := by simp [ev]
  have u := hh
  rw [← cut_anc] at u
  obtain ⟨k,kv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp u
  have kb : k ∈ band G V h := by
    have eq (b) (r : Reach (under G V) b k) : Clan G V h b ↔ Clan G V h k := by
      induction r using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | head e q ih =>
        exact (clan_edge ((mem_ancestors_iff_reaches _ _ _).mpr ⟨k,kv,reach_mono (sub_under _ _) q⟩)
          (mem_sdiff.mp e).1 (mem_sdiff.mp e).2).trans ih
    exact in_band.mpr ((eq _ p).mp clan_self)
  have parity : Leads G V t y (R 2) i ↔ Leads G V t y (R 2) k := by
    obtain ⟨c,hc,e⟩ := in_scope.mp si
    have d := clan_sub hh (in_band.mp hc)
    have first : Leads G V t y (R 2) i ↔ Leads G V t y (R 2) c := by
      rcases mem_insert.mp e with rfl|g
      · rfl
      exact lead_edge hG hr hv red ev ok d g nt
    apply first.trans
    exact clan_ind hh _ (fun _ b _ g n =>
      lead_edge hG hr hv red ev ok (clan_sub hh (in_band.mp b)) g
        (ne_of_mem_of_not_mem tv n).symm) hc kb
  obtain ⟨ca,cb⟩ := ok.2 h ht k kv p
  have iv' := iv
  rw [ev] at iv' kv
  rw [parity]
  rcases band_pure hG hr hv ev hh ht with d|d
  · have ia := (mem_union.mp ((mem_insert.mp iv').resolve_left nt)).resolve_right (fun x => disjoint_left.mp d si (mem_insert_of_mem x))
    have ka : k ∈ insert t (R 2) := mem_insert.mpr ((mem_insert.mp kv).imp_right
      (fun h => (mem_union.mp h).resolve_right (fun x => disjoint_left.mp d (self_scope kb) (mem_insert_of_mem x))))
    exact iff_of_true ((routes hG hr hv red ev (clan_sub hh (in_band.mp kb))).resolve_right (ca ka)) ia
  have nk := disjoint_left.mp d (self_scope kb)
  have bk := (mem_union.mp ((mem_insert.mp kv).resolve_left (fun e => nk (mem_insert.mpr
    (Or.inl e))))).resolve_left (fun e => nk (mem_insert_of_mem e))
  exact iff_of_false (cb bk) (fun e => disjoint_left.mp d si (mem_insert_of_mem e))

private theorem painted (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    (ev : V = insert t (R 2 ∪ R 3))
    (ok : PaintOK G V t y (R 2) (R 3))
    (iv : i ∈ V) (nt : i ≠ t) :
    Leads G V t y (R 2) i ↔ i ∈ R 2 := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  obtain ⟨c,hc,e⟩ := zone_cover ny iv (red_y hr red ev iv nt)
  rcases hc with hc|⟨h,ht,hh,b⟩
  · have tip : Tip G V y i := ⟨iv,c,hc,(mem_insert.mp e).resolve_left
      (ne_of_mem_of_not_mem iv (hidden_top ny hc))⟩
    rw [ev] at iv
    rcases mem_union.mp ((mem_insert.mp iv).resolve_left nt) with ia|ib
    · exact iff_of_true ⟨i,ia,tip,.refl⟩ ia
    exact iff_of_false (fun l => ok.1 i l (Or.inr ⟨i,ib,tip,.refl⟩)) (disjoint_right.mp ab ib)
  exact band_paint hG hr hv red ev ok hh ht (in_scope.mpr ⟨_,b,e⟩) iv nt

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

private theorem paint_ok (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (root : G t = ∅) (ev : V = insert t (R 2 ∪ R 3)) :
    PaintOK G V t y (R 2) (R 3) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have tv : t ∈ V := by simp [ev]
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  have pair := disjoint_insert_left.mpr ⟨tb,ab⟩
  constructor
  · rintro i ⟨v,va,tip,q⟩
    have r := top_source hG hr hv ev root (sub_under G {t}) (by intro i; simp [under])
      (tip_scope tip) (ne_of_mem_of_not_mem va ta) (Or.inl va) i q
    rintro (it|⟨j,jb,tj,p⟩)
    · exact r.1 it
    exact r.2 j (tip_scope tj) (ne_of_mem_of_not_mem jb tb)
      (ne_of_mem_of_not_mem va (disjoint_right.mp ab jb)) (Or.inl jb) (Or.inl tip.1) p
  intro h hh i iv p
  have nh := hidden_top ny hh
  have ht := (ne_of_mem_of_not_mem tv nh).symm
  obtain ⟨J,s,sink,q,lift,sep⟩ := isolate_path hG tv iv nh p
  have left : insert t (R 2) ⊆ V := by rw [ev]; exact insert_subset_insert _ subset_union_left
  have right : insert t (R 3) ⊆ V := by rw [ev]; exact insert_subset_insert _ subset_union_right
  constructor
  · intro ia
    have ne : i ≠ t := by
      rintro rfl
      exact ht (into_root root (reach_mono s q))
    have m := (mem_insert.mp ia).resolve_left ne
    have outside : i ∉ insert t (R 3) := by simp [ne,disjoint_left.mp ab m]
    have r := top_source hG hr hv ev root s sink (self_scope hh) ht
      (Or.inr ⟨nh,sep _ _ right outside m⟩) h .refl
    rintro (it|⟨j,jb,tj,pj⟩)
    · exact r.1 (q.trans (lift _ it))
    exact r.2 j (tip_scope tj) (ne_of_mem_of_not_mem jb tb)
      (ne_of_mem_of_not_mem tj.1 nh).symm (Or.inl jb) (Or.inr tj.1) (q.trans (lift _ pj))
  rintro ib ⟨j,ja,tj,pj⟩
  have r := top_source hG hr hv ev root s sink (tip_scope tj) (ne_of_mem_of_not_mem ja ta)
    (Or.inl ja) h (q.trans (lift _ pj))
  exact r.2 h (self_scope hh) ht (ne_of_mem_of_not_mem tj.1 nh)
    (Or.inr ⟨nh,sep _ _ left (disjoint_right.mp pair ib) ib⟩) (Or.inl tj.1) .refl


private theorem pre (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) :
    t ∉ ancestors G (R 2 ∪ R 3) := by
  intro h
  obtain ⟨i,hi,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
  have nt : t ∉ R 2 ∪ R 3 := by simp [(apart hr).2.1,(apart hr).2.2.1]
  have f (v) (m : v ∈ R 2 ∪ R 3) (tip : Tip G (insert t (R 2 ∪ R 3)) y v)
      (q : Reach (under G {t}) i v) : False :=
    tip_pre hG hr hv rfl tip m (p.trans (reach_mono (sub_under _ _) q))
  rcases routes hG hr hv red rfl (seed_mem_ancestors _ _ (mem_insert_of_mem hi)) with
      ⟨v,m,tip,q⟩|q|⟨v,m,tip,q⟩
  · exact f v (mem_union_left _ m) tip q
  · obtain ⟨rank,d⟩ := hG
    exact (not_lt_of_ge (reach_rank d (reach_mono (sub_under _ _) q)))
      (reach_rank_strict d p (ne_of_mem_of_not_mem hi nt).symm)
  exact f v (mem_union_right _ m) tip q

private theorem pre_edge (hG : Acyclic G) (pre : t ∉ ancestors G U)
    (hc : i ∈ ancestors G (insert t U)) (e : j ∈ G i) : j ≠ t := by
  rintro rfl
  obtain ⟨k,hk,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  rcases mem_insert.mp hk with rfl|hk
  · obtain ⟨r,d⟩ := hG
    exact (not_lt_of_ge (reach_rank d p)) (d _ _ e)
  exact pre ((mem_ancestors_iff_reaches _ _ _).mpr ⟨k,hk,p.head e⟩)

/- With a root treatment, the classification separates A from the
treatment and B in the ancestral graph. -/
private theorem no_A (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    (np : t ∉ ancestors G (R 2 ∪ R 3)) (ev : V = insert t (R 2 ∪ R 3)) (ok : PaintOK G V t y (R 2) (R 3)) :
    R 2 = ∅ := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  refine eq_empty_iff_forall_notMem.mpr ?_
  intro a ha
  apply (red.1 a ha).1
  have tV : t ∈ V := by simp [ev]
  have aV : a ∈ V := by simp [ev,ha]
  apply sep_coloring (fun i => ¬ Leads G V t y (R 2) i)
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact fun h => ok.1 _ h (Or.inl .refl)
    have iv : i ∈ V := by simp [ev,hi]
    exact fun h => disjoint_right.mp ab hi ((painted hG hr hv red ev ok iv
      (ne_of_mem_of_not_mem hi tb)).mp h)
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact not_not.mpr ((painted hG hr hv red ev ok aV (ne_of_mem_of_not_mem ha ta)).mpr ha)
  have eq : insert t (R 3) ∪ {a} ∪ (R 2 \ {a}) = V := by
    rw [ev]; ext i
    have h : i = a → i ∈ R 2 := by rintro rfl; exact ha
    simp only [mem_union,mem_insert,mem_sdiff,mem_singleton]; tauto
  rw [eq]
  intro c hc i hi ni j hj nj
  have aux (k) (hk : k ∈ insert c (G c)) (_nk : k ∉ (R 2 \ {a})) :
      Leads G V t y (R 2) k ↔ Leads G V t y (R 2) c := by
    rcases mem_insert.mp hk with rfl|g
    · rfl
    exact lead_edge hG hr hv red ev ok hc g (pre_edge hG np (ev ▸ hc) g)
  exact not_congr ((aux i hi ni).trans (aux j hj nj).symm)

private theorem backdoor (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (v : V = insert t (R 2 ∪ R 3)) :
    DSep (under G {t}) {t} {y} (R 2 ∪ R 3) := by
  obtain ⟨ty,_,_,ya,yb,_⟩ := apart hr
  have ny : y ∉ V := by simp [v,ty.symm,ya,yb]
  have tv : t ∈ V := by simp [v]
  have nt : ¬ Zone G V y t := by
    rintro (ht|⟨h,ht,ah,b⟩)
    · exact hidden_top ny ht tv
    rcases band_pure hG hr hv v ah ht with d|d <;>
      exact disjoint_left.mp d (self_scope b) (mem_insert_self _ _)
  apply DSep.symm
  apply sep_coloring (fun i => Zone G V y i)
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _))
  · simpa using nt
  intro c hc i hi ni j hj nj
  have e : {y} ∪ {t} ∪ (R 2 ∪ R 3) = insert y V := by rw [union_assoc,singleton_union,singleton_union,v]
  rw [e] at hc
  obtain ⟨k,hk,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  have gc := (mem_ancestors_iff_reaches _ _ _).mpr ⟨_,hk,reach_mono (sub_under _ _) p⟩
  have aux (i) (hi : i ∈ insert c (under G {t} c)) (ni : i ∉ R 2 ∪ R 3) :
      Zone G V y i ↔ Zone G V y c := by
    rcases mem_insert.mp hi with rfl|g
    · rfl
    exact zone_edge gc (mem_sdiff.mp g).1 (by rw [v]; simp [ni,show i ≠ t by simpa using (mem_sdiff.mp g).2])
  exact (aux _ hi ni).trans (aux _ hj nj).symm

private theorem avoid_sub {S : Finset (Fin n)} (np : t ∉ ancestors G U)
    (sub : S ⊆ U) : t ∉ ancestors G S := by
  intro h
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
  exact np ((mem_ancestors_iff_reaches _ _ _).mpr ⟨v,sub hv,p⟩)

private theorem root_sep (hG : Acyclic G) (root : G t = ∅)
    (np : t ∉ ancestors G (insert a U)) : DSep G {t} {a} U := by
  have at' : a ≠ t := by
    rintro rfl
    exact np (seed_mem_ancestors _ _ (mem_insert_self _ _))
  apply sep_coloring (· = t) (by simp) (by simp [at'])
  rw [union_assoc,singleton_union,singleton_union]
  intro c hc i hi _ j hj _
  have e (k) (hk : k ∈ insert c (G c)) : k = t ↔ c = t := by
    rcases mem_insert.mp hk with rfl|g
    · rfl
    exact iff_of_false (pre_edge hG np hc g) (by rintro rfl; simp [root] at g)
  exact (e _ hi).trans (e _ hj).symm

/- In the graph with a root treatment, summing over its values
removes it from the conditioning set of an outcome removal. -/
private theorem forget_root (hG : Acyclic G) (root : G t = ∅)
    (np : t ∉ ancestors G (insert a U)) (ty : t ≠ y)
    (ay : a ≠ y) (au : a ∉ U) (yu : y ∉ U)
    (ds : DSep G {y} {a} (insert t U)) : DSep G {a} {y} U := by
  have nt : t ∉ insert a U := fun h => np (seed_mem_ancestors _ _ h)
  obtain ⟨ta,tu⟩ := not_or.mp (mt mem_insert.mpr nt)
  apply completeSep (by simp [ay]) (by simp [au]) (by simp [yu])
  intro M w
  have he (z : State n) :
      cond M.joint {a} (insert t ({y} ∪ U)) z = cond M.joint {a} U z := by
    rw [← union_insert,globalMarkov hG M ds.symm]
    exact globalMarkov hG M (root_sep hG root np).symm z
  have tu' : t ∉ ({y} ∪ U) := by simp [ty,tu]
  have sumOne : ∑ v, cond M.joint {t} ({y} ∪ U) (Function.update w t v) = 1 := by
    have q := sum_cond_added M.joint ∅ ({y} ∪ U) (notMem_empty t) tu' w
    rw [insert_empty,show cond M.joint ∅ ({y} ∪ U) w = 1 by
      rw [cond,empty_union,div_self (positive_margin _ _ _).ne']] at q
    exact q
  rw [← tot M {a} ({y} ∪ U) (by simp [ta] : t ∉ ({a} : Finset _)) tu' w]
  simp only [he,const_cond M.joint (by simp [ta] : t ∉ ({a} : Finset _)) tu,← mul_sum,sumOne,mul_one]

private theorem decompose (ds : DSep G (insert t B) {a} A)
    (ab : Disjoint A B) (na : a ∉ A) : DSep G {a} B A := by
  obtain ⟨P,l,r,h⟩ := moral_region _ ds.symm
  apply sep_coloring P
  · exact fun _ hi => l _ hi (by rwa [mem_singleton.mp hi])
  · exact fun _ hi => r _ (mem_insert_of_mem hi) (disjoint_right.mp ab hi)
  intro c hc i hi ni j hj nj
  have mem : c ∈ ancestors G ({a} ∪ insert t B ∪ A) := by
    obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    have sub : {a} ∪ B ∪ A ⊆ ({a} ∪ insert t B ∪ A) :=
      union_subset_union (union_subset_union Subset.rfl (subset_insert _ _)) Subset.rfl
    exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨v,sub hv,p⟩
  exact ⟨h _ mem _ hi ni _ hj nj,h _ mem _ hj nj _ hi ni⟩

private theorem root_empty (hG : Acyclic G) (root : G t = ∅)
    (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) : R 2 = ∅ ∧ R 3 = ∅ := by
  have np := pre hG hr hv red
  have e := no_A hG hr hv red np rfl (paint_ok hG hr hv root rfl)
  refine ⟨e,eq_empty_iff_forall_notMem.mpr ?_⟩
  intro b hb
  apply (red.2 _ hb).1
  rw [e,insert_empty]
  apply root_sep hG root
  rw [← erase_eq,insert_erase hb]
  exact avoid_sub np subset_union_right

private theorem cut_sub (G : Graph (Fin n)) (t : Fin n) : (bar G {t}).Sub G := by
  intro i
  unfold bar
  split
  · exact empty_subset _
  exact Subset.rfl

private theorem transfer_drop (hG : Acyclic G) (ty : t ≠ y) (ay : a ≠ y)
    (na : a ∉ A) (nb : a ∉ B) (ab : Disjoint A B) (yu : y ∉ A ∪ B)
    (np : t ∉ ancestors G (insert a (A ∪ B)))
    (hd : DSep (bar G {t}) (insert t B) {a} A ∨
          DSep (bar G {t}) {y} {a} (insert t (A ∪ B))) :
    (DSep (bar G {t}) {a} B A ∧ t ∉ ancestors G A ∧ t ∉ ancestors G {a}) ∨
      DSep (bar G {t}) {a} {y} (A ∪ B) := by
  rcases hd with d|d
  · exact Or.inl ⟨decompose d ab na,avoid_sub np (subset_union_left.trans (subset_insert _ _)),
      avoid_sub np (by simp)⟩
  right
  have s := cut_sub G t
  apply forget_root (sub_ac hG s) (by simp [bar]) _ ty ay (by simp [na,nb]) yu d
  intro h
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
  exact np ((mem_ancestors_iff_reaches _ _ _).mpr ⟨v,hv,reach_mono s p⟩)

private theorem dropA2_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D_2 0).HoldsSets G (isolateRole R 0 v) ↔
    (DSep (bar G {t}) {v} (R 3) (R 2 \ {v}) ∧ t ∉ ancestors G (R 2 \ {v}) ∧
      t ∉ ancestors G {v}) ∨ DSep (bar G {t}) {v} {y} ((R 2 \ {v}) ∪ R 3) := by
  have h0 : isolateRole R 0 v 0 = {t} := by
    change remove R 0 v 0 = _
    exact (removed hr 0 v).treatment
  have h1 : isolateRole R 0 v 1 = {y} := (removed hr 0 v).outcome
  have h2 : isolateRole R 0 v 2 = R 2 \ {v} := by
    change Function.update R 2 (R 2 \ {v}) 2 = _
    rw [Function.update_self]
  have h3 : isolateRole R 0 v 3 = R 3 := by
    change Function.update R 2 (R 2 \ {v}) 3 = _
    rw [Function.update_of_ne (by decide)]
  have h4 : isolateRole R 0 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D_2, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4]

private theorem dropB2_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D_2 1).HoldsSets G (isolateRole R 1 v) ↔
    (DSep (bar G {t}) {v} (R 2) (R 3 \ {v}) ∧ t ∉ ancestors G (R 3 \ {v}) ∧
      t ∉ ancestors G {v}) ∨ DSep (bar G {t}) {v} {y} (R 2 ∪ (R 3 \ {v})) := by
  have h1 : isolateRole R 1 v 1 = {y} := (removed hr 1 v).outcome
  have h0 : isolateRole R 1 v 0 = {t} := (removed hr 1 v).treatment
  have h2 : isolateRole R 1 v 2 = R 2 := by
    change Function.update R 3 (R 3 \ {v}) 2 = _
    rw [Function.update_of_ne (by decide)]
  have h3 : isolateRole R 1 v 3 = R 3 \ {v} := by
    change Function.update R 3 (R 3 \ {v}) 3 = _
    rw [Function.update_self]
  have h4 : isolateRole R 1 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D_2, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4]

private theorem cut_drop (hG : Acyclic G) (hr : Binding R t y)
    (np : t ∉ ancestors G (R 2 ∪ R 3))
    (i : Fin 2) (v : Fin n) (hin : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets (bar G {t}) (isolateRole R i v)) :
    (D_2 i).HoldsSets G (isolateRole R i v) := by
  obtain ⟨ty,_,_,ya,yb,ab⟩ := apart hr
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · change v ∈ R 2 at hin
    apply (dropA2_iff G hr _).mpr
    exact transfer_drop hG ty (ne_of_mem_of_not_mem hin ya) (by simp)
      (disjoint_left.mp ab hin) (ab.mono_left sdiff_subset) (by simp [ya,yb])
      (by rwa [← insert_union,← erase_eq,insert_erase hin]) ((dropA_iff _ hr _).mp hd)
  change v ∈ R 3 at hin
  apply (dropB2_iff G hr _).mpr
  have d := (dropB_iff _ hr _).mp hd
  rw [union_comm (R 2)] at d ⊢
  exact transfer_drop hG ty (ne_of_mem_of_not_mem hin yb) (by simp)
    (disjoint_right.mp ab hin) (ab.symm.mono_left sdiff_subset) (by simp [ya,yb])
    (by rwa [← insert_union,← erase_eq,insert_erase hin,union_comm]) d

end

section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/- Run the same reduction first in G and then in the graph with
incoming arrows at t deleted. -/
private theorem reduce_valid (hG : Acyclic G) (P : (Fin 4 → Finset (Fin n)) → Prop)
    (base : ∀ R : Fin 4 → Finset (Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y →
      Reduced G t y (R 2) (R 3) → P R)
    (step : ∀ R : Fin 4 → Finset (Fin n), Binding R t y →
      ∀ (i : Fin 2) (v : Fin n), v ∈ R i.succ.succ →
        (D i).HoldsSets G (isolateRole R i v) → P (remove R i v) → P R)
    (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    P R := by
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases rem : ∃ i : Fin 2, ∃ v ∈ R i.succ.succ,
        (D i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i,v,hin,hd⟩ := rem
      apply step R hr i v hin hd
      refine ih _ ((size_remove i v hin).trans_eq hm) (removed hr i v) ?_ rfl
      intro card M x
      rw [← removal_preserves hG hr i v hin hd, hv card M x]
    · refine base R hr hv ⟨?_,?_⟩
      · intro v h
        exact not_or.mp (fun hh => rem ⟨0,v,h,(dropA_iff G hr v).mpr hh⟩)
      · intro v h
        exact not_or.mp (fun hh => rem ⟨1,v,h,(dropB_iff G hr v).mpr hh⟩)

private theorem cut_pruned (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (np : t ∉ ancestors G (R 2 ∪ R 3)) : Crit.Pruned C_2 D_2 G R := by
  have s := cut_sub G t
  have ac := sub_ac hG s
  have val : SetFormula.ValidAll (bar G {t}) (F.bindSets R) t y :=
    fun card => (hv card).anti s
  refine reduce_valid ac (fun S => t ∉ ancestors G (S 2 ∪ S 3) → Crit.Pruned C_2 D_2 G S)
    ?_ ?_ hr val np
  · intro S hs vs red _
    obtain ⟨e,f⟩ := root_empty ac (by simp [bar]) hs vs red
    exact Crit.Pruned.base _ (by simp [C_2,Crit.HoldsSets,e,f])
  intro S hs i v hin hd ih nt
  have sub (j : Fin 4) : remove S i v j ⊆ S j := by
    by_cases h : j = i.succ.succ
    · subst j
      rw [remove,Function.update_self]
      exact sdiff_subset
    simp [remove, Function.update_of_ne h]
  exact Crit.Pruned.step _ i v hin (cut_drop hG hs nt i v hin hd)
    (ih (avoid_sub nt (union_subset_union (sub 2) (sub 3))))

private theorem regroup_id (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3]] R = R := by
  have hs : ∀ i : Fin 4, (![[0], [1], [2], [3]] : Fin 4 → List (Fin 4)) i = [i] :=
    by decide
  funext i
  simp only [regroup, hs, roleUnion, List.toFinset_cons, List.toFinset_nil,
    biUnion_insert, biUnion_empty, union_empty]


theorem necessary : Formula.SetNecessary F H := by
  intro n G ac R t y hr hv
  refine reduce_valid ac (H n G) ?_ ?_ hr hv
  · intro S hs vs red
    unfold H
    apply GraphCond.Pruned.base
    refine Or.inr (Or.inr ⟨?_,?_⟩)
    · simpa [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, hs.treatment, hs.outcome]
        using backdoor ac hs vs rfl
    · rw [regroup_id]
      exact cut_pruned ac hs vs (pre ac hs vs red)
  intro S _ i v hin hd ih
  exact GraphCond.Pruned.step S i v hin hd ih
end
end Adj
open SetTools
set_option maxHeartbeats 2000000

noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n} {A B : Finset (Fin n)}


/- From here on the binding is explicit. Subgraphs may ignore any edges. -/
def Works (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) :=
  ∀ (card : Fin n → ℕ) (M : Model G (fun i => Fin (card i))) x,
    value M {t} {y} A B x = M.effect t y x

theorem Works.sub (h : Works G t y A B) {J : Graph (Fin n)} (s : J.Sub G) :
    Works J t y A B := fun c M x => h c (M.lift s) x

abbrev St (n : ℕ) := Fin n → Fin 3
abbrev Fee (n : ℕ) := Fin n → St n → Fin 3 → ℕ
def agree {n : ℕ} {card : Fin n → ℕ} (S : Finset (Fin n))
    (z : ∀ i, Fin (card i)) : Finset (∀ i, Fin (card i)) :=
  univ.filter (fun w => ∀ i ∈ S, w i = z i)

theorem mem_agree {n : ℕ} {card : Fin n → ℕ}
    {S : Finset (Fin n)} {z w : ∀ i, Fin (card i)} :
    w ∈ agree S z ↔ ∀ i ∈ S, w i = z i := by
  simp [agree]

theorem marg_eq_agree {n : ℕ} {card : Fin n → ℕ}
    (P : (∀ i, Fin (card i)) → ℝ)
    (S : Finset (Fin n)) (z : ∀ i, Fin (card i)) :
    marg P S z = ∑ w ∈ agree S z, P w := by
  unfold marg
  apply sum_congr ?_ (fun _ _ => rfl)
  ext w
  simp [agree]

theorem compareRare (L N e g h : ℝ) (l : 0 < L) (p : 0 < e) (m : 0 < N)
    (small : N*e < L^4 / 4) (sm : N*e < L/4)
    (lo : (L*e)^3 ≤ g) (hi : h*L ≤ 2*(N*e^4))
    (test : L*g ≤ N*e*(g+h)) : False := by
  have lg := mul_le_mul_of_nonneg_left lo l.le
  have h' : h ≤ g := by
    apply le_of_mul_le_mul_right _ l
    linarith only [hi,lg,mul_pos (pow_pos l 4) (pow_pos p 3),mul_lt_mul_of_pos_right small (show 0 < e^3 by positivity)]
  have gp := lt_of_lt_of_le (show 0 < (L*e)^3 by positivity) lo
  linarith only [test,mul_le_mul_of_nonneg_left h' (mul_pos m p).le,
    mul_lt_mul_of_pos_right sm gp,mul_pos l gp]


/- A local cost k gives a table entry proportional to e^k. The all-ones
row gives A a fixed positive mass. One row of cost one gives a term
of order at least e^3 in the numerator. The rival scores cost at least
four, whereas the interventional probability tends to zero. -/
theorem rareTest (hg : Acyclic G) (hv : Works G t y A B) (ty : t ≠ y)
    (ya : y ∉ A) (yb : y ∉ B) (ab : Disjoint A B)
    (f : Fee n)
    (hloc : ∀ i x x', (∀ j ∈ G i, x j = x' j) → f i x = f i x')
    (hd : ∀ i x, ∃ v, f i x v = 0)
    (z : St n) (zy : z y = 2)
    (base : ∀ i, f i (fun _ => 1) 1 = 0) (za : ∀ i ∈ A, z i = 1)
    (cost : (∑ i, f i z (z i)) = 1)
    (zero : ∀ x : St n, x y = 0 → ∃ i, 4 ≤ f i x (x i))
    (other : ∀ x : St n, x y = 1 → x t = z t → (∀ i ∈ A, x i = 1) →
      ∃ i, 4 ≤ f i x (x i))
    (bad : ∀ x : St n, x t = z t → x y = 2 → (∀ i, i ≠ t → f i x (x i) = 0) → False) :
    False := by
  classical
  let N : ℝ := Fintype.card (St n)
  let L := (1/3 : ℝ)^n
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hl : 0 < L := pow_pos (by norm_num) _
  let e := min 1 (min (L^4/4) (L/4) / N / 2)
  have es : e ≤ 1 := min_le_left _ _
  have hp : 0 < min (L^4/4) (L/4) / N := div_pos (lt_min (by positivity) (by positivity)) hn
  have ep : 0 < e := lt_min one_pos (half_pos hp)
  have sm : N*e < min (L^4/4) (L/4) := by
    rw [mul_comm,← lt_div_iff₀ hn]
    exact (min_le_right _ _).trans_lt (half_lt_self hp)
  let d (i : Fin n) (x : St n) := ∑ v, e ^ f i x v
  have dlo (i x) : 1 ≤ d i x := by
    obtain ⟨v,hv'⟩ := hd i x
    have h := single_le_sum (s := univ) (f := fun v => e ^ f i x v)
      (fun v _ => pow_nonneg ep.le _) (mem_univ v)
    simpa only [hv',pow_zero] using h
  have dhi (i x) : d i x ≤ 3 := by
    have h := sum_le_sum (s := univ) (fun v _ => pow_le_one₀ ep.le es (n := f i x v))
    simpa [d] using h
  have dp (i x) := zero_lt_one.trans_le (dlo i x)
  let M : Model G (fun _ => Fin 3) := {
    cpt := fun i x v => e ^ f i x v / d i x
    local_ := by intro i x x' h; simp only [d,hloc i x x' h]
    pos := fun i x v => div_pos (pow_pos ep _) (dp i x)
    norm := by intro i x; rw [← sum_div]; exact div_self (dp i x).ne'
  }
  have upper (x : St n) (S : Finset (Fin n)) (k : ℕ)
      (h : ∃ i ∈ S, k ≤ f i x (x i)) :
      ∏ i ∈ S, M.cpt i x (x i) ≤ e ^ k := by
    obtain ⟨i,hi,hw⟩ := h
    apply le_trans _ (pow_le_pow_of_le_one ep.le es (hw.trans
      (single_le_sum (f := fun j => f j x (x j)) (fun _ _ => Nat.zero_le _) hi)))
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod₀ (fun i _ => (M.pos _ _ _).le)
      fun j _ => div_le_self (pow_nonneg ep.le _) (dlo j x)
  have lower (x : St n) : e ^ (∑ i, f i x (x i)) * L ≤ M.joint x := by
    rw [show L = ∏ _i : Fin n, (1/3 : ℝ) by simp [L],← prod_pow_eq_pow_sum,
      ← prod_mul_distrib]
    refine prod_le_prod₀ (fun _ _ => mul_nonneg (pow_nonneg ep.le _) (by norm_num)) ?_
    intro i _
    rw [← mul_div_assoc,mul_one]
    exact div_le_div₀ (pow_nonneg ep.le _) le_rfl (dp i x) (dhi i x)
  have up (w : St n) (P : St n → ℝ) (S : Finset (Fin n)) (c : ℝ) (cp : 0 ≤ c)
      (h : ∀ x, (∀ i ∈ S, x i = w i) → P x ≤ c) : marg P S w ≤ N * c := by
    rw [marg_eq_agree]
    calc
      _ ≤ ∑ _x ∈ agree S w, c :=
        sum_le_sum fun x hx => h x (mem_agree.mp hx)
      _ ≤ ∑ _x : St n, c := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => cp)
      _ = _ := by simp [N]
  have u : M.effect t y z ≤ N*e := by
    apply up z _ _ _ ep.le
    intro x hx
    unfold Model.doJoint
    split
    next h =>
      rw [← pow_one e]
      apply upper
      by_contra! no
      exact bad x (h _ (by simp)) ((hx _ (by simp)).trans zy)
        fun i hi => Nat.lt_one_iff.mp (no i (by simp [hi]))
    next => exact ep.le
  have jp (x) : 0 < M.joint x := prod_pos fun _ _ => M.pos _ _ _
  have tot (x) : marg M.joint ∅ x = 1 := by
    rw [marg_empty,← M.doJoint_empty x,M.sum_doJoint hg]
  have low (x w : St n) (S) (h : ∀ i ∈ S, x i = w i) :
      M.joint x ≤ marg M.joint S w :=
    by rw [marg_eq_agree]; exact single_le_sum (fun i _ => (jp i).le) (mem_agree.mpr h)
  have cp (U V) (x : St n) : 0 < cond M.joint U V x := div_pos (joint_pos M _ _) (joint_pos M _ _)
  have cone (U V) (x : St n) : cond M.joint U V x ≤ 1 := by
    rw [cond,div_le_iff₀ (joint_pos M _ _),one_mul,marg_eq_agree,marg_eq_agree]
    exact sum_le_sum_of_subset_of_nonneg (fun i hi => mem_agree.mpr
      (fun j hj => (mem_agree.mp hi) _ (mem_union_right _ hj)))
      (fun i _ _ => (jp i).le)
  have cl (U V) : L*e ≤ cond M.joint U V z := by
    have h := lower z
    rw [cost,pow_one,mul_comm] at h
    apply le_trans (h.trans (low z z (U ∪ V) (fun _ _ => rfl)))
    rw [cond,le_div_iff₀ (joint_pos M _ _)]
    apply mul_le_of_le_one_right (joint_pos M _ _).le
    simpa only [cond,union_empty,tot,div_one] using cone V ∅ z
  have baseL : L ≤ M.joint (fun _ => 1) := by simpa [base] using lower (fun _ => 1)
  have aL : L ≤ cond M.joint A ∅ z := by
    rw [cond,union_empty,tot,div_one]
    exact baseL.trans (low _ _ _ fun i hi => (za _ hi).symm)
  let r := score M {t} {y} A B
  let w (v : Fin 3) := Function.update z y v
  have wp (v) : w v ∈ off {y} z := by
    simp only [w,off,mem_filter,mem_univ,true_and,mem_singleton]
    exact fun _ h => Function.update_of_ne h _ _
  have mp (x : St n) : 0 < mix M {y} A B x :=
    sum_pos (fun _ _ => mul_pos (cp _ _ _) (cp _ _ _)) ⟨x,by simp [off]⟩
  have rp (x) : 0 < r x := mul_pos (cp _ _ _) (mp _)
  have gl : (L*e)^3 ≤ r z := by
    rw [pow_succ,pow_two,mul_comm]
    apply mul_le_mul (cl _ _) _ (by positivity) (cp _ _ _).le
    apply le_trans (mul_le_mul (cl B A) (cl {y} B) (by positivity) (cp _ _ _).le)
    exact single_le_sum (fun _ _ => (mul_pos (cp _ _ _) (cp _ _ _)).le)
      (show z ∈ off B z by simp [off])
  have low0 : r (w 0)*L ≤ N*e^4 := by
    have k := avg_mix M ab (disjoint_singleton_right.mpr ya) (disjoint_singleton_right.mpr yb) (w 0)
    refine le_trans ?_ (show marg M.joint {y} (w 0) ≤ N*e^4 by
      apply up _ _ _ _ (by positivity)
      intro x hx
      obtain ⟨i,hi⟩ := zero x (by rw [hx _ (by simp)]; simp [w])
      exact upper _ _ _ ⟨i,mem_univ _,hi⟩)
    rw [cond,union_empty,tot,div_one] at k
    rw [← k,mul_comm]
    apply le_trans _ (single_le_sum (fun x _ => (mul_pos (cp _ _ x) (mp x)).le)
      (show w 0 ∈ off A (w 0) by simp [off]))
    apply mul_le_mul _ (mul_le_of_le_one_left (mp _).le (cone _ _ _)) (rp _).le (cp _ _ _).le
    rw [fixed_cond M (wp 0) (disjoint_singleton_left.mpr ya) (by simp)]
    exact aL
  have low1 : r (w 1)*L ≤ N*e^4 := by
    have h1 : L ≤ marg M.joint ({y} ∪ A) (w 1) := by
      apply baseL.trans (low _ _ _ ?_)
      intro i hi
      rcases mem_union.mp hi with hi|hi
      · rw [mem_singleton.mp hi]; simp [w]
      rw [agree_off (wp 1) (disjoint_singleton_left.mpr ya) _ hi,za _ hi]
    have h2 : mix M {y} A B (w 1) ≤ 1 := by
      rw [← mix_sum M (disjoint_singleton_left.mpr ya) (disjoint_singleton_left.mpr yb) ab.symm (w 1)]
      exact single_le_sum (fun x _ => (mp x).le) (by simp [off])
    refine le_trans (mul_le_mul (mul_le_of_le_one_right (cp _ _ _).le h2) h1 hl.le
      (cp {t} ({y} ∪ A) (w 1)).le) ?_
    rw [cond,div_mul_cancel₀ _ (massPos M _ _)]
    apply up _ _ _ _ (by positivity)
    intro x hx
    obtain ⟨i,hi⟩ := other x (by rw [hx _ (by simp)]; simp [w])
      (by rw [hx _ (by simp)]; simp [w,ty])
      (fun i hi => (hx i (by simp [hi])).trans
        ((agree_off (wp 1) (disjoint_singleton_left.mpr ya) _ hi).trans (za _ hi)))
    exact upper _ _ _ ⟨i,mem_univ _,hi⟩
  apply compareRare L N e (r z) (r (w 0)+r (w 1)) hl ep hn (lt_min_iff.mp sm).1 (lt_min_iff.mp sm).2
    gl (by linarith only [low0,low1])
  have den (x) : 0 < ∑ v ∈ off {y} x, r v :=
    sum_pos (fun _ _ => rp _) ⟨x,by simp [off]⟩
  rw [← hv (fun _ => 3) M z] at u
  have v : cond M.joint A ∅ z * (r z / ∑ v ∈ off {y} z, r v) ≤ N*e :=
    le_trans (single_le_sum (f := fun x => cond M.joint A ∅ x * (r x / ∑ v ∈ off {y} x, r v))
      (fun x _ => (mul_pos (cp _ _ _) (div_pos (rp _) (den _))).le) (show z ∈ off A z by simp [off])) u
  rw [← mul_div_assoc,div_le_iff₀ (den _)] at v
  have eq : (∑ v ∈ off {y} z, r v) = r z + (r (w 0) + r (w 1)) := by
    rw [← insert_empty_eq y,sum_off_insert (notMem_empty _),off_empty,sum_singleton,Fin.sum_univ_succ,
      Fin.sum_univ_two]
    have h2 : w 2 = z := by unfold w; rw [← zy,Function.update_eq_self]
    change r (w 0) + (r (w 1) + r (w 2)) = _
    rw [h2]; ring
  rw [eq] at v
  exact (mul_le_mul_of_nonneg_right aL (rp _).le).trans v

end

section
variable {n : ℕ} {G : Graph (Fin n)} {t y u : Fin n} {A B : Finset (Fin n)}

def region (G : Graph (Fin n)) (t y : Fin n) (A : Finset (Fin n)) :=
  ancestors (under G {y}) (insert t A)

def Connected (G : Graph (Fin n)) (A R : Finset (Fin n)) (t u : Fin n) :=
  ∀ P : Fin n → Prop, (∀ c ∈ R, ∀ i ∈ insert c (G c), i ∉ A →
    ∀ j ∈ insert c (G c), j ∉ A → (P i ↔ P j)) → P t → P u


/- Inside the ancestors of A and T with outgoing Y edges removed,
nonzero assignments must agree on a choice of row across each family,
except at A. Outside that region the distinguished input u is copied
to Y. Only u pays for the rare value on the second row. -/
theorem sourceConflict (hg : Acyclic G) (hv : Works G t y A B) (ty : t ≠ y)
    (ta : t ∉ A) (ya : y ∉ A) (yb : y ∉ B) (ab : Disjoint A B)
    (hu : u ∈ insert y (region G t y A)) (ua : u ∉ A) (ut : u ≠ t)
    (link : Connected G A (region G t y A) t u)
    (path : Reaches (bar G (region G t y A)) u y) : False := by
  classical
  let R := region G t y A
  have ha : A ⊆ R := fun i hi => ancSelf _ _ (mem_insert_of_mem hi)
  have ht : t ∈ R := ancSelf _ _ (mem_insert_self _ _)
  have hy : y ∉ R := by
    intro h
    obtain ⟨i,hi,hi'⟩ := anc_iff_reaches.mp h
    rcases hi'.cases_head with rfl | ⟨j,e,_⟩
    · simp [Ne.symm ty,ya] at hi
    exact (mem_sdiff.mp e).2 (mem_singleton_self _)
  let L (i) := Reaches (bar G R) u i
  have root : L u := .refl
  have inside (i) (hi : L i) (ir : i ∈ R) : i = u := by
    by_contra ne
    obtain ⟨j,_,hj⟩ := parent_on_path hi ne
    simp [bar,ir] at hj
  let z : St n := fun i => if i ∈ A then 1 else 2
  have za (i) (hi : i ∈ A) : z i = 1 := ite_eq_left hi
  have zb (i) (hi : i ∉ A) : z i = 2 := ite_eq_right hi
  let onPath (i) (x : St n) := ∃ j ∈ G i, L j ∧ x j = 2
  let good (i) (x : St n) (v : Fin 3) :=
    if i ∈ R then
      v = 0 ∨ (v = 1 ∧ ∀ j ∈ G i, x j = 1) ∨ (v = z i ∧ ∀ j ∈ G i, x j = z j)
    else if i = u then v = 1 ∨ v = 2
    else if L i then v = (if onPath i x then 2 else 1)
    else True
  let f : Fee n := fun i x v => if good i x v then (if i = u ∧ v = 2 then 1 else 0) else 4
  have loc (i) (x w : St n) (e : ∀ j ∈ G i, x j = w j) : f i x = f i w := by
    have a : (∀ j ∈ G i, x j = 1) ↔ (∀ j ∈ G i, w j = 1) :=
      forall₂_congr fun j hj => by rw [e j hj]
    have b : (∀ j ∈ G i, x j = z j) ↔ (∀ j ∈ G i, w j = z j) :=
      forall₂_congr fun j hj => by rw [e j hj]
    have c : onPath i x ↔ onPath i w :=
      exists_congr fun j => and_congr_right fun h => by rw [e j h]
    funext v
    simp only [f,good,a,b,c]
  have deflt (i) (x) : ∃ v, f i x v = 0 := by
    by_cases ir : i ∈ R
    · exact ⟨0,by simp [f,good,ir]⟩
    by_cases iu : i = u
    · exact ⟨1,by subst i; simp [f,good,ir]⟩
    exact ⟨if onPath i x then 2 else 1,by simp [f,good,ir,iu]⟩
  have bz (i) : good i z (z i) := by
    by_cases ir : i ∈ R
    · simp [good,ir]
    have ina : i ∉ A := fun h => ir (ha h)
    by_cases iu : i = u
    · simp only [good,ite_eq_right ir,ite_eq_left iu]
      exact Or.inr (zb _ ina)
    by_cases il : L i
    · obtain ⟨j,hj,he⟩ := parent_on_path il iu
      rw [bar,ite_eq_right ir] at he
      have jn : j ∉ A := fun h => ua ((inside j hj (ha h)) ▸ h)
      have op : onPath i z := ⟨j,he,hj,zb _ jn⟩
      simp [good,ir,iu,il,op,zb i ina]
    simp [good,ir,iu,il]
  have cost : (∑ i, f i z (z i)) = 1 := by
    rw [sum_eq_single_of_mem u (mem_univ _)]
    · rw [show f u z (z u) = _ from ite_eq_left (bz u),ite_eq_left ⟨rfl,zb _ ua⟩]
    intro i _ ne
    simp [f,bz,ne]
  have force (i) (x) (h : f i x (x i) < 4) : good i x (x i) := by
    by_contra no
    simp [f,no] at h
  have follow (x : St n) (h : ∀ i, i ∉ R → f i x (x i) < 4) :
      x y = 2 ↔ x u = 2 := by
    have aux (i) (il : L i) (iu : i ≠ u) :
        x i = 2 ↔ onPath i x := by
      have ir : i ∉ R := fun hi => iu (inside _ il hi)
      have g := force i x (h i ir)
      simp only [good,ite_eq_right ir,ite_eq_right iu,ite_eq_left il] at g
      rw [g]; by_cases b : onPath i x <;> simp [b]
    constructor
    · obtain ⟨r,hr⟩ := hg
      suffices ∀ i, L i → x i = 2 → x u = 2 from this y path
      intro i
      induction d : r i using Nat.strong_induction_on generalizing i with
      | ind k ih =>
        intro il h2
        by_cases iu : i = u
        · rwa [iu] at h2
        obtain ⟨j,hj,jl,j2⟩ := (aux i il iu).mp h2
        exact ih _ ((hr i _ hj).trans_eq d) j rfl jl j2
    intro e
    change Reaches (bar G R) u y at path
    clear hu
    suffices ∀ i, L i → x i = 2 from this y path
    intro i il
    induction il with
    | refl => exact e
    | @tail j i hj he ih =>
      by_cases iu : i = u
      · rwa [iu]
      apply (aux i (.tail hj he) iu).mpr
      rw [bar,ite_eq_right (show i ∉ R from fun h => iu (inside i (.tail hj he) h))] at he
      exact ⟨j,he,hj,ih⟩
  apply rareTest hg hv ty ya yb ab f loc deflt z (zb _ ya) _ za cost
  · intro x e
    refine ⟨y,?_⟩
    have no : ¬good y x (x y) := by
      simp only [good,ite_eq_right hy,e]
      split
      · decide
      split <;> decide
    simp [f,no]
  · intro x xy xt xa
    by_contra! lo
    have val (i) (ir : i ∈ R) (ne : x i ≠ 0) :
        (∀ j ∈ insert i (G i), x j = 1) ∨ (∀ j ∈ insert i (G i), x j = z j) := by
      have g := force i x (lo i)
      simp only [good,ite_eq_left ir] at g
      simpa only [forall_mem_insert] using g.resolve_left ne
    have nz (i) (ir : i ∈ R) : x i ≠ 0 := by
      obtain ⟨k,hk,h⟩ := anc_iff_reaches.mp ir
      have init : x k ≠ 0 := by
        rcases mem_insert.mp hk with rfl | hk
        · rw [xt,zb _ ta]; decide
        rw [xa _ hk]; decide
      have aux : i ∈ R ∧ x i ≠ 0 := by
        refine Relation.ReflTransGen.head_induction_on h
          (show k ∈ R ∧ x k ≠ 0 from ⟨ancSelf _ _ hk,init⟩) ?_
        intro j c he _ ih
        have e : j ∈ insert c (G c) := mem_insert_of_mem (mem_sdiff.mp he).1
        refine ⟨paClosed _ _ ih.1 he,?_⟩
        rcases val _ ih.1 ih.2 with v|v
        · rw [v j e]; decide
        rw [v j e]; unfold z; split <;> decide
      exact aux.2
    have xu : x u = 2 := by
      apply link (fun i => x i = 2) _ (xt.trans (zb _ ta))
      intro c hc i hi ni j hj nj
      rcases val c hc (nz c hc) with g|g
      · rw [g i hi,g j hj]
      rw [g i hi,g j hj,zb _ ni,zb _ nj]
    have := (follow x fun i _ => lo i).mpr xu
    rw [xy] at this
    contradiction
  · intro x _ xy h
    have xu := (follow x fun i hi => by rw [h i (fun e => hi (e.symm ▸ ht))]; decide).mp xy
    have he := h _ ut
    simp [f,xu] at he
    split at he <;> contradiction
  · intro i
    have no : ¬ onPath i (fun _ => 1) := by simp [onPath]
    simp [f,good,no]
end

section
variable {n : ℕ} {G : Graph (Fin n)} {t y u : Fin n} {A B : Finset (Fin n)}
theorem sep_coloring {X Y Z : Finset (Fin n)} (P : Fin n → Prop)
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


theorem region_outside {i : Fin n} (h : i ∈ ancestors G ({t} ∪ {y} ∪ A))
    (no : i ∉ region G t y A) : Reaches (bar G (region G t y A)) i y := by
  obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp h
  clear h
  revert no
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro nw
    by_cases wy : v = y
    · rw [wy]
    exact (nw (ancSelf _ _ (by simpa [wy] using hv))).elim
  | @head i j e _ ih =>
    intro ni
    by_cases iy : i = y
    · rw [iy]
    have nj : j ∉ region G t y A := fun hj =>
      ni (paClosed _ _ hj (mem_sdiff.mpr ⟨e,by simp [iy]⟩))
    exact (ih nj).head (by simpa [bar,nj] using e)

theorem separated (hg : Acyclic G) (hv : Works G t y A B) (ty : t ≠ y)
    (ta : t ∉ A) (ya : y ∉ A) (yb : y ∉ B) (ab : Disjoint A B)
    (no : ¬ Reaches (bar G (region G t y A)) t y) :
    DSep G {t} {y} A := by
  let R := region G t y A
  let P i := i ∈ insert y R ∧ Connected G A R t i
  have block (i) (ni : i ∉ A) (p : Reaches (bar G R) i y) : ¬ P i := by
    rintro ⟨h,k⟩
    by_cases e : i = t
    · apply no; rwa [e] at p
    exact sourceConflict hg hv ty ta ya yb ab h ni e k p
  have cl (c) (hc : c ∈ R) (i) (hi : i ∈ insert c (G c)) : i ∈ insert y R := by
    by_cases e : i = y
    · simp [e]
    apply mem_insert_of_mem
    rcases mem_insert.mp hi with rfl|h
    · exact hc
    exact paClosed _ _ hc (mem_sdiff.mpr ⟨h,by simp [e]⟩)
  apply sep_coloring P
  · intro i hi
    rw [mem_singleton.mp hi]
    exact ⟨mem_insert_of_mem (ancSelf _ _ (mem_insert_self _ _)),fun _ _ h => h⟩
  · intro i hi
    rw [mem_singleton.mp hi]
    exact block _ ya .refl
  intro c hc i hi ni j hj nj
  by_cases cr : c ∈ R
  · exact ⟨fun h => ⟨cl _ cr _ hj,fun Q e a => (e _ cr _ hi ni _ hj nj).mp (h.2 Q e a)⟩,
      fun h => ⟨cl _ cr _ hi,fun Q e a => (e _ cr _ hi ni _ hj nj).mpr (h.2 Q e a)⟩⟩
  have k (v) (h : v ∈ insert c (G c)) : Reaches (bar G R) v y := by
    have p := region_outside hc cr
    rcases mem_insert.mp h with rfl|e
    · exact p
    exact .head (by simpa [bar,cr] using e) p
  exact iff_of_false (block _ ni (k _ hi)) (block _ nj (k _ hj))

end

section
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n} {A B : Finset (Fin n)}
theorem noncausal (hg : Acyclic G) (hv : Works G t y A B) (ty : t ≠ y)
    (ta : t ∉ A) (ya : y ∉ A) (yb : y ∉ B) (ab : Disjoint A B)
    (no : ¬ Reaches G t y) : DSep G {t} {y} A := by
  apply separated hg hv ty ta ya yb ab
  exact fun p => no (reaches_sub (fun i => by unfold bar; split <;> simp) p)

end
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) (hG : Acyclic G)
variable {T Y A B : Finset ι}
include hG
theorem mix_marg (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hs : DSep G A B ∅ ∨ DSep G Y B ∅) :
    mix M Y A B = cond M.joint Y ∅ := by
  funext x
  unfold mix
  rcases hs with hs | hs
  · refine Eq.trans ?_ (total_marg M hyb.symm x)
    refine sum_congr rfl fun z _ => ?_
    have he := markov M hG hab.symm (by simp) (by simp) hs.symm z
    rw [union_empty] at he
    rw [he]
  · refine Eq.trans ?_ (avg_ignore M hab.symm hyb.symm (by simp : Disjoint B (∅ : Finset ι)) x)
    refine sum_congr rfl fun z _ => ?_
    have he := markov M hG hyb (by simp) (by simp) hs z
    rw [union_empty] at he
    rw [he]

/-- If T ignores Y given A, the treatment factor cancels. -/
theorem value_marg (hyt : Disjoint Y T) (hya : Disjoint Y A)
    (hyb : Disjoint Y B) (hta : Disjoint T A) (hab : Disjoint A B)
    (hs : DSep G T Y A) (x : ∀ j, V j) :
    value M T Y A B x = cond M.joint Y ∅ x := by
  have e : normalizeY Y (score M T Y A B) = mix M Y A B := by
    apply normalize_factor M hyt hya _ (mix_sum M hya hyb hab.symm)
    intro z
    rw [score, markov M hG hyt.symm hta hya hs]
  rw [value, e, avg_mix M hab hya.symm hyb.symm]
/-- Both factors simplify to the Bayes formula with no conditioning set. -/
theorem value_direct (hyt : Disjoint Y T) (hya : Disjoint Y A)
    (hyb : Disjoint Y B) (hta : Disjoint T A) (hab : Disjoint A B)
    (hs : DSep G T A Y) (hi : DSep G A B ∅ ∨ DSep G Y B ∅) (x : ∀ j, V j) :
    value M T Y A B x = cond M.joint Y T x := by
  have e : normalizeY Y (score M T Y A B) = cond M.joint Y (T ∪ ∅) := by
    apply normalize_bayes M hyt (by simp)
    intro z
    rw [score, union_comm Y A, markov M hG hta hyt.symm hya.symm hs,
      mix_marg M hG hyb hab hi, union_empty]
  rw [value, e, union_empty, avg_ignore M (by simp) hya.symm hta.symm]

end

section
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n} {A B : Finset (Fin n)}

theorem needConn (hg : Acyclic G) (hv : Works G t y A B) (ty : t ≠ y)
    (ta : t ∉ A) (ya : y ∉ A) (yb : y ∉ B) (ab : Disjoint A B)
    (p : Reaches G t y) : ¬ DSep G {t} {y} A := by
  intro h
  let M := signalModel G t
  let x : Fin n → Fin 2 := fun _ => 0
  let w := Function.update x t 1
  have m (z : Fin n → Fin 2) : marg (doAt G t (z t)) {y} z = cond M.joint {y} ∅ z := by
    have e : doAt G t (z t) = M.doJoint {t} z :=
      M.doJoint_congr _ (by simp)
    rw [e]
    exact (hv _ M z).symm.trans (value_marg M hg (by simp [ty.symm]) (by simp [ya])
      (by simp [yb]) (by simp [ta]) ab h z)
  have d := (m w).trans ((condEq M.joint (U := {y}) (W := ∅) (c := t)
    (by simp [ty]) x 1).trans (m x).symm)
  rw [do_single _ _ hg _ _ ty.symm,do_single _ _ hg _ _ ty.symm] at d
  simp [w,x,Function.update_of_ne ty.symm,bitSign,firstMoment_zero G hg] at d
  linarith only [d,firstMoment_pos _ hg _ _ p]


/- Retain just one edge out of T. A causal child reaching A without
going through Y would block every path from T in the graph used by
separated. The signal model in needConn rules this out. -/
theorem clearChild (hg : Acyclic G) (hv : Works G t y A B) (ty : t ≠ y)
    (ta : t ∉ A) (ya : y ∉ A) (yb : y ∉ B) (ab : Disjoint A B)
    {j} (e : t ∈ G j) (p : Reaches G j y) : j ∉ ancestors (under G {y}) A := by
  intro bad
  let J : Graph (Fin n) := fun i => if i = j then G i else under G {t} i
  have sub : J.Sub G := by
    intro i; unfold J; split
    · exact Subset.rfl
    exact sdiff_subset
  have hJ := acyclic_subgraph hg sub
  have avoid := mem_parent_no_reverse hg e
  have cut : (under G {t}).Sub J := by intro i; unfold J; split; exact sdiff_subset; exact Subset.rfl
  have py : Reaches J t y :=
    (reaches_sub cut (reach_cut_out_of_no_reaches p avoid)).head (by simpa [J] using e)
  have h : j ∈ region J t y A := by
    obtain ⟨a,ha,d⟩ := anc_iff_reaches.mp bad
    have s : (under G {y}).Sub G := fun _ => sdiff_subset
    have c : (under (under G {y}) {t}).Sub (under J {y}) := by
      intro i k hk
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hk
      obtain ⟨h₃,h₄⟩ := mem_sdiff.mp h₁
      exact mem_sdiff.mpr ⟨cut i (mem_sdiff.mpr ⟨h₃,h₂⟩),h₄⟩
    exact anc_iff_reaches.mpr ⟨a,mem_insert_of_mem ha,
      reaches_sub c (reach_cut_out_of_no_reaches d (fun r => avoid (reaches_sub s r)))⟩
  apply needConn hJ (hv.sub sub) ty ta ya yb ab py
  apply separated hJ (hv.sub sub) ty ta ya yb ab
  intro d
  rcases d.cases_head with r|⟨i,ei,_⟩
  · exact ty r
  by_cases hi : i ∈ region J t y A
  · simp [bar,hi] at ei
  have ne : i ≠ j := fun r => hi (r.symm ▸ h)
  rw [bar,ite_eq_right hi] at ei
  simp [J,ne,under] at ei

theorem needUnbiased (hg : Acyclic G) (hv : Works G t y A B) (ty : t ≠ y)
    (ta : t ∉ A) (ya : y ∉ A) (yb : y ∉ B) (ab : Disjoint A B)
    (h : DSep G {t} A {y}) (e : DSep G A B ∅ ∨ DSep G {y} B ∅) :
    DSep (under G {t}) {t} {y} ∅ := by
  apply noObsBias hg ty.symm
  intro M x
  rw [← hv _ M x]
  exact (value_direct M hg (by simp [ty.symm]) (by simp [ya]) (by simp [yb]) (by simp [ta]) ab h e x).symm
end

namespace Trial
open Filter Topology
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n} {A B : Finset (Fin n)}
abbrev X (n : ℕ) := Fin n → Fin 4
abbrev Law (n : ℕ) := X n → ℝ
abbrev Net (G : Graph (Fin n)) := Model G (fun _ => Fin 4)
def baseMix (P : Law n) (y : Fin n) (A B : Finset (Fin n)) (x : X n) :=
  ∑ z ∈ off B x, cond P B A z * cond P {y} B z
def rate (P Q : Law n) (y : Fin n) (A B : Finset (Fin n)) (x : X n) :=
  marg Q ({y} ∪ A) x / marg P ({y} ∪ A) x * baseMix P y A B x
def rateSum (P Q : Law n) (y : Fin n) (A B : Finset (Fin n)) (x : X n) :=
  ∑ z ∈ off {y} x, rate P Q y A B z
def doLaw (M : Net G) (t : Fin n) := M.doJoint {t} (fun _ => 3)


/- With constant probability c of the special treatment value, divide
both numerator and denominator by c. Q denotes the intervention law.
The new score is Q(y,a) times the B mixture divided by P(y,a). -/
theorem rateEquation (hv : Works G t y A B) (ty : t ≠ y) (ta : t ∉ A)
    (M : Net G) (c : ℝ) (hc : 0 < c) (h : ∀ x, M.cpt t x 3 = c) (x : X n) (hx : x t = 3) :
    (∑ z ∈ off A x, cond M.joint A ∅ z * (rate M.joint (doLaw M t) y A B z /
      rateSum M.joint (doLaw M t) y A B z)) = marg (doLaw M t) {y} x := by
  have e (z : X n) (hz : z t = 3) : score M {t} {y} A B z =
      c * rate M.joint (doLaw M t) y A B z := by
    have m : marg M.joint ({t} ∪ ({y} ∪ A)) z = c * marg (doLaw M t) ({y} ∪ A) z := by
      simp only [marg,sum_filter,Finset.mul_sum,doLaw,Model.doJoint,mem_union,mem_singleton,
        forall_eq]
      refine sum_congr rfl fun w _ => ?_
      by_cases hw : w t = 3
      · have ee : (∀ i, (i = t ∨ i = y ∨ i ∈ A) → w i = z i) ↔
            (∀ i, (i = y ∨ i ∈ A) → w i = z i) :=
          ⟨fun a i b => a i (.inr b),fun a i b => b.elim (by rintro rfl; exact hw.trans hz.symm) (a i)⟩
        simp only [ee,hw,ite_true,← erase_eq]
        split
        · rw [Model.joint,← mul_prod_erase _ _ (mem_univ t),hw,h]
        simp
      have ee : ¬ (∀ i, (i = t ∨ i = y ∨ i ∈ A) → w i = z i) :=
        fun a => hw ((a t (.inl rfl)).trans hz)
      simp [hw,hz]
    unfold score rate
    rw [cond,m,mul_div_assoc,mul_assoc]
    rfl
  have eq : doLaw M t = M.doJoint {t} x := M.doJoint_congr _ (by simp [hx])
  have v := hv (fun _ => 4) M x
  rw [Model.effect,← eq] at v
  rw [← v]
  refine sum_congr rfl fun z hz => ?_
  have tz := (agree_off hz (disjoint_singleton_right.mpr ta) t (mem_singleton_self _)).trans hx
  unfold normalizeY rateSum
  have d : ∑ w ∈ off {y} z, score M {t} {y} A B w =
      c * ∑ w ∈ off {y} z, rate M.joint (doLaw M t) y A B w := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun w hw => e _ ((agree_off hw (show Disjoint ({y} : Finset _) {t} by simp [ty.symm]) t (mem_singleton_self _)).trans tz)
  rw [d,e z tz,mul_div_mul_left _ _ hc.ne']

abbrev Lim (f : ℝ → ℝ) (a : ℝ) := Tendsto f (𝓝[>] 0) (𝓝 a)
theorem margLim {P : ℝ → Law n} {Q : Law n}
    (h : ∀ x, Lim (fun s => P s x) (Q x)) (U : Finset (Fin n)) (x : X n) :
    Lim (fun s => marg (P s) U x) (marg Q U x) := by
  unfold marg
  exact tendsto_finsetSum _ (fun z _ => h z)

theorem margSub (P : Law n) (hp : ∀ x, 0 ≤ P x) {S Z : Finset (Fin n)} (hs : S ⊆ Z)
    (x : X n) : marg P Z x ≤ marg P S x := by
  rw [marg_eq_agree,marg_eq_agree]
  exact sum_le_sum_of_subset_of_nonneg
    (fun _ h => mem_agree.mpr fun i hi => mem_agree.mp h _ (hs hi)) (fun i _ _ => hp i)

theorem mNonneg {P : Law n} (hp : ∀ x, 0 ≤ P x) (S : Finset (Fin n)) (x : X n) :
    0 ≤ marg P S x := sum_nonneg fun z _ => hp z


/- If a B assignment loses all mass, its mixture contribution tends
to zero by comparison with the weight of that assignment. -/
theorem mixLim {M : ℝ → Net G} {P : Law n}
    (h : ∀ x, Lim (fun s => (M s).joint x) (P x))
    (hp : ∀ x, 0 ≤ P x) (hA : ∀ x, 0 < marg P A x) (y : Fin n) (B : Finset (Fin n)) (x) :
    Lim (fun s => baseMix (M s).joint y A B x) (baseMix P y A B x) := by
  unfold baseMix
  apply tendsto_finsetSum
  intro z _
  have r : Lim (fun s => cond (M s).joint B A z) (cond P B A z) :=
    (margLim h _ z).div (margLim h _ z) (hA z).ne'
  by_cases p : marg P B z = 0
  · have e : marg P (B ∪ A) z = 0 :=
      le_antisymm ((margSub P hp subset_union_left z).trans_eq p) (mNonneg hp _ _)
    have c : cond P B A z = 0 := by rw [cond,e,zero_div]
    rw [c] at r ⊢
    rw [zero_mul]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds r
    · exact Eventually.of_forall fun s => (mul_pos
        (div_pos (joint_pos (M s) _ _) (joint_pos _ _ _))
        (div_pos (joint_pos (M s) _ _) (joint_pos _ _ _))).le
    apply Eventually.of_forall
    intro s
    apply mul_le_of_le_one_right (div_pos (joint_pos _ _ _) (joint_pos _ _ _)).le
    rw [cond,div_le_iff₀ (joint_pos _ _ _),one_mul]
    exact margSub _ (fun w => (prod_pos fun _ _ => (M s).pos _ w _).le) subset_union_right _
  exact r.mul ((margLim h _ z).div (margLim h _ z) p)

theorem limitEquation (hv : Works G t y A B) (ty : t ≠ y) (ta : t ∉ A)
    (M : ℝ → Net G) (P Q : Law n)
    (obs : ∀ x, Lim (fun s => (M s).joint x) (P x))
    (trial : ∀ x, Lim (fun s => doLaw (M s) t x) (Q x))
    (ct : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ c, 0 < c ∧ ∀ x, (M s).cpt t x 3 = c)
    (hp : ∀ x, 0 ≤ P x) (hp0 : ∀ x, 0 < marg P ({y} ∪ A) x)
    (den : ∀ x, rateSum P Q y A B x ≠ 0) (x : X n) (hx : x t = 3) :
    (∑ z ∈ off A x, cond P A ∅ z * (rate P Q y A B z /
      rateSum P Q y A B z)) = marg Q {y} x := by
  have pA (z) := (hp0 z).trans_le (margSub _ hp subset_union_right z)
  have pr (z) : Lim (fun s => rate (M s).joint (doLaw (M s) t) y A B z) (rate P Q y A B z) :=
    ((margLim trial _ z).div (margLim obs _ z) (hp0 z).ne').mul (mixLim obs hp pA _ _ z)
  refine tendsto_nhds_unique_of_eventuallyEq (f := fun s => ∑ z ∈ off A x, cond (M s).joint A ∅ z * (rate (M s).joint (doLaw (M s) t) y A B z / rateSum (M s).joint (doLaw (M s) t) y A B z)) ?_ (margLim trial _ x)
    (ct.mono fun s hs => ?_)
  · exact tendsto_finsetSum _ fun z _ => ((margLim obs _ z).div (margLim obs _ z)
      ((pA z).trans_le (margSub _ hp (empty_subset _) z)).ne').mul
      ((pr z).div (tendsto_finsetSum _ fun w _ => pr w) (den z))
  obtain ⟨c,hc,h⟩ := hs
  exact rateEquation hv ty ta (M s) c hc h x hx

end
end Trial
namespace Trial
open Filter Topology
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n} {A B : Finset (Fin n)}


/- These limiting tables may contain zeros. Validity is invoked only
on positive models obtained by mixing with the uniform table. -/
structure Table (G : Graph (Fin n)) where
  k : Fin n → X n → Fin 4 → ℝ
  loc : ∀ i x w, (∀ j ∈ G i, x j = w j) → k i x = k i w
  pos : ∀ i x v, 0 ≤ k i x v
  norm : ∀ i x, ∑ v, k i x v = 1

def Table.law (K : Table G) (x : X n) := ∏ i, K.k i x (x i)
theorem Table.nn (K : Table G) (x) : 0 ≤ K.law x := prod_nonneg fun _ _ => K.pos _ _ _

def smooth (K : Table G) (s : ℝ) : Net G where
  cpt i x v := if 0 < s ∧ s ≤ 1 then (1-s)*K.k i x v + s/4 else 1/4
  local_ i x w h := by simp only [K.loc i x w h]
  pos i x v := by
    split
    next h => exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h.2)
      (K.pos _ _ _)) (by have := h.1; positivity)
    norm_num
  norm i x := by
    by_cases h : 0 < s ∧ s ≤ 1
    · simp [h,sum_add_distrib,← Finset.mul_sum,K.norm]; ring
    norm_num [h]

theorem smoothLim (K : Table G) (i x v) :
    Lim (fun s => (smooth K s).cpt i x v) (K.k i x v) := by
  have a : Lim (fun s => s) 0 := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have b := ((tendsto_const_nhds (x := (1:ℝ))).sub a).mul (tendsto_const_nhds (x := K.k i x v))
  have h := b.add (a.div_const 4)
  simp only [sub_zero,one_mul,zero_div,add_zero] at h
  exact h.congr' (eventually_of_mem (Ioc_mem_nhdsGT zero_lt_one) fun s hs =>
    (ite_eq_left (show 0 < s ∧ s ≤ 1 from hs)).symm)

theorem jointLim (K : Table G) (x : X n) : Lim (fun s => (smooth K s).joint x) (K.law x) :=
  tendsto_finsetProd _ fun i _ => smoothLim K i x (x i)

theorem Table.total (hg : Acyclic G) (K : Table G) (x : X n) : marg K.law ∅ x = 1 := by
  apply tendsto_nhds_unique_of_eventuallyEq (margLim (jointLim K) _ x) tendsto_const_nhds
  apply Eventually.of_forall
  intro s
  dsimp only
  rw [marg_empty,← (smooth K s).doJoint_empty x,Model.sum_doJoint _ hg]

theorem Table.unchanged (hg : Acyclic G) (K L : Table G) (S : Finset (Fin n))
    (h : ∀ i ∈ ancestors G S, K.k i = L.k i) (x : X n) :
    marg K.law S x = marg L.law S x := by
  apply tendsto_nhds_unique_of_eventuallyEq (margLim (jointLim K) _ x) (margLim (jointLim L) _ x)
  apply Eventually.of_forall
  intro s
  dsimp only
  rw [marginalAnc hg _ (fun _ => paClosed G S) (ancSelf G S),marginalAnc hg _ (fun _ => paClosed G S) (ancSelf G S)]
  exact sum_congr rfl fun z _ => prod_congr rfl fun i hi => by simp only [smooth,h i hi]

structure Dist where
  p : Fin 4 → ℝ
  nn : ∀ i, 0 ≤ p i
  tot : ∑ i, p i = 1

def point (v : Fin 4) : Dist where
  p i := if i = v then 1 else 0
  nn _ := by split <;> norm_num
  tot := by simp

def flat : Dist where
  p _ := 1/4
  nn _ := by norm_num
  tot := by norm_num

-- Intermediates on directed treatment-outcome paths receive the extra value.
def wire (G : Graph (Fin n)) (t y i : Fin n) :=
  i ≠ y ∧ Reaches G t i ∧ Reaches G i y

def active (G : Graph (Fin n)) (t y i : Fin n) (x : X n) :=
  ∃ j ∈ G i, wire G t y j ∧ x j = 3

def run (K : Table G) (t y : Fin n) (d : Dist) (trial : Bool) : Table G := by
  classical
  exact {
    k := fun i x =>
      if trial ∨ (i ≠ t ∧ active G t y i x) then
        if i = y then d.p else if wire G t y i then (point 3).p else K.k i x
      else K.k i x
    loc := by
      intro i x w h
      have e : active G t y i x ↔ active G t y i w :=
        exists_congr fun j => and_congr_right fun hj => by rw [h j hj]
      simp only [e,K.loc i x w h]
    pos := by
      intro i x v
      split_ifs <;> first | exact K.pos _ _ _ | exact d.nn _ | exact (point 3).nn _
    norm := by
      intro i x
      split_ifs <;> first | exact K.norm _ _ | exact d.tot | exact (point 3).tot
  }

def Allowed (G : Graph (Fin n)) (t y i : Fin n) (v : Fin 4) :=
  ¬ (wire G t y i ∧ v = 3)

def Regular (K : Table G) (t y : Fin n) :=
  ∀ i x v, K.k i x v ≠ 0 ↔ Allowed G t y i v


/- The earliest occurrence of 3 on a wire has probability zero in
the observational limit. Under the intervention the earliest failure
to propagate 3 has probability zero instead. -/
theorem runObs (hg : Acyclic G) (K : Table G) (reg : Regular K t y) (d : Dist) :
    (run K t y d false).law = K.law := by
  classical
  funext x
  by_cases w : ∃ i, wire G t y i ∧ x i = 3
  · obtain ⟨r,hr⟩ := (show Acyclic G from hg)
    obtain ⟨i,hi,lo⟩ := (univ.filter fun i => wire G t y i ∧ x i = 3).exists_min_image r
      (by obtain ⟨i,h⟩ := w; exact ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    have ha : ¬active G t y i x := by
      rintro ⟨j,hj,h⟩
      exact (hr _ _ hj).not_ge (lo j (mem_filter.mpr ⟨mem_univ _,h⟩))
    have e : K.k i x (x i) = 0 := by
      by_contra ne
      exact (reg _ _ _).mp ne (mem_filter.mp hi).2
    have e' : (run K t y d false).k i x (x i) = 0 := by simp [run,ha,e]
    exact (prod_eq_zero (mem_univ i) e').trans (prod_eq_zero (mem_univ i) e).symm
  apply prod_congr rfl
  intro i _
  have ha : ¬active G t y i x := fun ⟨j,_,h⟩ => w ⟨j,h⟩
  simp [run,ha]

theorem runLimit (hg : Acyclic G) (K : Table G) (ty : t ≠ y)
    (p : Reaches G t y) (d : Dist) (x : X n) :
    Lim (fun s => doLaw (smooth (run K t y d false) s) t x) ((run K t y d true).law x) := by
  classical
  let U := run K t y d false
  let J := run K t y d true
  have wt : wire G t y t := ⟨ty,.refl,p⟩
  have et : J.k t x = (point 3).p := by simp [J,run,ty,wt]
  have det (i) (wi : wire G t y i) : J.k i x = (point 3).p := by simp [J,run,wi.1,wi]
  unfold doLaw Model.doJoint
  simp only [mem_singleton,forall_eq]
  by_cases xt : x t = 3
  · simp only [xt,ite_true]
    have eq : (∏ i ∈ univ \ ({t} : Finset _), U.k i x (x i)) = J.law x := by
      by_cases bad : ∃ i, wire G t y i ∧ x i ≠ 3
      · obtain ⟨r,hr⟩ := (show Acyclic G from hg)
        obtain ⟨i,hi,lo⟩ := (univ.filter fun i => wire G t y i ∧ x i ≠ 3).exists_min_image r
          (by obtain ⟨i,h⟩ := bad; exact ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
        obtain ⟨wi,xi⟩ := (mem_filter.mp hi).2
        have it : i ≠ t := fun e => xi (e.symm ▸ xt)
        obtain ⟨j,hj,e⟩ := parent_on_path wi.2.1 it
        have wj : wire G t y j := ⟨fun h => mem_parent_no_reverse hg e (h.symm ▸ wi.2.2),
          hj,wi.2.2.head e⟩
        have a : active G t y i x := ⟨j,e,wj,by
          by_contra ne
          exact (hr i j e).not_ge (lo j (mem_filter.mpr ⟨mem_univ _,wj,ne⟩))⟩
        have z : U.k i x (x i) = 0 := by simp [U,run,it,a,wi.1,wi,point,xi]
        have z' : J.k i x (x i) = 0 := by rw [det _ wi]; simp [point,xi]
        rw [prod_eq_zero (show i ∈ univ \ ({t} : Finset _) by simp [it]) z]
        exact (prod_eq_zero (mem_univ i) z').symm
      rw [Table.law,← mul_prod_erase _ _ (mem_univ t),et,xt,
        show (point 3).p 3 = 1 by simp [point],one_mul,← erase_eq]
      refine prod_congr rfl fun i hi => ?_
      have it := ne_of_mem_erase hi
      by_cases w : i = y ∨ wire G t y i
      · have r : Reaches G t i ∧ Reaches G i y := w.elim (by rintro rfl; exact ⟨p,.refl⟩) And.right
        obtain ⟨j,hj,e⟩ := parent_on_path r.1 it
        have wj : wire G t y j := ⟨fun h => mem_parent_no_reverse hg e (h.symm ▸ r.2),
          hj,r.2.head e⟩
        have a : active G t y i x := ⟨j,e,wj,by_contra fun ne => bad ⟨j,wj,ne⟩⟩
        simp [U,J,run,it,a]
      simp [U,J,run,(not_or.mp w).1,(not_or.mp w).2]
    rw [show (run K t y d true).law x = _ from eq.symm]
    exact tendsto_finsetProd _ fun i _ => smoothLim U i x (x i)
  have z : J.k t x (x t) = 0 := by rw [et]; simp [point,xt]
  rw [show (run K t y d true).law x = 0 from prod_eq_zero (mem_univ t) z]
  simp only [xt,ite_false]
  exact tendsto_const_nhds
end
end Trial
namespace Trial
open Filter Topology
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n} {A B : Finset (Fin n)}

def boost (v : Fin 4) : Dist where
  p i := if i = v then 5/8 else 1/8
  nn i := by split <;> norm_num
  tot := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_two]
    rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl|rfl|rfl|rfl <;> norm_num

theorem response (K : Table G) (t y : Fin n) (d : Dist) (x : X n) :
    marg (run K t y d true).law ({y} ∪ A) x =
    d.p (x y) * marg (run K t y (point (x y)) true).law A x := by
  rw [marg_eq_agree,marg_eq_agree,Finset.mul_sum]
  unfold agree
  rw [sum_filter,sum_filter]
  refine sum_congr rfl fun w _ => ?_
  have base (b : Dist) : (run K t y b true).law w =
      b.p (w y) * ∏ i ∈ univ.erase y, (run K t y flat true).k i w (w i) := by
    rw [Table.law,← mul_prod_erase _ _ (mem_univ y)]
    congr 1
    · simp [run]
    exact prod_congr rfl fun i hi => by simp [run,ne_of_mem_erase hi]
  simp only [singleton_union,forall_mem_insert,base]
  by_cases he : w y = x y
  · simp [point,he]
  simp [point,he]

theorem onWire (hg : Acyclic G) (ta : t ∉ A)
    (free : ∀ j, t ∈ G j → Reaches G j y → j ∉ ancestors (under G {y}) A)
    {i} (wi : wire G t y i) : i ∉ A := by
  intro ia
  rcases wi.2.1.cases_head with h|⟨j,e,p⟩
  · exact ta (h.symm ▸ ia)
  have no := reaches_asymm_of_ne hg wi.2.2 wi.1.symm
  apply free j e (p.trans wi.2.2)
  exact anc_iff_reaches.mpr ⟨i,ia,reach_cut_out p (fun k hk r => no (r.head hk))⟩

theorem marginPos (K : Table G) (S : Finset (Fin n)) (x w : X n)
    (h : ∀ i ∈ S, w i = x i) (hw : ∀ i, K.k i w (w i) ≠ 0) : 0 < marg K.law S x := by
  rw [marg_eq_agree]
  exact sum_pos' (fun i _ => K.nn i)
    ⟨w,mem_agree.mpr h,prod_pos (fun i _ => lt_of_le_of_ne (K.pos _ _ _) (Ne.symm (hw i)))⟩

theorem support (K : Table G) (reg : Regular K t y)
    (clean : ∀ i, wire G t y i → i ∉ A) (x : X n) :
    0 < marg K.law ({y} ∪ A) x ∧
    0 < marg (run K t y (point (x y)) true).law A x ∧
    0 < baseMix K.law y A B x := by
  classical
  let w (i) : Fin 4 := if wire G t y i then 0 else x i
  have ny : ¬ wire G t y y := fun h => h.1 rfl
  have aw (i) (hi : i ∈ A) : w i = x i := ite_eq_right (fun h => clean i h hi)
  have rw' (i) : K.k i w (w i) ≠ 0 :=
    (reg _ _ _).mpr fun ⟨h,e⟩ => by simp [w,h] at e
  have ma := marginPos K A x w aw rw'
  refine ⟨marginPos K _ x w ?_ rw',?_,?_⟩
  · simpa [singleton_union,forall_mem_insert,w,ny] using aw
  · let u (i) : Fin 4 := if wire G t y i then 3 else x i
    apply marginPos _ _ _ u (fun i hi => ite_eq_right (fun h => clean i h hi))
    intro i
    by_cases e : i = y
    · subst i; simp [run,u,ny,point]
    by_cases h : wire G t y i
    · simp [run,e,h,u,point]
    simpa [run,e,h] using ((reg i u (u i)).mpr (show Allowed G t y i (u i) from fun a => h a.1))
  let z (i) := if i ∈ B then w i else x i
  have offz : z ∈ off B x := by simp only [off,mem_filter,mem_univ,true_and]; exact fun i hi => ite_eq_right hi
  have wb (i) (hi : i ∈ B) : w i = z i := (ite_eq_left hi).symm
  have wa (i) (hi : i ∈ A) : w i = z i := by simp [z,aw i hi]
  have wy : w y = z y := by simp [z,w,ny]
  apply sum_pos' (fun _ _ => mul_nonneg
    (div_nonneg (mNonneg K.nn _ _) (mNonneg K.nn _ _))
    (div_nonneg (mNonneg K.nn _ _) (mNonneg K.nn _ _)))
  exact ⟨z,offz,mul_pos
    (div_pos (marginPos K _ z w (fun i hi => (mem_union.mp hi).elim (wb i) (wa i)) rw')
      (marginPos K A z w wa rw'))
    (div_pos (marginPos K _ z w (by rw [singleton_union,forall_mem_insert]; exact ⟨wy,wb⟩) rw')
      (marginPos K B z w wb rw'))⟩


/- The uniform outcome law and a law giving one outcome five times
the other weights force equality in each stratum. The gap is a sum
of squares with strictly positive weights. -/
theorem strictMean {ι : Type} (S : Finset ι) (a b c : ι → ℝ)
    (pa : ∀ i, 0 < a i) (pb : ∀ i, 0 < b i) (pc : ∀ i, 0 < c i)
    (tot : ∑ i ∈ S, a i = 1)
    (e : ∑ i ∈ S, a i * (b i / c i) = 1/4)
    (f : ∑ i ∈ S, a i * ((5/2*b i) / ((c i + 4*b i)/2)) = 5/8) :
    ∀ i ∈ S, 4*b i = c i := by
  let g (i) := a i * ((4*b i-c i)^2 / (c i * (c i + 4*b i)))
  have d (i) : g i = 4 * (a i * (b i / c i)) + a i -
      (16/5)*(a i * ((5/2*b i) / ((c i+4*b i)/2))) := by
    unfold g
    have u := pc i
    have v := pb i
    field_simp
    ring
  have eq : ∑ i ∈ S, g i = 0 := by
    simp only [d,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,e,f,tot]
    norm_num
  intro i hi
  by_contra ne
  have h : 0 < ∑ j ∈ S, g j := by
    have pos (j) : 0 < c j * (c j + 4*b j) := by have := pc j; have := pb j; positivity
    apply sum_pos' (fun j _ => mul_nonneg (pa j).le (div_nonneg (sq_nonneg _) (pos j).le))
    exact ⟨i,hi,mul_pos (pa i) (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) (pos i))⟩
  exact h.ne' eq


theorem massOff (hg : Acyclic G) (K : Table G) (S : Finset (Fin n)) (x : X n) :
    ∑ z ∈ off S x, cond K.law S ∅ z = 1 := by
  simp only [cond,union_empty,K.total hg,div_one]
  simpa only [union_empty,K.total hg] using sumMargSet K.law
    (show Disjoint S (∅ : Finset (Fin n)) by simp) x

theorem rprop (hg : Acyclic G) (ty : t ≠ y) (p : Reaches G t y)
    (hv : Works G t y A B) (ta : t ∉ A) (ya : y ∉ A)
    (clean : ∀ i, wire G t y i → i ∉ A) (K : Table G) (reg : Regular K t y)
    (x : X n) (xt : x t = 3) :
    4 * rate K.law (run K t y flat true).law y A B x =
      rateSum K.law (run K t y flat true).law y A B x := by
  classical
  let Q (d) := (run K t y d true).law
  let r := rate K.law (Q flat) y A B
  let D := rateSum K.law (Q flat) y A B
  have rateEq (d : Dist) (z : X n) :
      rate K.law (Q d) y A B z = (4*d.p (z y)) * r z := by
    unfold r rate Q
    rw [response,response,show flat.p (z y) = 1/4 from rfl]
    ring
  have sup (z) := support (B := B) K reg clean z
  have pos (d : Dist) (h : ∀ i, 0 < d.p i) (z : X n) : 0 < rate K.law (Q d) y A B z := by
    unfold rate Q
    rw [response]
    exact mul_pos (div_pos (mul_pos (h _) (sup _).2.1) (sup _).1) (sup _).2.2
  have den (d : Dist) (h : ∀ i, 0 < d.p i) (z : X n) : 0 < rateSum K.law (Q d) y A B z :=
    sum_pos (fun _ _ => pos _ h _) ⟨z,by simp [off]⟩
  have eq (d : Dist) (h : ∀ i, 0 < d.p i) :
      (∑ z ∈ off A x, cond K.law A ∅ z * (rate K.law (Q d) y A B z /
        rateSum K.law (Q d) y A B z)) = d.p (x y) := by
    let N := run K t y d false
    have m : marg (Q d) {y} x = d.p (x y) := by
      simpa only [union_empty,Table.total hg,mul_one,Q] using
        response (A := ∅) K t y d x
    rw [← m]
    refine limitEquation hv ty ta (smooth N) _ _ ?_ (runLimit hg K ty p d) ?_ K.nn
      (fun z => (sup z).1) (fun z => (den d h z).ne') x xt
    · rw [← runObs hg K reg d]
      exact jointLim _
    have zero (z) : K.k t z 3 = 0 := by
      by_contra ne
      exact (reg _ _ _).mp ne ⟨⟨ty,.refl,p⟩,rfl⟩
    apply eventually_of_mem (Ioc_mem_nhdsGT zero_lt_one)
    intro s hs
    have a : 0 < s ∧ s ≤ 1 := hs
    refine ⟨s/4,by have := a.1; positivity,fun z => ?_⟩
    simp [smooth,N,a,run,zero]
  have hflat (i) : 0 < flat.p i := by norm_num [flat]
  have pa (z) : 0 < cond K.law A ∅ z := by
    rw [cond,union_empty,K.total hg,div_one]
    exact (sup z).1.trans_le (margSub _ K.nn subset_union_right z)
  refine strictMean (off A x) (cond K.law A ∅) r D pa (pos _ hflat) (den _ hflat)
    (massOff hg K A x) (eq _ hflat) ?_ x (by simp [off])
  let d := boost (x y)
  have pd (i) : 0 < d.p i := by unfold d boost; dsimp; split <;> norm_num
  have ed := eq d pd
  rw [show d.p (x y) = 5/8 by simp [d,boost]] at ed
  rw [← ed]
  refine sum_congr rfl fun z hz => ?_
  have zy := agree_off hz (disjoint_singleton_right.mpr ya) y (mem_singleton_self _)
  have e : rateSum K.law (Q d) y A B z = (D z + 4 * r z)/2 := by
    have per (w : X n) : rate K.law (Q d) y A B w =
        (r w + (if w y = z y then 4*r w else 0))/2 := by
      rw [rateEq,zy]
      simp only [d,boost]; split <;> ring
    have sum : ∑ w ∈ off {y} z, (if w y = z y then 4*r w else 0) = 4*r z := by
      rw [sum_eq_single_of_mem z (by simp [off]),ite_eq_left rfl]
      intro w hw ne
      rw [ite_eq_right]
      intro k
      apply ne
      funext i
      by_cases iy : i = y
      · rwa [iy]
      exact agree_off hw (show Disjoint ({y} : Finset _) {i} by simp [Ne.symm iy]) i (mem_singleton_self _)
    unfold rateSum
    simp only [per,← sum_div,sum_add_distrib,sum]
    rfl
  rw [e,rateEq,show 4*d.p (z y) = 5/2 by norm_num [d,boost,zy]]

end
end Trial
namespace Trial
open Filter Topology
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n} {A B : Finset (Fin n)}

theorem sameA {x z : X n} (y : Fin n) (hz : z ∈ off {y} x) (ya : y ∉ A) (P : Law n) :
    marg P A z = marg P A x :=
  marg_congr _ _ (agree_off hz (disjoint_singleton_left.mpr ya))

theorem mMix (_hg : Acyclic G) (K : Table G) (hA : ∀ z, 0 < marg K.law A z)
    (ya : y ∉ A) (yb : y ∉ B) (ab : Disjoint A B) (x : X n) :
    ∑ z ∈ off {y} x, baseMix K.law y A B z = 1 := by
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_finsetSum (off {y} x)
    fun z _ => mixLim (jointLim K) K.nn hA y B z) tendsto_const_nhds ?_
  exact Eventually.of_forall fun s => mix_sum (smooth K s)
    (disjoint_singleton_left.mpr ya) (disjoint_singleton_left.mpr yb) ab.symm x


/- At fixed a, the product of the mixture and the probability of a
under the trial with outcome fixed to y is proportional to P(y,a),
with the same constant for every y. -/
theorem ratioConst (hg : Acyclic G) (ty : t ≠ y) (p : Reaches G t y)
    (hv : Works G t y A B) (ta : t ∉ A) (tb : t ∉ B) (ya : y ∉ A) (_yb : y ∉ B)
    (clean : ∀ i, wire G t y i → i ∉ A) (K : Table G) (reg : Regular K t y)
    (x : X n) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ off {y} x,
      marg (run K t y (point (z y)) true).law A z * baseMix K.law y A B z =
        c * marg K.law ({y} ∪ A) z := by
  let r := rate K.law (run K t y flat true).law y A B
  let v := Function.update x t 3
  have sup (z) := support (B := B) K reg clean z
  have rp (z) : 0 < r z := by
    unfold r rate
    rw [response]
    exact mul_pos (div_pos (mul_pos (by norm_num [flat]) (sup z).2.1) (sup z).1) (sup z).2.2
  refine ⟨∑ z ∈ off {y} v, r z,sum_pos (fun _ _ => rp _) ⟨v,by simp [off]⟩,?_⟩
  intro z hz
  let w := Function.update z t 3
  have wt : w t = 3 := by simp [w]
  have e : off {y} w = off {y} v := by
    ext i
    have h (j) (hj : j ∉ ({y} : Finset _)) : w j = v j := by
      by_cases jt : j = t
      · simp [jt,w,v]
      have a := agree_off hz (show Disjoint ({y} : Finset _) {j} by
        simpa [eq_comm] using hj) j (mem_singleton_self _)
      simp [w,v,jt,a]
    simp only [off,mem_filter,mem_univ,true_and]
    exact forall₂_congr fun j hj => by rw [h j hj]
  have ww : w ∈ off {t} z := by
    simp only [off,mem_filter,mem_univ,true_and,mem_singleton]
    exact fun _ h => Function.update_of_ne h _ _
  have u : baseMix K.law y A B w = baseMix K.law y A B z := by
    refine sum_agree B (K := ({y} ∪ A ∪ B)) (agree_off ww (by simp [ty,ta,tb])) _ ?_
    intro i j h
    congr 1 <;> apply cond_congr <;> intro k hk <;> apply h <;>
      simp only [mem_union] at hk ⊢ <;> tauto
  have a := rprop hg ty p hv ta ya clean K reg w wt
  change 4 * r w = ∑ i ∈ off {y} w, r i at a
  rw [← e,← a]
  unfold r rate
  rw [response,u,show w y = z y from Function.update_of_ne ty.symm _ _,
    sameA t ww ta,sameA t ww (show t ∉ ({y} ∪ A) by simp [ty,ta])]
  have := (sup z).1
  simp only [flat]
  field_simp


/- When Y cannot affect A in the graph of the baseline tables, sum
the proportionality relation over Y. Each term of the mixture
then gives an inequality between four observational margins. -/
theorem project (hg : Acyclic G) (ty : t ≠ y) (p : Reaches G t y)
    (hv : Works G t y A B) (ta : t ∉ A) (tb : t ∉ B) (ya : y ∉ A) (yb : y ∉ B)
    (ab : Disjoint A B)
    (clean : ∀ i, wire G t y i → i ∉ A) (K : Table G) (reg : Regular K t y)
    {J : Graph (Fin n)} (hj : Acyclic J) (loc : ∀ i z w, (∀ j ∈ J i, z j = w j) → K.k i z = K.k i w)
    (no : y ∉ ancestors J A) (x : X n) :
    marg K.law (B ∪ A) x * marg K.law ({y} ∪ B) x ≤
    marg K.law B x * marg K.law ({y} ∪ A) x := by
  classical
  let Q i := run K t y (point i) true
  let U (i : Fin 4) : Table J := {
    k := (Q i).k
    pos := (Q i).pos
    norm := (Q i).norm
    loc := by
      intro j z w e
      simp only [Q,run,loc j z w e,true_or,ite_true]
  }
  have eq (z : X n) (hz : z ∈ off {y} x) :
      marg (Q (z y)).law A z = marg (Q (x y)).law A x := by
    rw [sameA y hz ya]
    exact Table.unchanged hj (U _) (U _) A (fun i hi => by
      have ne : i ≠ y := fun e => no (e ▸ hi)
      simp [U,Q,run,ne]) x
  have sup (z) := support (B := B) K reg clean z
  have pa (z) := (sup z).1.trans_le (margSub _ K.nn subset_union_right z)
  obtain ⟨c,hc,prop⟩ := ratioConst hg ty p hv ta tb ya yb clean K reg x
  have h : marg (Q (x y)).law A x = c * marg K.law A x := by
    have e : ∑ z ∈ off {y} x, marg (Q (x y)).law A x * baseMix K.law y A B z = ∑ z ∈ off {y} x, c * marg K.law ({y} ∪ A) z := by
      refine sum_congr rfl fun z hz => ?_
      have d := prop z hz
      rw [eq z hz] at d
      exact d
    rwa [← Finset.mul_sum,← Finset.mul_sum,mMix hg K pa ya yb ab x,mul_one,
      sumMargSet _ (disjoint_singleton_left.mpr ya)] at e
  have e := prop x (by simp [off])
  rw [h,mul_assoc] at e
  have prod := mul_left_cancel₀ hc.ne' e
  have bound : cond K.law B A x * cond K.law {y} B x ≤ baseMix K.law y A B x :=
    single_le_sum (fun _ _ => mul_nonneg (div_nonneg (mNonneg K.nn _ _) (mNonneg K.nn _ _))
      (div_nonneg (mNonneg K.nn _ _) (mNonneg K.nn _ _))) (show x ∈ off B x by simp [off])
  by_cases b : marg K.law B x = 0
  · have z := margSub K.law K.nn (show B ⊆ B ∪ A from subset_union_left) x
    rw [b] at z
    rw [b,le_antisymm z (mNonneg K.nn _ _),zero_mul,zero_mul]
  have u := (mul_le_mul_of_nonneg_left bound (pa x).le).trans_eq prod
  rw [cond,cond,← mul_assoc,mul_div_cancel₀ _ (pa x).ne',← mul_div_assoc,
      div_le_iff₀ (lt_of_le_of_ne (mNonneg K.nn _ _) (Ne.symm b)),mul_comm _ (marg _ B x)] at u
  exact u
end
end Trial
namespace Trial
open Filter Topology
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n} {A B : Finset (Fin n)}

abbrev Cost (n : ℕ) := Fin n → X n → Fin 4 → ℕ
def price (f : Cost n) (x : X n) := ∑ i, f i x (x i)
def localCost (J : Graph (Fin n)) (f : Cost n) :=
  ∀ i x w, (∀ j ∈ J i, x j = w j) → f i x = f i w

def N (n : ℕ) : ℝ := Fintype.card (X n)
def L (n : ℕ) : ℝ := (1/4 : ℝ)^n
theorem Np (n) : 0 < N n := Nat.cast_pos.mpr Fintype.card_pos
theorem Lp (n) : 0 < L n := pow_pos (by norm_num) _

theorem priced (t y : Fin n) {J : Graph (Fin n)} (sub : J.Sub G)
    (f : Cost n) (loc : localCost J f)
    (zero : ∀ i x, ∃ v, v ≠ 3 ∧ f i x v = 0) {e : ℝ} (ep : 0 < e) (es : e ≤ 1) :
    ∃ K : Table G, Regular K t y ∧
      (∀ i z w, (∀ j ∈ J i, z j = w j) → K.k i z = K.k i w) ∧
      (∀ i x, K.k i x (x i) ≤ e ^ f i x (x i)) ∧
      (∀ i x v, v ≠ 3 → e ^ f i x v * (1/4) ≤ K.k i x v) := by
  classical
  let a (i) (x : X n) (v) := if Allowed G t y i v then e ^ f i x v else 0
  let d (i x) := ∑ v, a i x v
  have nn (i x v) : 0 ≤ a i x v := by unfold a; split <;> positivity
  have l (i x) : 1 ≤ d i x := by
    obtain ⟨v,ne,hv⟩ := zero i x
    have h := single_le_sum (s := univ) (f := a i x) (fun v _ => nn i x v) (mem_univ v)
    simpa [d,a,Allowed,hv,ne] using h
  have p (i x) := zero_lt_one.trans_le (l i x)
  have u (i x) : d i x ≤ 4 := by
    have h (v) : a i x v ≤ 1 := by
      unfold a
      split
      · exact pow_le_one₀ ep.le es
      · norm_num
    simpa [d] using sum_le_sum (s := univ) (fun i _ => h i)
  have localK (i x w) (h : ∀ j ∈ J i, x j = w j) :
      (fun v => a i x v / d i x) = fun v => a i w v / d i w := by
    simp only [d,a,loc i x w h]
  let K : Table G := {
    k := fun i x v => a i x v / d i x
    loc := fun i x w h => localK _ _ _ (fun j hj => h j (sub i hj))
    pos := fun i x v => div_nonneg (nn i x v) (p i x).le
    norm := fun i x => by rw [← sum_div]; exact div_self (p i x).ne'
  }
  refine ⟨K,?_,localK,?_,?_⟩
  · intro i x v
    change a i x v / d i x ≠ 0 ↔ _
    by_cases h : Allowed G t y i v
    · exact iff_of_true (div_ne_zero (by rw [show a i x v = _ from ite_eq_left h]; positivity) (p i x).ne') h
    simp [a,h]
  · intro i x
    apply le_trans (div_le_self (nn i x (x i)) (l i x))
    unfold a; split <;> first | exact le_rfl | positivity
  intro i x v h
  change _ ≤ a i x v / _
  rw [← mul_div_assoc,mul_one,show a i x v = e ^ f i x v by simp [a,Allowed,h]]
  exact div_le_div₀ (pow_nonneg ep.le _) le_rfl (p i x) (u i x)

theorem makeTable (t y : Fin n) {J : Graph (Fin n)} (sub : J.Sub G)
    (f : Cost n) (loc : localCost J f)
    (zero : ∀ i x, f i x 0 = 0) {e : ℝ} (ep : 0 < e) (es : e ≤ 1) :
    ∃ K : Table G, Regular K t y ∧
      (∀ i z w, (∀ j ∈ J i, z j = w j) → K.k i z = K.k i w) ∧
      (∀ i x, K.k i x (x i) ≤ e ^ f i x (x i)) ∧
      (∀ x : X n, (∀ i, x i ≠ 3) → e ^ price f x * L n ≤ K.law x) := by
  obtain ⟨K,hk,hl,hu,hd⟩ := priced t y sub f loc
    (fun i x => ⟨0,by decide,zero i x⟩) ep es
  refine ⟨K,hk,hl,hu,?_⟩
  intro x h
  rw [show L n = ∏ _i : Fin n, (1/4 : ℝ) by simp [L],price,← prod_pow_eq_pow_sum,
    ← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => mul_nonneg (pow_nonneg ep.le _) (by norm_num)) ?_
  intro i _
  exact hd i x _ (h i)

theorem high {e : ℝ} (ep : 0 < e) (es : e ≤ 1) (K : Table G) {f : Cost n}
    (h : ∀ i x, K.k i x (x i) ≤ e ^ f i x (x i)) (x : X n) (S) (k : ℕ)
    (bad : ∀ z, (∀ i ∈ S, z i = x i) → k ≤ price f z) :
    marg K.law S x ≤ N n * e ^ k := by
  have b (z) (hz : z ∈ agree S x) : K.law z ≤ e ^ k := by
    apply le_trans _ (pow_le_pow_of_le_one ep.le es (bad z (mem_agree.mp hz)))
    rw [price,← prod_pow_eq_pow_sum]
    exact prod_le_prod₀ (fun _ _ => K.pos _ _ _) fun i _ => h i z
  rw [marg_eq_agree]
  calc
    _ ≤ ∑ _z ∈ agree S x, e ^ k := sum_le_sum b
    _ ≤ ∑ _z : X n, e ^ k :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => pow_nonneg ep.le _)
    _ = _ := by simp [N]

theorem failProjection {J : Graph (Fin n)} (sub : J.Sub G)
    (pr : ∀ K : Table G, Regular K t y →
      (∀ i z w, (∀ j ∈ J i, z j = w j) → K.k i z = K.k i w) → ∀ x,
      marg K.law (B ∪ A) x * marg K.law ({y} ∪ B) x ≤
      marg K.law B x * marg K.law ({y} ∪ A) x)
    (f : Cost n) (loc : localCost J f) (zero : ∀ i x, f i x 0 = 0)
    (x u v : X n) (hu : ∀ i ∈ B ∪ A, u i = x i) (hv : ∀ i ∈ {y} ∪ B, v i = x i)
    (zu : ∀ i, u i ≠ 3) (zv : ∀ i, v i ≠ 3) (cu : price f u ≤ 1) (cv : price f v ≤ 1)
    (k l : ℕ) (kl : k+l = 3) (badB : ∀ z, (∀ i ∈ B, z i = x i) → k ≤ price f z)
    (badY : ∀ z, (∀ i ∈ {y} ∪ A, z i = x i) → l ≤ price f z) : False := by
  let e := min 1 ((L n * L n)/(N n * N n)/2)
  have a := Np n
  have b := Lp n
  have ep : 0 < e := lt_min one_pos (by positivity)
  have es : e ≤ 1 := min_le_left _ _
  have sm : e * (N n * N n) < L n * L n := by
    rw [← lt_div_iff₀ (mul_pos a a)]
    exact (min_le_right _ _).trans_lt (half_lt_self (by positivity))
  obtain ⟨K,r,c,h,d⟩ := makeTable t y sub f loc zero ep es
  have low (S) (w) (hw : ∀ i ∈ S, w i = x i) (zw : ∀ i, w i ≠ 3) (cw : price f w ≤ 1) :
      e * L n ≤ marg K.law S x := by
    rw [marg_eq_agree]
    apply le_trans _ (single_le_sum (fun i _ => K.nn i) (mem_agree.mpr hw))
    apply le_trans _ (d w zw)
    exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_of_le_one ep.le es cw) b.le
  have prod := (mul_le_mul (low _ _ hu zu cu) (low _ _ hv zv cv) (mul_pos ep b).le
    (mNonneg K.nn _ _)).trans ((pr K r c x).trans (mul_le_mul
    (high ep es K h x _ k badB) (high ep es K h x _ l badY) (mNonneg K.nn _ _) (by positivity)))
  rw [mul_mul_mul_comm (N n),← pow_add,kl] at prod
  linarith only [prod,mul_lt_mul_of_pos_right sm (pow_pos ep 2)]
end
end Trial
namespace Trial
open Filter Topology
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n} {A B : Finset (Fin n)}


/- Test the four-margin inequality with two assignments agreeing on B.
If the input to A and the input to Y coincide, their required values
conflict. For distinct but connected inputs, assigning B its specified
value costs at least one, and assigning A and Y together costs two. -/
theorem noBridge {J : Graph (Fin n)} (sub : J.Sub G) (sink : ∀ i, Disjoint (J i) B)
    (ya : y ∉ A) (yb : y ∉ B) (pr : ∀ K : Table G, Regular K t y →
      (∀ i z w, (∀ j ∈ J i, z j = w j) → K.k i z = K.k i w) → ∀ x,
      marg K.law (B ∪ A) x * marg K.law ({y} ∪ B) x ≤
      marg K.law B x * marg K.law ({y} ∪ A) x)
    (ab : Disjoint A B) (u v : Fin n) (hu : u ∈ ancestors J A) (hv : v ∈ ancestors J {y})
    (link : u ≠ v → u ∈ ancestors J B ∧ v ∈ ancestors J B ∧ Connected J B (ancestors J B) u v) :
    False := by
  classical
  have out {S} (hs : Disjoint S B) {i} (hi : i ∈ ancestors J S) : i ∉ B := by
    obtain ⟨k,hk,p⟩ := anc_iff_reaches.mp hi
    rcases p.cases_head with rfl|⟨j,e,_⟩
    · exact disjoint_left.mp hs hk
    exact disjoint_left.mp (sink j) e
  have hyb := disjoint_singleton_left.mpr yb
  have nu := out ab hu
  have nv := out hyb hv
  let a : X n := fun _ => 1
  let b : X n := fun i => if i ∈ B then 1 else 2
  let x : X n := fun i => if i = y then 2 else 1
  let matchAt (i) (z w : X n) (k : Fin 4) := k = w i ∧ ∀ j ∈ J i, z j = w j
  let ok (i) (z : X n) k := matchAt i z a k ∨ matchAt i z b k
  let f : Cost n := fun i z k =>
    if k = 0 then 0 else if ok i z k then
      if (i = u ∧ k = 1) ∨ (i = v ∧ k = 2) then 1 else 0
    else 3
  have loc : localCost J f := by
    intro i z w e
    funext k
    have m (r : X n) : matchAt i z r k ↔ matchAt i w r k :=
      and_congr_right fun _ => forall₂_congr fun j hj => by rw [e j hj]
    simp only [f,ok,m]
  have au : price f a ≤ 1 := by
    have m (i) : ok i a (a i) := .inl ⟨rfl,fun _ _ => rfl⟩
    rw [price,sum_eq_single_of_mem u (mem_univ _)]
    · simp [f,ok,matchAt,a]
    intro i _ ne
    unfold f
    rw [ite_eq_right (by decide : (1 : Fin 4) ≠ 0),ite_eq_left (m i)]
    simp [ne,a]
  have bv : price f b ≤ 1 := by
    have m (i) : ok i b (b i) := .inr ⟨rfl,fun _ _ => rfl⟩
    rw [price,sum_eq_single_of_mem v (mem_univ _)]
    · simp [f,m]
      split_ifs <;> omega
    intro i _ ne
    unfold f
    rw [ite_eq_left (m i)]
    by_cases iu : i = u
    · subst i; simp [b,nu,ne]
    simp [ne,iu]
  let k := if u = v then 0 else 1
  let l := if u = v then 3 else 2
  have unit (z) (i) : f i z (z i) ≤ price f z :=
    single_le_sum (f := fun j => f j z (z j)) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have fits (z) (sm : price f z < 3) (i) (hi : z i ≠ 0) : ok i z (z i) := by
    by_contra no
    have := unit z i
    simp only [f,ite_eq_right hi,ite_eq_right no] at this
    exact sm.not_ge this
  have toll (z : X n) (i) (h : i = u ∧ z i = 1 ∨ i = v ∧ z i = 2) :
      1 ≤ f i z (z i) := by
    have nn : z i ≠ 0 := by rcases h with ⟨_,e⟩|⟨_,e⟩ <;> rw [e] <;> decide
    unfold f
    rw [ite_eq_right nn,ite_eq_left h]; split <;> decide
  refine failProjection sub pr f loc (by simp [f]) x a b ?_ ?_ (fun _ => by decide)
    (fun i => by unfold b; split <;> decide) au bv k l (by unfold k l; split <;> decide) ?_ ?_
  · intro i hi
    have ne : i ≠ y := by rintro rfl; simp [ya,yb] at hi
    simp [a,x,ne]
  · intro i hi
    rcases mem_union.mp hi with e|e
    · rw [mem_singleton.mp e]; simp [x,b,yb]
    simp [b,x,e,ne_of_mem_of_not_mem e yb]
  · intro z h
    by_cases uv : u = v
    · simp [k,uv]
    rw [show k = 1 from ite_eq_right uv]
    by_contra! sm
    obtain ⟨ub,vb,r⟩ := link uv
    have nz (i) (hi : i ∈ ancestors J B) : z i ≠ 0 := by
      obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp hi
      have init : z j ≠ 0 := by simp [h _ hj,x,ne_of_mem_of_not_mem hj yb]
      refine Relation.ReflTransGen.head_induction_on p init ?_
      intro i c e _ ih
      rcases fits z (by omega) c ih with m|m
      · rw [m.2 _ e]; decide
      rw [m.2 _ e]; unfold b; split <;> decide
    have u2 : z u = 2 := by
      rcases fits z (by omega) u (nz u ub) with m|m
      · exact (sm.not_ge ((toll z u (.inl ⟨rfl,m.1⟩)).trans (unit z u))).elim
      exact m.1.trans (ite_eq_right nu)
    have v2 : z v = 2 := by
      apply r (fun i => z i = 2) _ u2
      intro c hc i hi ni j hj nj
      rcases fits z (by omega) c (nz c hc) with m|m
      · have eq : ∀ j ∈ insert c (J c), z j = a j := by simpa only [forall_mem_insert] using m
        rw [eq i hi,eq j hj]
      have eq : ∀ j ∈ insert c (J c), z j = b j := by simpa only [forall_mem_insert] using m
      rw [eq i hi,eq j hj,show b i = 2 from ite_eq_right ni,show b j = 2 from ite_eq_right nj]
    exact sm.not_ge ((toll z v (.inr ⟨rfl,v2⟩)).trans (unit z v))
  · intro z h
    by_contra! sm
    have sm' : price f z < 3 := by unfold l at sm; split at sm <;> omega
    have force (S) (hs : Disjoint S B) (r : Fin 4) (init : ∀ i ∈ S, z i = r)
        (hr : r = 1 ∨ r = 2) (i) (hi : i ∈ ancestors J S) : z i = r := by
      obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp hi
      suffices z i = r ∧ i ∉ B from this.1
      refine Relation.ReflTransGen.head_induction_on p ⟨init j hj,disjoint_left.mp hs hj⟩ ?_
      intro i c e _ ih
      have ni := disjoint_left.mp (sink c) e
      have nz : z c ≠ 0 := by rw [ih.1]; rcases hr with rfl|rfl <;> decide
      refine ⟨?_,ni⟩
      rcases fits z sm' c nz with m|m
      · rw [m.2 _ e,← ih.1,m.1]
      rw [m.2 _ e,← ih.1,m.1]; simp [b,ni,ih.2]
    have u1 := force A ab 1 (fun i hi => by rw [h _ (mem_union_right _ hi)]; simp [x,ne_of_mem_of_not_mem hi ya]) (.inl rfl) u hu
    have v2 := force {y} hyb 2 (by simp [h _ (mem_union_left A (mem_singleton_self y)),x]) (.inr rfl) v hv
    have uv : u ≠ v := by rintro rfl; rw [u1] at v2; contradiction
    rw [show l = 2 from ite_eq_right uv] at sm
    have m := sum_le_sum_of_subset_of_nonneg (f := fun i => f i z (z i))
      (subset_univ ({u,v} : Finset _)) (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair uv] at m
    exact sm.not_ge (le_trans (Nat.add_le_add (toll z u (.inl ⟨rfl,u1⟩)) (toll z v (.inr ⟨rfl,v2⟩))) m)
end
end Trial
namespace Trial
open Filter Topology
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n} {A B : Finset (Fin n)}

theorem reached (G : Graph (Fin n)) (B : Finset (Fin n)) {i j} (p : Reaches G i j) :
    Reaches (under G B) i j ∨ i ∈ ancestors (under G B) B := by
  induction p with
  | refl => exact .inl .refl
  | @tail u v _ e ih =>
    rcases ih with h|h
    · by_cases m : u ∈ B
      · exact .inr (anc_iff_reaches.mpr ⟨u,m,h⟩)
      exact .inl (h.tail (mem_sdiff.mpr ⟨e,m⟩))
    exact .inr h

theorem connL {J : Graph (Fin n)} {C R} {i j} (h : Connected J C R i j)
    (p : i ∈ R) (cl : ∀ c ∈ R, J c ⊆ R) : j ∈ R := by
  apply h (fun i => i ∈ R) _ p
  intro c hc a ha _ b hb _
  exact iff_of_true (insert_subset hc (cl c hc) ha) (insert_subset hc (cl c hc) hb)

theorem fromNoBridge (_ab : Disjoint A B) (_yb : y ∉ B)
    (no : ∀ u v, u ∈ ancestors (under G B) A → v ∈ ancestors (under G B) {y} →
      (u ≠ v → u ∈ ancestors (under G B) B ∧ v ∈ ancestors (under G B) B ∧
        Connected (under G B) B (ancestors (under G B) B) u v) → False) :
    DSep G A {y} B := by
  let J := under G B
  let R := ancestors J B
  let L := ancestors J A
  let V := ancestors J {y}
  let P (i) := i ∈ L ∨ ∃ u ∈ L, u ∈ R ∧ Connected J B R u i
  have nv (i) (vi : i ∈ V) : ¬ P i := by
    rintro (h|⟨u,lu,ru,m⟩)
    · exact no i i h vi (fun n => (n rfl).elim)
    exact no u i lu vi fun _ => ⟨ru,connL m ru (fun _ => paClosed _ _),m⟩
  have inc (c) (i) (hi : i ∈ insert c (G c)) (ni : i ∉ B) : i ∈ insert c (J c) := by
    rcases mem_insert.mp hi with rfl|e
    · exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨e,ni⟩)
  apply sep_coloring P
  · exact fun _ hi => .inl (ancSelf _ _ hi)
  · exact fun _ hi => nv _ (ancSelf _ _ hi)
  intro c hc i hi ni j hj nj
  have hi' := inc _ _ hi ni
  have hj' := inc _ _ hj nj
  by_cases cr : c ∈ R
  · have part (a) (ha : a ∈ insert c (J c)) (na : a ∉ B)
        (b) (hb : b ∈ insert c (J c)) (nb : b ∉ B) (h : P a) : P b := by
      apply Or.inr
      rcases h with h|⟨u,lu,ru,m⟩
      · exact ⟨a,h,insert_subset cr (paClosed J _ cr) ha,
          fun Q k g => (k _ cr _ ha na _ hb nb).mp g⟩
      exact ⟨u,lu,ru,fun Q k g => (k _ cr _ ha na _ hb nb).mp (m Q k g)⟩
    exact ⟨part i hi' ni j hj' nj,part j hj' nj i hi' ni⟩
  obtain ⟨w,hw,p⟩ := anc_iff_reaches.mp hc
  have q := (reached _ B p).resolve_right cr
  rcases mem_union.mp hw with hw|h
  · rcases mem_union.mp hw with h|h
    · have hL : c ∈ L := anc_iff_reaches.mpr ⟨w,h,q⟩
      have e := insert_subset hL (paClosed J _ hL)
      exact iff_of_true (.inl (e hi')) (.inl (e hj'))
    have hv : c ∈ V := anc_iff_reaches.mpr ⟨w,h,q⟩
    have e := insert_subset hv (paClosed J _ hv)
    exact iff_of_false (nv _ (e hi')) (nv _ (e hj'))
  exact (cr (anc_iff_reaches.mpr ⟨w,h,q⟩)).elim

theorem causalSep (hg : Acyclic G) (ty : t ≠ y) (p : Reaches G t y)
    (hv : Works G t y A B) (ta : t ∉ A) (tb : t ∉ B) (ya : y ∉ A) (yb : y ∉ B)
    (ab : Disjoint A B)
    (clean : ∀ i, wire G t y i → i ∉ A)
    (no : y ∉ ancestors (under G B) A) : DSep G {y} A B := by
  let J := under G B
  have sub : J.Sub G := fun _ => sdiff_subset
  apply DSep.symm
  apply fromNoBridge ab yb
  exact noBridge sub (fun i => disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2)
    ya yb (fun K reg loc => project hg ty p hv ta tb ya yb ab clean K reg
      (acyclic_subgraph hg sub) loc no) ab

end
end Trial
namespace Trial
open Filter Topology
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n} {A B : Finset (Fin n)}
theorem high1 (K : Table G) {e : ℝ} (ep : 0 < e) {S} (x : X n)
    (h : ∀ w, (∀ i ∈ S, w i = x i) → ∃ i, K.k i w (w i) ≤ e) :
    marg K.law S x ≤ N n * e := by
  have le (w) (i) : K.law w ≤ K.k i w (w i) := by
    rw [Table.law,← mul_prod_erase _ _ (mem_univ i)]
    apply mul_le_of_le_one_right (K.pos _ _ _)
    apply le_trans (b := ∏ _i ∈ univ.erase i, (1:ℝ)) _ (by simp)
    apply prod_le_prod₀ (fun _ _ => K.pos _ _ _)
    intro j _
    exact (single_le_sum (f := K.k j w) (fun v _ => K.pos j w v) (mem_univ (w j))).trans_eq (K.norm _ _)
  rw [marg_eq_agree]
  calc
    _ ≤ ∑ _z ∈ agree S x, e := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨i,hi⟩ := h z (mem_agree.mp hz)
      exact (le z i).trans hi
    _ ≤ ∑ _z : X n, e := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ep.le)
    _ = _ := by simp [N]

theorem low1 (K : Table G) {S} (x w : X n)
    (hw : ∀ i ∈ S, w i = x i) (h : ∀ i, (1:ℝ)/4 ≤ K.k i w (w i)) :
    L n ≤ marg K.law S x := by
  rw [marg_eq_agree]
  apply le_trans _ (single_le_sum (fun _ _ => K.nn _) (mem_agree.mpr hw))
  rw [show L n = ∏ _i : Fin n, (1/4 : ℝ) by simp [L]]
  exact prod_le_prod₀ (fun _ _ => by norm_num) (fun i _ => h i)

theorem signalBad (hg : Acyclic G) (ty : t ≠ y) (p : Reaches G t y)
    (hv : Works G t y A B) (ta : t ∉ A) (tb : t ∉ B) (ya : y ∉ A) (yb : y ∉ B)
    (ab : Disjoint A B) (clean : ∀ i, wire G t y i → i ∉ A)
    {b} (hb : b ∈ B)
    (f : Cost n) (loc : localCost G f)
    (zero : ∀ i x, ∃ v, v ≠ 3 ∧ f i x v = 0)
    (good : ∀ i, f i (fun _ => 1) 1 = 0)
    (trial : ∀ i, f i (fun j => @ite (Fin 4) (wire G t y j) (Classical.propDecidable _) 3 1) 1 = 0)
    (w : X n) (nw : ∀ i, w i ≠ 3) (wy : w y = 2) (wa : ∀ i ∈ A, w i = 1) (cost : price f w ≤ 1)
    (obs : ∀ z, (∀ i, f i z (z i) = 0) →
      ((∀ i ∈ A, z i = 1) → z b = 1) ∧ (z y = 2 → z b = 2))
    (cut : ∀ z, z y = 2 → (∀ i ∈ A, z i = 1) →
      (∀ i, i ≠ y → ¬ wire G t y i → f i z (z i) = 0) → False) : False := by
  classical
  let e := min 1 (L n ^ 5 / N n ^ 3 / 2)
  have np := Np n
  have lp := Lp n
  have ep : 0 < e := lt_min one_pos (by positivity)
  have es : e ≤ 1 := min_le_left _ _
  have small : e * N n ^ 3 < L n ^ 5 := by
    rw [← lt_div_iff₀ (pow_pos np _)]
    exact (min_le_right _ _).trans_lt (half_lt_self (by positivity))
  obtain ⟨K,reg,_,hi,lo⟩ := priced t y (G := G) (J := G) (fun _ => Subset.rfl) f loc zero ep es
  let Q v := run K t y (point v) true
  let x : X n := fun _ => 1
  let z := Function.update x y 2
  have zy : z y = 2 := by simp [z]
  have za (i) (h : i ∈ A) : z i = 1 := Function.update_of_ne (ne_of_mem_of_not_mem h ya) _ _
  have hz : z ∈ off {y} x := by simp only [off,mem_filter,mem_univ,true_and,mem_singleton]; exact fun i h => Function.update_of_ne h _ _
  have low (S) : L n ≤ marg K.law S x := by
    apply low1 _ _ x (fun _ _ => rfl)
    intro i
    simpa [x,good] using lo i x 1 (by decide)
  have q1 : L n ≤ marg (Q (x y)).law A x := by
    let v : X n := fun i => if wire G t y i then 3 else 1
    apply low1 _ _ v (fun i h => ite_eq_right (fun a => clean i a h))
    intro i
    have e' : f i v 1 = 0 := by simpa [v] using trial i
    by_cases iy : i = y
    · subst i
      simp [Q,run,point,v,x,wire]; norm_num
    by_cases h : wire G t y i
    · norm_num [Q,run,point,v,h,iy]
    have d := lo i v 1 (by decide)
    rw [e',pow_zero,one_mul] at d
    simpa [Q,run,iy,h,v] using d
  have low2 : e * L n ≤ marg K.law ({y} ∪ A) z := by
    rw [marg_eq_agree]
    have h : w ∈ agree ({y} ∪ A) z := by
      refine mem_agree.mpr fun i hi => ?_
      rcases mem_union.mp hi with a|a
      · rw [mem_singleton.mp a,wy,zy]
      exact (wa _ a).trans (za _ a).symm
    apply le_trans _ (single_le_sum (fun _ _ => K.nn _) h)
    apply le_trans (b := e ^ price f w * L n)
    · exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_of_le_one ep.le es cost) lp.le
    rw [show L n = ∏ _i : Fin n, (1/4 : ℝ) by simp [L],price,← prod_pow_eq_pow_sum,← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => lo i w _ (nw i))
  have force (u i) (h : e < K.k i u (u i)) : f i u (u i) = 0 := by
    by_contra no
    exact h.not_ge ((hi i u).trans (by simpa using pow_le_pow_of_le_one ep.le es (Nat.one_le_iff_ne_zero.mpr no)))
  have q2 : marg (Q (z y)).law A z ≤ N n * e := by
    refine high1 _ ep _ fun u h => ?_
    by_contra! no
    have uy : u y = 2 := by
      by_contra a
      have g := no y
      simp [Q,run,point,zy,a] at g
      exact ep.not_gt g
    apply cut u uy (fun i hi => (h _ hi).trans (za i hi))
    intro i iy w
    exact force u i (by simpa [Q,run,iy,w] using no i)
  have bound (S) : marg K.law S x ≤ 1 :=
    (margSub _ K.nn (empty_subset _) x).trans_eq (K.total hg x)
  have bc (U V) : L n ≤ cond K.law U V x := by
    rw [cond,le_div_iff₀ (lp.trans_le (low _))]
    exact (mul_le_of_le_one_right lp.le (bound V)).trans (low _)
  have s1 : L n * L n ≤ baseMix K.law y A B x :=
    (mul_le_mul (bc B A) (bc {y} B) lp.le (lp.trans_le (bc _ _)).le).trans
      (single_le_sum (fun _ _ => mul_nonneg (div_nonneg (mNonneg K.nn _ _) (mNonneg K.nn _ _))
        (div_nonneg (mNonneg K.nn _ _) (mNonneg K.nn _ _))) (show x ∈ off B x by simp [off]))
  have s2 : baseMix K.law y A B z * L n ≤ N n * (N n * e) := by
    have ub (r : X n) (hr : r ∈ off B z) :
        cond K.law B A r * cond K.law {y} B r * L n ≤ N n * e := by
      have ra i (h : i ∈ A) := (agree_off hr ab.symm i h).trans (za i h)
      have ry : r y = 2 := (agree_off hr (disjoint_singleton_right.mpr yb) _ (mem_singleton_self _)).trans zy
      have l : L n ≤ marg K.law A r := by rw [marg_congr _ A ra]; exact low _
      rw [mul_right_comm]
      have m : cond K.law B A r * L n ≤ marg K.law (B ∪ A) r := by
        rw [cond]; exact (mul_le_mul_of_nonneg_left l (div_nonneg (mNonneg K.nn _ _) (mNonneg K.nn _ _))).trans_eq
          (div_mul_cancel₀ _ (lp.trans_le l).ne')
      have cond0 : 0 ≤ cond K.law {y} B r := div_nonneg (mNonneg K.nn _ _) (mNonneg K.nn _ _)
      apply le_trans (mul_le_mul_of_nonneg_right m cond0)
      by_cases br : r b = 1
      · apply le_trans (mul_le_mul_of_nonneg_right (margSub _ K.nn subset_union_left r) cond0)
        rw [cond]
        apply le_trans (b := marg K.law ({y} ∪ B) r)
        · by_cases k : marg K.law B r = 0
          · rw [k,zero_mul]; exact mNonneg K.nn _ _
          rw [mul_div_cancel₀ _ k]
        refine high1 _ ep _ fun u h => ?_
        by_contra! no
        have e' := (obs u fun i => force _ i (no i)).2 ((h y (by simp)).trans ry)
        rw [h b (by simp [hb]),br] at e'
        contradiction
      have c : cond K.law {y} B r ≤ 1 := by
        by_cases k : marg K.law B r = 0
        · simp [cond,k]
        rw [cond,div_le_iff₀ (lt_of_le_of_ne (mNonneg K.nn _ _) (Ne.symm k)),one_mul]
        exact margSub _ K.nn subset_union_right _
      apply le_trans (mul_le_of_le_one_right (mNonneg K.nn _ _) c)
      refine high1 _ ep _ fun u h => ?_
      by_contra! no
      have e' := (obs u fun i => force _ i (no i)).1 fun i hi => (h i (mem_union_right _ hi)).trans (ra i hi)
      exact br ((h b (mem_union_left _ hb)).symm.trans e')
    rw [baseMix,Finset.sum_mul]
    apply le_trans (sum_le_sum ub)
    apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (mul_pos np ep).le))
    simp [N]
  obtain ⟨c,hc,eq⟩ := ratioConst hg ty p hv ta tb ya yb clean K reg x
  have cl : L n * (L n * L n) ≤ c :=
    (mul_le_mul q1 s1 (by positivity) (mNonneg (Q _).nn _ _)).trans
      ((eq x (by simp [off])).le.trans (mul_le_of_le_one_right hc.le (bound _)))
  have e2 := eq z hz
  have ls := mul_le_mul_of_nonneg_right
    (mul_le_mul cl low2 (by positivity) hc.le) lp.le
  rw [← e2,mul_assoc (marg _ A z)] at ls
  have r := ls.trans (mul_le_mul q2 s2
    (mul_nonneg (support (B := B) K reg clean z).2.2.le lp.le) (by positivity))
  linarith only [r,mul_lt_mul_of_pos_right small ep]
end
end Trial
namespace Trial
open Filter Topology
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n} {A B : Finset (Fin n)}


/- The common source q transmits a value to Y and B. The path out of Y
copies that value to a. Under the intervention fixing Y to 2, seeing
a equal to 1 requires at least one transmission error. -/
theorem conflictCopy (hg : Acyclic G) (ty : t ≠ y) (p : Reaches G t y)
    (hv : Works G t y A B) (ta : t ∉ A) (tb : t ∉ B) (ya : y ∉ A) (yb : y ∉ B)
    (ab : Disjoint A B) (clean : ∀ i, wire G t y i → i ∉ A)
    {a b q : Fin n} (ha : a ∈ A) (hb : b ∈ B)
    (qy : Reaches (under G A) q y) (ay : Reaches (under G A) y a)
    (qb : Reaches (under G A) q b ∨ Reaches G a b) : False := by
  classical
  let J := under G A
  have sub : J.Sub G := fun _ => sdiff_subset
  let D (i) := Reaches G a i
  let P (i) := Reaches J q i ∧ i ∉ A ∧ ¬D i
  have ny : y ≠ a := ne_of_mem_of_not_mem ha ya |>.symm
  have dy : ¬D y := reaches_asymm_of_ne hg (reaches_sub sub ay) ny.symm
  have py : P y := ⟨qy,ya,dy⟩
  have back (i) (hi : P i) (j) (e : j ∈ J i) (pj : Reaches J q j) : P j :=
    ⟨pj,(mem_sdiff.mp e).2,fun h => hi.2.2 (h.tail (sub i e))⟩
  have pq : P q := by
    refine ⟨.refl,?_,fun h => dy (h.trans (reaches_sub sub qy))⟩
    rcases qy.cases_head with e|⟨i,hi,_⟩
    · rwa [e]
    exact (mem_sdiff.mp hi).2
  have da : D a := .refl
  have act (i) (hi : P i) (ne : i ≠ q) : ∃ j ∈ G i, P j := by
    obtain ⟨j,pj,e⟩ := parent_on_path hi.1 ne
    exact ⟨j,sub i e,back _ hi j e pj⟩
  have ent : ∃ j ∈ G a, P j := by
    obtain ⟨j,pj,e⟩ := parent_on_path ay ny.symm
    exact ⟨j,sub a e,qy.trans pj,(mem_sdiff.mp e).2,mem_parent_no_reverse hg (sub a e)⟩
  let fire (H : Fin n → Prop) (i : Fin n) (x : X n) := ∃ j ∈ G i, H j ∧ x j = 2
  let src (i : Fin n) := if D i ∧ i ≠ a then D else P
  let pick (i) (x) : Fin 4 := if (D i ∨ P i) ∧ fire (src i) i x then 2 else 1
  let ok (i) (x) (v : Fin 4) := if i = q then v = 1 ∨ v = 2 else v = pick i x
  let f : Cost n := fun i x v => if ok i x v then 0 else 1
  have loc : localCost G f := by
    intro i x w h
    have e : fire (src i) i x ↔ fire (src i) i w :=
      exists_congr fun j => and_congr_right fun hj => by rw [h _ hj]
    simp only [f,ok,pick,e]
  have zero (i x) : ∃ v, v ≠ 3 ∧ f i x v = 0 := by
    by_cases iq : i = q
    · exact ⟨1,by decide,by simp [f,ok,iq]⟩
    exact ⟨pick i x,by unfold pick; split <;> decide,by simp [f,ok,iq]⟩
  have one (i) (x : X n) (h : ∀ j, x j ≠ 2) : f i x 1 = 0 := by
    have no : ¬fire (src i) i x := fun ⟨j,_,_,e⟩ => h j e
    simp [f,ok,pick,no]
  let w : X n := fun i => if P i then 2 else 1
  have low (i) (ne : i ≠ a) : f i w (w i) = 0 := by
    by_cases ip : P i
    · by_cases iq : i = q
      · rw [show w i = 2 from ite_eq_left ip]
        simp [f,ok,iq]
      obtain ⟨j,hj,jp⟩ := act i ip iq
      have z : fire (src i) i w := ⟨j,hj,by simp [src,ip.2.2,jp],ite_eq_left jp⟩
      rw [show w i = 2 from ite_eq_left ip]
      simp [f,ok,pick,ip,z]
    have no : ¬ ((D i ∨ P i) ∧ fire (src i) i w) := by
      rintro ⟨h,j,_,sj,wj⟩
      have dj : D j := by simpa [src,h.resolve_right ip,ne] using sj
      have nj : ¬P j := fun a => a.2.2 dj
      rw [show w j = 1 from ite_eq_right nj] at wj
      contradiction
    rw [show w i = 1 from ite_eq_right ip]
    have e : pick i w = 1 := ite_eq_right no
    simp [f,ok,e]
  have nextVal (z : X n) (i) (h : f i z (z i) = 0) (nq : i ≠ q) : z i = pick i z := by
    simpa [f,ok,nq] using h
  have step (z : X n) (i) (h : f i z (z i) = 0) (nq : i ≠ q)
      (active : D i ∨ P i) (j) (e : j ∈ G i) (sj : src i j) (zj : z j = 2) : z i = 2 :=
    (nextVal z i h nq).trans (ite_eq_left ⟨active,j,e,sj,zj⟩)
  have advance (z : X n) (zy : z y = 2)
      (h : ∀ i, i ≠ y → ¬ wire G t y i → f i z (z i) = 0) : z a = 2 := by
    suffices ∀ i, Reaches J y i → Reaches J i a → z i = 2 from this a ay .refl
    intro i e
    induction e with
    | refl => exact fun _ => zy
    | @tail j i d he ih =>
      intro ia
      have yi : Reaches G y i := reaches_sub sub (d.tail he)
      have ij := mem_parent_no_reverse hg (sub i he)
      have no : ¬ Reaches G i y := fun g => ij (g.trans (reaches_sub sub d))
      have inq : i ≠ q := fun e => no (e.symm ▸ reaches_sub sub qy)
      have jp : P j := ⟨qy.trans d,(mem_sdiff.mp he).2,fun r => ij ((reaches_sub sub ia).trans r)⟩
      have noD : ¬ (D i ∧ i ≠ a) :=
        fun r => reaches_asymm_of_ne hg r.1 r.2 (reaches_sub sub ia)
      apply step z i (h _ (fun e => no (e ▸ Relation.ReflTransGen.refl))
        (fun r => no r.2.2)) inq _ j (sub i he) (by simpa [src,noD] using jp) (ih (ia.head he))
      by_cases eq : i = a
      · exact .inl (eq.symm ▸ da)
      obtain ⟨k,hk,_⟩ := ia.cases_head.resolve_left eq
      exact .inr ⟨qy.trans (d.tail he),(mem_sdiff.mp hk).2,fun r => noD ⟨r,eq⟩⟩
  refine signalBad hg ty p hv ta tb ya yb ab clean hb f loc zero (fun i => one i _ (fun _ => by decide))
    (fun i => one i _ (fun j => by split <;> decide))
    w (fun i => by unfold w; split <;> decide) (ite_eq_left py)
    (fun i hi => ite_eq_right fun e => e.2.1 hi) ?_ ?_ ?_
  · rw [price,sum_eq_single_of_mem a (mem_univ a) (fun j _ h => low j h)]
    unfold f; split <;> decide
  · intro z h
    obtain ⟨r,hr⟩ := hg
    have qp : z q = 1 ∨ z q = 2 := by apply or_iff_not_imp_left.mpr; simpa [f,ok] using h q
    have e (i) (hi : D i ∨ P i) : z i = z q := by
      induction i using (measure r).wf.induction with
      | h i ih =>
        by_cases iq : i = q
        · rw [iq]
        have sc (j) (s : src i j) : D j ∨ P j := by
          unfold src at s
          split at s
          · exact .inl s
          exact .inr s
        have existS : ∃ j ∈ G i, src i j := by
          by_cases di : D i ∧ i ≠ a
          · obtain ⟨j,dj,ej⟩ := parent_on_path di.1 di.2
            exact ⟨j,ej,by simpa [src,di] using dj⟩
          simp only [src,ite_eq_right di]
          rcases hi with d|g
          · have := (not_and.mp di d)
            have eq : i = a := by_contra fun n => this n
            rwa [eq]
          exact act i g iq
        rw [nextVal z i (h i) iq]
        rcases qp with hq|hq
        · have nd : ¬ fire (src i) i z := by
            rintro ⟨j,hj,s,v⟩
            rw [ih j (hr _ _ hj) (sc _ s),hq] at v
            contradiction
          rw [hq]; exact ite_eq_right fun r => nd r.2
        obtain ⟨j,hj,s⟩ := existS
        rw [hq]
        exact ite_eq_left ⟨hi,j,hj,s,(ih j (hr _ _ hj) (sc _ s)).trans hq⟩
    have eb : z b = z q := by
      apply e
      by_cases db : D b
      · exact .inl db
      exact .inr ⟨qb.resolve_right db,disjoint_right.mp ab hb,db⟩
    exact ⟨fun u => eb.trans ((e a (.inl da)).symm.trans (u a ha)),
      fun u => eb.trans ((e y (.inr py)).symm.trans u)⟩
  intro z zy za h
  have two := advance z zy h
  rw [za a ha] at two
  contradiction
end
end Trial
namespace Trial
open Filter Topology
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n} {A B : Finset (Fin n)}

theorem firstHit {u v : Fin n} (A : Finset (Fin n)) (p : Reaches G u v) :
    Reaches (under G A) u v ∨ ∃ a ∈ A, Reaches (under G A) u a ∧ Reaches G a v := by
  induction p with
  | refl => exact Or.inl .refl
  | @tail j i r e ih =>
    rcases ih with h|⟨a,ha,d,s⟩
    · by_cases m : j ∈ A
      · exact Or.inr ⟨j,m,h,.single e⟩
      exact Or.inl (h.tail (mem_sdiff.mpr ⟨e,m⟩))
    exact Or.inr ⟨a,ha,d,s.tail e⟩

theorem colors (p : Reaches G t y)
    (noA : ∀ i, Reaches G i y → i ∉ ancestors (under G {y}) A)
    (noB : ∀ i, Reaches G i y → i ∉ ancestors G B) :
    DSep G {t} A {y} ∧ DSep G {y} B ∅ := by
  have up (c) (h : Reaches G c y) (i) (e : i ∈ insert c (G c)) : Reaches G i y := by
    rcases mem_insert.mp e with rfl|e
    · exact h
    exact h.head e
  have dn (c) (h : ¬ Reaches G c y) {S} (a : c ∈ ancestors G S) :
      c ∈ ancestors (under G {y}) S := by
    obtain ⟨i,hi,q⟩ := anc_iff_reaches.mp a
    exact anc_iff_reaches.mpr ⟨i,hi,reach_cut_out_of_no_reaches q h⟩
  constructor
  · apply sep_coloring (fun i => Reaches G i y)
    · simpa using p
    · exact fun i hi d => noA i d (ancSelf _ _ hi)
    intro c hc i hi ni j hj nj
    by_cases h : Reaches G c y
    · exact iff_of_true (up _ h _ hi) (up _ h _ hj)
    have u : c ∈ ancestors (under G {y}) A := by
      apply dn _ h
      obtain ⟨k,hk,d⟩ := anc_iff_reaches.mp hc
      rcases mem_union.mp hk with hk|hk
      · rcases mem_union.mp hk with hk|hk
        · rw [mem_singleton.mp hk] at d
          exact (h (d.trans p)).elim
        exact anc_iff_reaches.mpr ⟨k,hk,d⟩
      rw [mem_singleton.mp hk] at d
      exact (h d).elim
    have ns (a) (e : a ∈ insert c (G c)) (ne : a ∉ ({y} : Finset _)) :
        ¬ Reaches G a y := by
      rcases mem_insert.mp e with rfl|e
      · exact h
      exact fun r => noA a r (paClosed _ _ u (mem_sdiff.mpr ⟨e,ne⟩))
    exact iff_of_false (ns _ hi ni) (ns _ hj nj)
  apply sep_coloring (fun i => Reaches G i y)
  · intro i hi; rw [mem_singleton.mp hi]
  · exact fun i hi d => noB i d (ancSelf _ _ hi)
  intro c hc i hi _ j hj _
  by_cases h : Reaches G c y
  · exact iff_of_true (up _ h _ hi) (up _ h _ hj)
  have u : c ∈ ancestors G B := by
    rw [union_empty] at hc
    obtain ⟨k,hk,d⟩ := anc_iff_reaches.mp hc
    rcases mem_union.mp hk with hk|hk
    · rw [mem_singleton.mp hk] at d; exact (h d).elim
    exact anc_iff_reaches.mpr ⟨k,hk,d⟩
  have m := insert_subset u (paClosed G _ u)
  exact iff_of_false (fun r => noB i r (m hi)) (fun r => noB j r (m hj))


/- In the remaining case use the first member of A reached from Y.
A simultaneous reachability argument excludes common sources for
Y and B and for Y and A with outgoing Y edges cut. -/
theorem causal (hg : Acyclic G) (ty : t ≠ y) (p : Reaches G t y)
    (hv : Works G t y A B) (ta : t ∉ A) (tb : t ∉ B) (ya : y ∉ A) (yb : y ∉ B)
    (ab : Disjoint A B)
    (free : ∀ j, t ∈ G j → Reaches G j y → j ∉ ancestors (under G {y}) A) :
    DSep G {y} A B ∨ DSep G {t} A {y} ∧ DSep G {y} B ∅ := by
  classical
  have clean : ∀ i, wire G t y i → i ∉ A := fun _ wi => onWire hg ta free wi
  by_cases out : y ∈ ancestors (under G B) A
  case neg => exact .inl (causalSep hg ty p hv ta tb ya yb ab clean out)
  right
  have yA : ∃ a ∈ A, Reaches (under G A) y a := by
    obtain ⟨i,h,d⟩ := anc_iff_reaches.mp out
    have sub : (under G B).Sub G := fun _ => sdiff_subset
    rcases firstHit A (reaches_sub sub d) with h'|⟨a,ha,pa,_⟩
    · exact ⟨i,h,h'⟩
    exact ⟨a,ha,pa⟩
  have fork (q) (qy : Reaches (under G A) q y) (b) (hb : b ∈ B)
      (qb : Reaches (under G A) q b) : False := by
    obtain ⟨a,ha,ay⟩ := yA
    exact conflictCopy hg ty p hv ta tb ya yb ab clean ha hb qy ay (.inl qb)
  have noY (b) (hb : b ∈ B) (d : Reaches G y b) : False := by
    rcases firstHit A d with qb|⟨a,ha,ay,ab'⟩
    · exact fork y .refl b hb qb
    exact conflictCopy hg ty p hv ta tb ya yb ab clean ha hb .refl ay (.inr ab')
  let H := under G {y}
  let J := under H B
  have sg : H.Sub G := fun _ => sdiff_subset
  have sj : J.Sub H := fun _ => sdiff_subset
  have jg : J.Sub G := fun i => Subset.trans (sj i) (sg i)
  have nyt : y ∉ ancestors J A := by
    intro e
    obtain ⟨a,ha,r⟩ := anc_iff_reaches.mp e
    rcases (reaches_sub sj r).cases_head with rfl|⟨j,h,_⟩
    · exact ya ha
    exact (mem_sdiff.mp h).2 (mem_singleton_self _)
  have block (q) (qy : Reaches J q y) (a) (ha : a ∈ A) (qa : Reaches J q a) : False := by
    have pr := fun K reg loc =>
      project hg ty p hv ta tb ya yb ab clean K reg (acyclic_subgraph hg jg) loc nyt
    exact noBridge jg (fun i => disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2)
      ya yb pr ab q q (anc_iff_reaches.mpr ⟨a,ha,qa⟩)
      (anc_iff_reaches.mpr ⟨y,mem_singleton_self _,qy⟩) (fun n => (n rfl).elim)
  have clear (i) (r : Reaches G i y) :
      Reaches J i y ∧ Reaches (under G A) i y := by
    induction r using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨.refl,.refl⟩
    | @head i j e d ih =>
      have iy : i ∉ ({y} : Finset _) := by
        rw [mem_singleton]; rintro rfl; exact mem_parent_no_reverse hg e d
      have bn : i ∉ B := by
        intro bi
        have ni := disjoint_right.mp ab bi
        exact fork i (ih.2.head (mem_sdiff.mpr ⟨e,ni⟩)) i bi .refl
      have h : Reaches J i y :=
        ih.1.head (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨e,iy⟩,bn⟩)
      have an : i ∉ A := fun ai => block i h i ai .refl
      exact ⟨h,ih.2.head (mem_sdiff.mpr ⟨e,an⟩)⟩
  have avoid (i) (r : Reaches G i y) (j) (d : Reaches H i j) :
      Reaches J i j ∧ Reaches (under G A) i j := by
    induction d with
    | refl => exact ⟨.refl,.refl⟩
    | @tail k j _ e ih =>
      have kn : k ∉ B := fun m => fork i (clear _ r).2 k m ih.2
      have ka : k ∉ A := fun m => block i (clear _ r).1 k m ih.1
      exact ⟨ih.1.tail (mem_sdiff.mpr ⟨e,kn⟩),ih.2.tail (mem_sdiff.mpr ⟨sg _ e,ka⟩)⟩
  apply colors p
  · intro i r e
    obtain ⟨j,hj,d⟩ := anc_iff_reaches.mp e
    exact block i (clear _ r).1 j hj (avoid i r _ d).1
  intro i r e
  obtain ⟨j,hj,d⟩ := anc_iff_reaches.mp e
  have q : Reaches H i j := reach_cut_out d fun k hk g => noY _ hj (g.head hk)
  exact fork i (clear _ r).2 j hj (avoid i r _ q).2

end
end Trial

section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
private theorem apart (hr : Binding R t y) :
    t ≠ y ∧ t ∉ R 2 ∧ t ∉ R 3 ∧ y ∉ R 2 ∧ y ∉ R 3 ∧ Disjoint (R 2) (R 3) := by
  have hh (i j : Fin 4) (h : i ≠ j) := hr.disjoint i j h
  refine ⟨?_,?_,?_,?_,?_,hh 2 3 (by decide)⟩
  · simpa [hr.treatment,hr.outcome] using hh 0 1 (by decide)
  · simpa [hr.treatment] using hh 0 2 (by decide)
  · simpa [hr.treatment] using hh 0 3 (by decide)
  · simpa [hr.outcome] using hh 1 2 (by decide)
  · simpa [hr.outcome] using hh 1 3 (by decide)

end

theorem necessary : Formula.SetNecessary F H := by
    intro n G hg R t y hr hv
    obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
    have w : Works G t y (R 2) (R 3) := by
      intro card M x
      rw [← hv card M x,eval_shape M hr,hr.treatment,hr.outcome]
    have base : C.HoldsSets G R → H n G R := fun c => GraphCond.Pruned.base _ (Or.inl c)
    by_cases p : Reaches G t y
    · have free := fun j => clearChild hg w ty ta ya yb ab (j := j)
      rcases Trial.causal hg ty p w ta tb ya yb ab free with d | ⟨d,e⟩
      · apply reduce_via hg hr _ hv Adj.necessary
        simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.outcome] using d
      · apply base
        simp only [C,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome,
          List.toFinset_cons,List.toFinset_nil,biUnion_insert,biUnion_empty,union_empty,
          bar_empty,under_empty]
        exact Or.inr (Or.inr ⟨d,Or.inr e,needUnbiased hg w ty ta ya yb ab d (.inr e)⟩)
    · apply base
      simp only [C,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome,
        List.toFinset_cons,List.toFinset_nil,biUnion_insert,biUnion_empty,union_empty,
        bar_empty,under_empty,mem_singleton,exists_eq_left]
      refine Or.inl ⟨?_, noncausal hg w ty ta ya yb ab p⟩
      simpa [anc_iff_reaches] using p

end IdTheory.Discovered.Shape68

example : IdTheory.Formula.SetNecessary IdTheory.Discovered.Shape68.F IdTheory.Discovered.Shape68.H :=
  IdTheory.Discovered.Shape68.necessary

example : IdTheory.Formula.SetNecessaryMixed IdTheory.Discovered.Shape68.F IdTheory.Discovered.Shape68.H :=
  IdTheory.Formula.SetNecessary.mixed IdTheory.Discovered.Shape68.necessary

#print axioms IdTheory.Discovered.Shape68.necessary
