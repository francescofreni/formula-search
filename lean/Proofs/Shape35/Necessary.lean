import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape35

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a) P(y | a, b, t) (sum_{t} P(b | a, t) P(t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 ∅) (.mul (.prob 1 {0, 2, 3}) (.sum {0} (.mul (.prob 3 {0, 2}) (.prob 0 ∅))))))

/-- The criterion: ((((({T} ⊥ {Y} | {} in G[under T]) ∧ ({Y} ⊥ {A} | {T} in G)) ∨ (({T} ⊥ {A} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {A} in G[under T]))) ∧ (({B} ⊥ {T} | {A} in G) ∨ ({Y} ⊥ {B} | {A, T} in G))) ∨ (({T} ⊥ {B} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({A} ⊥ {B, Y} | {T} in G)) ∨ (({T} ⊥ {A} | {} in G) ∧ ({T} ⊥ {A, B} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {A, B} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [1] [2] [0])) (.and (.dsep ⟨[0], []⟩ [0] [2] []) (.dsep ⟨[], [0]⟩ [0] [1] [2]))) (.or (.dsep ⟨[], []⟩ [3] [0] [2]) (.dsep ⟨[], []⟩ [1] [3] [2, 0]))) (.or (.and (.dsep ⟨[0], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.dsep ⟨[], []⟩ [2] [3, 1] [0]))) (.and (.dsep ⟨[], []⟩ [0] [2] []) (.and (.dsep ⟨[0], []⟩ [0] [2, 3] []) (.dsep ⟨[], [0]⟩ [0] [1] [2, 3])))))
/-
Necessity for shape 35. The roles in order are T, Y, A, B.
An Arrow joins two roles by a directed path whose interior avoids all roles.
A Fork has two such paths from a common nonrole vertex.

The proof first shows how to test validity against a binary model built from
any selection of Arrows and Forks. It then excludes specific configurations
by exact rational calculations. Finally, colorSep turns absence of paths
into separation in the original graph. The case splits in necessary concern
only the existence of paths. All lemmas allow arbitrarily many other vertices.
-/

-- Binary arithmetic. Each role table returns the numerator of the probability
-- of true over 8. The k independent fair bits index the chosen Forks.
-- With cut = true we omit the treatment factor, evaluating at T = true.
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

abbrev R := Fin 4
abbrev Bits := R → Bool
abbrev Noise (k : ℕ) := Fin k → Bool
abbrev Table (k : ℕ) := R → Bits → Noise k → ℕ

def vec (t y a b : Bool) : Bits := fun i =>
  if i = 0 then t else if i = 1 then y else if i = 2 then a else b

def plusB {α : Type} [Add α] (f : Bool → α) := f true + f false

def total : (k : ℕ) → (Noise k → ℕ) → ℕ
  | 0, f => f (fun _ => false)
  | k+1, f => plusB fun b => total k (fun z => f (Fin.cons b z))

def wt {k : ℕ} (p : Table k) (i : R) (x : Bits) (z : Noise k) :=
  if x i then p i x z else 8 - p i x z

def count {k : ℕ} (p : Table k) (cut : Bool) (x : Bits) : ℕ :=
  total k fun z => (if cut then 8 else wt p 0 x z) *
    wt p 1 x z * wt p 2 x z * wt p 3 x z

def joint4 {k : ℕ} (p : Table k) (cut t y a b : Bool) : ℚ :=
  (count p cut (vec t y a b) : ℚ) / (2^k * 8^4)

abbrev Law := Bool → Bool → Bool → Bool → ℚ
def tab (f : Law) (t a b : Bool) := plusB fun y => f t y a b
def ta (f : Law) (t a : Bool) := plusB (tab f t a)
def tm (f : Law) (t : Bool) := plusB (ta f t)
def am (f : Law) (a : Bool) := plusB fun t => ta f t a
def calcF (f : Law) := plusB fun b => plusB fun a =>
  am f a / plusB (tm f) * (f true true a b / tab f true a b *
    plusB fun t => tab f t a b / ta f t a * (tm f t / plusB (tm f)))
def calcY (f : Law) := plusB fun b => plusB fun a => f true true a b
def bit (b : Bool) : ℕ := if b then 1 else 0

noncomputable section

-- Elementary right limits, to allow perfect copying on hidden paths.
def Stable (f : ℝ → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ t, 0 < t → t < d → |f t - f 0| < e

namespace Stable
variable {f g : ℝ → ℝ}

theorem const (c : ℝ) : Stable (fun _ => c) :=
  fun _ he => ⟨1, one_pos, fun _ _ _ => by simpa using he⟩

theorem add (hf : Stable f) (hg : Stable g) : Stable (fun t => f t + g t) := by
  intro e he
  obtain ⟨d, hd, H⟩ := hf (e/2) (half_pos he)
  obtain ⟨b, hb, B⟩ := hg (e/2) (half_pos he)
  refine ⟨min d b, lt_min hd hb, fun t ht ht' => ?_⟩
  obtain ⟨h, h'⟩ := lt_min_iff.mp ht'
  rw [show f t + g t - (f 0 + g 0) = f t - f 0 + (g t - g 0) by ring]
  exact lt_of_le_of_lt (abs_add_le _ _) (by linarith [H t ht h, B t ht h'])

theorem mul (hf : Stable f) (hg : Stable g) : Stable (fun t => f t * g t) := by
  intro e he
  have u : 0 < |f 0| + 1 := by linarith [abs_nonneg (f 0)]
  have v : 0 < |g 0| + 1 := by linarith [abs_nonneg (g 0)]
  obtain ⟨d, hd, H⟩ := hf (min 1 (e/2 / (|g 0|+1))) (lt_min one_pos (div_pos (half_pos he) v))
  obtain ⟨b, hb, B⟩ := hg (e/2 / (|f 0|+1)) (div_pos (half_pos he) u)
  refine ⟨min d b, lt_min hd hb, fun t ht ht' => ?_⟩
  obtain ⟨h, h'⟩ := lt_min_iff.mp ht'
  obtain ⟨p, q⟩ := lt_min_iff.mp (H t ht h)
  have r := (lt_div_iff₀ v).mp q
  have s := (lt_div_iff₀ u).mp (B t ht h')
  have m : |f t| ≤ |f 0| + 1 := by linarith [abs_sub_abs_le_abs_sub (f t) (f 0)]
  rw [show f t * g t - f 0 * g 0 = (g t - g 0)*f t + (f t - f 0)*g 0 by ring]
  refine lt_of_le_of_lt (abs_add_le _ _) ?_
  rw [abs_mul, abs_mul]
  linarith [mul_le_mul_of_nonneg_left m (abs_nonneg (g t - g 0)), abs_nonneg (f t - f 0)]

theorem inv (hf : Stable f) (hp : 0 < f 0) : Stable (fun t => (f t)⁻¹) := by
  intro e he
  obtain ⟨d, hd, H⟩ := hf (min (f 0/2) (e * (f 0/2 * f 0)))
    (lt_min (half_pos hp) (mul_pos he (mul_pos (half_pos hp) hp)))
  refine ⟨d, hd, fun t ht ht' => ?_⟩
  obtain ⟨p, q⟩ := lt_min_iff.mp (H t ht ht')
  have u : f 0/2 < f t := by linarith [(abs_lt.mp p).1]
  have v := lt_trans (half_pos hp) u
  change |(f t)⁻¹ - (f 0)⁻¹| < e
  rw [← one_div, ← one_div, div_sub_div _ _ v.ne' hp.ne', one_mul, mul_one,
    abs_div, abs_of_pos (mul_pos v hp), abs_sub_comm]
  exact (div_lt_iff₀ (mul_pos v hp)).mpr
    (lt_trans q (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right u hp) he))

theorem div (hf : Stable f) (hg : Stable g) (hp : 0 < g 0) : Stable (fun t => f t / g t) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hp)

theorem sum {ι : Type} (s : Finset ι) {a : ℝ → ι → ℝ} (ha : ∀ i, Stable (fun t => a t i)) :
    Stable (fun t => ∑ i ∈ s, a t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih => simp only [sum_insert hi]; exact (ha i).add ih

theorem prod {ι : Type} (s : Finset ι) {a : ℝ → ι → ℝ} (ha : ∀ i, Stable (fun t => a t i)) :
    Stable (fun t => ∏ i ∈ s, a t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | @insert i s hi ih => simp only [prod_insert hi]; exact (ha i).mul ih

theorem agree (hf : Stable f) (hg : Stable g) (h : ∀ t, 0 < t → t < 1 → f t = g t) :
    f 0 = g 0 := by
  by_contra ne
  have e := half_pos (abs_pos.mpr (sub_ne_zero.mpr ne))
  obtain ⟨d, hd, H⟩ := hf _ e
  obtain ⟨b, hb, B⟩ := hg _ e
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min one_pos (lt_min hd hb))
  obtain ⟨a, w⟩ := lt_min_iff.mp ht'
  obtain ⟨u, v⟩ := lt_min_iff.mp w
  have p := H t ht u
  rw [h t ht a, abs_sub_comm (g t)] at p
  linarith [B t ht v, abs_sub_le (f 0) (g t) (g 0)]
end Stable

-- Validity extends to nonnegative tables whose joint role margin has full
-- support. Mix every local table with uniform noise and take the limit.
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}
abbrev Values {n : ℕ} (c : Fin n → ℕ) := ∀ i, Fin (c i)
structure Weak (G : Graph (Fin n)) (c : Fin n → ℕ) where
  row : ∀ i, Values c → Fin (c i) → ℝ
  loc : ∀ i x y, (∀ j ∈ G i, x j = y j) → row i x = row i y
  nn : ∀ i x v, 0 ≤ row i x v
  norm : ∀ i x, ∑ v, row i x v = 1

variable {c : Fin n → ℕ}

def law (M : Weak G c) (cut : Bool) (T : Fin n) (x z : Values c) :=
  ∏ i, if cut = true ∧ i = T then (if z i = x i then (1:ℝ) else 0)
       else M.row i z (z i)

def mixRow (M : Weak G c) (t : ℝ) (i : Fin n) (x : Values c) (v : Fin (c i)) :=
  (1-t) * M.row i x v + t * (c i : ℝ)⁻¹

def smooth (M : Weak G c) (hc : ∀ i, 0 < c i) (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    Model G (fun i => Fin (c i)) where
  cpt := mixRow M t
  local_ i x y h := by funext v; simp only [mixRow, M.loc i x y h]
  pos i x v := add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht'.le) (M.nn i x v))
    (mul_pos ht (inv_pos.mpr (Nat.cast_pos.mpr (hc i))))
  norm i x := by
    have h : (c i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hc i)).ne'
    simp only [mixRow, sum_add_distrib, ← mul_sum, M.norm, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ h]
    ring

def full (r : R → Fin n) := univ.image r

theorem stableF (P : ℝ → Values c → ℝ) (hs : ∀ x, Stable fun t => P t x)
    (hn : ∀ x, 0 ≤ P 0 x) (hp : ∀ x, 0 < marg (P 0) (full r) x)
    (x : Values c) : Stable fun t => (F.map r).eval (P t) x := by
  have sm (S : Finset (Fin n)) (z : Values c) : Stable (fun t => marg (P t) S z) :=
    Stable.sum _ hs
  have ps (S : Finset (Fin n)) (h : S ⊆ full r) (z : Values c) : 0 < marg (P 0) S z := by
    refine lt_of_lt_of_le (hp z) (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hn i))
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact fun j hj => hi j (h hj)
  have sc (i : R) (s : Finset R) (z : Values c) :
      Stable (fun t => cond (P t) {r i} (s.image r) z) :=
    (sm _ _).div (sm _ _) (ps _ (image_subset_image (subset_univ _)) z)
  simp only [F, Formula.map, Formula.eval_sum, Formula.eval_mul, Formula.eval_prob]
  apply Stable.sum
  intro z
  apply Stable.mul (sc _ _ _)
  apply Stable.mul (sc _ _ _)
  apply Stable.sum
  intro w
  exact (sc _ _ _).mul (sc _ _ _)

theorem weak_valid (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (M : Weak G c) (x : Values c)
    (hp : ∀ z, 0 < marg (law M false (r 0) x) (full r) z) :
    (F.map r).eval (law M false (r 0) x) x = marg (law M true (r 0) x) {r 1} x := by
  let P := fun t (z : Values c) => ∏ i, mixRow M t i z (z i)
  let Q := fun t (z : Values c) =>
    ∏ i, if i = r 0 then (if z i = x i then (1:ℝ) else 0) else mixRow M t i z (z i)
  have p0 : P 0 = law M false (r 0) x := by funext z; simp [P, mixRow, law]
  have q0 : Q 0 = law M true (r 0) x := by funext z; simp [Q, mixRow, law]
  rw [← p0] at hp ⊢
  rw [← q0]
  have sr (i : Fin n) (z : Values c) : Stable fun t => mixRow M t i z (z i) := by
    have a : Stable (fun t => t) := fun e he => ⟨e, he, fun t ht he' => by simpa [abs_of_pos ht]⟩
    have b : Stable (fun t => 1-t) := by
      simpa [sub_eq_add_neg] using (Stable.const 1).add ((Stable.const (-1)).mul a)
    exact (b.mul (Stable.const _)).add (a.mul (Stable.const _))
  apply Stable.agree (f := fun t => (F.map r).eval (P t) x)
    (g := fun t => marg (Q t) {r 1} x)
  · apply stableF P (fun z => Stable.prod _ fun i => sr i z) _ hp
    rw [p0]
    intro z
    simp only [law, Bool.false_eq_true, false_and, ite_false]
    exact prod_nonneg fun i _ => M.nn i z _
  · apply Stable.sum
    intro z
    apply Stable.prod
    intro i
    by_cases e : i = r 0
    · simp only [e, ite_true]; exact Stable.const _
    · simp only [e, ite_false]; exact sr i z
  · intro t ht ht'
    let A := smooth M (fun i => Nat.zero_lt_of_lt (x i).isLt) t ht ht'
    have eq : Q t = A.doJoint {r 0} x := by
      funext z
      unfold Q Model.doJoint
      rw [prod_ite]
      simp only [mem_singleton, forall_eq]
      have h : (univ.filter fun i => i = r 0) = {r 0} := by ext; simp
      have k : (univ.filter fun i => ¬ i = r 0) = univ \ {r 0} := by ext; simp
      rw [h, k, prod_singleton]
      split <;> simp [A, smooth]
    rw [eq]
    exact hv c A x

-- Reindex the formula and the effect in terms of just the four bits.
-- The treatment in the inner sum is rebound using putB.
abbrev Enc (c : Fin n → ℕ) (r : R → Fin n) := ∀ i, Bool ≃ Fin (c (r i))

def readB (E : Enc c r) (x : Values c) : Bits := fun i => (E i).symm (x (r i))

def putB (E : Enc c r) (x : Values c) (i : R) (b : Bool) : Values c :=
  Function.update x (r i) (E i b)

theorem read_put (hr : Function.Injective r) (E : Enc c r) (x : Values c)
    (i : R) (b : Bool) (j : R) :
    readB E (putB E x i b) j = if j = i then b else readB E x j := by
  by_cases h : j = i
  · subst j; simp [readB, putB]
  simp [readB, putB, Function.update_of_ne (hr.ne h), h]

theorem peel (E : Enc c r) (P : Values c → ℝ) (i : R)
    (S : Finset (Fin n)) (h : r i ∉ S) (x : Values c) :
    marg P S x = plusB fun b => marg P (insert (r i) S) (putB E x i b) := by
  rw [← sum_marg_insert P h x, ← Equiv.sum_comp (E i), Fintype.sum_bool]
  rfl

theorem offB (E : Enc c r) (i : R)
    (S : Finset (Fin n)) (h : r i ∉ S) (x : Values c) (f : Values c → ℝ) :
    ∑ z ∈ off (insert (r i) S) x, f z =
      ∑ z ∈ off S x, plusB fun b => f (putB E z i b) := by
  rw [sum_off_insert h]
  apply sum_congr rfl
  intro z _
  rw [← Equiv.sum_comp (E i), Fintype.sum_bool]
  rfl

def match4 (E : Enc c r) (P : Values c → ℝ) (f : Law) : Prop :=
  ∀ x, marg P (full r) x = (f (readB E x 0) (readB E x 1) (readB E x 2) (readB E x 3) : ℝ)

theorem full_eq : full r = {r 1,r 0,r 2,r 3} := by
  ext i
  simp [full, Fin.exists_fin_succ]
  tauto

theorem reduceF (hr : Function.Injective r) (E : Enc c r) (P : Values c → ℝ)
    (f : Law) (H : match4 E P f) (x : Values c)
    (xt : readB E x 0 = true) (xy : readB E x 1 = true) :
    (F.map r).eval P x = (calcF f : ℝ) := by
  unfold match4 at H
  rw [full_eq] at H
  have m3 (z : Values c) : marg P {r 0, r 2, r 3} z =
      (tab f (readB E z 0) (readB E z 2) (readB E z 3) : ℝ) := by
    rw [peel E P 1 _ (by simp [hr.eq_iff])]
    simp [plusB, H, read_put hr, tab]
  have m2 (z : Values c) : marg P {r 0, r 2} z =
      (ta f (readB E z 0) (readB E z 2) : ℝ) := by
    rw [peel E P 3 _ (by simp [hr.eq_iff]), insert_comm (r 3), pair_comm (r 3)]
    simp [plusB, m3, read_put hr, ta]
  have mt (z : Values c) : marg P {r 0} z = (tm f (readB E z 0) : ℝ) := by
    rw [peel E P 2 _ (by simp [hr.eq_iff]), pair_comm (r 2)]
    simp [plusB, m2, read_put hr, tm]
  have ma (z : Values c) : marg P {r 2} z = (am f (readB E z 2) : ℝ) := by
    rw [peel E P 0 _ (by simp [hr.eq_iff])]
    simp [plusB, m2, read_put hr, am]
  have m0 (z : Values c) : marg P ∅ z = ((plusB (tm f) : ℚ) : ℝ) := by
    rw [peel E P 0 _ (by simp)]
    simp [plusB, mt, read_put hr]
  have mb (z : Values c) : marg P {r 3, r 0, r 2} z =
      (tab f (readB E z 0) (readB E z 2) (readB E z 3) : ℝ) := by
    rw [insert_comm, pair_comm (r 3), m3]
  have s0 (z : Values c) (g : Values c → ℝ) :
      ∑ w ∈ off {r 0} z, g w = plusB fun b => g (putB E z 0 b) := by
    simpa only [off_empty, sum_singleton, insert_empty_eq] using offB E 0 ∅ (by simp) z g
  have s2 (g : Values c → ℝ) : ∑ z ∈ off {r 2,r 3} x, g z =
      plusB fun b => plusB fun a => g (putB E (putB E x 3 b) 2 a) := by
    rw [offB E 2 _ (by simp [hr.eq_iff]), ← insert_empty_eq (r 3), offB E 3 ∅ (by simp), off_empty, sum_singleton]
  unfold off at s0 s2
  simp only [F, Formula.map, image_insert, image_empty, image_singleton, Formula.eval_sum, Formula.eval_mul,
    Formula.eval_prob, s2, s0, cond, union_empty, ← insert_eq, ma, m0, mt, mb, m2, H, m3]
  simp [calcF, plusB, read_put hr, xt, xy]

theorem reduceY (hr : Function.Injective r) (E : Enc c r) (M : Weak G c)
    (x : Values c) (f : Law)
    (H : ∀ z, readB E z 0 = true →
      marg (law M true (r 0) x) (full r) z =
        (f true (readB E z 1) (readB E z 2) (readB E z 3) : ℝ))
    (xt : readB E x 0 = true) (xy : readB E x 1 = true) :
    marg (law M true (r 0) x) {r 1} x = (calcY f : ℝ) := by
  let P := law M true (r 0) x
  have eq : marg P {r 1} x = marg P {r 0,r 1} x := by
    symm
    apply sum_subset
    · intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz ⊢
      exact fun i hi => hz i (mem_insert_of_mem hi)
    · intro z hz hz'
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
        forall_eq, forall_eq_or_imp] at hz hz'
      have ne : z (r 0) ≠ x (r 0) := fun h => hz' ⟨h,hz⟩
      exact prod_eq_zero (mem_univ (r 0)) (by simp [ne])
  have ex (z : Values c) (ht : readB E z 0 = true) (hy : readB E z 1 = true) :
      marg P {r 3,r 0,r 1} z =
       ((plusB fun a => f true true a (readB E z 3) : ℚ) : ℝ) := by
    rw [peel E P 2 _ (by simp [hr.eq_iff])]
    have hs : ({r 2,r 3,r 0,r 1} : Finset (Fin n)) = full r := by
      rw [full_eq]; ext; simp only [mem_insert, mem_singleton]; tauto
    rw [hs]
    have ht' (a : Bool) : readB E (putB E z 2 a) 0 = true := by simp [read_put hr, ht]
    simp only [plusB, P, H _ (ht' _), Rat.cast_add]
    simp [read_put hr, hy]
  rw [eq, peel E P 3 _ (by simp [hr.eq_iff])]
  have ht' (b : Bool) : readB E (putB E x 3 b) 0 = true := by simp [read_put hr, xt]
  have hy' (b : Bool) : readB E (putB E x 3 b) 1 = true := by simp [read_put hr, xy]
  simp only [plusB, ex _ (ht' _) (hy' _)]
  simp [calcY, plusB, read_put hr]

-- Paths with no internal role, and pairs of such paths.
inductive Way (G : Graph (Fin n)) (r : R → Fin n) (a : Fin n) : Fin n → Prop
  | edge {b} : a ∈ G b → Way G r a b
  | more {b d} : Way G r a b → b ∉ full r → b ∈ G d → Way G r a d

def Arrow (G : Graph (Fin n)) (r : R → Fin n) (i j : R) := Way G r (r i) (r j)
def Fork (G : Graph (Fin n)) (r : R → Fin n) (i j : R) :=
  ∃ a, a ∉ full r ∧ Way G r a (r i) ∧ Way G r a (r j)

theorem memFull (r : R → Fin n) (j : R) : r j ∈ full r :=
  mem_image_of_mem _ (mem_univ _)

def piece {β : Fin n → Type} (r : R → Fin n)
    (f : ∀ j, β (r j)) (g : ∀ i, i ∉ full r → β i) (i : Fin n) : β i :=
  if h : i ∈ full r then
    let a := mem_image.mp h
    (a.choose_spec.2 ▸ f a.choose : β i)
  else g i h

theorem piece_role {β : Fin n → Type} (hr : Function.Injective r)
    (f : ∀ j, β (r j)) (g : ∀ i, i ∉ full r → β i) (j : R) :
    piece r f g (r j) = f j := by
  unfold piece
  rw [dite_eq_left (memFull r j)]
  have transport (l : R) (e : r l = r j) : (e ▸ f l : β (r j)) = f j := by
    have h := hr e
    subst l; rfl
  exact transport _ _

theorem piece_hid {β : Fin n → Type}
    (f : ∀ j, β (r j)) (g : ∀ i, i ∉ full r → β i) {i : Fin n} (hi : i ∉ full r) :
    piece r f g i = g i hi := dite_eq_right hi

variable {k : ℕ}
abbrev Slot (k : ℕ) := R ⊕ Fin k
abbrev DataB (k : ℕ) := Slot k → Bool

-- A role stores one bit. At each nonrole vertex there is a slot for each
-- role and each fork source. Two fork sources can occupy the same vertex.
-- Each slot follows its own path even where paths share vertices.
structure Wires (G : Graph (Fin n)) (r : R → Fin n) (c : Fin n → ℕ) (k : ℕ) where
  inj : Function.Injective r
  e : Enc c r
  u : ∀ i, i ∉ full r → (DataB k ≃ Fin (c i))
  src : Fin k → Fin n
  hidden : ∀ i, src i ∉ full r

namespace Wires
open scoped Classical

variable (w : Wires G r c k)

def origin : Slot k → Fin n := Sum.elim r w.src

def view (x : Values c) : Fin n → DataB k :=
  piece (β := fun _ => DataB k) r (fun j _ => readB w.e x j)
    (fun i h => (w.u i h).symm (x i))

-- Canonical assignment for fixed role and source bits. A nonrole slot
-- contains its source bit if reachable, and false otherwise.
def extend (b : Bits) (z : Noise k) : Values c := by
  classical
  exact piece (β := fun i => Fin (c i)) r (fun j => w.e j (b j))
    (fun i h => w.u i h fun s =>
      if w.origin s = i ∨ Way G r (w.origin s) i then Sum.elim b z s else false)

theorem rext (b : Bits) (z : Noise k) (j : R) : w.extend b z (r j) = w.e j (b j) := by
  unfold extend
  rw [piece_role w.inj]

theorem vext (b : Bits) (z : Noise k) {i : Fin n} (hi : i ∉ full r) (s : Slot k) :
    w.view (w.extend b z) i s =
      if w.origin s = i ∨ Way G r (w.origin s) i then Sum.elim b z s else false := by
  classical
  unfold view extend
  rw [piece_hid _ _ hi, piece_hid _ _ hi, Equiv.symm_apply_apply]

def extract (x : Values c) : Noise k := fun j => w.view x (w.src j) (.inr j)

theorem extract_ext (b : Bits) (z : Noise k) : w.extract (w.extend b z) = z := by
  funext j
  unfold extract
  rw [w.vext _ _ (w.hidden j), ite_eq_left (Or.inl (show w.origin (.inr j) = w.src j from rfl))]
  rfl

theorem last {a i : Fin n} (h : Way G r a i) :
    ∃ j ∈ G i, a = j ∨ j ∉ full r ∧ Way G r a j := by
  cases h with
  | edge m => exact ⟨_, m, Or.inl rfl⟩
  | more p q m => exact ⟨_, m, Or.inr ⟨q,p⟩⟩

-- Choose one last edge for each incoming signal. Only parent values
-- are consulted, so these functions can be used in local tables.
def arrive (x : Values c) (i : Fin n) : DataB k := by
  classical
  exact fun s => if h : Way G r (w.origin s) i then w.view x (last h).choose s else false

theorem arrive_local (x y : Values c) (i : Fin n) (h : ∀ j ∈ G i, x j = y j) :
    w.arrive x i = w.arrive y i := by
  funext s
  unfold arrive
  split
  · rename_i a
    generalize hj : (last a).choose = j
    have hj' : j ∈ G i := hj ▸ (last a).choose_spec.1
    by_cases m : j ∈ full r
    · obtain ⟨l,_,rfl⟩ := mem_image.mp m
      simp only [view, piece_role w.inj, readB, h _ hj']
    simp only [view, piece_hid _ _ m, h _ hj']
  · rfl

theorem source_view (x : Values c) (s : Slot k) :
    w.view x (w.origin s) s = Sum.elim (readB w.e x) (w.extract x) s := by
  cases s with
  | inl j => simp [view, origin, piece_role w.inj]
  | inr j => rfl

theorem read_ext (b : Bits) (z : Noise k) : readB w.e (w.extend b z) = b := by
  funext j
  simp [readB, rext]

theorem arrive_ext (b : Bits) (z : Noise k) (i : Fin n) (s : Slot k)
    (h : Way G r (w.origin s) i) :
    w.arrive (w.extend b z) i s = Sum.elim b z s := by
  unfold arrive
  rw [dite_eq_left h]
  rcases (last h).choose_spec.2 with he|⟨hj,p⟩
  · rw [← he, source_view, read_ext, extract_ext]
  · rw [vext _ _ _ hj, ite_eq_left (Or.inr p)]

def Correct (x : Values c) : Prop :=
  ∀ i, i ∉ full r → ∀ s, w.origin s ≠ i → w.view x i s = w.arrive x i s

theorem correct_ext (b : Bits) (z : Noise k) : w.Correct (w.extend b z) := by
  intro i hi s hs
  rw [vext _ _ _ hi]
  by_cases h : Way G r (w.origin s) i
  · rw [ite_eq_left (Or.inr h), arrive_ext _ _ _ _ _ h]
  simp [hs, h, arrive]

-- Acyclicity ensures that the local relay equations have a unique
-- solution once the role bits and the freely sampled bits are known.
theorem recover (acy : Acyclic G) (x : Values c) (hx : w.Correct x) :
    x = w.extend (readB w.e x) (w.extract x) := by
  obtain ⟨rank, h⟩ := acy
  let y := w.extend (readB w.e x) (w.extract x)
  have recov (l : ℕ) (i : Fin n) (hl : rank i < l) : x i = y i := by
    induction l generalizing i with
    | zero => omega
    | succ l ih =>
      by_cases m : i ∈ full r
      · obtain ⟨j,_,rfl⟩ := mem_image.mp m
        simp [y, rext, readB]
      have eq : w.view x i = w.view y i := by
        funext s
        by_cases he : w.origin s = i
        · subst i
          rw [source_view, source_view, read_ext, extract_ext]
        rw [hx i m s he, w.correct_ext _ _ i m s he]
        exact congrFun (w.arrive_local x y i (fun j hj =>
          ih j (lt_of_lt_of_le (h i j hj) (Nat.le_of_lt_succ hl)))) s
      unfold view at eq
      rw [piece_hid _ _ m, piece_hid _ _ m] at eq
      exact (w.u i m).symm.injective eq
  exact funext fun i => recov _ i (Nat.lt_succ_self _)

def channel (i : Fin n) (x : Values c) (s : Slot k) (b : Bool) : ℝ :=
  if w.origin s = i then 1/2 else if b = w.arrive x i s then 1 else 0

def relay (i : Fin n) (h : i ∉ full r) (x : Values c) (v : Fin (c i)) : ℝ :=
  ∏ s, w.channel i x s ((w.u i h).symm v s)

theorem relay_norm (i : Fin n) (h : i ∉ full r) (x : Values c) :
    ∑ v, w.relay i h x v = 1 := by
  rw [← Equiv.sum_comp (w.u i h)]
  simp only [relay, Equiv.symm_apply_apply]
  rw [← Fintype.prod_sum (w.channel i x)]
  apply prod_eq_one
  intro s _
  rw [Fintype.sum_bool]
  cases ha : w.arrive x i s <;> by_cases hs : w.origin s = i <;> norm_num [channel, hs, ha]

def Fits (p : Table k) : Prop :=
  ∀ (j : R) (b : Bits) (z : Noise k) (b' : Bits) (z' : Noise k),
    (∀ a, Arrow G r a j → b' a = b a) →
    (∀ a, Way G r (w.src a) (r j) → z' a = z a) → p j b' z' = p j b z

def input (p : Table k) (j : R) (x : Values c) :=
  p j (fun i => w.arrive x (r j) (.inl i)) (fun i => w.arrive x (r j) (.inr i))

def bern (d : ℕ) (b : Bool) : ℝ := ((if b then d else 8-d : ℕ) : ℝ)/8

def rows (p : Table k) : ∀ i, Values c → Fin (c i) → ℝ :=
  piece (β := fun i => Values c → Fin (c i) → ℝ) r
    (fun j x v => bern (w.input p j x) ((w.e j).symm v)) w.relay

theorem row_role (p : Table k) (j : R) (x : Values c) (v : Fin (c (r j))) :
    w.rows p (r j) x v = bern (w.input p j x) ((w.e j).symm v) := by
  unfold rows
  rw [piece_role w.inj]

theorem row_hid (p : Table k) {i : Fin n} (h : i ∉ full r) (x : Values c) (v : Fin (c i)) :
    w.rows p i x v = w.relay i h x v := by
  unfold rows
  rw [piece_hid _ _ h]

def Bounded (p : Table k) : Prop := ∀ j b z, 0 < p j b z ∧ p j b z < 8

def model (p : Table k) (hp : Bounded p) : Weak G c where
  row := w.rows p
  loc i x y h := by
    funext v
    by_cases hi : i ∈ full r
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      simp only [row_role, input, w.arrive_local x y _ h]
    simp only [row_hid _ _ hi, relay, channel, w.arrive_local x y _ h]
  nn i x v := by
    by_cases hi : i ∈ full r
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      rw [row_role]
      exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
    rw [row_hid _ _ hi]
    apply prod_nonneg
    intro s _
    unfold channel
    split_ifs <;> norm_num
  norm i x := by
    by_cases hi : i ∈ full r
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      have h : w.input p j x < 8 := (hp _ _ _).2
      rw [← Equiv.sum_comp (w.e j), Fintype.sum_bool]
      simp only [row_role, Equiv.symm_apply_apply, bern, ite_true, Bool.false_eq_true,
        ite_false, Nat.cast_sub h.le]
      norm_num
      ring
    simp only [row_hid _ _ hi, relay_norm]

theorem correct_of_ne (p : Table k) (hp : Bounded p) (cut : Bool) (x y : Values c)
    (hn : law (w.model p hp) cut (r 0) x y ≠ 0) : w.Correct y := by
  intro i hi s hs
  have h : i ≠ r 0 := by rintro rfl; exact hi (memFull _ _)
  by_contra he
  apply hn
  apply prod_eq_zero (mem_univ i)
  simp only [h, and_false, ite_false, model, row_hid _ _ hi]
  apply prod_eq_zero (mem_univ s)
  rw [view, piece_hid _ _ hi] at he
  simp [channel, hs, he]

theorem hidden_prod (p : Table k) (hp : Bounded p) (cut : Bool) (x y : Values c)
    (hc : w.Correct y) :
    (∏ i ∈ univ \ full r, if cut = true ∧ i = r 0 then (if y i = x i then (1:ℝ) else 0)
       else (w.model p hp).row i y (y i)) = 1/2^k := by
  let m (i : Fin n) (s : Slot k) : ℝ := if w.origin s = i then 1/2 else 1
  trans ∏ i ∈ univ \ full r, ∏ s, m i s
  · apply prod_congr rfl
    intro i hi
    have h := (mem_sdiff.mp hi).2
    have h0 : i ≠ r 0 := by rintro rfl; exact h (memFull r 0)
    simp only [h0, and_false, ite_false, model, row_hid _ _ h, relay]
    apply prod_congr rfl
    intro s _
    by_cases hs : w.origin s = i
    · simp [m, channel, hs]
    have he := hc i h s hs
    rw [view, piece_hid _ _ h] at he
    simp [m, channel, hs, he]
  rw [prod_comm]
  have hh (s : Slot k) : (∏ i ∈ univ \ full r, m i s) =
      if w.origin s ∈ univ \ full r then 1/2 else 1 :=
    prod_ite_eq _ (w.origin s) (fun _ => (1:ℝ)/2)
  simp only [hh, Fintype.prod_sum_type, origin, Sum.elim_inl, Sum.elim_inr,
    mem_sdiff, mem_univ, true_and, memFull, w.hidden, not_true_eq_false, ite_false,
    not_false_eq_true, ite_true, prod_const_one, one_mul, prod_const, card_univ, Fintype.card_fin, one_div_pow]

theorem eval_input (p : Table k) (hf : w.Fits p) (b : Bits) (z : Noise k) (j : R) :
    w.input p j (w.extend b z) = p j b z := by
  apply hf
  · intro a h; exact w.arrive_ext b z _ (.inl a) h
  · intro a h; exact w.arrive_ext b z _ (.inr a) h

def num (p : Table k) (cut : Bool) (b : Bits) (z : Noise k) :=
  (if cut then 8 else wt p 0 b z) * wt p 1 b z * wt p 2 b z * wt p 3 b z

theorem weight (p : Table k) (hp : Bounded p) (hf : w.Fits p)
    (cut : Bool) (x : Values c) (b : Bits) (z : Noise k)
    (h : cut = true → b 0 = readB w.e x 0) :
    law (w.model p hp) cut (r 0) x (w.extend b z) =
      (num p cut b z : ℝ) / (2^k * 8^4) := by
  unfold law
  rw [← prod_sdiff (subset_univ (full r)), w.hidden_prod _ _ _ _ _ (w.correct_ext b z)]
  unfold full
  rw [prod_image w.inj.injOn, Fin.prod_univ_four]
  cases cut
  · simp [model, row_role, rext, eval_input _ _ hf, w.inj.eq_iff, bern, num, wt, -ite_mul, -mul_ite,
      div_mul_div_comm]
    ring
  · have he : w.e 0 (b 0) = x (r 0) := by rw [h rfl, readB, Equiv.apply_symm_apply]
    simp [model, row_role, rext, eval_input _ _ hf, w.inj.eq_iff, he, bern, num, wt, -ite_mul, -mul_ite,
      div_mul_div_comm]
    ring

theorem total_sum (f : Noise k → ℕ) : total k f = ∑ z, f z := by
  induction k with
  | zero =>
    rw [Fintype.sum_unique, total]
    exact congrArg f (Subsingleton.elim _ _)
  | succ k ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => Bool)),
      Fintype.sum_prod_type, Fintype.sum_bool, total]
    simp only [plusB, ih, Fin.consEquiv_apply]

theorem mass_eq (p : Table k) (cut : Bool) (b : Bits) :
    (joint4 p cut (b 0) (b 1) (b 2) (b 3) : ℝ) =
     ∑ z, (num p cut b z : ℝ) / (2^k * 8^4) := by
  have ev : vec (b 0) (b 1) (b 2) (b 3) = b := by
    funext i
    revert i
    simp [Fin.forall_fin_succ, vec]
  have pw (a : ℚ) (m : ℕ) : ((a ^ m : ℚ) : ℝ) = (a : ℝ)^m := map_pow (Rat.castHom ℝ) a m
  rw [joint4, ev, count, total_sum, ← sum_div]
  simp only [Rat.cast_div, Rat.cast_sum, Rat.cast_natCast, Rat.cast_mul, pw, Rat.cast_ofNat, Nat.cast_sum, num]

theorem mass_pos (p : Table k) (hp : Bounded p) (b : Bits) :
    0 < (joint4 p false (b 0) (b 1) (b 2) (b 3) : ℝ) := by
  rw [mass_eq]
  apply sum_pos _ univ_nonempty
  intro z _
  apply div_pos _ (mul_pos (pow_pos (by norm_num) _) (by norm_num))
  apply Nat.cast_pos.mpr
  have u (j : R) : 0 < wt p j b z := by
    unfold wt
    split
    · exact (hp _ _ _).1
    · exact Nat.sub_pos_of_lt (hp _ _ _).2
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (u 0) (u 1)) (u 2)) (u 3)

-- Only canonical assignments can contribute to a role margin. Their
-- hidden factors multiply to 1 / 2^k, also after fixing the treatment.
theorem margin (acy : Acyclic G) (p : Table k) (hp : Bounded p) (hf : w.Fits p)
    (cut : Bool) (x y : Values c)
    (h : cut = true → readB w.e y 0 = readB w.e x 0) :
    marg (law (w.model p hp) cut (r 0) x) (full r) y =
      (joint4 p cut (readB w.e y 0) (readB w.e y 1) (readB w.e y 2) (readB w.e y 3) : ℝ) := by
  let b := readB w.e y
  let L := law (w.model p hp) cut (r 0) x
  rw [mass_eq]
  trans ∑ a ∈ univ.image (w.extend b), L a
  · symm
    apply sum_subset
    · intro a ha
      obtain ⟨z,_,rfl⟩ := mem_image.mp ha
      simp only [mem_filter, mem_univ, true_and]
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      simp [rext, b, readB]
    · intro a ha hn
      by_contra ne
      have hx := w.correct_of_ne p hp cut x a ne
      have he : readB w.e a = b := by
        simp only [mem_filter,mem_univ,true_and] at ha
        funext j
        simp only [b, readB, ha _ (memFull r j)]
      apply hn
      exact mem_image.mpr ⟨w.extract a, mem_univ _, by rw [← he]; exact (w.recover acy _ hx).symm⟩
  have inj : Function.Injective (w.extend b) :=
    Function.LeftInverse.injective (w.extract_ext b)
  rw [sum_image inj.injOn]
  exact sum_congr rfl fun z _ => w.weight p hp hf cut x b z h

theorem invalid (acy : Acyclic G) (p : Table k) (hp : Bounded p) (hf : w.Fits p)
    (bad : calcF (joint4 p false) ≠ calcY (joint4 p true)) :
    ¬ Formula.ValidAll G (F.map r) (r 0) (r 1) := by
  intro hv
  let x := w.extend (fun _ => true) (fun _ => true)
  have xt : readB w.e x 0 = true := by simp [x, read_ext]
  have xy : readB w.e x 1 = true := by simp [x, read_ext]
  have H : match4 w.e (law (w.model p hp) false (r 0) x) (joint4 p false) :=
    fun y => w.margin acy p hp hf false x y (by simp)
  have H' (z : Values c) (hz : readB w.e z 0 = true) :
      marg (law (w.model p hp) true (r 0) x) (full r) z =
        (joint4 p true true (readB w.e z 1) (readB w.e z 2) (readB w.e z 3) : ℝ) := by
    rw [w.margin acy p hp hf true x z (by simp [hz, xt]), hz]
  have he := weak_valid hv (w.model p hp) x (fun y => by
    rw [H y]; exact mass_pos p hp (readB w.e y))
  rw [reduceF w.inj _ _ _ H x xt xy, reduceY w.inj w.e _ x _ H' xt xy] at he
  exact bad (Rat.cast_injective (α := ℝ) he)

end Wires

structure ValidAt (G : Graph (Fin n)) (r : R → Fin n) : Prop where
  acy : Acyclic G
  inj : Function.Injective r
  valid : Formula.ValidAll G (F.map r) (r 0) (r 1)

theorem exclude (v : ValidAt G r) (src : Fin k → Fin n) (hs : ∀ i, src i ∉ full r)
    (p : Table k) (hp : Wires.Bounded p)
    (hf : ∀ (j : R) (b : Bits) (z : Noise k) (b' : Bits) (z' : Noise k),
      (∀ a, Arrow G r a j → b' a = b a) →
      (∀ a, Way G r (src a) (r j) → z' a = z a) → p j b' z' = p j b z)
    (bad : calcF (joint4 p false) ≠ calcY (joint4 p true)) : False := by
  let d := fun i : Fin n => if i ∈ full r then Fintype.card Bool else Fintype.card (DataB k)
  have e : Enc d r := fun j => (Fintype.equivFin Bool).trans
    (finCongr (by simp [d, memFull]))
  have u : ∀ i, i ∉ full r → (DataB k ≃ Fin (d i)) :=
    fun i hi => (Fintype.equivFin _).trans (finCongr (by simp [d, hi]))
  let w : Wires G r d k := ⟨v.inj, e, u, src, hs⟩
  exact w.invalid v.acy p hp hf bad v.valid

-- Each ban lemma supplies an explicit table and witnesses for its inputs.
-- In the names, ij means an Arrow from i to j, hij a Fork joining i and j.
-- The final argument of exclude checks the discrepancy by kernel reduction.
theorem four {P : R → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) : ∀ i, P i := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  exact ⟨a,b,c,d⟩

theorem bounds1 (a : Bool) : 0 < 1 + bit a ∧ 1 + bit a < 8 := by cases a <;> decide
theorem bounds2 (a b : Bool) : 0 < 1 + bit a + bit b ∧ 1 + bit a + bit b < 8 := by
  cases a <;> cases b <;> decide
theorem bounds3 (a b d : Bool) : 0 < 1 + bit a + bit b + bit d ∧ 1 + bit a + bit b + bit d < 8 := by
  cases a <;> cases b <;> cases d <;> decide

def p10 : Table 0 := fun j b _ =>
  ![1 + bit (b 1), 1, 1, 1] j
theorem ban10 (v : ValidAt G r) : Arrow G r 1 0 → False := by
  intro h10
  refine exclude v (fun i : Fin 0 => i.elim0) ?_ p10 ?_ ?_ (by decide +kernel)
  · simp
  · apply four
    · intro b z; exact bounds1 (b 1)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
  · apply four
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 1 h10)))
    · intros; rfl
    · intros; rfl
    · intros; rfl

def ph01 : Table 1 := fun j _ z =>
  ![1 + bit (z 0), 1 + bit (z 0), 1, 1] j
theorem banh01 (v : ValidAt G r) : Fork G r 0 1 → False := by
  intro hh01
  obtain ⟨x0, h0, a00, a01⟩ := hh01
  refine exclude v ![x0] ?_ ph01 ?_ ?_ (by decide +kernel)
  · simp [h0]
  · apply four
    · intro b z; exact bounds1 (z 0)
    · intro b z; exact bounds1 (z 0)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
  · apply four
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a00)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a01)))
    · intros; rfl
    · intros; rfl

def ph02_h12 : Table 2 := fun j _ z =>
  ![1 + bit (z 0), 1 + bit (z 1), 1 + bit (z 0) + bit (z 1), 1] j
theorem banh02_h12 (v : ValidAt G r) : Fork G r 0 2 → Fork G r 1 2 → False := by
  intro hh02 hh12
  obtain ⟨x0, h0, a00, a02⟩ := hh02
  obtain ⟨x1, h1, a11, a12⟩ := hh12
  refine exclude v ![x0,x1] ?_ ph02_h12 ?_ ?_ (by decide +kernel)
  · simp [Fin.forall_fin_succ, h0, h1]
  · apply four
    · intro b z; exact bounds1 (z 0)
    · intro b z; exact bounds1 (z 1)
    · intro b z; exact bounds2 (z 0) (z 1)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
  · apply four
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a00)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 1 a11)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a02))) (congrArg bit (hz 1 a12)))
    · intros; rfl

def p02_h12 : Table 1 := fun j b z =>
  ![1, 1 + bit (z 0), 1 + bit (b 0) + bit (z 0), 1] j
theorem ban02_h12 (v : ValidAt G r) : Arrow G r 0 2 → Fork G r 1 2 → False := by
  intro h02 hh12
  obtain ⟨x0, h0, a01, a02⟩ := hh12
  refine exclude v ![x0] ?_ p02_h12 ?_ ?_ (by decide +kernel)
  · simp [h0]
  · apply four
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds1 (z 0)
    · intro b z; exact bounds2 (b 0) (z 0)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
  · apply four
    · intros; rfl
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a01)))
    · intro b z b' z' hb hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 0 h02))) (congrArg bit (hz 0 a02)))
    · intros; rfl

def p02_21 : Table 0 := fun j b _ =>
  ![1, 1 + bit (b 2), 1 + bit (b 0), 1] j
theorem ban02_21 (v : ValidAt G r) : Arrow G r 0 2 → Arrow G r 2 1 → False := by
  intro h02 h21
  refine exclude v (fun i : Fin 0 => i.elim0) ?_ p02_21 ?_ ?_ (by decide +kernel)
  · simp
  · apply four
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds1 (b 2)
    · intro b z; exact bounds1 (b 0)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
  · apply four
    · intros; rfl
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 2 h21)))
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 0 h02)))
    · intros; rfl

def ph02_12 : Table 1 := fun j b z =>
  ![1 + bit (z 0), 1, 1 + bit (z 0) + bit (b 1), 1] j
theorem banh02_12 (v : ValidAt G r) : Fork G r 0 2 → Arrow G r 1 2 → False := by
  intro hh02 h12
  obtain ⟨x0, h0, a00, a02⟩ := hh02
  refine exclude v ![x0] ?_ ph02_12 ?_ ?_ (by decide +kernel)
  · simp [h0]
  · apply four
    · intro b z; exact bounds1 (z 0)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds2 (z 0) (b 1)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
  · apply four
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a00)))
    · intros; rfl
    · intro b z b' z' hb hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a02))) (congrArg bit (hb 1 h12)))
    · intros; rfl

def p02_12 : Table 0 := fun j b _ =>
  ![1, 1, 1 + bit (b 0) + bit (b 1), 1] j
theorem ban02_12 (v : ValidAt G r) : Arrow G r 0 2 → Arrow G r 1 2 → False := by
  intro h02 h12
  refine exclude v (fun i : Fin 0 => i.elim0) ?_ p02_12 ?_ ?_ (by decide +kernel)
  · simp
  · apply four
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds2 (b 0) (b 1)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
  · apply four
    · intros; rfl
    · intros; rfl
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 0 h02))) (congrArg bit (hb 1 h12)))
    · intros; rfl

def p01_12 : Table 0 := fun j b _ =>
  ![1, 1 + bit (b 0), 1 + bit (b 1), 1] j
theorem ban01_12 (v : ValidAt G r) : Arrow G r 0 1 → Arrow G r 1 2 → False := by
  intro h01 h12
  refine exclude v (fun i : Fin 0 => i.elim0) ?_ p01_12 ?_ ?_ (by decide +kernel)
  · simp
  · apply four
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds1 (b 0)
    · intro b z; exact bounds1 (b 1)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
  · apply four
    · intros; rfl
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 0 h01)))
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 1 h12)))
    · intros; rfl

def ph03_h13 : Table 2 := fun j _ z =>
  ![1 + bit (z 0), 1 + bit (z 1), 1, 1 + bit (z 0) + bit (z 1)] j
theorem banh03_h13 (v : ValidAt G r) : Fork G r 0 3 → Fork G r 1 3 → False := by
  intro hh03 hh13
  obtain ⟨x0, h0, a00, a03⟩ := hh03
  obtain ⟨x1, h1, a11, a13⟩ := hh13
  refine exclude v ![x0,x1] ?_ ph03_h13 ?_ ?_ (by decide +kernel)
  · simp [Fin.forall_fin_succ, h0, h1]
  · apply four
    · intro b z; exact bounds1 (z 0)
    · intro b z; exact bounds1 (z 1)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds2 (z 0) (z 1)
  · apply four
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a00)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 1 a11)))
    · intros; rfl
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a03))) (congrArg bit (hz 1 a13)))

def p03_h13 : Table 1 := fun j b z =>
  ![1, 1 + bit (z 0), 1, 1 + bit (b 0) + bit (z 0)] j
theorem ban03_h13 (v : ValidAt G r) : Arrow G r 0 3 → Fork G r 1 3 → False := by
  intro h03 hh13
  obtain ⟨x0, h0, a01, a03⟩ := hh13
  refine exclude v ![x0] ?_ p03_h13 ?_ ?_ (by decide +kernel)
  · simp [h0]
  · apply four
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds1 (z 0)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds2 (b 0) (z 0)
  · apply four
    · intros; rfl
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a01)))
    · intros; rfl
    · intro b z b' z' hb hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 0 h03))) (congrArg bit (hz 0 a03)))

def p03_31 : Table 0 := fun j b _ =>
  ![1, 1 + bit (b 3), 1, 1 + bit (b 0)] j
theorem ban03_31 (v : ValidAt G r) : Arrow G r 0 3 → Arrow G r 3 1 → False := by
  intro h03 h31
  refine exclude v (fun i : Fin 0 => i.elim0) ?_ p03_31 ?_ ?_ (by decide +kernel)
  · simp
  · apply four
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds1 (b 3)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds1 (b 0)
  · apply four
    · intros; rfl
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h31)))
    · intros; rfl
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 0 h03)))

def ph03_13 : Table 1 := fun j b z =>
  ![1 + bit (z 0), 1, 1, 1 + bit (z 0) + bit (b 1)] j
theorem banh03_13 (v : ValidAt G r) : Fork G r 0 3 → Arrow G r 1 3 → False := by
  intro hh03 h13
  obtain ⟨x0, h0, a00, a03⟩ := hh03
  refine exclude v ![x0] ?_ ph03_13 ?_ ?_ (by decide +kernel)
  · simp [h0]
  · apply four
    · intro b z; exact bounds1 (z 0)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds2 (z 0) (b 1)
  · apply four
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a00)))
    · intros; rfl
    · intros; rfl
    · intro b z b' z' hb hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a03))) (congrArg bit (hb 1 h13)))

def p03_13 : Table 0 := fun j b _ =>
  ![1, 1, 1, 1 + bit (b 0) + bit (b 1)] j
theorem ban03_13 (v : ValidAt G r) : Arrow G r 0 3 → Arrow G r 1 3 → False := by
  intro h03 h13
  refine exclude v (fun i : Fin 0 => i.elim0) ?_ p03_13 ?_ ?_ (by decide +kernel)
  · simp
  · apply four
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds2 (b 0) (b 1)
  · apply four
    · intros; rfl
    · intros; rfl
    · intros; rfl
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 0 h03))) (congrArg bit (hb 1 h13)))

def p01_13 : Table 0 := fun j b _ =>
  ![1, 1 + bit (b 0), 1, 1 + bit (b 1)] j
theorem ban01_13 (v : ValidAt G r) : Arrow G r 0 1 → Arrow G r 1 3 → False := by
  intro h01 h13
  refine exclude v (fun i : Fin 0 => i.elim0) ?_ p01_13 ?_ ?_ (by decide +kernel)
  · simp
  · apply four
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds1 (b 0)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds1 (b 1)
  · apply four
    · intros; rfl
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 0 h01)))
    · intros; rfl
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 1 h13)))

def ph23_03_12 : Table 1 := fun j b z =>
  ![1, 1, 1 + bit (z 0) + bit (b 1), 1 + bit (z 0) + bit (b 0)] j
theorem banh23_03_12 (v : ValidAt G r) : Fork G r 2 3 → Arrow G r 0 3 → Arrow G r 1 2 → False := by
  intro hh23 h03 h12
  obtain ⟨x0, h0, a02, a03⟩ := hh23
  refine exclude v ![x0] ?_ ph23_03_12 ?_ ?_ (by decide +kernel)
  · simp [h0]
  · apply four
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds2 (z 0) (b 1)
    · intro b z; exact bounds2 (z 0) (b 0)
  · apply four
    · intros; rfl
    · intros; rfl
    · intro b z b' z' hb hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a02))) (congrArg bit (hb 1 h12)))
    · intro b z b' z' hb hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a03))) (congrArg bit (hb 0 h03)))

def ph23_03_h12 : Table 2 := fun j b z =>
  ![1, 1 + bit (z 1), 1 + bit (z 0) + bit (z 1), 1 + bit (z 0) + bit (b 0)] j
theorem banh23_03_h12 (v : ValidAt G r) : Fork G r 2 3 → Arrow G r 0 3 → Fork G r 1 2 → False := by
  intro hh23 h03 hh12
  obtain ⟨x0, h0, a02, a03⟩ := hh23
  obtain ⟨x1, h1, a11, a12⟩ := hh12
  refine exclude v ![x0,x1] ?_ ph23_03_h12 ?_ ?_ (by decide +kernel)
  · simp [Fin.forall_fin_succ, h0, h1]
  · apply four
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds1 (z 1)
    · intro b z; exact bounds2 (z 0) (z 1)
    · intro b z; exact bounds2 (z 0) (b 0)
  · apply four
    · intros; rfl
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 1 a11)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a02))) (congrArg bit (hz 1 a12)))
    · intro b z b' z' hb hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a03))) (congrArg bit (hb 0 h03)))

def ph23_h03_12 : Table 2 := fun j b z =>
  ![1 + bit (z 1), 1, 1 + bit (z 0) + bit (b 1), 1 + bit (z 0) + bit (z 1)] j
theorem banh23_h03_12 (v : ValidAt G r) : Fork G r 2 3 → Fork G r 0 3 → Arrow G r 1 2 → False := by
  intro hh23 hh03 h12
  obtain ⟨x0, h0, a02, a03⟩ := hh23
  obtain ⟨x1, h1, a10, a13⟩ := hh03
  refine exclude v ![x0,x1] ?_ ph23_h03_12 ?_ ?_ (by decide +kernel)
  · simp [Fin.forall_fin_succ, h0, h1]
  · apply four
    · intro b z; exact bounds1 (z 1)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds2 (z 0) (b 1)
    · intro b z; exact bounds2 (z 0) (z 1)
  · apply four
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 1 a10)))
    · intros; rfl
    · intro b z b' z' hb hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a02))) (congrArg bit (hb 1 h12)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a03))) (congrArg bit (hz 1 a13)))

def ph23_h03_h12 : Table 3 := fun j _ z =>
  ![1 + bit (z 1), 1 + bit (z 2), 1 + bit (z 0) + bit (z 2), 1 + bit (z 0) + bit (z 1)] j
theorem banh23_h03_h12 (v : ValidAt G r) : Fork G r 2 3 → Fork G r 0 3 → Fork G r 1 2 → False := by
  intro hh23 hh03 hh12
  obtain ⟨x0, h0, a02, a03⟩ := hh23
  obtain ⟨x1, h1, a10, a13⟩ := hh03
  obtain ⟨x2, h2, a21, a22⟩ := hh12
  refine exclude v ![x0,x1,x2] ?_ ph23_h03_h12 ?_ ?_ (by decide +kernel)
  · simp [Fin.forall_fin_succ, h0, h1, h2]
  · apply four
    · intro b z; exact bounds1 (z 1)
    · intro b z; exact bounds1 (z 2)
    · intro b z; exact bounds2 (z 0) (z 2)
    · intro b z; exact bounds2 (z 0) (z 1)
  · apply four
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 1 a10)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 2 a21)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a02))) (congrArg bit (hz 2 a22)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a03))) (congrArg bit (hz 1 a13)))

def ph23_30_12 : Table 1 := fun j b z =>
  ![1 + bit (b 3), 1, 1 + bit (z 0) + bit (b 1), 1 + bit (z 0)] j
theorem banh23_30_12 (v : ValidAt G r) : Fork G r 2 3 → Arrow G r 3 0 → Arrow G r 1 2 → False := by
  intro hh23 h30 h12
  obtain ⟨x0, h0, a02, a03⟩ := hh23
  refine exclude v ![x0] ?_ ph23_30_12 ?_ ?_ (by decide +kernel)
  · simp [h0]
  · apply four
    · intro b z; exact bounds1 (b 3)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds2 (z 0) (b 1)
    · intro b z; exact bounds1 (z 0)
  · apply four
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h30)))
    · intros; rfl
    · intro b z b' z' hb hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a02))) (congrArg bit (hb 1 h12)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a03)))

def ph23_30_h12 : Table 2 := fun j b z =>
  ![1 + bit (b 3), 1 + bit (z 1), 1 + bit (z 0) + bit (z 1), 1 + bit (z 0)] j
theorem banh23_30_h12 (v : ValidAt G r) : Fork G r 2 3 → Arrow G r 3 0 → Fork G r 1 2 → False := by
  intro hh23 h30 hh12
  obtain ⟨x0, h0, a02, a03⟩ := hh23
  obtain ⟨x1, h1, a11, a12⟩ := hh12
  refine exclude v ![x0,x1] ?_ ph23_30_h12 ?_ ?_ (by decide +kernel)
  · simp [Fin.forall_fin_succ, h0, h1]
  · apply four
    · intro b z; exact bounds1 (b 3)
    · intro b z; exact bounds1 (z 1)
    · intro b z; exact bounds2 (z 0) (z 1)
    · intro b z; exact bounds1 (z 0)
  · apply four
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h30)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 1 a11)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a02))) (congrArg bit (hz 1 a12)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a03)))

def p32_03_12 : Table 0 := fun j b _ =>
  ![1, 1, 1 + bit (b 3) + bit (b 1), 1 + bit (b 0)] j
theorem ban32_03_12 (v : ValidAt G r) : Arrow G r 3 2 → Arrow G r 0 3 → Arrow G r 1 2 → False := by
  intro h32 h03 h12
  refine exclude v (fun i : Fin 0 => i.elim0) ?_ p32_03_12 ?_ ?_ (by decide +kernel)
  · simp
  · apply four
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds2 (b 3) (b 1)
    · intro b z; exact bounds1 (b 0)
  · apply four
    · intros; rfl
    · intros; rfl
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h32))) (congrArg bit (hb 1 h12)))
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 0 h03)))

def p32_03_h12 : Table 1 := fun j b z =>
  ![1, 1 + bit (z 0), 1 + bit (b 3) + bit (z 0), 1 + bit (b 0)] j
theorem ban32_03_h12 (v : ValidAt G r) : Arrow G r 3 2 → Arrow G r 0 3 → Fork G r 1 2 → False := by
  intro h32 h03 hh12
  obtain ⟨x0, h0, a01, a02⟩ := hh12
  refine exclude v ![x0] ?_ p32_03_h12 ?_ ?_ (by decide +kernel)
  · simp [h0]
  · apply four
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds1 (z 0)
    · intro b z; exact bounds2 (b 3) (z 0)
    · intro b z; exact bounds1 (b 0)
  · apply four
    · intros; rfl
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a01)))
    · intro b z b' z' hb hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h32))) (congrArg bit (hz 0 a02)))
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 0 h03)))

def p32_03_21 : Table 0 := fun j b _ =>
  ![1, 1 + bit (b 2), 1 + bit (b 3), 1 + bit (b 0)] j
theorem ban32_03_21 (v : ValidAt G r) : Arrow G r 3 2 → Arrow G r 0 3 → Arrow G r 2 1 → False := by
  intro h32 h03 h21
  refine exclude v (fun i : Fin 0 => i.elim0) ?_ p32_03_21 ?_ ?_ (by decide +kernel)
  · simp
  · apply four
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds1 (b 2)
    · intro b z; exact bounds1 (b 3)
    · intro b z; exact bounds1 (b 0)
  · apply four
    · intros; rfl
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 2 h21)))
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h32)))
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 0 h03)))

def p32_h03_12 : Table 1 := fun j b z =>
  ![1 + bit (z 0), 1, 1 + bit (b 3) + bit (b 1), 1 + bit (z 0)] j
theorem ban32_h03_12 (v : ValidAt G r) : Arrow G r 3 2 → Fork G r 0 3 → Arrow G r 1 2 → False := by
  intro h32 hh03 h12
  obtain ⟨x0, h0, a00, a03⟩ := hh03
  refine exclude v ![x0] ?_ p32_h03_12 ?_ ?_ (by decide +kernel)
  · simp [h0]
  · apply four
    · intro b z; exact bounds1 (z 0)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds2 (b 3) (b 1)
    · intro b z; exact bounds1 (z 0)
  · apply four
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a00)))
    · intros; rfl
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h32))) (congrArg bit (hb 1 h12)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a03)))

def p32_h03_h12 : Table 2 := fun j b z =>
  ![1 + bit (z 0), 1 + bit (z 1), 1 + bit (b 3) + bit (z 1), 1 + bit (z 0)] j
theorem ban32_h03_h12 (v : ValidAt G r) : Arrow G r 3 2 → Fork G r 0 3 → Fork G r 1 2 → False := by
  intro h32 hh03 hh12
  obtain ⟨x0, h0, a00, a03⟩ := hh03
  obtain ⟨x1, h1, a11, a12⟩ := hh12
  refine exclude v ![x0,x1] ?_ p32_h03_h12 ?_ ?_ (by decide +kernel)
  · simp [Fin.forall_fin_succ, h0, h1]
  · apply four
    · intro b z; exact bounds1 (z 0)
    · intro b z; exact bounds1 (z 1)
    · intro b z; exact bounds2 (b 3) (z 1)
    · intro b z; exact bounds1 (z 0)
  · apply four
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a00)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 1 a11)))
    · intro b z b' z' hb hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h32))) (congrArg bit (hz 1 a12)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a03)))

def p32_30_12 : Table 0 := fun j b _ =>
  ![1 + bit (b 3), 1, 1 + bit (b 3) + bit (b 1), 1] j
theorem ban32_30_12 (v : ValidAt G r) : Arrow G r 3 2 → Arrow G r 3 0 → Arrow G r 1 2 → False := by
  intro h32 h30 h12
  refine exclude v (fun i : Fin 0 => i.elim0) ?_ p32_30_12 ?_ ?_ (by decide +kernel)
  · simp
  · apply four
    · intro b z; exact bounds1 (b 3)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds2 (b 3) (b 1)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
  · apply four
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h30)))
    · intros; rfl
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h32))) (congrArg bit (hb 1 h12)))
    · intros; rfl

def p32_30_h12 : Table 1 := fun j b z =>
  ![1 + bit (b 3), 1 + bit (z 0), 1 + bit (b 3) + bit (z 0), 1] j
theorem ban32_30_h12 (v : ValidAt G r) : Arrow G r 3 2 → Arrow G r 3 0 → Fork G r 1 2 → False := by
  intro h32 h30 hh12
  obtain ⟨x0, h0, a01, a02⟩ := hh12
  refine exclude v ![x0] ?_ p32_30_h12 ?_ ?_ (by decide +kernel)
  · simp [h0]
  · apply four
    · intro b z; exact bounds1 (b 3)
    · intro b z; exact bounds1 (z 0)
    · intro b z; exact bounds2 (b 3) (z 0)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
  · apply four
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h30)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a01)))
    · intro b z b' z' hb hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h32))) (congrArg bit (hz 0 a02)))
    · intros; rfl

def p23_02_31 : Table 0 := fun j b _ =>
  ![1, 1 + bit (b 3), 1 + bit (b 0), 1 + bit (b 2)] j
theorem ban23_02_31 (v : ValidAt G r) : Arrow G r 2 3 → Arrow G r 0 2 → Arrow G r 3 1 → False := by
  intro h23 h02 h31
  refine exclude v (fun i : Fin 0 => i.elim0) ?_ p23_02_31 ?_ ?_ (by decide +kernel)
  · simp
  · apply four
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds1 (b 3)
    · intro b z; exact bounds1 (b 0)
    · intro b z; exact bounds1 (b 2)
  · apply four
    · intros; rfl
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h31)))
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 0 h02)))
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 2 h23)))

def ph23_02_13 : Table 1 := fun j b z =>
  ![1, 1, 1 + bit (z 0) + bit (b 0), 1 + bit (z 0) + bit (b 1)] j
theorem banh23_02_13 (v : ValidAt G r) : Fork G r 2 3 → Arrow G r 0 2 → Arrow G r 1 3 → False := by
  intro hh23 h02 h13
  obtain ⟨x0, h0, a02, a03⟩ := hh23
  refine exclude v ![x0] ?_ ph23_02_13 ?_ ?_ (by decide +kernel)
  · simp [h0]
  · apply four
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds2 (z 0) (b 0)
    · intro b z; exact bounds2 (z 0) (b 1)
  · apply four
    · intros; rfl
    · intros; rfl
    · intro b z b' z' hb hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a02))) (congrArg bit (hb 0 h02)))
    · intro b z b' z' hb hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a03))) (congrArg bit (hb 1 h13)))

def ph23_02_h13 : Table 2 := fun j b z =>
  ![1, 1 + bit (z 1), 1 + bit (z 0) + bit (b 0), 1 + bit (z 0) + bit (z 1)] j
theorem banh23_02_h13 (v : ValidAt G r) : Fork G r 2 3 → Arrow G r 0 2 → Fork G r 1 3 → False := by
  intro hh23 h02 hh13
  obtain ⟨x0, h0, a02, a03⟩ := hh23
  obtain ⟨x1, h1, a11, a13⟩ := hh13
  refine exclude v ![x0,x1] ?_ ph23_02_h13 ?_ ?_ (by decide +kernel)
  · simp [Fin.forall_fin_succ, h0, h1]
  · apply four
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds1 (z 1)
    · intro b z; exact bounds2 (z 0) (b 0)
    · intro b z; exact bounds2 (z 0) (z 1)
  · apply four
    · intros; rfl
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 1 a11)))
    · intro b z b' z' hb hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a02))) (congrArg bit (hb 0 h02)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a03))) (congrArg bit (hz 1 a13)))

def ph23_02_31 : Table 1 := fun j b z =>
  ![1, 1 + bit (b 3), 1 + bit (z 0) + bit (b 0), 1 + bit (z 0)] j
theorem banh23_02_31 (v : ValidAt G r) : Fork G r 2 3 → Arrow G r 0 2 → Arrow G r 3 1 → False := by
  intro hh23 h02 h31
  obtain ⟨x0, h0, a02, a03⟩ := hh23
  refine exclude v ![x0] ?_ ph23_02_31 ?_ ?_ (by decide +kernel)
  · simp [h0]
  · apply four
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds1 (b 3)
    · intro b z; exact bounds2 (z 0) (b 0)
    · intro b z; exact bounds1 (z 0)
  · apply four
    · intros; rfl
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h31)))
    · intro b z b' z' hb hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a02))) (congrArg bit (hb 0 h02)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a03)))

def ph23_h02_13 : Table 2 := fun j b z =>
  ![1 + bit (z 1), 1, 1 + bit (z 0) + bit (z 1), 1 + bit (z 0) + bit (b 1)] j
theorem banh23_h02_13 (v : ValidAt G r) : Fork G r 2 3 → Fork G r 0 2 → Arrow G r 1 3 → False := by
  intro hh23 hh02 h13
  obtain ⟨x0, h0, a02, a03⟩ := hh23
  obtain ⟨x1, h1, a10, a12⟩ := hh02
  refine exclude v ![x0,x1] ?_ ph23_h02_13 ?_ ?_ (by decide +kernel)
  · simp [Fin.forall_fin_succ, h0, h1]
  · apply four
    · intro b z; exact bounds1 (z 1)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds2 (z 0) (z 1)
    · intro b z; exact bounds2 (z 0) (b 1)
  · apply four
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 1 a10)))
    · intros; rfl
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a02))) (congrArg bit (hz 1 a12)))
    · intro b z b' z' hb hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a03))) (congrArg bit (hb 1 h13)))

def ph23_h02_h13 : Table 3 := fun j _ z =>
  ![1 + bit (z 1), 1 + bit (z 2), 1 + bit (z 0) + bit (z 1), 1 + bit (z 0) + bit (z 2)] j
theorem banh23_h02_h13 (v : ValidAt G r) : Fork G r 2 3 → Fork G r 0 2 → Fork G r 1 3 → False := by
  intro hh23 hh02 hh13
  obtain ⟨x0, h0, a02, a03⟩ := hh23
  obtain ⟨x1, h1, a10, a12⟩ := hh02
  obtain ⟨x2, h2, a21, a23⟩ := hh13
  refine exclude v ![x0,x1,x2] ?_ ph23_h02_h13 ?_ ?_ (by decide +kernel)
  · simp [Fin.forall_fin_succ, h0, h1, h2]
  · apply four
    · intro b z; exact bounds1 (z 1)
    · intro b z; exact bounds1 (z 2)
    · intro b z; exact bounds2 (z 0) (z 1)
    · intro b z; exact bounds2 (z 0) (z 2)
  · apply four
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 1 a10)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 2 a21)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a02))) (congrArg bit (hz 1 a12)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a03))) (congrArg bit (hz 2 a23)))

def ph23_h02_31 : Table 2 := fun j b z =>
  ![1 + bit (z 1), 1 + bit (b 3), 1 + bit (z 0) + bit (z 1), 1 + bit (z 0)] j
theorem banh23_h02_31 (v : ValidAt G r) : Fork G r 2 3 → Fork G r 0 2 → Arrow G r 3 1 → False := by
  intro hh23 hh02 h31
  obtain ⟨x0, h0, a02, a03⟩ := hh23
  obtain ⟨x1, h1, a10, a12⟩ := hh02
  refine exclude v ![x0,x1] ?_ ph23_h02_31 ?_ ?_ (by decide +kernel)
  · simp [Fin.forall_fin_succ, h0, h1]
  · apply four
    · intro b z; exact bounds1 (z 1)
    · intro b z; exact bounds1 (b 3)
    · intro b z; exact bounds2 (z 0) (z 1)
    · intro b z; exact bounds1 (z 0)
  · apply four
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 1 a10)))
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h31)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a02))) (congrArg bit (hz 1 a12)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a03)))

def p32_02_13 : Table 0 := fun j b _ =>
  ![1, 1, 1 + bit (b 3) + bit (b 0), 1 + bit (b 1)] j
theorem ban32_02_13 (v : ValidAt G r) : Arrow G r 3 2 → Arrow G r 0 2 → Arrow G r 1 3 → False := by
  intro h32 h02 h13
  refine exclude v (fun i : Fin 0 => i.elim0) ?_ p32_02_13 ?_ ?_ (by decide +kernel)
  · simp
  · apply four
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds2 (b 3) (b 0)
    · intro b z; exact bounds1 (b 1)
  · apply four
    · intros; rfl
    · intros; rfl
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h32))) (congrArg bit (hb 0 h02)))
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 1 h13)))

def p32_02_h13 : Table 1 := fun j b z =>
  ![1, 1 + bit (z 0), 1 + bit (b 3) + bit (b 0), 1 + bit (z 0)] j
theorem ban32_02_h13 (v : ValidAt G r) : Arrow G r 3 2 → Arrow G r 0 2 → Fork G r 1 3 → False := by
  intro h32 h02 hh13
  obtain ⟨x0, h0, a01, a03⟩ := hh13
  refine exclude v ![x0] ?_ p32_02_h13 ?_ ?_ (by decide +kernel)
  · simp [h0]
  · apply four
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds1 (z 0)
    · intro b z; exact bounds2 (b 3) (b 0)
    · intro b z; exact bounds1 (z 0)
  · apply four
    · intros; rfl
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a01)))
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h32))) (congrArg bit (hb 0 h02)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a03)))

def p32_02_31 : Table 0 := fun j b _ =>
  ![1, 1 + bit (b 3), 1 + bit (b 3) + bit (b 0), 1] j
theorem ban32_02_31 (v : ValidAt G r) : Arrow G r 3 2 → Arrow G r 0 2 → Arrow G r 3 1 → False := by
  intro h32 h02 h31
  refine exclude v (fun i : Fin 0 => i.elim0) ?_ p32_02_31 ?_ ?_ (by decide +kernel)
  · simp
  · apply four
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds1 (b 3)
    · intro b z; exact bounds2 (b 3) (b 0)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
  · apply four
    · intros; rfl
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h31)))
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h32))) (congrArg bit (hb 0 h02)))
    · intros; rfl

def p32_h02_13 : Table 1 := fun j b z =>
  ![1 + bit (z 0), 1, 1 + bit (b 3) + bit (z 0), 1 + bit (b 1)] j
theorem ban32_h02_13 (v : ValidAt G r) : Arrow G r 3 2 → Fork G r 0 2 → Arrow G r 1 3 → False := by
  intro h32 hh02 h13
  obtain ⟨x0, h0, a00, a02⟩ := hh02
  refine exclude v ![x0] ?_ p32_h02_13 ?_ ?_ (by decide +kernel)
  · simp [h0]
  · apply four
    · intro b z; exact bounds1 (z 0)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds2 (b 3) (z 0)
    · intro b z; exact bounds1 (b 1)
  · apply four
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a00)))
    · intros; rfl
    · intro b z b' z' hb hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h32))) (congrArg bit (hz 0 a02)))
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 1 h13)))

def p32_h02_h13 : Table 2 := fun j b z =>
  ![1 + bit (z 0), 1 + bit (z 1), 1 + bit (b 3) + bit (z 0), 1 + bit (z 1)] j
theorem ban32_h02_h13 (v : ValidAt G r) : Arrow G r 3 2 → Fork G r 0 2 → Fork G r 1 3 → False := by
  intro h32 hh02 hh13
  obtain ⟨x0, h0, a00, a02⟩ := hh02
  obtain ⟨x1, h1, a11, a13⟩ := hh13
  refine exclude v ![x0,x1] ?_ p32_h02_h13 ?_ ?_ (by decide +kernel)
  · simp [Fin.forall_fin_succ, h0, h1]
  · apply four
    · intro b z; exact bounds1 (z 0)
    · intro b z; exact bounds1 (z 1)
    · intro b z; exact bounds2 (b 3) (z 0)
    · intro b z; exact bounds1 (z 1)
  · apply four
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a00)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 1 a11)))
    · intro b z b' z' hb hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h32))) (congrArg bit (hz 0 a02)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 1 a13)))

def p32_h02_31 : Table 1 := fun j b z =>
  ![1 + bit (z 0), 1 + bit (b 3), 1 + bit (b 3) + bit (z 0), 1] j
theorem ban32_h02_31 (v : ValidAt G r) : Arrow G r 3 2 → Fork G r 0 2 → Arrow G r 3 1 → False := by
  intro h32 hh02 h31
  obtain ⟨x0, h0, a00, a02⟩ := hh02
  refine exclude v ![x0] ?_ p32_h02_31 ?_ ?_ (by decide +kernel)
  · simp [h0]
  · apply four
    · intro b z; exact bounds1 (z 0)
    · intro b z; exact bounds1 (b 3)
    · intro b z; exact bounds2 (b 3) (z 0)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
  · apply four
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a00)))
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h31)))
    · intro b z b' z' hb hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h32))) (congrArg bit (hz 0 a02)))
    · intros; rfl

def p23_30_13 : Table 0 := fun j b _ =>
  ![1 + bit (b 3), 1, 1, 1 + bit (b 2) + bit (b 1)] j
theorem ban23_30_13 (v : ValidAt G r) : Arrow G r 2 3 → Arrow G r 3 0 → Arrow G r 1 3 → False := by
  intro h23 h30 h13
  refine exclude v (fun i : Fin 0 => i.elim0) ?_ p23_30_13 ?_ ?_ (by decide +kernel)
  · simp
  · apply four
    · intro b z; exact bounds1 (b 3)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds2 (b 2) (b 1)
  · apply four
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h30)))
    · intros; rfl
    · intros; rfl
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 2 h23))) (congrArg bit (hb 1 h13)))

def p23_30_h13 : Table 1 := fun j b z =>
  ![1 + bit (b 3), 1 + bit (z 0), 1, 1 + bit (b 2) + bit (z 0)] j
theorem ban23_30_h13 (v : ValidAt G r) : Arrow G r 2 3 → Arrow G r 3 0 → Fork G r 1 3 → False := by
  intro h23 h30 hh13
  obtain ⟨x0, h0, a01, a03⟩ := hh13
  refine exclude v ![x0] ?_ p23_30_h13 ?_ ?_ (by decide +kernel)
  · simp [h0]
  · apply four
    · intro b z; exact bounds1 (b 3)
    · intro b z; exact bounds1 (z 0)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds2 (b 2) (z 0)
  · apply four
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h30)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a01)))
    · intros; rfl
    · intro b z b' z' hb hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 2 h23))) (congrArg bit (hz 0 a03)))

def p23_30_31 : Table 0 := fun j b _ =>
  ![1 + bit (b 3), 1 + bit (b 3), 1, 1 + bit (b 2)] j
theorem ban23_30_31 (v : ValidAt G r) : Arrow G r 2 3 → Arrow G r 3 0 → Arrow G r 3 1 → False := by
  intro h23 h30 h31
  refine exclude v (fun i : Fin 0 => i.elim0) ?_ p23_30_31 ?_ ?_ (by decide +kernel)
  · simp
  · apply four
    · intro b z; exact bounds1 (b 3)
    · intro b z; exact bounds1 (b 3)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds1 (b 2)
  · apply four
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h30)))
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h31)))
    · intros; rfl
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 2 h23)))

def ph23_30_13 : Table 1 := fun j b z =>
  ![1 + bit (b 3), 1, 1 + bit (z 0), 1 + bit (z 0) + bit (b 1)] j
theorem banh23_30_13 (v : ValidAt G r) : Fork G r 2 3 → Arrow G r 3 0 → Arrow G r 1 3 → False := by
  intro hh23 h30 h13
  obtain ⟨x0, h0, a02, a03⟩ := hh23
  refine exclude v ![x0] ?_ ph23_30_13 ?_ ?_ (by decide +kernel)
  · simp [h0]
  · apply four
    · intro b z; exact bounds1 (b 3)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds1 (z 0)
    · intro b z; exact bounds2 (z 0) (b 1)
  · apply four
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h30)))
    · intros; rfl
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a02)))
    · intro b z b' z' hb hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a03))) (congrArg bit (hb 1 h13)))

def ph23_30_h13 : Table 2 := fun j b z =>
  ![1 + bit (b 3), 1 + bit (z 1), 1 + bit (z 0), 1 + bit (z 0) + bit (z 1)] j
theorem banh23_30_h13 (v : ValidAt G r) : Fork G r 2 3 → Arrow G r 3 0 → Fork G r 1 3 → False := by
  intro hh23 h30 hh13
  obtain ⟨x0, h0, a02, a03⟩ := hh23
  obtain ⟨x1, h1, a11, a13⟩ := hh13
  refine exclude v ![x0,x1] ?_ ph23_30_h13 ?_ ?_ (by decide +kernel)
  · simp [Fin.forall_fin_succ, h0, h1]
  · apply four
    · intro b z; exact bounds1 (b 3)
    · intro b z; exact bounds1 (z 1)
    · intro b z; exact bounds1 (z 0)
    · intro b z; exact bounds2 (z 0) (z 1)
  · apply four
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h30)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 1 a11)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a02)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a03))) (congrArg bit (hz 1 a13)))

def ph23_30_31 : Table 1 := fun j b z =>
  ![1 + bit (b 3), 1 + bit (b 3), 1 + bit (z 0), 1 + bit (z 0)] j
theorem banh23_30_31 (v : ValidAt G r) : Fork G r 2 3 → Arrow G r 3 0 → Arrow G r 3 1 → False := by
  intro hh23 h30 h31
  obtain ⟨x0, h0, a02, a03⟩ := hh23
  refine exclude v ![x0] ?_ ph23_30_31 ?_ ?_ (by decide +kernel)
  · simp [h0]
  · apply four
    · intro b z; exact bounds1 (b 3)
    · intro b z; exact bounds1 (b 3)
    · intro b z; exact bounds1 (z 0)
    · intro b z; exact bounds1 (z 0)
  · apply four
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h30)))
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h31)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a02)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a03)))

def p32_h03_31 : Table 1 := fun j b z =>
  ![1 + bit (z 0), 1 + bit (b 3), 1 + bit (b 3), 1 + bit (z 0)] j
theorem ban32_h03_31 (v : ValidAt G r) : Arrow G r 3 2 → Fork G r 0 3 → Arrow G r 3 1 → False := by
  intro h32 hh03 h31
  obtain ⟨x0, h0, a00, a03⟩ := hh03
  refine exclude v ![x0] ?_ p32_h03_31 ?_ ?_ (by decide +kernel)
  · simp [h0]
  · apply four
    · intro b z; exact bounds1 (z 0)
    · intro b z; exact bounds1 (b 3)
    · intro b z; exact bounds1 (b 3)
    · intro b z; exact bounds1 (z 0)
  · apply four
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a00)))
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h31)))
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h32)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a03)))

def p32_30_13 : Table 0 := fun j b _ =>
  ![1 + bit (b 3), 1, 1 + bit (b 3), 1 + bit (b 1)] j
theorem ban32_30_13 (v : ValidAt G r) : Arrow G r 3 2 → Arrow G r 3 0 → Arrow G r 1 3 → False := by
  intro h32 h30 h13
  refine exclude v (fun i : Fin 0 => i.elim0) ?_ p32_30_13 ?_ ?_ (by decide +kernel)
  · simp
  · apply four
    · intro b z; exact bounds1 (b 3)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds1 (b 3)
    · intro b z; exact bounds1 (b 1)
  · apply four
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h30)))
    · intros; rfl
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h32)))
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 1 h13)))

def p32_30_h13 : Table 1 := fun j b z =>
  ![1 + bit (b 3), 1 + bit (z 0), 1 + bit (b 3), 1 + bit (z 0)] j
theorem ban32_30_h13 (v : ValidAt G r) : Arrow G r 3 2 → Arrow G r 3 0 → Fork G r 1 3 → False := by
  intro h32 h30 hh13
  obtain ⟨x0, h0, a01, a03⟩ := hh13
  refine exclude v ![x0] ?_ p32_30_h13 ?_ ?_ (by decide +kernel)
  · simp [h0]
  · apply four
    · intro b z; exact bounds1 (b 3)
    · intro b z; exact bounds1 (z 0)
    · intro b z; exact bounds1 (b 3)
    · intro b z; exact bounds1 (z 0)
  · apply four
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h30)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a01)))
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h32)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a03)))

def p32_30_31 : Table 0 := fun j b _ =>
  ![1 + bit (b 3), 1 + bit (b 3), 1 + bit (b 3), 1] j
theorem ban32_30_31 (v : ValidAt G r) : Arrow G r 3 2 → Arrow G r 3 0 → Arrow G r 3 1 → False := by
  intro h32 h30 h31
  refine exclude v (fun i : Fin 0 => i.elim0) ?_ p32_30_31 ?_ ?_ (by decide +kernel)
  · simp
  · apply four
    · intro b z; exact bounds1 (b 3)
    · intro b z; exact bounds1 (b 3)
    · intro b z; exact bounds1 (b 3)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
  · apply four
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h30)))
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h31)))
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h32)))
    · intros; rfl

def ph02_h03_31 : Table 2 := fun j b z =>
  ![1 + bit (z 0) + bit (z 1), 1 + bit (b 3), 1 + bit (z 0), 1 + bit (z 1)] j
theorem banh02_h03_31 (v : ValidAt G r) : Fork G r 0 2 → Fork G r 0 3 → Arrow G r 3 1 → False := by
  intro hh02 hh03 h31
  obtain ⟨x0, h0, a00, a02⟩ := hh02
  obtain ⟨x1, h1, a10, a13⟩ := hh03
  refine exclude v ![x0,x1] ?_ ph02_h03_31 ?_ ?_ (by decide +kernel)
  · simp [Fin.forall_fin_succ, h0, h1]
  · apply four
    · intro b z; exact bounds2 (z 0) (z 1)
    · intro b z; exact bounds1 (b 3)
    · intro b z; exact bounds1 (z 0)
    · intro b z; exact bounds1 (z 1)
  · apply four
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a00))) (congrArg bit (hz 1 a10)))
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h31)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a02)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 1 a13)))

def ph02_30_13 : Table 1 := fun j b z =>
  ![1 + bit (z 0) + bit (b 3), 1, 1 + bit (z 0), 1 + bit (b 1)] j
theorem banh02_30_13 (v : ValidAt G r) : Fork G r 0 2 → Arrow G r 3 0 → Arrow G r 1 3 → False := by
  intro hh02 h30 h13
  obtain ⟨x0, h0, a00, a02⟩ := hh02
  refine exclude v ![x0] ?_ ph02_30_13 ?_ ?_ (by decide +kernel)
  · simp [h0]
  · apply four
    · intro b z; exact bounds2 (z 0) (b 3)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds1 (z 0)
    · intro b z; exact bounds1 (b 1)
  · apply four
    · intro b z b' z' hb hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a00))) (congrArg bit (hb 3 h30)))
    · intros; rfl
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a02)))
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 1 h13)))

def ph02_30_h13 : Table 2 := fun j b z =>
  ![1 + bit (z 0) + bit (b 3), 1 + bit (z 1), 1 + bit (z 0), 1 + bit (z 1)] j
theorem banh02_30_h13 (v : ValidAt G r) : Fork G r 0 2 → Arrow G r 3 0 → Fork G r 1 3 → False := by
  intro hh02 h30 hh13
  obtain ⟨x0, h0, a00, a02⟩ := hh02
  obtain ⟨x1, h1, a11, a13⟩ := hh13
  refine exclude v ![x0,x1] ?_ ph02_30_h13 ?_ ?_ (by decide +kernel)
  · simp [Fin.forall_fin_succ, h0, h1]
  · apply four
    · intro b z; exact bounds2 (z 0) (b 3)
    · intro b z; exact bounds1 (z 1)
    · intro b z; exact bounds1 (z 0)
    · intro b z; exact bounds1 (z 1)
  · apply four
    · intro b z b' z' hb hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a00))) (congrArg bit (hb 3 h30)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 1 a11)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a02)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 1 a13)))

def ph02_30_31 : Table 1 := fun j b z =>
  ![1 + bit (z 0) + bit (b 3), 1 + bit (b 3), 1 + bit (z 0), 1] j
theorem banh02_30_31 (v : ValidAt G r) : Fork G r 0 2 → Arrow G r 3 0 → Arrow G r 3 1 → False := by
  intro hh02 h30 h31
  obtain ⟨x0, h0, a00, a02⟩ := hh02
  refine exclude v ![x0] ?_ ph02_30_31 ?_ ?_ (by decide +kernel)
  · simp [h0]
  · apply four
    · intro b z; exact bounds2 (z 0) (b 3)
    · intro b z; exact bounds1 (b 3)
    · intro b z; exact bounds1 (z 0)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
  · apply four
    · intro b z b' z' hb hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a00))) (congrArg bit (hb 3 h30)))
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h31)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a02)))
    · intros; rfl

def p20_h03_31 : Table 1 := fun j b z =>
  ![1 + bit (b 2) + bit (z 0), 1 + bit (b 3), 1, 1 + bit (z 0)] j
theorem ban20_h03_31 (v : ValidAt G r) : Arrow G r 2 0 → Fork G r 0 3 → Arrow G r 3 1 → False := by
  intro h20 hh03 h31
  obtain ⟨x0, h0, a00, a03⟩ := hh03
  refine exclude v ![x0] ?_ p20_h03_31 ?_ ?_ (by decide +kernel)
  · simp [h0]
  · apply four
    · intro b z; exact bounds2 (b 2) (z 0)
    · intro b z; exact bounds1 (b 3)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds1 (z 0)
  · apply four
    · intro b z b' z' hb hz
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 2 h20))) (congrArg bit (hz 0 a00)))
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h31)))
    · intros; rfl
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a03)))

def p20_30_13 : Table 0 := fun j b _ =>
  ![1 + bit (b 2) + bit (b 3), 1, 1, 1 + bit (b 1)] j
theorem ban20_30_13 (v : ValidAt G r) : Arrow G r 2 0 → Arrow G r 3 0 → Arrow G r 1 3 → False := by
  intro h20 h30 h13
  refine exclude v (fun i : Fin 0 => i.elim0) ?_ p20_30_13 ?_ ?_ (by decide +kernel)
  · simp
  · apply four
    · intro b z; exact bounds2 (b 2) (b 3)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds1 (b 1)
  · apply four
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 2 h20))) (congrArg bit (hb 3 h30)))
    · intros; rfl
    · intros; rfl
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 1 h13)))

def p20_30_h13 : Table 1 := fun j b z =>
  ![1 + bit (b 2) + bit (b 3), 1 + bit (z 0), 1, 1 + bit (z 0)] j
theorem ban20_30_h13 (v : ValidAt G r) : Arrow G r 2 0 → Arrow G r 3 0 → Fork G r 1 3 → False := by
  intro h20 h30 hh13
  obtain ⟨x0, h0, a01, a03⟩ := hh13
  refine exclude v ![x0] ?_ p20_30_h13 ?_ ?_ (by decide +kernel)
  · simp [h0]
  · apply four
    · intro b z; exact bounds2 (b 2) (b 3)
    · intro b z; exact bounds1 (z 0)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds1 (z 0)
  · apply four
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 2 h20))) (congrArg bit (hb 3 h30)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a01)))
    · intros; rfl
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a03)))

def p20_30_31 : Table 0 := fun j b _ =>
  ![1 + bit (b 2) + bit (b 3), 1 + bit (b 3), 1, 1] j
theorem ban20_30_31 (v : ValidAt G r) : Arrow G r 2 0 → Arrow G r 3 0 → Arrow G r 3 1 → False := by
  intro h20 h30 h31
  refine exclude v (fun i : Fin 0 => i.elim0) ?_ p20_30_31 ?_ ?_ (by decide +kernel)
  · simp
  · apply four
    · intro b z; exact bounds2 (b 2) (b 3)
    · intro b z; exact bounds1 (b 3)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
  · apply four
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 2 h20))) (congrArg bit (hb 3 h30)))
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h31)))
    · intros; rfl
    · intros; rfl

def ph03_12_31 : Table 1 := fun j b z =>
  ![1 + bit (z 0), 1 + bit (b 3), 1 + bit (b 1), 1 + bit (z 0)] j
theorem banh03_12_31 (v : ValidAt G r) : Fork G r 0 3 → Arrow G r 1 2 → Arrow G r 3 1 → False := by
  intro hh03 h12 h31
  obtain ⟨x0, h0, a00, a03⟩ := hh03
  refine exclude v ![x0] ?_ ph03_12_31 ?_ ?_ (by decide +kernel)
  · simp [h0]
  · apply four
    · intro b z; exact bounds1 (z 0)
    · intro b z; exact bounds1 (b 3)
    · intro b z; exact bounds1 (b 1)
    · intro b z; exact bounds1 (z 0)
  · apply four
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a00)))
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h31)))
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 1 h12)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a03)))

def p30_12_13 : Table 0 := fun j b _ =>
  ![1 + bit (b 3), 1, 1 + bit (b 1), 1 + bit (b 1)] j
theorem ban30_12_13 (v : ValidAt G r) : Arrow G r 3 0 → Arrow G r 1 2 → Arrow G r 1 3 → False := by
  intro h30 h12 h13
  refine exclude v (fun i : Fin 0 => i.elim0) ?_ p30_12_13 ?_ ?_ (by decide +kernel)
  · simp
  · apply four
    · intro b z; exact bounds1 (b 3)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds1 (b 1)
    · intro b z; exact bounds1 (b 1)
  · apply four
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h30)))
    · intros; rfl
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 1 h12)))
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 1 h13)))

def p30_12_h13 : Table 1 := fun j b z =>
  ![1 + bit (b 3), 1 + bit (z 0), 1 + bit (b 1), 1 + bit (z 0)] j
theorem ban30_12_h13 (v : ValidAt G r) : Arrow G r 3 0 → Arrow G r 1 2 → Fork G r 1 3 → False := by
  intro h30 h12 hh13
  obtain ⟨x0, h0, a01, a03⟩ := hh13
  refine exclude v ![x0] ?_ p30_12_h13 ?_ ?_ (by decide +kernel)
  · simp [h0]
  · apply four
    · intro b z; exact bounds1 (b 3)
    · intro b z; exact bounds1 (z 0)
    · intro b z; exact bounds1 (b 1)
    · intro b z; exact bounds1 (z 0)
  · apply four
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h30)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a01)))
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 1 h12)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a03)))

def p30_12_31 : Table 0 := fun j b _ =>
  ![1 + bit (b 3), 1 + bit (b 3), 1 + bit (b 1), 1] j
theorem ban30_12_31 (v : ValidAt G r) : Arrow G r 3 0 → Arrow G r 1 2 → Arrow G r 3 1 → False := by
  intro h30 h12 h31
  refine exclude v (fun i : Fin 0 => i.elim0) ?_ p30_12_31 ?_ ?_ (by decide +kernel)
  · simp
  · apply four
    · intro b z; exact bounds1 (b 3)
    · intro b z; exact bounds1 (b 3)
    · intro b z; exact bounds1 (b 1)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
  · apply four
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h30)))
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h31)))
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 1 h12)))
    · intros; rfl

def p30_h12_13 : Table 1 := fun j b z =>
  ![1 + bit (b 3), 1 + bit (z 0), 1 + bit (z 0), 1 + bit (b 1)] j
theorem ban30_h12_13 (v : ValidAt G r) : Arrow G r 3 0 → Fork G r 1 2 → Arrow G r 1 3 → False := by
  intro h30 hh12 h13
  obtain ⟨x0, h0, a01, a02⟩ := hh12
  refine exclude v ![x0] ?_ p30_h12_13 ?_ ?_ (by decide +kernel)
  · simp [h0]
  · apply four
    · intro b z; exact bounds1 (b 3)
    · intro b z; exact bounds1 (z 0)
    · intro b z; exact bounds1 (z 0)
    · intro b z; exact bounds1 (b 1)
  · apply four
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h30)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a01)))
    · intro b z b' z' _ hz
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hz 0 a02)))
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 1 h13)))

def p30_21_13 : Table 0 := fun j b _ =>
  ![1 + bit (b 3), 1 + bit (b 2), 1, 1 + bit (b 1)] j
theorem ban30_21_13 (v : ValidAt G r) : Arrow G r 3 0 → Arrow G r 2 1 → Arrow G r 1 3 → False := by
  intro h30 h21 h13
  refine exclude v (fun i : Fin 0 => i.elim0) ?_ p30_21_13 ?_ ?_ (by decide +kernel)
  · simp
  · apply four
    · intro b z; exact bounds1 (b 3)
    · intro b z; exact bounds1 (b 2)
    · intro b z; exact (by decide : 0 < (1:ℕ) ∧ 1 < 8)
    · intro b z; exact bounds1 (b 1)
  · apply four
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 3 h30)))
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 2 h21)))
    · intros; rfl
    · intro b z b' z' hb _
      exact (congrArg₂ Nat.add (rfl : (1:ℕ) = 1) (congrArg bit (hb 1 h13)))

-- A coloring certificate for separation by moralization. A conditioned
-- vertex still has an input color, which connects its parents.
theorem colorDir {X Y Z : Finset (Fin n)} (M : Fin n → ℕ → Prop)
    (pure : ∀ i a b, M i a → M i b → a = b)
    (up : ∀ i j a, M i a → j ∈ G i → j ∉ Z → M j a)
    {l u : ℕ} (diff : l ≠ u)
    (left : ∀ i ∈ X, M i l) (right : ∀ i ∈ Y, M i u)
    (fixed : ∀ i ∈ Z, ∃ a, M i a) : DSepDir G X Y Z := by
  let A := ancestors G (X ∪ Y ∪ Z)
  have marked (i : Fin n) (hi : i ∈ A) : ∃ a, M i a := by
    suffices ∀ k : ℕ, ∀ j ∈ (addParents G)^[k] (X ∪ Y ∪ Z), ∃ a, M j a from
      this _ i hi
    intro k
    induction k with
    | zero =>
      intro j hj
      simp only [Function.iterate_zero, id_eq, mem_union] at hj
      rcases hj with (h|h)|h
      · exact ⟨l, left j h⟩
      · exact ⟨u, right j h⟩
      · exact fixed j h
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hj
      rcases hj with h | ⟨v,hv,e⟩
      · exact ih j h
      by_cases m : j ∈ Z
      · exact fixed j m
      obtain ⟨a,ha⟩ := ih v hv
      exact ⟨a, up _ _ _ ha e m⟩
  have walk (k : ℕ) : ∀ i ∈ (addNeighbours G A Z)^[k] (X \ Z), i ∉ Z ∧ M i l := by
    induction k with
    | zero =>
      intro i hi
      exact ⟨(mem_sdiff.mp hi).2, left _ (mem_sdiff.mp hi).1⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and] at hj
      rcases hj with h | ⟨hz,i,hi,_,hj',e⟩
      · exact ih j h
      obtain ⟨iz,il⟩ := ih i hi
      refine ⟨hz, ?_⟩
      rcases e with e|e|⟨v,hv,p,q⟩
      · exact up _ _ _ il e hz
      · obtain ⟨a,ha⟩ := marked j hj'
        rw [pure _ _ _ il (up _ _ _ ha e iz)]
        exact ha
      · obtain ⟨a,ha⟩ := marked v hv
        rw [pure _ _ _ il (up _ _ _ ha p iz)]
        exact up _ _ _ ha q hz
  apply disjoint_left.mpr
  intro i hi hy
  exact diff (pure _ _ _ (walk _ i hi).2 (right i (mem_sdiff.mp hy).1))

theorem Way.prepend {a b d : Fin n} (p : Way G r b d) (h : b ∉ full r) (e : a ∈ G b) :
    Way G r a d := by
  induction p with
  | edge m => exact .more (.edge e) h m
  | more _ hi m ih => exact .more ih hi m

-- Zero means inactive. The other colors mark the two sides. A hidden
-- vertex inherits the color of every active first role reachable from it
-- along an uncut path. The Fork condition makes this color unique.
def paint (G : Graph (Fin n)) (r : R → Fin n) (B : Finset (Fin n)) (q : R → ℕ)
    (i : Fin n) (a : ℕ) : Prop :=
  a ≠ 0 ∧ ∃ j, q j = a ∧ (i = r j ∨ i ∉ full r ∧ Way G r i (r j) ∧ r j ∉ B)

theorem paintRole {B : Finset (Fin n)} {q : R → ℕ} (j : R) {a : ℕ}
    (ha : a ≠ 0) (h : q j = a) : paint G r B q (r j) a :=
  ⟨ha, j, h, Or.inl rfl⟩

theorem colorSep (hr : Function.Injective r) (B U X Y Z : Finset (Fin n)) (q : R → ℕ)
    (left : ∀ i ∈ X, ∃ j, i = r j ∧ q j = 1)
    (right : ∀ i ∈ Y, ∃ j, i = r j ∧ q j = 2)
    (fixed : ∀ i ∈ Z, ∃ j, i = r j ∧ q j ≠ 0)
    (dirs : ∀ i j, r i ∉ U → r j ∉ B → r i ∉ Z → q j ≠ 0 → q i ≠ q j → ¬ Arrow G r i j)
    (forks : ∀ i j, i < j → r i ∉ B → r j ∉ B → q i ≠ 0 → q j ≠ 0 →
        q i ≠ q j → ¬ Fork G r i j) :
    DSep (under (bar G B) U) X Y Z := by
  let M := paint G r B q
  have pure (i : Fin n) (a b : ℕ) (pa : M i a) (pb : M i b) : a = b := by
    obtain ⟨na,j,rfl,ha⟩ := pa
    obtain ⟨nb,k,rfl,hb⟩ := pb
    by_contra ne
    rcases ha with rfl|⟨hj,p,h1⟩ <;> rcases hb with h|⟨hk,t,h2⟩
    · exact ne (congrArg q (hr h))
    · exact hk (memFull r _)
    · exact hj (h ▸ memFull r k)
    rcases lt_or_gt_of_ne (ne_of_apply_ne q ne) with e|e
    · exact forks j k e h1 h2 na nb ne ⟨i,hj,p,t⟩
    · exact forks k j e h2 h1 nb na (Ne.symm ne) ⟨i,hj,t,p⟩
  have up (i d : Fin n) (a : ℕ) (hi : M i a) (e : d ∈ under (bar G B) U i)
      (hz : d ∉ Z) : M d a := by
    obtain ⟨he,hu⟩ := mem_sdiff.mp e
    have hB : i ∉ B := by
      intro m
      simp [bar, m] at he
    rw [bar, ite_eq_right hB] at he
    obtain ⟨na,j,rfl,hj⟩ := hi
    have path : Way G r d (r j) ∧ r j ∉ B := by
      rcases hj with rfl|⟨hm,p,h⟩
      · exact ⟨Way.edge he, hB⟩
      · exact ⟨p.prepend hm he,h⟩
    by_cases m : d ∈ full r
    · obtain ⟨k,_,rfl⟩ := mem_image.mp m
      exact paintRole k na (by
        by_contra ne
        exact dirs k j hu path.2 hz na ne path.1)
    exact ⟨na,j,rfl,Or.inr ⟨m,path⟩⟩
  have hl (i) (h : i ∈ X) : M i 1 := by
    obtain ⟨j,rfl,hj⟩ := left i h
    exact paintRole j (by decide) hj
  have hy (i) (h : i ∈ Y) : M i 2 := by
    obtain ⟨j,rfl,hj⟩ := right i h
    exact paintRole j (by decide) hj
  have hz (i) (h : i ∈ Z) : ∃ a, M i a := by
    obtain ⟨j,rfl,hj⟩ := fixed i h
    exact ⟨_,paintRole j hj rfl⟩
  exact ⟨colorDir M pure up (by decide : 1 ≠ 2) hl hy hz,
    colorDir M pure up (by decide : 2 ≠ 1) hy hl hz⟩

-- Concrete certificates for the separation atoms of C. The four digits
-- after the underscore give the input colors in role order.

theorem sep0_1210 (hr : Function.Injective r)
    (n10 : ¬ Arrow G r 1 0) (n12 : ¬ Arrow G r 1 2) (n21 : ¬ Arrow G r 2 1)
    (n30 : ¬ Arrow G r 3 0) (n31 : ¬ Arrow G r 3 1) (n32 : ¬ Arrow G r 3 2)
    (nh01 : ¬ Fork G r 0 1) (nh12 : ¬ Fork G r 1 2) :
    DSep (under (bar G ∅) {r 0}) {r 0} {r 1} ∅ := by
  apply colorSep hr _ _ _ _ _ ![1,2,1,0]
  all_goals simp [Fin.exists_fin_succ, Fin.forall_fin_succ, hr.eq_iff, *]

theorem sep1_2120 (hr : Function.Injective r)
    (n10 : ¬ Arrow G r 1 0) (n12 : ¬ Arrow G r 1 2) (n21 : ¬ Arrow G r 2 1)
    (n30 : ¬ Arrow G r 3 0) (n31 : ¬ Arrow G r 3 1) (n32 : ¬ Arrow G r 3 2)
    (nh01 : ¬ Fork G r 0 1) (nh12 : ¬ Fork G r 1 2) :
    DSep (under (bar G ∅) ∅) {r 1} {r 2} {r 0} := by
  apply colorSep hr _ _ _ _ _ ![2,1,2,0]
  all_goals simp [Fin.exists_fin_succ, Fin.forall_fin_succ, hr.eq_iff, *]

theorem sep4_2021 (hr : Function.Injective r)
    (n03 : ¬ Arrow G r 0 3) (n10 : ¬ Arrow G r 1 0) (n12 : ¬ Arrow G r 1 2)
    (n13 : ¬ Arrow G r 1 3) (n30 : ¬ Arrow G r 3 0) (n32 : ¬ Arrow G r 3 2)
    (nh03 : ¬ Fork G r 0 3) (nh23 : ¬ Fork G r 2 3) :
    DSep (under (bar G ∅) ∅) {r 3} {r 0} {r 2} := by
  apply colorSep hr _ _ _ _ _ ![2,0,2,1]
  all_goals simp [Fin.exists_fin_succ, Fin.forall_fin_succ, hr.eq_iff, *]

theorem sep4_2121 (hr : Function.Injective r)
    (n01 : ¬ Arrow G r 0 1) (n03 : ¬ Arrow G r 0 3) (n10 : ¬ Arrow G r 1 0)
    (n12 : ¬ Arrow G r 1 2) (n30 : ¬ Arrow G r 3 0) (n32 : ¬ Arrow G r 3 2)
    (nh01 : ¬ Fork G r 0 1) (nh03 : ¬ Fork G r 0 3) (nh12 : ¬ Fork G r 1 2)
    (nh23 : ¬ Fork G r 2 3) :
    DSep (under (bar G ∅) ∅) {r 3} {r 0} {r 2} := by
  apply colorSep hr _ _ _ _ _ ![2,1,2,1]
  all_goals simp [Fin.exists_fin_succ, Fin.forall_fin_succ, hr.eq_iff, *]

theorem sep6_1002 (hr : Function.Injective r)
    (n03 : ¬ Arrow G r 0 3) (n13 : ¬ Arrow G r 1 3) (n23 : ¬ Arrow G r 2 3) :
    DSep (under (bar G {r 0}) ∅) {r 0} {r 3} ∅ := by
  apply colorSep hr _ _ _ _ _ ![1,0,0,2]
  all_goals simp [Fin.exists_fin_succ, Fin.forall_fin_succ, hr.eq_iff, *]

theorem sep7_1212 (hr : Function.Injective r)
    (n10 : ¬ Arrow G r 1 0) (n12 : ¬ Arrow G r 1 2) (n21 : ¬ Arrow G r 2 1)
    (n23 : ¬ Arrow G r 2 3) (nh01 : ¬ Fork G r 0 1) (nh03 : ¬ Fork G r 0 3)
    (nh12 : ¬ Fork G r 1 2) (nh23 : ¬ Fork G r 2 3) :
    DSep (under (bar G ∅) {r 0}) {r 0} {r 1} {r 3} := by
  apply colorSep hr _ _ _ _ _ ![1,2,1,2]
  all_goals simp [Fin.exists_fin_succ, Fin.forall_fin_succ, hr.eq_iff, *]

theorem sep8_1212 (hr : Function.Injective r)
    (n10 : ¬ Arrow G r 1 0) (n12 : ¬ Arrow G r 1 2) (n21 : ¬ Arrow G r 2 1)
    (n23 : ¬ Arrow G r 2 3) (n30 : ¬ Arrow G r 3 0) (n32 : ¬ Arrow G r 3 2)
    (nh01 : ¬ Fork G r 0 1) (nh03 : ¬ Fork G r 0 3) (nh12 : ¬ Fork G r 1 2)
    (nh23 : ¬ Fork G r 2 3) :
    DSep (under (bar G ∅) ∅) {r 2} {r 3,r 1} {r 0} := by
  apply colorSep hr _ _ _ _ _ ![1,2,1,2]
  all_goals simp [Fin.exists_fin_succ, Fin.forall_fin_succ, hr.eq_iff, *]

theorem sep6_1202 (hr : Function.Injective r)
    (n01 : ¬ Arrow G r 0 1) (n03 : ¬ Arrow G r 0 3) (n21 : ¬ Arrow G r 2 1)
    (n23 : ¬ Arrow G r 2 3) :
    DSep (under (bar G {r 0}) ∅) {r 0} {r 3} ∅ := by
  apply colorSep hr _ _ _ _ _ ![1,2,0,2]
  all_goals simp [Fin.exists_fin_succ, Fin.forall_fin_succ, hr.eq_iff, *]

theorem sep0_1211 (hr : Function.Injective r)
    (n10 : ¬ Arrow G r 1 0) (n12 : ¬ Arrow G r 1 2) (n13 : ¬ Arrow G r 1 3)
    (n21 : ¬ Arrow G r 2 1) (n31 : ¬ Arrow G r 3 1) (nh01 : ¬ Fork G r 0 1)
    (nh12 : ¬ Fork G r 1 2) (nh13 : ¬ Fork G r 1 3) :
    DSep (under (bar G ∅) {r 0}) {r 0} {r 1} ∅ := by
  apply colorSep hr _ _ _ _ _ ![1,2,1,1]
  all_goals simp [Fin.exists_fin_succ, Fin.forall_fin_succ, hr.eq_iff, *]

theorem sep1_2122 (hr : Function.Injective r)
    (n10 : ¬ Arrow G r 1 0) (n12 : ¬ Arrow G r 1 2) (n13 : ¬ Arrow G r 1 3)
    (n21 : ¬ Arrow G r 2 1) (n31 : ¬ Arrow G r 3 1) (nh01 : ¬ Fork G r 0 1)
    (nh12 : ¬ Fork G r 1 2) (nh13 : ¬ Fork G r 1 3) :
    DSep (under (bar G ∅) ∅) {r 1} {r 2} {r 0} := by
  apply colorSep hr _ _ _ _ _ ![2,1,2,2]
  all_goals simp [Fin.exists_fin_succ, Fin.forall_fin_succ, hr.eq_iff, *]

theorem sep5_2122 (hr : Function.Injective r)
    (n10 : ¬ Arrow G r 1 0) (n12 : ¬ Arrow G r 1 2) (n13 : ¬ Arrow G r 1 3)
    (n31 : ¬ Arrow G r 3 1) (nh01 : ¬ Fork G r 0 1) (nh12 : ¬ Fork G r 1 2)
    (nh13 : ¬ Fork G r 1 3) :
    DSep (under (bar G ∅) ∅) {r 1} {r 3} {r 2,r 0} := by
  apply colorSep hr _ _ _ _ _ ![2,1,2,2]
  all_goals simp [Fin.exists_fin_succ, Fin.forall_fin_succ, hr.eq_iff, *]

theorem sep2_1022 (hr : Function.Injective r)
    (n02 : ¬ Arrow G r 0 2) (n03 : ¬ Arrow G r 0 3) (n12 : ¬ Arrow G r 1 2)
    (n13 : ¬ Arrow G r 1 3) :
    DSep (under (bar G {r 0}) ∅) {r 0} {r 2} ∅ := by
  apply colorSep hr _ _ _ _ _ ![1,0,2,2]
  all_goals simp [Fin.exists_fin_succ, Fin.forall_fin_succ, hr.eq_iff, *]

theorem sep3_1212 (hr : Function.Injective r)
    (n10 : ¬ Arrow G r 1 0) (n12 : ¬ Arrow G r 1 2) (n30 : ¬ Arrow G r 3 0)
    (n32 : ¬ Arrow G r 3 2) (nh01 : ¬ Fork G r 0 1) (nh03 : ¬ Fork G r 0 3)
    (nh12 : ¬ Fork G r 1 2) (nh23 : ¬ Fork G r 2 3) :
    DSep (under (bar G ∅) {r 0}) {r 0} {r 1} {r 2} := by
  apply colorSep hr _ _ _ _ _ ![1,2,1,2]
  all_goals simp [Fin.exists_fin_succ, Fin.forall_fin_succ, hr.eq_iff, *]

theorem sep2_1222 (hr : Function.Injective r)
    (n01 : ¬ Arrow G r 0 1) (n02 : ¬ Arrow G r 0 2) (n03 : ¬ Arrow G r 0 3) :
    DSep (under (bar G {r 0}) ∅) {r 0} {r 2} ∅ := by
  apply colorSep hr _ _ _ _ _ ![1,2,2,2]
  all_goals simp [Fin.exists_fin_succ, Fin.forall_fin_succ, hr.eq_iff, *]

theorem sep3_1222 (hr : Function.Injective r)
    (n10 : ¬ Arrow G r 1 0) (n30 : ¬ Arrow G r 3 0) (nh01 : ¬ Fork G r 0 1)
    (nh02 : ¬ Fork G r 0 2) (nh03 : ¬ Fork G r 0 3) :
    DSep (under (bar G ∅) {r 0}) {r 0} {r 1} {r 2} := by
  apply colorSep hr _ _ _ _ _ ![1,2,2,2]
  all_goals simp [Fin.exists_fin_succ, Fin.forall_fin_succ, hr.eq_iff, *]

theorem sep4_2011 (hr : Function.Injective r)
    (n02 : ¬ Arrow G r 0 2) (n03 : ¬ Arrow G r 0 3) (n10 : ¬ Arrow G r 1 0)
    (n12 : ¬ Arrow G r 1 2) (n13 : ¬ Arrow G r 1 3) (n30 : ¬ Arrow G r 3 0)
    (nh02 : ¬ Fork G r 0 2) (nh03 : ¬ Fork G r 0 3) :
    DSep (under (bar G ∅) ∅) {r 3} {r 0} {r 2} := by
  apply colorSep hr _ _ _ _ _ ![2,0,1,1]
  all_goals simp [Fin.exists_fin_succ, Fin.forall_fin_succ, hr.eq_iff, *]

theorem sep4_2111 (hr : Function.Injective r)
    (n01 : ¬ Arrow G r 0 1) (n02 : ¬ Arrow G r 0 2) (n03 : ¬ Arrow G r 0 3)
    (n10 : ¬ Arrow G r 1 0) (n30 : ¬ Arrow G r 3 0) (nh01 : ¬ Fork G r 0 1)
    (nh02 : ¬ Fork G r 0 2) (nh03 : ¬ Fork G r 0 3) :
    DSep (under (bar G ∅) ∅) {r 3} {r 0} {r 2} := by
  apply colorSep hr _ _ _ _ _ ![2,1,1,1]
  all_goals simp [Fin.exists_fin_succ, Fin.forall_fin_succ, hr.eq_iff, *]

theorem sep2_1020 (hr : Function.Injective r)
    (n02 : ¬ Arrow G r 0 2) (n12 : ¬ Arrow G r 1 2) (n32 : ¬ Arrow G r 3 2) :
    DSep (under (bar G {r 0}) ∅) {r 0} {r 2} ∅ := by
  apply colorSep hr _ _ _ _ _ ![1,0,2,0]
  all_goals simp [Fin.exists_fin_succ, Fin.forall_fin_succ, hr.eq_iff, *]

theorem sep3_1211 (hr : Function.Injective r)
    (n10 : ¬ Arrow G r 1 0) (n12 : ¬ Arrow G r 1 2) (n13 : ¬ Arrow G r 1 3)
    (n31 : ¬ Arrow G r 3 1) (nh01 : ¬ Fork G r 0 1) (nh12 : ¬ Fork G r 1 2)
    (nh13 : ¬ Fork G r 1 3) :
    DSep (under (bar G ∅) {r 0}) {r 0} {r 1} {r 2} := by
  apply colorSep hr _ _ _ _ _ ![1,2,1,1]
  all_goals simp [Fin.exists_fin_succ, Fin.forall_fin_succ, hr.eq_iff, *]

theorem sep3_1221 (hr : Function.Injective r)
    (n10 : ¬ Arrow G r 1 0) (n13 : ¬ Arrow G r 1 3) (n31 : ¬ Arrow G r 3 1)
    (n32 : ¬ Arrow G r 3 2) (nh01 : ¬ Fork G r 0 1) (nh02 : ¬ Fork G r 0 2)
    (nh13 : ¬ Fork G r 1 3) (nh23 : ¬ Fork G r 2 3) :
    DSep (under (bar G ∅) {r 0}) {r 0} {r 1} {r 2} := by
  apply colorSep hr _ _ _ _ _ ![1,2,2,1]
  all_goals simp [Fin.exists_fin_succ, Fin.forall_fin_succ, hr.eq_iff, *]

theorem sep5_2112 (hr : Function.Injective r)
    (n10 : ¬ Arrow G r 1 0) (n13 : ¬ Arrow G r 1 3) (n31 : ¬ Arrow G r 3 1)
    (n32 : ¬ Arrow G r 3 2) (nh01 : ¬ Fork G r 0 1) (nh02 : ¬ Fork G r 0 2)
    (nh13 : ¬ Fork G r 1 3) (nh23 : ¬ Fork G r 2 3) :
    DSep (under (bar G ∅) ∅) {r 1} {r 3} {r 2,r 0} := by
  apply colorSep hr _ _ _ _ _ ![2,1,1,2]
  all_goals simp [Fin.exists_fin_succ, Fin.forall_fin_succ, hr.eq_iff, *]

theorem sep2_1220 (hr : Function.Injective r)
    (n01 : ¬ Arrow G r 0 1) (n02 : ¬ Arrow G r 0 2) (n31 : ¬ Arrow G r 3 1)
    (n32 : ¬ Arrow G r 3 2) :
    DSep (under (bar G {r 0}) ∅) {r 0} {r 2} ∅ := by
  apply colorSep hr _ _ _ _ _ ![1,2,2,0]
  all_goals simp [Fin.exists_fin_succ, Fin.forall_fin_succ, hr.eq_iff, *]

theorem sep7_1221 (hr : Function.Injective r)
    (n10 : ¬ Arrow G r 1 0) (n13 : ¬ Arrow G r 1 3) (n20 : ¬ Arrow G r 2 0)
    (n23 : ¬ Arrow G r 2 3) (nh01 : ¬ Fork G r 0 1) (nh02 : ¬ Fork G r 0 2)
    (nh13 : ¬ Fork G r 1 3) (nh23 : ¬ Fork G r 2 3) :
    DSep (under (bar G ∅) {r 0}) {r 0} {r 1} {r 3} := by
  apply colorSep hr _ _ _ _ _ ![1,2,2,1]
  all_goals simp [Fin.exists_fin_succ, Fin.forall_fin_succ, hr.eq_iff, *]

theorem sep8_2212 (hr : Function.Injective r)
    (n12 : ¬ Arrow G r 1 2) (n20 : ¬ Arrow G r 2 0) (n21 : ¬ Arrow G r 2 1)
    (n23 : ¬ Arrow G r 2 3) (n32 : ¬ Arrow G r 3 2) (nh02 : ¬ Fork G r 0 2)
    (nh12 : ¬ Fork G r 1 2) (nh23 : ¬ Fork G r 2 3) :
    DSep (under (bar G ∅) ∅) {r 2} {r 3,r 1} {r 0} := by
  apply colorSep hr _ _ _ _ _ ![2,2,1,2]
  all_goals simp [Fin.exists_fin_succ, Fin.forall_fin_succ, hr.eq_iff, *]

theorem sep7_1222 (hr : Function.Injective r)
    (n10 : ¬ Arrow G r 1 0) (n20 : ¬ Arrow G r 2 0) (nh01 : ¬ Fork G r 0 1)
    (nh02 : ¬ Fork G r 0 2) (nh03 : ¬ Fork G r 0 3) :
    DSep (under (bar G ∅) {r 0}) {r 0} {r 1} {r 3} := by
  apply colorSep hr _ _ _ _ _ ![1,2,2,2]
  all_goals simp [Fin.exists_fin_succ, Fin.forall_fin_succ, hr.eq_iff, *]

theorem sep9_1020 (hr : Function.Injective r)
    (n02 : ¬ Arrow G r 0 2) (n10 : ¬ Arrow G r 1 0) (n12 : ¬ Arrow G r 1 2)
    (n20 : ¬ Arrow G r 2 0) (n30 : ¬ Arrow G r 3 0) (n32 : ¬ Arrow G r 3 2)
    (nh02 : ¬ Fork G r 0 2) :
    DSep (under (bar G ∅) ∅) {r 0} {r 2} ∅ := by
  apply colorSep hr _ _ _ _ _ ![1,0,2,0]
  all_goals simp [Fin.exists_fin_succ, Fin.forall_fin_succ, *]

theorem sep10_1022 (hr : Function.Injective r)
    (n02 : ¬ Arrow G r 0 2) (n03 : ¬ Arrow G r 0 3) (n12 : ¬ Arrow G r 1 2)
    (n13 : ¬ Arrow G r 1 3) :
    DSep (under (bar G {r 0}) ∅) {r 0} {r 2,r 3} ∅ := by
  apply colorSep hr _ _ _ _ _ ![1,0,2,2]
  all_goals simp [Fin.exists_fin_succ, Fin.forall_fin_succ, hr.eq_iff, *]

theorem sep11_1211 (hr : Function.Injective r)
    (n10 : ¬ Arrow G r 1 0) (n12 : ¬ Arrow G r 1 2) (n13 : ¬ Arrow G r 1 3)
    (nh01 : ¬ Fork G r 0 1) (nh12 : ¬ Fork G r 1 2) (nh13 : ¬ Fork G r 1 3) :
    DSep (under (bar G ∅) {r 0}) {r 0} {r 1} {r 2,r 3} := by
  apply colorSep hr _ _ _ _ _ ![1,2,1,1]
  all_goals simp [Fin.exists_fin_succ, Fin.forall_fin_succ, hr.eq_iff, *]

theorem sep11_1221 (hr : Function.Injective r)
    (n10 : ¬ Arrow G r 1 0) (n13 : ¬ Arrow G r 1 3) (nh01 : ¬ Fork G r 0 1)
    (nh02 : ¬ Fork G r 0 2) (nh13 : ¬ Fork G r 1 3) (nh23 : ¬ Fork G r 2 3) :
    DSep (under (bar G ∅) {r 0}) {r 0} {r 1} {r 2,r 3} := by
  apply colorSep hr _ _ _ _ _ ![1,2,2,1]
  all_goals simp [Fin.exists_fin_succ, Fin.forall_fin_succ, hr.eq_iff, *]

theorem sep9_1021 (hr : Function.Injective r)
    (n02 : ¬ Arrow G r 0 2) (n10 : ¬ Arrow G r 1 0) (n12 : ¬ Arrow G r 1 2)
    (n13 : ¬ Arrow G r 1 3) (n20 : ¬ Arrow G r 2 0) (n23 : ¬ Arrow G r 2 3)
    (n32 : ¬ Arrow G r 3 2) (nh02 : ¬ Fork G r 0 2) (nh23 : ¬ Fork G r 2 3) :
    DSep (under (bar G ∅) ∅) {r 0} {r 2} ∅ := by
  apply colorSep hr _ _ _ _ _ ![1,0,2,1]
  all_goals simp [Fin.exists_fin_succ, Fin.forall_fin_succ, hr.eq_iff, *]

theorem sep11_1222 (hr : Function.Injective r)
    (n10 : ¬ Arrow G r 1 0) (nh01 : ¬ Fork G r 0 1) (nh02 : ¬ Fork G r 0 2)
    (nh03 : ¬ Fork G r 0 3) :
    DSep (under (bar G ∅) {r 0}) {r 0} {r 1} {r 2,r 3} := by
  apply colorSep hr _ _ _ _ _ ![1,2,2,2]
  all_goals simp [Fin.exists_fin_succ, Fin.forall_fin_succ, hr.eq_iff, *]

-- Combine separation certificates into the disjuncts of C.

theorem via0 (hr : Function.Injective r)
    (n03 : ¬ Arrow G r 0 3) (n10 : ¬ Arrow G r 1 0) (n12 : ¬ Arrow G r 1 2)
    (n13 : ¬ Arrow G r 1 3) (n21 : ¬ Arrow G r 2 1) (n30 : ¬ Arrow G r 3 0)
    (n31 : ¬ Arrow G r 3 1) (n32 : ¬ Arrow G r 3 2) (nh01 : ¬ Fork G r 0 1)
    (nh03 : ¬ Fork G r 0 3) (nh12 : ¬ Fork G r 1 2) (nh23 : ¬ Fork G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, insert_empty_eq]
  exact Or.inl ⟨Or.inl ⟨(sep0_1210 hr n10 n12 n21 n30 n31 n32 nh01 nh12),
    (sep1_2120 hr n10 n12 n21 n30 n31 n32 nh01 nh12)⟩,
    Or.inl (sep4_2021 hr n03 n10 n12 n13 n30 n32 nh03 nh23)⟩

theorem via1 (hr : Function.Injective r)
    (n01 : ¬ Arrow G r 0 1) (n03 : ¬ Arrow G r 0 3) (n10 : ¬ Arrow G r 1 0)
    (n12 : ¬ Arrow G r 1 2) (n21 : ¬ Arrow G r 2 1) (n30 : ¬ Arrow G r 3 0)
    (n31 : ¬ Arrow G r 3 1) (n32 : ¬ Arrow G r 3 2) (nh01 : ¬ Fork G r 0 1)
    (nh03 : ¬ Fork G r 0 3) (nh12 : ¬ Fork G r 1 2) (nh23 : ¬ Fork G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, insert_empty_eq]
  exact Or.inl ⟨Or.inl ⟨(sep0_1210 hr n10 n12 n21 n30 n31 n32 nh01 nh12),
    (sep1_2120 hr n10 n12 n21 n30 n31 n32 nh01 nh12)⟩,
    Or.inl (sep4_2121 hr n01 n03 n10 n12 n30 n32 nh01 nh03 nh12 nh23)⟩

theorem via2 (hr : Function.Injective r)
    (n03 : ¬ Arrow G r 0 3) (n10 : ¬ Arrow G r 1 0) (n12 : ¬ Arrow G r 1 2)
    (n13 : ¬ Arrow G r 1 3) (n21 : ¬ Arrow G r 2 1) (n23 : ¬ Arrow G r 2 3)
    (n30 : ¬ Arrow G r 3 0) (n32 : ¬ Arrow G r 3 2) (nh01 : ¬ Fork G r 0 1)
    (nh03 : ¬ Fork G r 0 3) (nh12 : ¬ Fork G r 1 2) (nh23 : ¬ Fork G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, insert_empty_eq]
  exact Or.inr (Or.inl ⟨(sep6_1002 hr n03 n13 n23),
    (sep7_1212 hr n10 n12 n21 n23 nh01 nh03 nh12 nh23),
    (sep8_1212 hr n10 n12 n21 n23 n30 n32 nh01 nh03 nh12 nh23)⟩)

theorem via3 (hr : Function.Injective r)
    (n01 : ¬ Arrow G r 0 1) (n03 : ¬ Arrow G r 0 3) (n10 : ¬ Arrow G r 1 0)
    (n12 : ¬ Arrow G r 1 2) (n21 : ¬ Arrow G r 2 1) (n23 : ¬ Arrow G r 2 3)
    (n30 : ¬ Arrow G r 3 0) (n32 : ¬ Arrow G r 3 2) (nh01 : ¬ Fork G r 0 1)
    (nh03 : ¬ Fork G r 0 3) (nh12 : ¬ Fork G r 1 2) (nh23 : ¬ Fork G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, insert_empty_eq]
  exact Or.inr (Or.inl ⟨(sep6_1202 hr n01 n03 n21 n23),
    (sep7_1212 hr n10 n12 n21 n23 nh01 nh03 nh12 nh23),
    (sep8_1212 hr n10 n12 n21 n23 n30 n32 nh01 nh03 nh12 nh23)⟩)

theorem via4 (hr : Function.Injective r)
    (n10 : ¬ Arrow G r 1 0) (n12 : ¬ Arrow G r 1 2) (n13 : ¬ Arrow G r 1 3)
    (n21 : ¬ Arrow G r 2 1) (n31 : ¬ Arrow G r 3 1) (nh01 : ¬ Fork G r 0 1)
    (nh12 : ¬ Fork G r 1 2) (nh13 : ¬ Fork G r 1 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, insert_empty_eq]
  exact Or.inl ⟨Or.inl ⟨(sep0_1211 hr n10 n12 n13 n21 n31 nh01 nh12 nh13),
    (sep1_2122 hr n10 n12 n13 n21 n31 nh01 nh12 nh13)⟩,
    Or.inr (sep5_2122 hr n10 n12 n13 n31 nh01 nh12 nh13)⟩

theorem via5 (hr : Function.Injective r)
    (n02 : ¬ Arrow G r 0 2) (n03 : ¬ Arrow G r 0 3) (n10 : ¬ Arrow G r 1 0)
    (n12 : ¬ Arrow G r 1 2) (n13 : ¬ Arrow G r 1 3) (n30 : ¬ Arrow G r 3 0)
    (n32 : ¬ Arrow G r 3 2) (nh01 : ¬ Fork G r 0 1) (nh03 : ¬ Fork G r 0 3)
    (nh12 : ¬ Fork G r 1 2) (nh23 : ¬ Fork G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, insert_empty_eq]
  exact Or.inl ⟨Or.inr ⟨(sep2_1022 hr n02 n03 n12 n13),
    (sep3_1212 hr n10 n12 n30 n32 nh01 nh03 nh12 nh23)⟩,
    Or.inl (sep4_2021 hr n03 n10 n12 n13 n30 n32 nh03 nh23)⟩

theorem via6 (hr : Function.Injective r)
    (n01 : ¬ Arrow G r 0 1) (n02 : ¬ Arrow G r 0 2) (n03 : ¬ Arrow G r 0 3)
    (n10 : ¬ Arrow G r 1 0) (n12 : ¬ Arrow G r 1 2) (n30 : ¬ Arrow G r 3 0)
    (n32 : ¬ Arrow G r 3 2) (nh01 : ¬ Fork G r 0 1) (nh03 : ¬ Fork G r 0 3)
    (nh12 : ¬ Fork G r 1 2) (nh23 : ¬ Fork G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, insert_empty_eq]
  exact Or.inl ⟨Or.inr ⟨(sep2_1222 hr n01 n02 n03),
    (sep3_1212 hr n10 n12 n30 n32 nh01 nh03 nh12 nh23)⟩,
    Or.inl (sep4_2121 hr n01 n03 n10 n12 n30 n32 nh01 nh03 nh12 nh23)⟩

theorem via7 (hr : Function.Injective r)
    (n02 : ¬ Arrow G r 0 2) (n03 : ¬ Arrow G r 0 3) (n10 : ¬ Arrow G r 1 0)
    (n12 : ¬ Arrow G r 1 2) (n13 : ¬ Arrow G r 1 3) (n30 : ¬ Arrow G r 3 0)
    (nh01 : ¬ Fork G r 0 1) (nh02 : ¬ Fork G r 0 2) (nh03 : ¬ Fork G r 0 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, insert_empty_eq]
  exact Or.inl ⟨Or.inr ⟨(sep2_1022 hr n02 n03 n12 n13),
    (sep3_1222 hr n10 n30 nh01 nh02 nh03)⟩,
    Or.inl (sep4_2011 hr n02 n03 n10 n12 n13 n30 nh02 nh03)⟩

theorem via8 (hr : Function.Injective r)
    (n01 : ¬ Arrow G r 0 1) (n02 : ¬ Arrow G r 0 2) (n03 : ¬ Arrow G r 0 3)
    (n10 : ¬ Arrow G r 1 0) (n30 : ¬ Arrow G r 3 0) (nh01 : ¬ Fork G r 0 1)
    (nh02 : ¬ Fork G r 0 2) (nh03 : ¬ Fork G r 0 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, insert_empty_eq]
  exact Or.inl ⟨Or.inr ⟨(sep2_1222 hr n01 n02 n03),
    (sep3_1222 hr n10 n30 nh01 nh02 nh03)⟩,
    Or.inl (sep4_2111 hr n01 n02 n03 n10 n30 nh01 nh02 nh03)⟩

theorem via9 (hr : Function.Injective r)
    (n02 : ¬ Arrow G r 0 2) (n10 : ¬ Arrow G r 1 0) (n12 : ¬ Arrow G r 1 2)
    (n13 : ¬ Arrow G r 1 3) (n31 : ¬ Arrow G r 3 1) (n32 : ¬ Arrow G r 3 2)
    (nh01 : ¬ Fork G r 0 1) (nh12 : ¬ Fork G r 1 2) (nh13 : ¬ Fork G r 1 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, insert_empty_eq]
  exact Or.inl ⟨Or.inr ⟨(sep2_1020 hr n02 n12 n32),
    (sep3_1211 hr n10 n12 n13 n31 nh01 nh12 nh13)⟩,
    Or.inr (sep5_2122 hr n10 n12 n13 n31 nh01 nh12 nh13)⟩

theorem via10 (hr : Function.Injective r)
    (n02 : ¬ Arrow G r 0 2) (n10 : ¬ Arrow G r 1 0) (n12 : ¬ Arrow G r 1 2)
    (n13 : ¬ Arrow G r 1 3) (n31 : ¬ Arrow G r 3 1) (n32 : ¬ Arrow G r 3 2)
    (nh01 : ¬ Fork G r 0 1) (nh02 : ¬ Fork G r 0 2) (nh13 : ¬ Fork G r 1 3)
    (nh23 : ¬ Fork G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, insert_empty_eq]
  exact Or.inl ⟨Or.inr ⟨(sep2_1020 hr n02 n12 n32),
    (sep3_1221 hr n10 n13 n31 n32 nh01 nh02 nh13 nh23)⟩,
    Or.inr (sep5_2112 hr n10 n13 n31 n32 nh01 nh02 nh13 nh23)⟩

theorem via11 (hr : Function.Injective r)
    (n02 : ¬ Arrow G r 0 2) (n03 : ¬ Arrow G r 0 3) (n10 : ¬ Arrow G r 1 0)
    (n12 : ¬ Arrow G r 1 2) (n13 : ¬ Arrow G r 1 3) (n31 : ¬ Arrow G r 3 1)
    (nh01 : ¬ Fork G r 0 1) (nh12 : ¬ Fork G r 1 2) (nh13 : ¬ Fork G r 1 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, insert_empty_eq]
  exact Or.inl ⟨Or.inr ⟨(sep2_1022 hr n02 n03 n12 n13),
    (sep3_1211 hr n10 n12 n13 n31 nh01 nh12 nh13)⟩,
    Or.inr (sep5_2122 hr n10 n12 n13 n31 nh01 nh12 nh13)⟩

theorem via12 (hr : Function.Injective r)
    (n01 : ¬ Arrow G r 0 1) (n02 : ¬ Arrow G r 0 2) (n10 : ¬ Arrow G r 1 0)
    (n13 : ¬ Arrow G r 1 3) (n31 : ¬ Arrow G r 3 1) (n32 : ¬ Arrow G r 3 2)
    (nh01 : ¬ Fork G r 0 1) (nh02 : ¬ Fork G r 0 2) (nh13 : ¬ Fork G r 1 3)
    (nh23 : ¬ Fork G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, insert_empty_eq]
  exact Or.inl ⟨Or.inr ⟨(sep2_1220 hr n01 n02 n31 n32),
    (sep3_1221 hr n10 n13 n31 n32 nh01 nh02 nh13 nh23)⟩,
    Or.inr (sep5_2112 hr n10 n13 n31 n32 nh01 nh02 nh13 nh23)⟩

theorem via13 (hr : Function.Injective r)
    (n03 : ¬ Arrow G r 0 3) (n10 : ¬ Arrow G r 1 0) (n12 : ¬ Arrow G r 1 2)
    (n13 : ¬ Arrow G r 1 3) (n20 : ¬ Arrow G r 2 0) (n21 : ¬ Arrow G r 2 1)
    (n23 : ¬ Arrow G r 2 3) (n32 : ¬ Arrow G r 3 2) (nh01 : ¬ Fork G r 0 1)
    (nh02 : ¬ Fork G r 0 2) (nh12 : ¬ Fork G r 1 2) (nh13 : ¬ Fork G r 1 3)
    (nh23 : ¬ Fork G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, insert_empty_eq]
  exact Or.inr (Or.inl ⟨(sep6_1002 hr n03 n13 n23),
    (sep7_1221 hr n10 n13 n20 n23 nh01 nh02 nh13 nh23),
    (sep8_2212 hr n12 n20 n21 n23 n32 nh02 nh12 nh23)⟩)

theorem via14 (hr : Function.Injective r)
    (n03 : ¬ Arrow G r 0 3) (n10 : ¬ Arrow G r 1 0) (n12 : ¬ Arrow G r 1 2)
    (n13 : ¬ Arrow G r 1 3) (n20 : ¬ Arrow G r 2 0) (n21 : ¬ Arrow G r 2 1)
    (n23 : ¬ Arrow G r 2 3) (n32 : ¬ Arrow G r 3 2) (nh01 : ¬ Fork G r 0 1)
    (nh02 : ¬ Fork G r 0 2) (nh03 : ¬ Fork G r 0 3) (nh12 : ¬ Fork G r 1 2)
    (nh23 : ¬ Fork G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, insert_empty_eq]
  exact Or.inr (Or.inl ⟨(sep6_1002 hr n03 n13 n23),
    (sep7_1222 hr n10 n20 nh01 nh02 nh03),
    (sep8_2212 hr n12 n20 n21 n23 n32 nh02 nh12 nh23)⟩)

theorem via15 (hr : Function.Injective r)
    (n01 : ¬ Arrow G r 0 1) (n03 : ¬ Arrow G r 0 3) (n10 : ¬ Arrow G r 1 0)
    (n12 : ¬ Arrow G r 1 2) (n20 : ¬ Arrow G r 2 0) (n21 : ¬ Arrow G r 2 1)
    (n23 : ¬ Arrow G r 2 3) (n32 : ¬ Arrow G r 3 2) (nh01 : ¬ Fork G r 0 1)
    (nh02 : ¬ Fork G r 0 2) (nh03 : ¬ Fork G r 0 3) (nh12 : ¬ Fork G r 1 2)
    (nh23 : ¬ Fork G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, insert_empty_eq]
  exact Or.inr (Or.inl ⟨(sep6_1202 hr n01 n03 n21 n23),
    (sep7_1222 hr n10 n20 nh01 nh02 nh03),
    (sep8_2212 hr n12 n20 n21 n23 n32 nh02 nh12 nh23)⟩)

theorem via16 (hr : Function.Injective r)
    (n02 : ¬ Arrow G r 0 2) (n03 : ¬ Arrow G r 0 3) (n10 : ¬ Arrow G r 1 0)
    (n12 : ¬ Arrow G r 1 2) (n13 : ¬ Arrow G r 1 3) (n20 : ¬ Arrow G r 2 0)
    (n30 : ¬ Arrow G r 3 0) (n32 : ¬ Arrow G r 3 2) (nh01 : ¬ Fork G r 0 1)
    (nh02 : ¬ Fork G r 0 2) (nh12 : ¬ Fork G r 1 2) (nh13 : ¬ Fork G r 1 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, insert_empty_eq]
  exact Or.inr (Or.inr ⟨(sep9_1020 hr n02 n10 n12 n20 n30 n32 nh02),
    (sep10_1022 hr n02 n03 n12 n13),
    (sep11_1211 hr n10 n12 n13 nh01 nh12 nh13)⟩)

theorem via17 (hr : Function.Injective r)
    (n02 : ¬ Arrow G r 0 2) (n03 : ¬ Arrow G r 0 3) (n10 : ¬ Arrow G r 1 0)
    (n12 : ¬ Arrow G r 1 2) (n13 : ¬ Arrow G r 1 3) (n20 : ¬ Arrow G r 2 0)
    (n30 : ¬ Arrow G r 3 0) (n32 : ¬ Arrow G r 3 2) (nh01 : ¬ Fork G r 0 1)
    (nh02 : ¬ Fork G r 0 2) (nh13 : ¬ Fork G r 1 3) (nh23 : ¬ Fork G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, insert_empty_eq]
  exact Or.inr (Or.inr ⟨(sep9_1020 hr n02 n10 n12 n20 n30 n32 nh02),
    (sep10_1022 hr n02 n03 n12 n13),
    (sep11_1221 hr n10 n13 nh01 nh02 nh13 nh23)⟩)

theorem via18 (hr : Function.Injective r)
    (n02 : ¬ Arrow G r 0 2) (n03 : ¬ Arrow G r 0 3) (n10 : ¬ Arrow G r 1 0)
    (n12 : ¬ Arrow G r 1 2) (n13 : ¬ Arrow G r 1 3) (n20 : ¬ Arrow G r 2 0)
    (n23 : ¬ Arrow G r 2 3) (n32 : ¬ Arrow G r 3 2) (nh01 : ¬ Fork G r 0 1)
    (nh02 : ¬ Fork G r 0 2) (nh13 : ¬ Fork G r 1 3) (nh23 : ¬ Fork G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, insert_empty_eq]
  exact Or.inr (Or.inr ⟨(sep9_1021 hr n02 n10 n12 n13 n20 n23 n32 nh02 nh23),
    (sep10_1022 hr n02 n03 n12 n13),
    (sep11_1221 hr n10 n13 nh01 nh02 nh13 nh23)⟩)

theorem via19 (hr : Function.Injective r)
    (n02 : ¬ Arrow G r 0 2) (n03 : ¬ Arrow G r 0 3) (n10 : ¬ Arrow G r 1 0)
    (n12 : ¬ Arrow G r 1 2) (n13 : ¬ Arrow G r 1 3) (n20 : ¬ Arrow G r 2 0)
    (n23 : ¬ Arrow G r 2 3) (n32 : ¬ Arrow G r 3 2) (nh01 : ¬ Fork G r 0 1)
    (nh02 : ¬ Fork G r 0 2) (nh03 : ¬ Fork G r 0 3) (nh23 : ¬ Fork G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, insert_empty_eq]
  exact Or.inr (Or.inr ⟨(sep9_1021 hr n02 n10 n12 n13 n20 n23 n32 nh02 nh23),
    (sep10_1022 hr n02 n03 n12 n13),
    (sep11_1222 hr n10 nh01 nh02 nh03)⟩)

-- Split on path existence, using the exclusions to obtain the absent
-- paths required by one of the certificates above.
theorem necessary : Formula.Necessary F C := by
  intro n G acy r hr hv
  have v : ValidAt G r := ⟨acy,hr,hv⟩
  have n10 := ban10 v
  have nh01 := banh01 v
  by_cases h30 : Arrow G r 3 0
  · by_cases h13 : Arrow G r 1 3
    · have n01 : ¬ Arrow G r 0 1 := fun h01 => ban01_13 v h01 h13
      have n03 : ¬ Arrow G r 0 3 := fun h03 => ban03_13 v h03 h13
      have n12 : ¬ Arrow G r 1 2 := fun h12 => ban30_12_13 v h30 h12 h13
      have n20 : ¬ Arrow G r 2 0 := fun h20 => ban20_30_13 v h20 h30 h13
      have n21 : ¬ Arrow G r 2 1 := fun h21 => ban30_21_13 v h30 h21 h13
      have n23 : ¬ Arrow G r 2 3 := fun h23 => ban23_30_13 v h23 h30 h13
      have n32 : ¬ Arrow G r 3 2 := fun h32 => ban32_30_13 v h32 h30 h13
      have nh02 : ¬ Fork G r 0 2 := fun hh02 => banh02_30_13 v hh02 h30 h13
      have nh03 : ¬ Fork G r 0 3 := fun hh03 => banh03_13 v hh03 h13
      have nh12 : ¬ Fork G r 1 2 := fun hh12 => ban30_h12_13 v h30 hh12 h13
      have nh23 : ¬ Fork G r 2 3 := fun hh23 => banh23_30_13 v hh23 h30 h13
      exact via15 hr n01 n03 n10 n12 n20 n21 n23 n32 nh01 nh02 nh03 nh12 nh23
    have n13 := h13
    by_cases h31 : Arrow G r 3 1
    · by_cases h02 : Arrow G r 0 2
      · by_cases hh03 : Fork G r 0 3
        · have n03 : ¬ Arrow G r 0 3 := fun h03 => ban03_31 v h03 h31
          have n12 : ¬ Arrow G r 1 2 := fun h12 => ban02_12 v h02 h12
          have n20 : ¬ Arrow G r 2 0 := fun h20 => ban20_h03_31 v h20 hh03 h31
          have n21 : ¬ Arrow G r 2 1 := fun h21 => ban02_21 v h02 h21
          have n23 : ¬ Arrow G r 2 3 := fun h23 => ban23_02_31 v h23 h02 h31
          have n32 : ¬ Arrow G r 3 2 := fun h32 => ban32_02_31 v h32 h02 h31
          have nh02 : ¬ Fork G r 0 2 := fun hh02 => banh02_h03_31 v hh02 hh03 h31
          have nh12 : ¬ Fork G r 1 2 := fun hh12 => ban02_h12 v h02 hh12
          have nh13 : ¬ Fork G r 1 3 := fun hh13 => banh03_h13 v hh03 hh13
          have nh23 : ¬ Fork G r 2 3 := fun hh23 => banh23_02_31 v hh23 h02 h31
          exact via13 hr n03 n10 n12 n13 n20 n21 n23 n32 nh01 nh02 nh12 nh13 nh23
        have nh03 := hh03
        have n03 : ¬ Arrow G r 0 3 := fun h03 => ban03_31 v h03 h31
        have n12 : ¬ Arrow G r 1 2 := fun h12 => ban02_12 v h02 h12
        have n20 : ¬ Arrow G r 2 0 := fun h20 => ban20_30_31 v h20 h30 h31
        have n21 : ¬ Arrow G r 2 1 := fun h21 => ban02_21 v h02 h21
        have n23 : ¬ Arrow G r 2 3 := fun h23 => ban23_02_31 v h23 h02 h31
        have n32 : ¬ Arrow G r 3 2 := fun h32 => ban32_02_31 v h32 h02 h31
        have nh02 : ¬ Fork G r 0 2 := fun hh02 => banh02_30_31 v hh02 h30 h31
        have nh12 : ¬ Fork G r 1 2 := fun hh12 => ban02_h12 v h02 hh12
        have nh23 : ¬ Fork G r 2 3 := fun hh23 => banh23_02_31 v hh23 h02 h31
        exact via14 hr n03 n10 n12 n13 n20 n21 n23 n32 nh01 nh02 nh03 nh12 nh23
      have n02 := h02
      by_cases hh03 : Fork G r 0 3
      · have n03 : ¬ Arrow G r 0 3 := fun h03 => ban03_31 v h03 h31
        have n12 : ¬ Arrow G r 1 2 := fun h12 => banh03_12_31 v hh03 h12 h31
        have n20 : ¬ Arrow G r 2 0 := fun h20 => ban20_h03_31 v h20 hh03 h31
        have n23 : ¬ Arrow G r 2 3 := fun h23 => ban23_30_31 v h23 h30 h31
        have n32 : ¬ Arrow G r 3 2 := fun h32 => ban32_h03_31 v h32 hh03 h31
        have nh02 : ¬ Fork G r 0 2 := fun hh02 => banh02_h03_31 v hh02 hh03 h31
        have nh13 : ¬ Fork G r 1 3 := fun hh13 => banh03_h13 v hh03 hh13
        have nh23 : ¬ Fork G r 2 3 := fun hh23 => banh23_30_31 v hh23 h30 h31
        exact via18 hr n02 n03 n10 n12 n13 n20 n23 n32 nh01 nh02 nh13 nh23
      have nh03 := hh03
      have n03 : ¬ Arrow G r 0 3 := fun h03 => ban03_31 v h03 h31
      have n12 : ¬ Arrow G r 1 2 := fun h12 => ban30_12_31 v h30 h12 h31
      have n20 : ¬ Arrow G r 2 0 := fun h20 => ban20_30_31 v h20 h30 h31
      have n23 : ¬ Arrow G r 2 3 := fun h23 => ban23_30_31 v h23 h30 h31
      have n32 : ¬ Arrow G r 3 2 := fun h32 => ban32_30_31 v h32 h30 h31
      have nh02 : ¬ Fork G r 0 2 := fun hh02 => banh02_30_31 v hh02 h30 h31
      have nh23 : ¬ Fork G r 2 3 := fun hh23 => banh23_30_31 v hh23 h30 h31
      exact via19 hr n02 n03 n10 n12 n13 n20 n23 n32 nh01 nh02 nh03 nh23
    have n31 := h31
    by_cases hh13 : Fork G r 1 3
    · by_cases h02 : Arrow G r 0 2
      · have n03 : ¬ Arrow G r 0 3 := fun h03 => ban03_h13 v h03 hh13
        have n12 : ¬ Arrow G r 1 2 := fun h12 => ban02_12 v h02 h12
        have n20 : ¬ Arrow G r 2 0 := fun h20 => ban20_30_h13 v h20 h30 hh13
        have n21 : ¬ Arrow G r 2 1 := fun h21 => ban02_21 v h02 h21
        have n23 : ¬ Arrow G r 2 3 := fun h23 => ban23_30_h13 v h23 h30 hh13
        have n32 : ¬ Arrow G r 3 2 := fun h32 => ban32_02_h13 v h32 h02 hh13
        have nh02 : ¬ Fork G r 0 2 := fun hh02 => banh02_30_h13 v hh02 h30 hh13
        have nh03 : ¬ Fork G r 0 3 := fun hh03 => banh03_h13 v hh03 hh13
        have nh12 : ¬ Fork G r 1 2 := fun hh12 => ban02_h12 v h02 hh12
        have nh23 : ¬ Fork G r 2 3 := fun hh23 => banh23_02_h13 v hh23 h02 hh13
        exact via14 hr n03 n10 n12 n13 n20 n21 n23 n32 nh01 nh02 nh03 nh12 nh23
      have n02 := h02
      have n03 : ¬ Arrow G r 0 3 := fun h03 => ban03_h13 v h03 hh13
      have n12 : ¬ Arrow G r 1 2 := fun h12 => ban30_12_h13 v h30 h12 hh13
      have n20 : ¬ Arrow G r 2 0 := fun h20 => ban20_30_h13 v h20 h30 hh13
      have n23 : ¬ Arrow G r 2 3 := fun h23 => ban23_30_h13 v h23 h30 hh13
      have n32 : ¬ Arrow G r 3 2 := fun h32 => ban32_30_h13 v h32 h30 hh13
      have nh02 : ¬ Fork G r 0 2 := fun hh02 => banh02_30_h13 v hh02 h30 hh13
      have nh03 : ¬ Fork G r 0 3 := fun hh03 => banh03_h13 v hh03 hh13
      have nh23 : ¬ Fork G r 2 3 := fun hh23 => banh23_30_h13 v hh23 h30 hh13
      exact via19 hr n02 n03 n10 n12 n13 n20 n23 n32 nh01 nh02 nh03 nh23
    have nh13 := hh13
    by_cases h12 : Arrow G r 1 2
    · have n01 : ¬ Arrow G r 0 1 := fun h01 => ban01_12 v h01 h12
      have n02 : ¬ Arrow G r 0 2 := fun h02 => ban02_12 v h02 h12
      have n32 : ¬ Arrow G r 3 2 := fun h32 => ban32_30_12 v h32 h30 h12
      have nh02 : ¬ Fork G r 0 2 := fun hh02 => banh02_12 v hh02 h12
      have nh23 : ¬ Fork G r 2 3 := fun hh23 => banh23_30_12 v hh23 h30 h12
      exact via12 hr n01 n02 n10 n13 n31 n32 nh01 nh02 nh13 nh23
    have n12 := h12
    by_cases hh12 : Fork G r 1 2
    · have n02 : ¬ Arrow G r 0 2 := fun h02 => ban02_h12 v h02 hh12
      have n32 : ¬ Arrow G r 3 2 := fun h32 => ban32_30_h12 v h32 h30 hh12
      have nh02 : ¬ Fork G r 0 2 := fun hh02 => banh02_h12 v hh02 hh12
      have nh23 : ¬ Fork G r 2 3 := fun hh23 => banh23_30_h12 v hh23 h30 hh12
      exact via10 hr n02 n10 n12 n13 n31 n32 nh01 nh02 nh13 nh23
    have nh12 := hh12
    by_cases h02 : Arrow G r 0 2
    · have n21 : ¬ Arrow G r 2 1 := fun h21 => ban02_21 v h02 h21
      exact via4 hr n10 n12 n13 n21 n31 nh01 nh12 nh13
    have n02 := h02
    by_cases h32 : Arrow G r 3 2
    · by_cases h03 : Arrow G r 0 3
      · have n21 : ¬ Arrow G r 2 1 := fun h21 => ban32_03_21 v h32 h03 h21
        exact via4 hr n10 n12 n13 n21 n31 nh01 nh12 nh13
      have n03 := h03
      exact via11 hr n02 n03 n10 n12 n13 n31 nh01 nh12 nh13
    have n32 := h32
    exact via9 hr n02 n10 n12 n13 n31 n32 nh01 nh12 nh13
  have n30 := h30
  by_cases h32 : Arrow G r 3 2
  · by_cases h02 : Arrow G r 0 2
    · have n12 : ¬ Arrow G r 1 2 := fun h12 => ban02_12 v h02 h12
      have n13 : ¬ Arrow G r 1 3 := fun h13 => ban32_02_13 v h32 h02 h13
      have n21 : ¬ Arrow G r 2 1 := fun h21 => ban02_21 v h02 h21
      have n31 : ¬ Arrow G r 3 1 := fun h31 => ban32_02_31 v h32 h02 h31
      have nh12 : ¬ Fork G r 1 2 := fun hh12 => ban02_h12 v h02 hh12
      have nh13 : ¬ Fork G r 1 3 := fun hh13 => ban32_02_h13 v h32 h02 hh13
      exact via4 hr n10 n12 n13 n21 n31 nh01 nh12 nh13
    have n02 := h02
    by_cases hh03 : Fork G r 0 3
    · by_cases h03 : Arrow G r 0 3
      · have n12 : ¬ Arrow G r 1 2 := fun h12 => ban32_03_12 v h32 h03 h12
        have n13 : ¬ Arrow G r 1 3 := fun h13 => banh03_13 v hh03 h13
        have n21 : ¬ Arrow G r 2 1 := fun h21 => ban32_03_21 v h32 h03 h21
        have n31 : ¬ Arrow G r 3 1 := fun h31 => ban03_31 v h03 h31
        have nh12 : ¬ Fork G r 1 2 := fun hh12 => ban32_03_h12 v h32 h03 hh12
        have nh13 : ¬ Fork G r 1 3 := fun hh13 => banh03_h13 v hh03 hh13
        exact via4 hr n10 n12 n13 n21 n31 nh01 nh12 nh13
      have n03 := h03
      have n12 : ¬ Arrow G r 1 2 := fun h12 => ban32_h03_12 v h32 hh03 h12
      have n13 : ¬ Arrow G r 1 3 := fun h13 => banh03_13 v hh03 h13
      have n31 : ¬ Arrow G r 3 1 := fun h31 => ban32_h03_31 v h32 hh03 h31
      have nh12 : ¬ Fork G r 1 2 := fun hh12 => ban32_h03_h12 v h32 hh03 hh12
      have nh13 : ¬ Fork G r 1 3 := fun hh13 => banh03_h13 v hh03 hh13
      exact via11 hr n02 n03 n10 n12 n13 n31 nh01 nh12 nh13
    have nh03 := hh03
    by_cases h03 : Arrow G r 0 3
    · have n12 : ¬ Arrow G r 1 2 := fun h12 => ban32_03_12 v h32 h03 h12
      have n13 : ¬ Arrow G r 1 3 := fun h13 => ban03_13 v h03 h13
      have n21 : ¬ Arrow G r 2 1 := fun h21 => ban32_03_21 v h32 h03 h21
      have n31 : ¬ Arrow G r 3 1 := fun h31 => ban03_31 v h03 h31
      have nh12 : ¬ Fork G r 1 2 := fun hh12 => ban32_03_h12 v h32 h03 hh12
      have nh13 : ¬ Fork G r 1 3 := fun hh13 => ban03_h13 v h03 hh13
      exact via4 hr n10 n12 n13 n21 n31 nh01 nh12 nh13
    have n03 := h03
    by_cases hh02 : Fork G r 0 2
    · have n12 : ¬ Arrow G r 1 2 := fun h12 => banh02_12 v hh02 h12
      have n13 : ¬ Arrow G r 1 3 := fun h13 => ban32_h02_13 v h32 hh02 h13
      have n31 : ¬ Arrow G r 3 1 := fun h31 => ban32_h02_31 v h32 hh02 h31
      have nh12 : ¬ Fork G r 1 2 := fun hh12 => banh02_h12 v hh02 hh12
      have nh13 : ¬ Fork G r 1 3 := fun hh13 => ban32_h02_h13 v h32 hh02 hh13
      exact via11 hr n02 n03 n10 n12 n13 n31 nh01 nh12 nh13
    have nh02 := hh02
    by_cases h01 : Arrow G r 0 1
    · have n12 : ¬ Arrow G r 1 2 := fun h12 => ban01_12 v h01 h12
      have n13 : ¬ Arrow G r 1 3 := fun h13 => ban01_13 v h01 h13
      exact via7 hr n02 n03 n10 n12 n13 n30 nh01 nh02 nh03
    have n01 := h01
    exact via8 hr n01 n02 n03 n10 n30 nh01 nh02 nh03
  have n32 := h32
  by_cases hh23 : Fork G r 2 3
  · by_cases h02 : Arrow G r 0 2
    · have n12 : ¬ Arrow G r 1 2 := fun h12 => ban02_12 v h02 h12
      have n13 : ¬ Arrow G r 1 3 := fun h13 => banh23_02_13 v hh23 h02 h13
      have n21 : ¬ Arrow G r 2 1 := fun h21 => ban02_21 v h02 h21
      have n31 : ¬ Arrow G r 3 1 := fun h31 => banh23_02_31 v hh23 h02 h31
      have nh12 : ¬ Fork G r 1 2 := fun hh12 => ban02_h12 v h02 hh12
      have nh13 : ¬ Fork G r 1 3 := fun hh13 => banh23_02_h13 v hh23 h02 hh13
      exact via4 hr n10 n12 n13 n21 n31 nh01 nh12 nh13
    have n02 := h02
    by_cases hh03 : Fork G r 0 3
    · by_cases h31 : Arrow G r 3 1
      · have n03 : ¬ Arrow G r 0 3 := fun h03 => ban03_31 v h03 h31
        have n12 : ¬ Arrow G r 1 2 := fun h12 => banh23_h03_12 v hh23 hh03 h12
        have n13 : ¬ Arrow G r 1 3 := fun h13 => banh03_13 v hh03 h13
        have n20 : ¬ Arrow G r 2 0 := fun h20 => ban20_h03_31 v h20 hh03 h31
        have nh02 : ¬ Fork G r 0 2 := fun hh02 => banh23_h02_31 v hh23 hh02 h31
        have nh12 : ¬ Fork G r 1 2 := fun hh12 => banh23_h03_h12 v hh23 hh03 hh12
        have nh13 : ¬ Fork G r 1 3 := fun hh13 => banh03_h13 v hh03 hh13
        exact via16 hr n02 n03 n10 n12 n13 n20 n30 n32 nh01 nh02 nh12 nh13
      have n31 := h31
      have n12 : ¬ Arrow G r 1 2 := fun h12 => banh23_h03_12 v hh23 hh03 h12
      have n13 : ¬ Arrow G r 1 3 := fun h13 => banh03_13 v hh03 h13
      have nh12 : ¬ Fork G r 1 2 := fun hh12 => banh23_h03_h12 v hh23 hh03 hh12
      have nh13 : ¬ Fork G r 1 3 := fun hh13 => banh03_h13 v hh03 hh13
      exact via9 hr n02 n10 n12 n13 n31 n32 nh01 nh12 nh13
    have nh03 := hh03
    by_cases h03 : Arrow G r 0 3
    · have n12 : ¬ Arrow G r 1 2 := fun h12 => banh23_03_12 v hh23 h03 h12
      have n13 : ¬ Arrow G r 1 3 := fun h13 => ban03_13 v h03 h13
      have n31 : ¬ Arrow G r 3 1 := fun h31 => ban03_31 v h03 h31
      have nh12 : ¬ Fork G r 1 2 := fun hh12 => banh23_03_h12 v hh23 h03 hh12
      have nh13 : ¬ Fork G r 1 3 := fun hh13 => ban03_h13 v h03 hh13
      exact via9 hr n02 n10 n12 n13 n31 n32 nh01 nh12 nh13
    have n03 := h03
    by_cases hh02 : Fork G r 0 2
    · have n12 : ¬ Arrow G r 1 2 := fun h12 => banh02_12 v hh02 h12
      have n13 : ¬ Arrow G r 1 3 := fun h13 => banh23_h02_13 v hh23 hh02 h13
      have n31 : ¬ Arrow G r 3 1 := fun h31 => banh23_h02_31 v hh23 hh02 h31
      have nh12 : ¬ Fork G r 1 2 := fun hh12 => banh02_h12 v hh02 hh12
      have nh13 : ¬ Fork G r 1 3 := fun hh13 => banh23_h02_h13 v hh23 hh02 hh13
      exact via9 hr n02 n10 n12 n13 n31 n32 nh01 nh12 nh13
    have nh02 := hh02
    by_cases h01 : Arrow G r 0 1
    · have n12 : ¬ Arrow G r 1 2 := fun h12 => ban01_12 v h01 h12
      have n13 : ¬ Arrow G r 1 3 := fun h13 => ban01_13 v h01 h13
      exact via7 hr n02 n03 n10 n12 n13 n30 nh01 nh02 nh03
    have n01 := h01
    exact via8 hr n01 n02 n03 n10 n30 nh01 nh02 nh03
  have nh23 := hh23
  by_cases h12 : Arrow G r 1 2
  · by_cases hh03 : Fork G r 0 3
    · have n01 : ¬ Arrow G r 0 1 := fun h01 => ban01_12 v h01 h12
      have n02 : ¬ Arrow G r 0 2 := fun h02 => ban02_12 v h02 h12
      have n13 : ¬ Arrow G r 1 3 := fun h13 => banh03_13 v hh03 h13
      have n31 : ¬ Arrow G r 3 1 := fun h31 => banh03_12_31 v hh03 h12 h31
      have nh02 : ¬ Fork G r 0 2 := fun hh02 => banh02_12 v hh02 h12
      have nh13 : ¬ Fork G r 1 3 := fun hh13 => banh03_h13 v hh03 hh13
      exact via12 hr n01 n02 n10 n13 n31 n32 nh01 nh02 nh13 nh23
    have nh03 := hh03
    by_cases h03 : Arrow G r 0 3
    · have n01 : ¬ Arrow G r 0 1 := fun h01 => ban01_12 v h01 h12
      have n02 : ¬ Arrow G r 0 2 := fun h02 => ban02_12 v h02 h12
      have n13 : ¬ Arrow G r 1 3 := fun h13 => ban03_13 v h03 h13
      have n31 : ¬ Arrow G r 3 1 := fun h31 => ban03_31 v h03 h31
      have nh02 : ¬ Fork G r 0 2 := fun hh02 => banh02_12 v hh02 h12
      have nh13 : ¬ Fork G r 1 3 := fun hh13 => ban03_h13 v h03 hh13
      exact via12 hr n01 n02 n10 n13 n31 n32 nh01 nh02 nh13 nh23
    have n03 := h03
    have n01 : ¬ Arrow G r 0 1 := fun h01 => ban01_12 v h01 h12
    have n02 : ¬ Arrow G r 0 2 := fun h02 => ban02_12 v h02 h12
    have nh02 : ¬ Fork G r 0 2 := fun hh02 => banh02_12 v hh02 h12
    exact via8 hr n01 n02 n03 n10 n30 nh01 nh02 nh03
  have n12 := h12
  by_cases h03 : Arrow G r 0 3
  · by_cases h02 : Arrow G r 0 2
    · have n13 : ¬ Arrow G r 1 3 := fun h13 => ban03_13 v h03 h13
      have n21 : ¬ Arrow G r 2 1 := fun h21 => ban02_21 v h02 h21
      have n31 : ¬ Arrow G r 3 1 := fun h31 => ban03_31 v h03 h31
      have nh12 : ¬ Fork G r 1 2 := fun hh12 => ban02_h12 v h02 hh12
      have nh13 : ¬ Fork G r 1 3 := fun hh13 => ban03_h13 v h03 hh13
      exact via4 hr n10 n12 n13 n21 n31 nh01 nh12 nh13
    have n02 := h02
    by_cases hh02 : Fork G r 0 2
    · have n13 : ¬ Arrow G r 1 3 := fun h13 => ban03_13 v h03 h13
      have n31 : ¬ Arrow G r 3 1 := fun h31 => ban03_31 v h03 h31
      have nh12 : ¬ Fork G r 1 2 := fun hh12 => banh02_h12 v hh02 hh12
      have nh13 : ¬ Fork G r 1 3 := fun hh13 => ban03_h13 v h03 hh13
      exact via9 hr n02 n10 n12 n13 n31 n32 nh01 nh12 nh13
    have nh02 := hh02
    have n13 : ¬ Arrow G r 1 3 := fun h13 => ban03_13 v h03 h13
    have n31 : ¬ Arrow G r 3 1 := fun h31 => ban03_31 v h03 h31
    have nh13 : ¬ Fork G r 1 3 := fun hh13 => ban03_h13 v h03 hh13
    exact via10 hr n02 n10 n12 n13 n31 n32 nh01 nh02 nh13 nh23
  have n03 := h03
  by_cases hh03 : Fork G r 0 3
  · by_cases h02 : Arrow G r 0 2
    · by_cases h31 : Arrow G r 3 1
      · have n13 : ¬ Arrow G r 1 3 := fun h13 => banh03_13 v hh03 h13
        have n20 : ¬ Arrow G r 2 0 := fun h20 => ban20_h03_31 v h20 hh03 h31
        have n21 : ¬ Arrow G r 2 1 := fun h21 => ban02_21 v h02 h21
        have n23 : ¬ Arrow G r 2 3 := fun h23 => ban23_02_31 v h23 h02 h31
        have nh02 : ¬ Fork G r 0 2 := fun hh02 => banh02_h03_31 v hh02 hh03 h31
        have nh12 : ¬ Fork G r 1 2 := fun hh12 => ban02_h12 v h02 hh12
        have nh13 : ¬ Fork G r 1 3 := fun hh13 => banh03_h13 v hh03 hh13
        exact via13 hr n03 n10 n12 n13 n20 n21 n23 n32 nh01 nh02 nh12 nh13 nh23
      have n31 := h31
      have n13 : ¬ Arrow G r 1 3 := fun h13 => banh03_13 v hh03 h13
      have n21 : ¬ Arrow G r 2 1 := fun h21 => ban02_21 v h02 h21
      have nh12 : ¬ Fork G r 1 2 := fun hh12 => ban02_h12 v h02 hh12
      have nh13 : ¬ Fork G r 1 3 := fun hh13 => banh03_h13 v hh03 hh13
      exact via4 hr n10 n12 n13 n21 n31 nh01 nh12 nh13
    have n02 := h02
    by_cases hh02 : Fork G r 0 2
    · have n13 : ¬ Arrow G r 1 3 := fun h13 => banh03_13 v hh03 h13
      have n31 : ¬ Arrow G r 3 1 := fun h31 => banh02_h03_31 v hh02 hh03 h31
      have nh12 : ¬ Fork G r 1 2 := fun hh12 => banh02_h12 v hh02 hh12
      have nh13 : ¬ Fork G r 1 3 := fun hh13 => banh03_h13 v hh03 hh13
      exact via9 hr n02 n10 n12 n13 n31 n32 nh01 nh12 nh13
    have nh02 := hh02
    by_cases h31 : Arrow G r 3 1
    · have n13 : ¬ Arrow G r 1 3 := fun h13 => banh03_13 v hh03 h13
      have n20 : ¬ Arrow G r 2 0 := fun h20 => ban20_h03_31 v h20 hh03 h31
      have nh13 : ¬ Fork G r 1 3 := fun hh13 => banh03_h13 v hh03 hh13
      exact via17 hr n02 n03 n10 n12 n13 n20 n30 n32 nh01 nh02 nh13 nh23
    have n31 := h31
    have n13 : ¬ Arrow G r 1 3 := fun h13 => banh03_13 v hh03 h13
    have nh13 : ¬ Fork G r 1 3 := fun hh13 => banh03_h13 v hh03 hh13
    exact via10 hr n02 n10 n12 n13 n31 n32 nh01 nh02 nh13 nh23
  have nh03 := hh03
  by_cases h02 : Arrow G r 0 2
  · by_cases h13 : Arrow G r 1 3
    · by_cases h23 : Arrow G r 2 3
      · have n01 : ¬ Arrow G r 0 1 := fun h01 => ban01_13 v h01 h13
        have n21 : ¬ Arrow G r 2 1 := fun h21 => ban02_21 v h02 h21
        have n31 : ¬ Arrow G r 3 1 := fun h31 => ban23_02_31 v h23 h02 h31
        have nh12 : ¬ Fork G r 1 2 := fun hh12 => ban02_h12 v h02 hh12
        exact via1 hr n01 n03 n10 n12 n21 n30 n31 n32 nh01 nh03 nh12 nh23
      have n23 := h23
      have n01 : ¬ Arrow G r 0 1 := fun h01 => ban01_13 v h01 h13
      have n21 : ¬ Arrow G r 2 1 := fun h21 => ban02_21 v h02 h21
      have nh12 : ¬ Fork G r 1 2 := fun hh12 => ban02_h12 v h02 hh12
      exact via3 hr n01 n03 n10 n12 n21 n23 n30 n32 nh01 nh03 nh12 nh23
    have n13 := h13
    by_cases h23 : Arrow G r 2 3
    · have n21 : ¬ Arrow G r 2 1 := fun h21 => ban02_21 v h02 h21
      have n31 : ¬ Arrow G r 3 1 := fun h31 => ban23_02_31 v h23 h02 h31
      have nh12 : ¬ Fork G r 1 2 := fun hh12 => ban02_h12 v h02 hh12
      exact via0 hr n03 n10 n12 n13 n21 n30 n31 n32 nh01 nh03 nh12 nh23
    have n23 := h23
    have n21 : ¬ Arrow G r 2 1 := fun h21 => ban02_21 v h02 h21
    have nh12 : ¬ Fork G r 1 2 := fun hh12 => ban02_h12 v h02 hh12
    exact via2 hr n03 n10 n12 n13 n21 n23 n30 n32 nh01 nh03 nh12 nh23
  have n02 := h02
  by_cases h13 : Arrow G r 1 3
  · by_cases hh12 : Fork G r 1 2
    · have n01 : ¬ Arrow G r 0 1 := fun h01 => ban01_13 v h01 h13
      have nh02 : ¬ Fork G r 0 2 := fun hh02 => banh02_h12 v hh02 hh12
      exact via8 hr n01 n02 n03 n10 n30 nh01 nh02 nh03
    have nh12 := hh12
    have n01 : ¬ Arrow G r 0 1 := fun h01 => ban01_13 v h01 h13
    exact via6 hr n01 n02 n03 n10 n12 n30 n32 nh01 nh03 nh12 nh23
  have n13 := h13
  by_cases hh12 : Fork G r 1 2
  · have nh02 : ¬ Fork G r 0 2 := fun hh02 => banh02_h12 v hh02 hh12
    exact via7 hr n02 n03 n10 n12 n13 n30 nh01 nh02 nh03
  have nh12 := hh12
  exact via5 hr n02 n03 n10 n12 n13 n30 n32 nh01 nh03 nh12 nh23

end

end IdTheory.Discovered.Shape35

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape35.F IdTheory.Discovered.Shape35.C :=
  IdTheory.Discovered.Shape35.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape35.F IdTheory.Discovered.Shape35.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape35.necessary

#print axioms IdTheory.Discovered.Shape35.necessary
