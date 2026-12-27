import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape27

open IdTheory Finset

/-- The shape: ((sum_{a, b} P(a) P(b) P(t | a, b) P(y | a, t))) / ((sum_{a, b, y} P(a) P(b) P(t | a, b) P(y | a, t))). -/
def F : Formula (Fin 4) := (.div (.sum {2, 3} (.mul (.prob 2 ∅) (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2}))))) (.sum {1, 2, 3} (.mul (.prob 2 ∅) (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2}))))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ (({A} ⊥ {Y} | {T} in G) ∨ ({A} ⊥ {B} | {} in G) ∨ ({T} ⊥ {B} | {A} in G))) ∨ (({T} ⊥ {A} | {B} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [2] [1] [0]) (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [0] [3] [2])))) (.and (.dsep ⟨[], []⟩ [0] [2] [3]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [0] [1] [2]))))
/-!
## Necessity for the normalized formula

We test validity on binary variables with values ±1 and conditional means
linear in the parents. The polynomials `co` and `eff` compute their pair
moments and intervention means. For sufficiently small coefficients these
are strictly positive models. The proofs of `moment`, `doMoment` and
`scaledLaw` below connect the recurrences to the framework's probabilities.

The main algebraic step is `adjust`. If the observational TY moment can
differ from the causal mean, the formula forces both an identity for TA
given B and a zero causal mean for A under intervention on T. Otherwise
the identity factors directly. The lemma `criterion` converts these cases
to the required graph statements using `sepZero`, `sepCI` and `noAnc`.

All specializations of the coefficients outside the range of positive
models take place in polynomial identities extended by `fitsAll`.
-/

noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

-- Univariate polynomials, used to extend identities along lines of tables.
inductive Uni : (ℝ → ℝ) → Prop
  | const (a : ℝ) : Uni (fun _ => a)
  | step (a : ℝ) {f : ℝ → ℝ} : Uni f → Uni (fun t => a + t * f t)

variable {f g : ℝ → ℝ}

theorem Uni.add (hf : Uni f) (hg : Uni g) : Uni (fun t => f t + g t) := by
  induction hf generalizing g with
  | const a =>
    cases hg with
    | const b => exact .const _
    | step b h => simp only [← add_assoc]; exact .step _ h
  | @step a f h ih =>
    cases hg with
    | const b =>
      simpa only [add_right_comm a b] using Uni.step (a+b) h
    | @step b g hg =>
      convert Uni.step (a+b) (ih hg) using 1
      funext t
      ring

theorem Uni.smul (a : ℝ) (hf : Uni f) : Uni (fun t => a * f t) := by
  induction hf with
  | const => exact .const _
  | step b _ ih =>
    convert Uni.step (a*b) ih using 1
    funext t
    ring

theorem Uni.mul (hf : Uni f) (hg : Uni g) : Uni (fun t => f t * g t) := by
  induction hf with
  | const a => exact hg.smul a
  | step a _ ih =>
    convert (hg.smul a).add (Uni.step 0 ih) using 1
    funext t
    ring

theorem Uni.bound (h : Uni f) : ∃ b : ℝ, 0 < b ∧ ∀ t : ℝ, 0 < t → t < 1 → |f t| ≤ b := by
  induction h with
  | const a =>
    exact ⟨|a|+1, by linarith [abs_nonneg a], fun _ _ _ => by linarith⟩
  | @step a f _ ih =>
    obtain ⟨b,hb,h⟩ := ih
    refine ⟨|a|+b, by linarith [abs_nonneg a], fun t ht ht' => ?_⟩
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_pos ht]
    exact add_le_add le_rfl ((mul_le_mul ht'.le (h t ht ht') (abs_nonneg _) zero_le_one).trans (one_mul b).le)

theorem Uni.alt (h : Uni f) :
    (∀ t, f t = 0) ∨ ∃ b : ℝ, 0 < b ∧ ∀ t : ℝ, 0 < t → t < b → f t ≠ 0 := by
  induction h with
  | const a =>
    by_cases e : a = 0
    · exact .inl fun _ => e
    exact .inr ⟨1, one_pos, fun _ _ _ => e⟩
  | @step a f h ih =>
    by_cases e : a = 0
    · subst a
      rcases ih with ih | ⟨b,hb,ih⟩
      · left; simp [ih]
      right
      exact ⟨b,hb,fun t ht ht' => by simpa only [zero_add] using mul_ne_zero ht.ne' (ih t ht ht')⟩
    obtain ⟨b,hb,hf⟩ := h.bound
    right
    refine ⟨min 1 (|a|/b), lt_min one_pos (div_pos (abs_pos.mpr e) hb), fun t ht ht' he => ?_⟩
    obtain ⟨h1,h2⟩ := lt_min_iff.mp ht'
    have hh := (mul_le_mul_of_nonneg_left (hf t ht h1) ht.le).trans_lt ((lt_div_iff₀ hb).mp h2)
    have ee : |a| = t * |f t| := by
      conv => lhs; rw [show a = -(t*f t) by linarith, abs_neg, abs_mul, abs_of_pos ht]
    exact hh.ne ee.symm

variable {n : ℕ}

abbrev Tables (n : ℕ) := Fin n → Fin n → ℝ

def Reg (f : Tables n → ℝ) : Prop :=
  ∀ u v : Tables n, Uni (fun t => f (fun i j => u i j + t * v i j))

namespace Reg
variable {p q : Tables n → ℝ}
theorem const (a : ℝ) : Reg (n:=n) (fun _ => a) := fun _ _ => Uni.const a
theorem coord (i j : Fin n) : Reg (n:=n) (fun w => w i j) :=
  fun u v => Uni.step (u i j) (Uni.const (v i j))
theorem add (hp : Reg p) (hq : Reg q) : Reg (fun w => p w + q w) :=
  fun u v => (hp u v).add (hq u v)
theorem mul (hp : Reg p) (hq : Reg q) : Reg (fun w => p w * q w) :=
  fun u v => (hp u v).mul (hq u v)
theorem sub (hp : Reg p) (hq : Reg q) : Reg (fun w => p w - q w) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hp.add ((const (-1)).mul hq)
theorem sum (s : Finset (Fin n)) (p : Fin n → Tables n → ℝ)
    (h : ∀ i ∈ s, Reg (p i)) : Reg (fun w => ∑ i ∈ s, p i w) := by
  induction s using Finset.induction_on with
  | empty => simpa using (const (n:=n) 0)
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem split (hp : Reg p) (hq : Reg q) (e : ∀ w, p w * q w = 0) :
    (∀ w, p w = 0) ∨ (∀ w, q w = 0) := by
  by_contra! bad
  obtain ⟨⟨u,hu⟩,v,hv⟩ := bad
  let d : Tables n := fun i j => v i j - u i j
  rcases (hp u d).alt with h | ⟨b,hb,h⟩
  · exact hu (by simpa using h 0)
  rcases (hq u d).alt with k | ⟨c,hc,k⟩
  · exact hv (by simpa [d] using k 1)
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hb hc)
  exact mul_ne_zero (h t ht (lt_min_iff.mp ht').1) (k t ht (lt_min_iff.mp ht').2) (e _)

theorem cancel (hp : Reg p) (hq : Reg q) (hn : ¬ ∀ w, p w = 0)
    (e : ∀ w, p w * q w = 0) : ∀ w, q w = 0 := (hp.split hq e).resolve_left hn
end Reg

structure Net (n : ℕ) where
  G : Graph (Fin n)
  r : Fin n → ℕ
  inj : Function.Injective r
  lt : ∀ i, ∀ j ∈ G i, r j < r i

namespace Net

variable (N : Net n) (w : Tables n) (x y z : Fin n)

def co (x y : Fin n) : ℝ :=
  if _h : N.r x < N.r y then ∑ i ∈ N.G y, if _hi : i ∈ N.G y then w y i * co x i else 0
  else if _h' : N.r y < N.r x then ∑ i ∈ N.G x, if _hi : i ∈ N.G x then w x i * co i y else 0
  else 1
termination_by N.r x + N.r y
decreasing_by all_goals have := N.lt _ _ _hi; omega

def eff (x y : Fin n) : ℝ :=
  if y = x then 1 else ∑ i ∈ N.G y, if _hi : i ∈ N.G y then w y i * eff x i else 0
termination_by N.r y
decreasing_by exact N.lt _ _ _hi

variable {x y z}
theorem sym (x y : Fin n) : N.co w x y = N.co w y x := by
  conv => lhs; rw [co]
  conv => rhs; rw [co]
  split_ifs with h h' h''
  · omega
  · exact sum_congr rfl fun i hi => congrArg (w y i * ·) (sym x i)
  · exact sum_congr rfl fun i hi => congrArg (w x i * ·) (sym i y)
  · rfl
termination_by N.r x + N.r y
decreasing_by all_goals have := N.lt _ _ hi; omega

@[simp] theorem diag (x : Fin n) : N.co w x x = 1 := by rw [co]; simp
@[simp] theorem self (x : Fin n) : N.eff w x x = 1 := by rw [eff]; simp
theorem later (h : N.r x < N.r y) :
    N.co w x y = ∑ i ∈ N.G y, w y i * N.co w x i := by rw [co, dite_eq_left h]; exact sum_congr rfl fun i hi => dite_eq_left hi

theorem before {x y : Fin n} (h : N.r y < N.r x) : N.eff w x y = 0 := by
  rw [eff, ite_eq_right (fun e => h.ne (congrArg N.r e))]
  exact sum_eq_zero fun i hi => by rw [dite_eq_left hi, before ((N.lt y i hi).trans h), mul_zero]
termination_by N.r y
decreasing_by exact N.lt _ _ hi

theorem coReg (x y : Fin n) : Reg (fun w => N.co w x y) := by
  conv => arg 1; ext w; rw [co]
  split_ifs
  · exact Reg.sum _ _ fun i hi => (Reg.coord y i).mul (coReg x i)
  · exact Reg.sum _ _ fun i hi => (Reg.coord x i).mul (coReg i y)
  · exact Reg.const 1
termination_by N.r x + N.r y
decreasing_by all_goals have := N.lt _ _ hi; omega

theorem effReg (x y : Fin n) : Reg (fun w => N.eff w x y) := by
  conv => arg 1; ext w; rw [eff]
  split_ifs
  · exact Reg.const 1
  · exact Reg.sum _ _ fun i hi => (Reg.coord y i).mul (effReg x i)
termination_by N.r y
decreasing_by exact N.lt _ _ hi
end Net
end

noncomputable section
namespace Net
variable {n : ℕ} (N : Net n) (w : Tables n) {x y z : Fin n}

theorem nextEff (h : y ≠ x) : N.eff w x y = ∑ i ∈ N.G y, w y i * N.eff w x i := by
  rw [eff, ite_eq_right h]
  exact sum_congr rfl fun i hi => dite_eq_left hi

theorem casesRank {P : Prop} (h : x ≠ y)
    (l : N.r x < N.r y → P) (r : N.r y < N.r x → P) : P :=
  (lt_or_gt_of_ne (N.inj.ne h)).elim l r

theorem zeroCo (h : x ≠ y) : N.co (fun _ _ => 0) x y = 0 := by
  apply N.casesRank h <;> intro e
  · simp [N.later _ e]
  · rw [N.sym]; simp [N.later _ e]

theorem cancelSq (h : x ≠ y) {p : Tables n → ℝ} (hp : Reg p)
    (e : ∀ w, (1-N.co w x y*N.co w x y) * p w = 0) : ∀ w, p w = 0 := by
  apply ((Reg.const 1).sub ((N.coReg x y).mul (N.coReg x y))).cancel hp _ e
  intro k
  simpa [N.zeroCo h] using k (fun _ _ => 0)

-- Changing one row leaves every earlier moment fixed. Picking one parent
-- substitutes that parent for the node in correlations with earlier nodes.
def row (z : Fin n) (v : Fin n → ℝ) : Tables n := Function.update w z v

theorem fixedCo (z : Fin n) (v : Fin n → ℝ) (x y : Fin n) (hx : N.r x < N.r z)
    (hy : N.r y < N.r z) : N.co (row w z v) x y = N.co w x y := by
  by_cases h : x = y
  · subst y; simp
  rcases lt_or_gt_of_ne (N.inj.ne h) with e | e
  · rw [N.later _ e,N.later _ e]
    refine sum_congr rfl fun i hi => ?_
    rw [fixedCo z v x i hx ((N.lt y i hi).trans hy)]
    simp [row, show y ≠ z from fun eq => hy.ne (congrArg N.r eq)]
  rw [N.sym _ x y, N.sym w x y, N.later _ e,N.later _ e]
  refine sum_congr rfl fun i hi => ?_
  rw [fixedCo z v y i hy ((N.lt x i hi).trans hx)]
  simp [row, show x ≠ z from fun eq => hx.ne (congrArg N.r eq)]
termination_by N.r x + N.r y
decreasing_by all_goals have := N.lt _ _ hi; omega

theorem fixedEff (z : Fin n) (v : Fin n → ℝ) (x y : Fin n) (hy : N.r y < N.r z) :
    N.eff (row w z v) x y = N.eff w x y := by
  by_cases h : y = x
  · subst y; simp
  rw [N.nextEff _ h, N.nextEff _ h]
  refine sum_congr rfl fun i hi => ?_
  rw [fixedEff z v x i ((N.lt y i hi).trans hy)]
  simp [row, show y ≠ z from fun eq => hy.ne (congrArg N.r eq)]
termination_by N.r y
decreasing_by exact N.lt _ _ hi

abbrev pick (y i : Fin n) := row w y (fun j => if j = i then 1 else 0)
abbrev scale (y : Fin n) (k : ℝ) := row w y (fun j => k * w y j)

theorem rowCo (h : N.r x < N.r y) (v : Fin n → ℝ) :
    N.co (row w y v) x y = ∑ i ∈ N.G y, v i * N.co w x i := by
  rw [N.later _ h]
  exact sum_congr rfl fun i hi => by rw [N.fixedCo _ _ _ _ _ h (N.lt y i hi)]; simp [row]

theorem rowEff (h : y ≠ x) (v : Fin n → ℝ) :
    N.eff (row w y v) x y = ∑ i ∈ N.G y, v i * N.eff w x i := by
  rw [N.nextEff _ h]
  exact sum_congr rfl fun i hi => by rw [N.fixedEff _ _ _ _ _ (N.lt y i hi)]; simp [row]

theorem pickCo (h : N.r x < N.r y) {i : Fin n} (hi : i ∈ N.G y) :
    N.co (pick w y i) x y = N.co w x i := by simp [pick,N.rowCo w h,ite_mul,hi]
theorem pickEff (h : y ≠ x) {i : Fin n} (hi : i ∈ N.G y) :
    N.eff (pick w y i) x y = N.eff w x i := by simp [pick,N.rowEff w h,ite_mul,hi]
theorem scaleCo (h : N.r x < N.r y) (k : ℝ) :
    N.co (scale w y k) x y = k * N.co w x y := by
  rw [scale, N.rowCo w h, N.later w h, mul_sum]; simp only [mul_assoc]
theorem scaleEff (h : y ≠ x) (k : ℝ) :
    N.eff (scale w y k) x y = k * N.eff w x y := by
  rw [scale, N.rowEff w h, N.nextEff w h, mul_sum]; simp only [mul_assoc]

def cut (t : Fin n) : Net n :=
  ⟨under N.G {t}, N.r, N.inj, fun i j h => N.lt i j (mem_sdiff.mp h).1⟩
def mute (t : Fin n) : Tables n := fun i j => if j = t then 0 else w i j

theorem cutCo (t x y : Fin n) : (N.cut t).co w x y = N.co (mute w t) x y := by
  by_cases e : x = y
  · subst y; simp
  rcases lt_or_gt_of_ne (N.inj.ne e) with h | h
  · rw [(N.cut t).later _ (x:=x) (y:=y) h, N.later _ h]
    change ∑ i ∈ N.G y \ {t}, _ = _
    rw [Finset.sdiff_eq_filter]
    simp only [mem_singleton, sum_filter, mute, ite_mul, zero_mul, ite_not]
    exact sum_congr rfl fun i hi => by rw [cutCo t x i]
  rw [(N.cut t).sym _ x y, N.sym _ x y, (N.cut t).later _ (x:=y) (y:=x) h, N.later _ h]
  change ∑ i ∈ N.G x \ {t}, _ = _
  rw [Finset.sdiff_eq_filter]
  simp only [mem_singleton, sum_filter, mute, ite_mul, zero_mul, ite_not]
  exact sum_congr rfl fun i hi => by rw [cutCo t y i]
termination_by N.r x + N.r y
decreasing_by all_goals have := N.lt _ _ hi; omega

theorem muteEff (t y : Fin n) (e : y ≠ t) : N.eff (mute w t) t y = 0 := by
  rw [N.nextEff _ e]
  apply sum_eq_zero
  intro i hi
  by_cases h : i = t
  · simp [mute,h]
  rw [muteEff t i h,mul_zero]
termination_by N.r y
decreasing_by exact N.lt _ _ hi
end Net
end

noncomputable section
namespace Net
variable {n : ℕ} (N : Net n) {x y z i j : Fin n} {Z : Finset (Fin n)}

-- Up Z x i means that a directed path from i to x avoids Z, endpoints included.
inductive Up (Z : Finset (Fin n)) (x : Fin n) : Fin n → Prop
  | root : x ∉ Z → Up Z x x
  | parent {i j : Fin n} : Up Z x i → j ∈ N.G i → j ∉ Z → Up Z x j

theorem upInd {P : Fin n → Prop} (h : N.Up Z x i) (a : x ∉ Z → P x)
    (b : ∀ j, P j → ∀ k ∈ N.G j, k ∉ Z → P k) : P i := by
  induction h with
  | root h => exact a h
  | parent _ h e ih => exact b _ ih _ h e

theorem upOut (h : N.Up Z x i) : i ∉ Z := by cases h <;> assumption

theorem upCase (h : N.Up Z x i) :
    i = x ∨ ∃ p ∈ N.G x, p ∉ Z ∧ N.Up Z p i := by
  induction h with
  | root => exact .inl rfl
  | parent h hp he ih =>
    right
    rcases ih with rfl | ⟨p,hp',ho,u⟩
    · exact ⟨_,hp,he,.root he⟩
    exact ⟨_,hp',ho,.parent u hp he⟩

theorem rankUp (h : N.Up Z x i) : N.r i ≤ N.r x := by
  induction h with
  | root => exact le_rfl
  | parent _ h _ ih => exact (N.lt _ _ h).le.trans ih

def Apart (Z : Finset (Fin n)) (x y : Fin n) :=
  ∀ i, N.Up Z x i → N.Up Z y i → False

theorem apartSym (h : N.Apart Z x y) : N.Apart Z y x := fun i a b => h i b a

theorem apartStep (e : N.r x < N.r y)
    (h : ∀ p ∈ N.G y, p ∉ Z → N.Apart Z x p) : N.Apart Z x y := by
  intro i a b
  rcases N.upCase b with rfl | ⟨p,hp,ho,u⟩
  · exact e.not_ge (N.rankUp a)
  exact h p hp ho i a u

theorem ancInd {P : Fin n → Prop} {S : Finset (Fin n)}
    (a : ∀ i ∈ S, P i) (b : ∀ j, P j → ∀ k ∈ N.G j, P k)
    (hi : i ∈ ancestors N.G S) : P i := by
  unfold ancestors at hi
  generalize Fintype.card (Fin n) = m at hi
  induction m generalizing i with
  | zero => exact a _ hi
  | succ m ih =>
    rw [Function.iterate_succ_apply',addParents] at hi
    rcases mem_union.mp hi with h | h
    · exact ih h
    simp only [mem_filter] at h
    obtain ⟨j,hj,h⟩ := h.2
    exact b j (ih hj) _ h

theorem dir {P : Fin n → Prop} (hx : P x) (hy : ¬P y)
    (step : ∀ i j, i ∉ Z → j ∉ Z → moralAdj N.G (ancestors N.G ({x} ∪ {y} ∪ Z)) i j →
        P i → P j) : DSepDir N.G {x} {y} Z := by
  unfold DSepDir
  dsimp only
  apply disjoint_left.mpr
  intro i h h'
  have e := mem_singleton.mp (mem_sdiff.mp h').1
  have reach : ∀ (m : ℕ) k, k ∈ (addNeighbours N.G (ancestors N.G ({x} ∪ {y} ∪ Z)) Z)^[m]
      ({x} \ Z) → k ∉ Z ∧ P k := by
    intro m
    induction m with
    | zero =>
      intro k hk
      exact ⟨(mem_sdiff.mp hk).2, (mem_singleton.mp (mem_sdiff.mp hk).1).symm ▸ hx⟩
    | succ m ih =>
      intro k hk
      rw [Function.iterate_succ_apply',addNeighbours] at hk
      rcases mem_union.mp hk with h | h
      · exact ih _ h
      simp only [mem_filter] at h
      obtain ⟨ho,j,hj,ha⟩ := h.2
      exact ⟨ho,step _ _ (ih j hj).1 ho ha (ih j hj).2⟩
  exact hy (e ▸ (reach _ i h).2)

-- Color the ancestral moral graph by membership in Up Z x. The hypotheses
-- ensure that every moral edge avoiding Z preserves this color.
theorem separate (hx : x ∉ Z) (hy : y ∉ Z) (h : N.Apart Z x y)
    (free : ∀ z ∈ Z, ∀ i, N.Up Z x i → N.Up ∅ z i → False) :
    DSep N.G {x} {y} Z := by
  let A := ancestors N.G ({x} ∪ {y} ∪ Z)
  let P := N.Up Z x
  let Q := fun i => N.Up Z y i ∨ ∃ z ∈ Z, N.Up ∅ z i
  have dis : ∀ i, P i → Q i → False := by
    rintro i a (b | ⟨z,hz,b⟩)
    · exact h _ a b
    exact free _ hz _ a b
  have part : ∀ i ∈ A, P i ∨ Q i := by
    intro i hi
    refine N.ancInd (P:=fun i => P i ∨ Q i) ?_ ?_ hi
    · intro j hj
      simp only [mem_union,mem_singleton] at hj
      rcases hj with (rfl|rfl)|hz
      · exact .inl (.root hx)
      · exact .inr (.inl (.root hy))
      exact .inr (.inr ⟨_,hz,.root (notMem_empty _)⟩)
    intro j hj k hk
    by_cases e : k ∈ Z
    · exact .inr (.inr ⟨_,e,.root (notMem_empty _)⟩)
    rcases hj with a | b | ⟨z,hz,u⟩
    · exact .inl (.parent a hk e)
    · exact .inr (.inl (.parent b hk e))
    exact .inr (.inr ⟨z,hz,.parent u hk (notMem_empty _)⟩)
  have edge : ∀ i ∈ A, ∀ j ∈ N.G i, j ∉ Z → (P i ↔ P j) := by
    intro i hi j hj ho
    refine ⟨fun a => .parent a hj ho, fun a => ?_⟩
    rcases part i hi with b | b | ⟨z,hz,u⟩
    · exact b
    · exact (dis j a (.inl (.parent b hj ho))).elim
    exact (dis j a (.inr ⟨z,hz,.parent u hj (notMem_empty _)⟩)).elim
  have same : ∀ i j, i ∉ Z → j ∉ Z → moralAdj N.G A i j → (P i ↔ P j) := by
    rintro i j hi hj ⟨a,b,hij|hji|⟨c,hc,hic,hjc⟩⟩
    · exact edge _ a _ hij hj
    · exact (edge _ b _ hji hi).symm
    exact (edge _ hc _ hic hi).symm.trans (edge _ hc _ hjc hj)
  have px : P x := .root hx
  have py : ¬ P y := fun a => h y a (.root hy)
  refine ⟨N.dir (P:=P) px py (fun i j a b e => (same i j a b e).mp),
    N.dir (P:=fun i => ¬P i) py (not_not.mpr px) ?_⟩
  intro i j a b e
  rw [union_comm ({y} : Finset _) {x}] at e
  exact (not_congr (same i j a b e)).mp

theorem apartZero (x y : Fin n) (h : ∀ w, N.co w x y = 0) : N.Apart Z x y := by
  rcases lt_trichotomy (N.r x) (N.r y) with e|e|e
  · apply N.apartStep e
    intro p hp _
    apply apartZero x p
    intro w
    rw [← N.pickCo w e hp, h]
  · have := h 0
    rw [N.inj e,N.diag] at this
    exact (one_ne_zero this).elim
  apply N.apartSym
  apply N.apartStep e
  intro p hp _
  apply apartZero y p
  intro w
  rw [← N.pickCo w e hp,N.sym _ y x,h]
termination_by N.r x + N.r y
decreasing_by all_goals have := N.lt _ _ hp; omega

theorem sepZero (h : ∀ w, N.co w x y = 0) : DSep N.G {x} {y} ∅ :=
  N.separate (notMem_empty _) (notMem_empty _) (N.apartZero _ _ h) (by simp)

def Clear (z x : Fin n) := ∀ i, N.Up {z} x i → N.Up ∅ z i → False

theorem clearZero (h : ∀ w, N.co w x z = 0) : N.Clear z x := by
  intro i a b
  apply N.apartZero x z h i _ b
  exact N.upInd a (fun _ => .root (notMem_empty _)) fun _ u _ hp _ => .parent u hp (notMem_empty _)

def Good (z x y : Fin n) :=
  N.Apart {z} x y ∧ (N.Clear z x ∨ N.Clear z y)

theorem swapGood (h : N.Good z x y) : N.Good z y x := ⟨N.apartSym h.1,h.2.symm⟩

theorem goodStep (e : N.r x < N.r y) (a : N.r z < N.r y)
    (h : ∀ p ∈ N.G y, p ≠ z → N.Good z x p) : N.Good z x y := by
  refine ⟨N.apartStep e (fun p hp ho => (h p hp (by simpa using ho)).1), ?_⟩
  by_cases b : N.Clear z x
  · exact .inl b
  right
  intro i u v
  rcases N.upCase u with rfl|⟨p,hp,ho,w⟩
  · exact a.not_ge (N.rankUp v)
  exact ((h _ hp (by simpa using ho)).2.resolve_left b) i w v

-- For one conditioning variable z, peel off the latest endpoint. If z
-- itself is latest, zeroing its row first gives unconditional separation.
-- The original product identity then separates one endpoint from z.
theorem goodCI (z x y : Fin n) (hx : x ≠ z) (hy : y ≠ z)
    (h : ∀ w, N.co w x y = N.co w x z * N.co w y z) : N.Good z x y := by
  have he : x ≠ y := by
    rintro rfl
    have := h (fun _ _ => 0)
    simp [N.zeroCo hx] at this
  have ex := N.inj.ne hx
  have ey := N.inj.ne hy
  have ee := N.inj.ne he
  by_cases a : N.r x < N.r z ∧ N.r y < N.r z
  · have k : ∀ w, N.co w x y = 0 := by
      intro w
      have e := h (scale w z 0)
      rw [N.scaleCo w a.1,N.fixedCo w z _ x y a.1 a.2,zero_mul,zero_mul] at e
      exact e
    refine ⟨N.apartZero _ _ k, ?_⟩
    exact ((N.coReg x z).split (N.coReg y z) (fun w => (h w).symm.trans (k w))).imp
      (fun e => N.clearZero e) (fun e => N.clearZero e)
  rcases lt_or_gt_of_ne ee with l|l
  · have m : N.r z < N.r y := by omega
    apply N.goodStep l m
    intro p hp ho
    apply goodCI z x p hx ho
    intro w
    have k := h (pick w y p)
    rw [N.pickCo w l hp, N.fixedCo w y _ x z l m, N.sym _ y z,N.pickCo w m hp,N.sym w z p] at k
    exact k
  have m : N.r z < N.r x := by omega
  apply N.swapGood
  apply N.goodStep l m
  intro p hp ho
  apply goodCI z y p hy ho
  intro w
  have k := h (pick w x p)
  rw [N.sym _ x y, N.pickCo w l hp, N.fixedCo w x _ y z l m, N.sym _ x z,
    N.pickCo w m hp,N.sym w z p,mul_comm] at k
  exact k
termination_by N.r x + N.r y
decreasing_by all_goals have := N.lt _ _ hp; omega

theorem sepCI (hx : x ≠ z) (hy : y ≠ z)
    (h : ∀ w, N.co w x y = N.co w x z * N.co w y z) : DSep N.G {x} {y} {z} := by
  obtain ⟨a,b|b⟩ := N.goodCI z x y hx hy h
  · exact N.separate (by simpa) (by simpa) a (by simpa [Clear] using b)
  exact (N.separate (by simpa) (by simpa) (N.apartSym a) (by simpa [Clear] using b)).symm

theorem noAnc (h : ∀ w, N.eff w x y = 0) : x ∉ ancestors N.G {y} := by
  intro a
  have b : ∀ w, N.eff w x x = 0 := by
    refine N.ancInd (P:=fun j => ∀ w, N.eff w x j = 0) (by simpa) ?_ a
    intro j hj i hi w
    by_cases e : j = x
    · subst j; simpa using hj w
    rw [← N.pickEff w e hi,hj]
  simpa using b 0

end Net
end

noncomputable section

-- The cleared identity, with correlations AB, TA, TB, TY, AY and causal mean D.
def Law (u v b s r d : ℝ) :=
  (s-d)*(1-u*u)*(1-v*v) = u*(b-u*v)*(r-v*s)

theorem lawT {u v b s r : ℝ} (h : Law u v b s r 0)
    (k : Law u (2*v) (2*b) (2*s) r 0) : s*(v*(v-u*b)) = 0 := by
  unfold Law at *
  linarith only [h,k]

theorem lawB {u v b d : ℝ} (h : Law u v b b u d)
    (k : Law (2*u) v (2*b) (2*b) (2*u) (2*d)) : (1-v*v)*(b-d) = 0 := by
  unfold Law at *
  linarith only [h,k]

theorem lawA {u v b d : ℝ} (h : Law u v b v 1 d) :
    (1-v*v)*(v-d+u*u*d-u*b) = 0 := by
  unfold Law at *
  linarith only [h]

theorem lawOrd {u v b s r d : ℝ} (h : Law u v b s r d) (e : v = u*b) :
    (1-u*u)*(s-d-v*(r-v*d)) = 0 := by
  subst v
  unfold Law at *
  linarith only [h]

namespace Net
variable {n : ℕ} (N : Net n) {t a b y x : Fin n}

-- With every coefficient set to 2, each off-diagonal correlation polynomial
-- either vanishes identically or takes a value at least 2.
def big : Tables n := fun _ _ => 2

theorem sizeStep (e : N.r x < N.r y)
    (ih : ∀ p ∈ N.G y, (∀ w, N.co w x p = 0) ∨ 1 ≤ N.co big x p) :
    (∀ w, N.co w x y = 0) ∨ 2 ≤ N.co big x y := by
  by_cases h : ∀ p ∈ N.G y, ∀ w, N.co w x p = 0
  · exact .inl fun w => by rw [N.later w e]; exact sum_eq_zero fun i hi => by rw [h i hi w,mul_zero]
  push Not at h
  obtain ⟨p,hp,w,hw⟩ := h
  right
  rw [N.later big e]
  apply le_trans _ (Finset.single_le_sum (f:=fun i => big y i * N.co big x i) _ hp)
  · change (2:ℝ) ≤ 2 * _
    linarith [(ih p hp).resolve_left (fun k => hw (k w))]
  intro i hi
  change (0:ℝ) ≤ 2 * _
  rcases ih i hi with k | k
  · rw [k big,mul_zero]
  linarith

theorem sizeCo (x y : Fin n) : (∀ w, N.co w x y = 0) ∨ 1 ≤ N.co big x y := by
  rcases lt_trichotomy (N.r x) (N.r y) with h|h|h
  · exact (N.sizeStep h fun i hi => sizeCo x i).imp_right (fun k => by linarith)
  · right; rw [N.inj h,N.diag]
  simp only [N.sym _ x y]
  exact (N.sizeStep h fun i hi => sizeCo y i).imp_right (fun k => by linarith)
termination_by N.r x + N.r y
decreasing_by all_goals have := N.lt _ _ hi; omega

theorem large (h : x ≠ y) : (∀ w, N.co w x y = 0) ∨ 2 ≤ N.co big x y := by
  apply N.casesRank h <;> intro e
  · exact N.sizeStep e fun i _ => N.sizeCo x i
  simp only [N.sym _ x y]
  exact N.sizeStep e fun i _ => N.sizeCo y i

theorem nonnegBig (x y : Fin n) : 0 ≤ N.co big x y := by
  rcases N.sizeCo x y with k|k
  · exact (k big).ge
  exact zero_le_one.trans k

def Fits (t a b y : Fin n) :=
  ∀ w, Law (N.co w a b) (N.co w t a) (N.co w t b) (N.co w t y) (N.co w a y) (N.eff w t y)

def Bias (t y : Fin n) := ¬ ∀ w, N.co w t y - N.eff w t y = 0

def Adjust (t a b : Fin n) :=
  (∀ w, N.co w t a = N.co w a b * N.co w t b) ∧ (∀ w, N.eff w t a = 0)

-- Compare the identity at two scales of the incoming edges of T.
-- The evaluation at big rules out a vanishing TA factor when there is bias.
theorem lastT (hab : a ≠ b) (at' : N.r a < N.r t) (bt : N.r b < N.r t)
    (yt : N.r y < N.r t) (h : N.Fits t a b y) (bias : N.Bias t y) :
    N.Adjust t a b := by
  have hs : ¬ ∀ w, N.co w t y = 0 := fun k => bias fun w => by rw [k w,N.before w yt,sub_zero]
  have h0 := fun w => h w
  simp only [N.before _ yt] at h0
  have hv : ¬ ∀ w, N.co w t a = 0 := by
    intro v
    have e := h0 big
    unfold Law at e
    rw [v big] at e
    have ps := (N.sizeCo t y).resolve_left hs
    rcases N.large hab with z|z
    · rw [z big] at e; linarith
    have hn : 1 - N.co big a b * N.co big a b < 0 := by nlinarith
    have hh := mul_neg_of_pos_of_neg (zero_lt_one.trans_le ps) hn
    have hp := mul_nonneg (mul_nonneg (N.nonnegBig a b) (N.nonnegBig t b)) (N.nonnegBig a y)
    linarith only [hh,hp,e]
  refine ⟨?_,fun w => N.before w at'⟩
  have p := (N.coReg t a).sub ((N.coReg a b).mul (N.coReg t b))
  apply fun w => sub_eq_zero.mp (show N.co w t a - N.co w a b * N.co w t b = 0 from ?_)
  refine (N.coReg t a).cancel p hv ((N.coReg t y).cancel ((N.coReg t a).mul p) hs ?_) w
  intro u
  apply lawT (h0 u)
  have k := h0 (scale u t 2)
  rw [N.sym _ t a,N.sym _ t b,N.sym _ t y,N.scaleCo _ at',N.scaleCo _ bt,N.scaleCo _ yt,
      N.fixedCo u t _ a b at' bt,N.fixedCo u t _ a y at' yt,N.sym u a t,N.sym u b t,N.sym u y t] at k
  exact k

theorem lastA (hta : t ≠ a) (ta : N.r t < N.r a) (ba : N.r b < N.r a)
    (h : N.Fits t a b a) (bias : N.Bias t a) : N.Adjust t a b := by
  have v := N.coReg t a
  have u := N.coReg a b
  have d := N.effReg t a
  have e := N.cancelSq hta (((v.sub d).add ((u.mul u).mul d)).sub (u.mul (N.coReg t b)))
    (fun w => lawA (by simpa only [N.diag] using h w))
  have hu : ¬ ∀ w, N.co w a b = 0 := by
    intro k
    apply bias
    intro w
    simpa [k w] using e w
  have hd : ∀ w, N.eff w t a = 0 := by
    apply u.cancel d hu
    apply u.cancel (u.mul d) hu
    intro w
    have k := e (scale w a 2)
    rw [N.sym _ a b,N.scaleCo _ ta,N.scaleCo _ ba,N.scaleEff _ hta.symm,
      N.fixedCo w a _ t b ta ba,N.sym w b a] at k
    linarith only [k,e w]
  exact ⟨fun w => sub_eq_zero.mp (by simpa [hd w] using e w),hd⟩

theorem lastB (hta : t ≠ a) (htb : t ≠ b) (tb : N.r t < N.r b) (ab : N.r a < N.r b)
    (h : N.Fits t a b b) (bias : N.Bias t b) : False := by
  apply bias
  apply N.cancelSq hta ((N.coReg t b).sub (N.effReg t b))
  intro w
  apply lawB (h w)
  have k := h (scale w b 2)
  rw [N.scaleCo _ ab,N.scaleCo _ tb,N.scaleEff _ htb.symm,N.fixedCo w b _ t a tb ab] at k
  exact k

-- When Y is latest, both sides are linear in its incoming weights.
-- A nonzero discrepancy must persist at some parent.
theorem earlierY (t a b y : Fin n) (ty : N.r t < N.r y) (ay : N.r a < N.r y)
    (by' : N.r b < N.r y) (h : N.Fits t a b y) (bias : N.Bias t y) :
    ∃ p ∈ N.G y, N.Fits t a b p ∧ N.Bias t p := by
  have ne : y ≠ t := fun e => ty.ne (congrArg N.r e.symm)
  have ex : ∃ p ∈ N.G y, N.Bias t p := by
    by_contra! k
    apply bias
    intro w
    rw [N.later w ty,N.nextEff w ne]
    apply sub_eq_zero.mpr
    apply sum_congr rfl
    intro i hi
    have e : ¬ ¬ ∀ w, N.co w t i - N.eff w t i = 0 := k i hi
    rw [sub_eq_zero.mp (not_not.mp e w)]
  obtain ⟨p,hp,e⟩ := ex
  refine ⟨p,hp,?_,e⟩
  intro w
  have k := h (pick w y p)
  rw [N.pickCo _ ty hp,N.pickCo _ ay hp,N.pickEff _ ne hp,N.fixedCo w y _ a b ay by',
    N.fixedCo w y _ t a ty ay,N.fixedCo w y _ t b ty by'] at k
  exact k

-- Recurse on Y until T, A or B is latest. In this recursion Y may
-- coincide with one of the other roles, so the equalities are handled here.
theorem adjust (hta : t ≠ a) (htb : t ≠ b) (hab : a ≠ b) (y : Fin n)
    (h : N.Fits t a b y) (bias : N.Bias t y) : N.Adjust t a b := by
  have nt := N.inj.ne hta
  have nb := N.inj.ne htb
  have na := N.inj.ne hab
  by_cases last : N.r t < N.r y ∧ N.r a < N.r y ∧ N.r b < N.r y
  · obtain ⟨p,hp,f,g⟩ := N.earlierY _ _ _ _ last.1 last.2.1 last.2.2 h bias
    exact adjust hta htb hab p f g
  by_cases L : N.r a < N.r t ∧ N.r b < N.r t
  · by_cases e : y = t
    · subst y; exact (bias (by simp)).elim
    have := N.inj.ne e
    exact N.lastT hab L.1 L.2 (by omega) h bias
  by_cases M : N.r t < N.r a ∧ N.r b < N.r a
  · by_cases e : y = a
    · subst y; exact N.lastA hta M.1 M.2 h bias
    have := N.inj.ne e
    have ya : N.r y < N.r a := by omega
    exfalso
    apply bias
    intro w
    have k := h (scale w a 0)
    rw [N.sym _ a b,N.scaleCo _ M.2,N.scaleCo _ M.1,N.fixedCo w a _ t y M.1 ya,
      N.fixedEff w a _ t y ya] at k
    simpa [Law] using k
  have tb : N.r t < N.r b := by omega
  have ab : N.r a < N.r b := by omega
  by_cases e : y = b
  · subst y; exact (N.lastB hta htb tb ab h bias).elim
  have := N.inj.ne e
  have yb : N.r y < N.r b := by omega
  exfalso
  apply bias
  apply N.cancelSq hta ((N.coReg t y).sub (N.effReg t y))
  intro w
  have k := h (scale w b 0)
  rw [N.scaleCo _ ab,N.fixedCo w b _ t y tb yb,N.fixedCo w b _ t a tb ab,
      N.fixedEff w b _ t y yb] at k
  simpa [Law,mul_comm] using k
termination_by N.r y
decreasing_by exact N.lt _ _ hp
end Net
end

noncomputable section
namespace Net
variable {n : ℕ} (N : Net n) {t a b y : Fin n}

theorem criterion (hta : t ≠ a) (htb : t ≠ b) (hty : t ≠ y) (hab : a ≠ b)
    (hay : a ≠ y) (h : N.Fits t a b y) :
    (DSep (under N.G {t}) {t} {y} ∅ ∧
      (DSep N.G {a} {y} {t} ∨ DSep N.G {a} {b} ∅ ∨ DSep N.G {t} {b} {a})) ∨
    (DSep N.G {t} {a} {b} ∧ t ∉ ancestors N.G {a} ∧ DSep (under N.G {t}) {t} {y} {a}) := by
  by_cases k : N.Bias t y
  · right
    obtain ⟨e,d⟩ := N.adjust hta htb hab y h k
    refine ⟨N.sepCI htb hab (fun w => (e w).trans (mul_comm _ _)),N.noAnc d,?_⟩
    have v := N.coReg t a
    have m := N.effReg t y
    have u := N.cancelSq hab (((N.coReg t y).sub m).sub (v.mul ((N.coReg a y).sub (v.mul m))))
        (fun w => lawOrd (h w) (e w))
    apply (N.cut t).sepCI hta hay.symm
    intro w
    rw [(N.cut t).sym w y a,N.cutCo,N.cutCo,N.cutCo]
    exact sub_eq_zero.mp (by simpa [N.muteEff w t y hty.symm] using u (mute w t))
  left
  have z := not_not.mp (show ¬ ¬ ∀ w, N.co w t y - N.eff w t y = 0 from k)
  constructor
  · apply (N.cut t).sepZero
    intro w
    rw [N.cutCo]
    simpa [N.muteEff w t y hty.symm] using z (mute w t)
  have u := N.coReg a b
  have v := N.coReg t a
  have p := (N.coReg t b).sub (u.mul v)
  have q := (N.coReg a y).sub (v.mul (N.coReg t y))
  have j := (u.mul p).split q (fun w => (h w).symm.trans (by rw [z w,zero_mul,zero_mul]))
  rcases j with j | j
  · right
    rcases u.split p j with l | l
    · exact .inl (N.sepZero l)
    right
    apply N.sepCI hta hab.symm
    intro w
    rw [N.sym w b a,mul_comm]
    exact sub_eq_zero.mp (l w)
  left
  apply N.sepCI hta.symm hty.symm
  intro w
  rw [N.sym w a t,N.sym w y t]
  exact sub_eq_zero.mp (j w)

end Net
end

noncomputable section
variable {n : ℕ}

abbrev Bits (n : ℕ) := Fin n → Fin 2
def signB (x : Fin 2) : ℝ := if x = 0 then 1 else -1

@[simp] theorem plusB : signB 0 = 1 := by simp [signB]
@[simp] theorem minusB : signB 1 = -1 := by simp [signB]
@[simp] theorem sqB (x : Fin 2) : signB x * signB x = 1 := by
  unfold signB; split <;> simp
@[simp] theorem absB (x : Fin 2) : |signB x| = 1 := by
  unfold signB; split <;> simp

namespace Net
variable (N : Net n) (w : Tables n)

def avg (i : Fin n) (x : Bits n) : ℝ := ∑ j ∈ N.G i, w i j * signB (x j)

def Small := ∀ i, ∑ j ∈ N.G i, |w i j| < 1

theorem avgLocal (i : Fin n) (x y : Bits n) (h : ∀ j ∈ N.G i, x j = y j) :
    N.avg w i x = N.avg w i y :=
  sum_congr rfl fun j hj => by rw [h j hj]

-- Each bit has conditional mean avg under the encoding signB.
def model (hw : N.Small w) : Model N.G (fun _ => Fin 2) where
  cpt i x v := (1 + signB v * N.avg w i x) / 2
  local_ i x y h := by rw [N.avgLocal w i x y h]
  pos i x v := by
    have b : |signB v * N.avg w i x| < 1 := by
      rw [abs_mul,absB,one_mul,avg]
      apply (Finset.abs_sum_le_sum_abs _ _).trans_lt
      simpa only [abs_mul,absB,mul_one] using hw i
    linarith [(abs_lt.mp b).1]
  norm i x := by rw [Fin.sum_univ_two]; simp only [plusB,minusB]; ring

theorem ac : Acyclic N.G := ⟨N.r,N.lt⟩

variable (hw : N.Small w)

-- Eliminate variables in decreasing rank. At i the weighted residual sums to zero.
theorem residualAux (i : Fin n) (f : Bits n → ℝ)
    (lo : ∀ (x : Bits n) m, N.r i ≤ N.r m → ∀ v, f (Function.update x m v) = f x)
    (U : Finset (Fin n)) (hi : i ∈ U) :
    ∑ x ∈ off U (0 : Bits n), (∏ j ∈ U, (N.model w hw).cpt j x (x j)) *
        (f x * (signB (x i) - N.avg w i x)) = 0 := by
  let M := N.model w hw
  induction U using Finset.strongInduction with
  | H U ih =>
    obtain ⟨m,hm,hmax⟩ := U.exists_max_image N.r ⟨i,hi⟩
    have er : m ∉ U.erase m := notMem_erase _ _
    have ep : ∀ j ∈ U, ∀ k ∈ N.G j, k ≠ m := by
      intro j hj k hk e
      subst k
      exact (N.lt j m hk).not_ge (hmax j hj)
    have hp (x : Bits n) (v : Fin 2) :
        (∏ j ∈ insert m (U.erase m), M.cpt j (Function.update x m v) (Function.update x m v j)) =
        M.cpt m x v * ∏ j ∈ U.erase m, M.cpt j x (x j) := by
      rw [prod_insert er,Function.update_self]
      congr 1
      · exact congrFun (M.local_ m _ _ fun k hk => Function.update_of_ne (ep m hm k hk) _ _) v
      refine prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (ne_of_mem_erase hj)]
      exact congrFun (M.local_ j _ _ fun k hk =>
        Function.update_of_ne (ep j (mem_of_mem_erase hj) k hk) _ _) _
    dsimp only [M] at hp
    have ha (x : Bits n) (v : Fin 2) : N.avg w i (Function.update x m v) = N.avg w i x :=
      N.avgLocal w i _ _ fun k hk => Function.update_of_ne (ep i hi k hk) _ _
    rw [← insert_erase hm, sum_off_insert er]
    by_cases e : i = m
    · subst i
      apply sum_eq_zero
      intro x _
      simp only [hp,lo x m le_rfl,ha,Function.update_self, Fin.sum_univ_two]
      simp only [model,plusB,minusB]
      ring
    rw [← ih (U.erase m) (erase_ssubset hm) (mem_erase.mpr ⟨e,hi⟩)]
    refine sum_congr rfl fun x _ => ?_
    simp only [hp,lo x m (hmax i hi),ha,Function.update_of_ne e, mul_assoc, ← sum_mul]
    rw [(N.model w hw).norm m x, one_mul]

theorem residual (i : Fin n) (f : Bits n → ℝ)
    (lo : ∀ (x : Bits n) m, N.r i ≤ N.r m → ∀ v, f (Function.update x m v) = f x)
    (X : Finset (Fin n)) (hi : i ∉ X) :
    let P := (N.model w hw).doJoint X (0 : Bits n)
    ∑ x, P x * (f x * signB (x i)) =
      ∑ j ∈ N.G i, w i j * ∑ x, P x * (f x * signB (x j)) := by
  let P := (N.model w hw).doJoint X (0 : Bits n)
  have k : ∑ x, P x * (f x * (signB (x i)-N.avg w i x)) = 0 := by
    rw [← N.residualAux w hw i f lo (univ \ X) (by simp [hi])]
    simp only [P,Model.doJoint,off,sum_filter,mem_sdiff,mem_univ,true_and,not_not,ite_mul,zero_mul]
  simp only [mul_sub,sum_sub_distrib] at k
  dsimp only
  rw [sub_eq_zero.mp k]
  simp only [avg,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => sum_congr rfl fun x _ => ?_
  ring

theorem total : ∑ x, (N.model w hw).joint x = 1 := by
  simpa only [Model.doJoint_empty] using (N.model w hw).sum_doJoint N.ac ∅ 0

theorem momentStep {i j : Fin n} (h : N.r i < N.r j) :
    ∑ x, (N.model w hw).joint x * (signB (x i) * signB (x j)) =
      ∑ p ∈ N.G j, w j p * ∑ x, (N.model w hw).joint x * (signB (x i) * signB (x p)) := by
  have k := N.residual w hw j (fun x => signB (x i)) (by
    intro x m hm v
    rw [Function.update_of_ne (show i ≠ m by intro e; subst m; omega)]) ∅ (notMem_empty _)
  simpa only [Model.doJoint_empty] using k

theorem moment (i j : Fin n) : ∑ x, (N.model w hw).joint x * (signB (x i) * signB (x j)) =
    N.co w i j := by
  rcases lt_trichotomy (N.r i) (N.r j) with h|h|h
  · rw [N.momentStep w hw h, N.later w h]
    exact sum_congr rfl fun p hp => by rw [moment i p]
  · simp only [N.inj h,sqB,mul_one,N.diag,N.total w hw]
  conv => lhs; arg 2; ext x; rw [mul_comm (signB (x i)) (signB (x j))]
  rw [N.momentStep w hw h,N.sym _ i j,N.later w h]
  exact sum_congr rfl fun p hp => by rw [moment j p]
termination_by N.r i + N.r j
decreasing_by all_goals have := N.lt _ _ hp; omega

theorem doMoment (t y : Fin n) :
    ∑ x, (N.model w hw).doJoint {t} 0 x * signB (x y) = N.eff w t y := by
  by_cases e : y = t
  · subst y
    rw [N.self, ← (N.model w hw).sum_doJoint N.ac {t} (0 : Bits n)]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : x t = 0
    · simp [h]
    simp [Model.doJoint,h]
  have k := N.residual w hw y (fun _ => 1) (fun _ _ _ _ => rfl) {t} (by simpa)
  simp only [one_mul] at k
  rw [k,N.nextEff w e]
  exact sum_congr rfl fun p hp => by rw [doMoment t p]
termination_by N.r y
decreasing_by exact N.lt _ _ hp

end Net
end

noncomputable section
variable {n : ℕ}

def invertB (v : Fin 2) : Fin 2 := if v = 0 then 1 else 0
@[simp] theorem invert_twice (v : Fin 2) : invertB (invertB v) = v := by
  have : v = 0 ∨ v = 1 := by omega
  rcases this with rfl|rfl <;> decide
@[simp] theorem invert_sign (v : Fin 2) : signB (invertB v) = -signB v := by
  have : v = 0 ∨ v = 1 := by omega
  rcases this with rfl|rfl <;> simp [invertB]

def reverseB (x : Bits n) : Bits n := fun i => invertB (x i)

theorem matchB (x y : Fin 2) : (if x = y then (2:ℝ) else 0) = 1 + signB x * signB y := by
  have hx : x = 0 ∨ x = 1 := by omega
  have hy : y = 0 ∨ y = 1 := by omega
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> norm_num

namespace Net
variable (N : Net n) (w : Tables n) (hw : N.Small w)

theorem reverseProb (x : Bits n) :
    (N.model w hw).joint (reverseB x) = (N.model w hw).joint x := by
  apply prod_congr rfl
  intro i _
  simp only [model,reverseB,avg,invert_sign,mul_neg,sum_neg_distrib,neg_mul,neg_neg]

theorem oddZero (f : Bits n → ℝ) (h : ∀ x, f (reverseB x) = - f x) :
    ∑ x, (N.model w hw).joint x * f x = 0 := by
  have k : ∑ x, (N.model w hw).joint x * f x = - ∑ x, (N.model w hw).joint x * f x := by
    rw [← sum_neg_distrib]
    apply sum_nbij' reverseB reverseB
    · simp
    · simp
    · intro x _; funext i; simp [reverseB]
    · intro x _; funext i; simp [reverseB]
    intro x _
    rw [N.reverseProb w hw,h,mul_neg,neg_neg]
  linarith

theorem meanZero (i : Fin n) : ∑ x, (N.model w hw).joint x * signB (x i) = 0 :=
  N.oddZero w hw (fun x => signB (x i)) (by simp [reverseB])

theorem tripleZero (i j k : Fin n) :
    ∑ x, (N.model w hw).joint x * (signB (x i) * signB (x j) * signB (x k)) = 0 :=
  N.oddZero w hw (fun x => signB (x i)*signB (x j)*signB (x k)) (by simp [reverseB])

theorem mOne (P : Bits n → ℝ) (x : Bits n) (i : Fin n) :
    2 * marg P {i} x = (∑ z, P z) + signB (x i) * ∑ z, P z * signB (z i) := by
  rw [marg, sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  simp only [mem_singleton,forall_eq]
  have k := congrArg (· * P z) (matchB (z i) (x i))
  simp only [ite_mul,zero_mul] at k
  split_ifs at * <;> linarith only [k]

theorem effectB (t y : Fin n) :
    (N.model w hw).effect t y 0 = (1 + N.eff w t y) / 2 := by
  have k := mOne ((N.model w hw).doJoint {t} 0) 0 y
  rw [(N.model w hw).sum_doJoint N.ac, N.doMoment w hw,Pi.zero_apply,plusB] at k
  unfold Model.effect
  linarith

theorem condOne (i : Fin n) (x : Bits n) :
    cond (N.model w hw).joint {i} ∅ x = 1/2 := by
  have k := mOne (N.model w hw).joint x i
  rw [N.total w hw,N.meanZero w hw] at k
  rw [cond,marg_empty,N.total w hw,union_empty,div_one]
  linarith

theorem mPair (i j : Fin n) (x : Bits n) :
    4 * marg (N.model w hw).joint {i,j} x =
      1 + signB (x i)*signB (x j)*N.co w i j := by
  let P := (N.model w hw).joint
  let a := signB (x i)
  let b := signB (x j)
  calc
    _ = (∑ z, P z) + a * (∑ z, P z * signB (z i)) + b * (∑ z, P z * signB (z j)) +
        a*b * ∑ z, P z * (signB (z i)*signB (z j)) := by
      simp only [marg,sum_filter, Finset.mem_insert,mem_singleton,forall_eq_or_imp,forall_eq,
        mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun z _ => ?_
      have k := congrArg (· * P z) (congrArg₂ (· * ·) (matchB (z i) (x i)) (matchB (z j) (x j)))
      dsimp only [a,b,P] at *
      by_cases ha : z i = x i <;> by_cases hb : z j = x j <;>
        simp only [ha,hb,ite_true,ite_false,and_true,and_false] at k ⊢ <;> linarith only [k]
    _ = _ := by simp only [P,N.total w hw,N.meanZero w hw,N.moment w hw,mul_zero,add_zero]; rfl

theorem mTriple (i j k : Fin n) (x : Bits n) :
    8 * marg (N.model w hw).joint {i,j,k} x =
      1 + signB (x i)*signB (x j)*N.co w i j +
      signB (x i)*signB (x k)*N.co w i k + signB (x j)*signB (x k)*N.co w j k := by
  let P := (N.model w hw).joint
  let a := signB (x i)
  let b := signB (x j)
  let c := signB (x k)
  calc
    _ = (∑ z, P z) + a * (∑ z, P z * signB (z i)) + b * (∑ z, P z * signB (z j)) +
        c * (∑ z, P z * signB (z k)) +
        a*b * (∑ z, P z * (signB (z i)*signB (z j))) +
        a*c * (∑ z, P z * (signB (z i)*signB (z k))) +
        b*c * (∑ z, P z * (signB (z j)*signB (z k))) +
        a*b*c * ∑ z, P z * (signB (z i)*signB (z j)*signB (z k)) := by
      simp only [marg,sum_filter, Finset.mem_insert,mem_singleton,forall_eq_or_imp,forall_eq,
        mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun z _ => ?_
      have e := congrArg (· * P z) (congrArg₂ (· * ·)
        (congrArg₂ (· * ·) (matchB (z i) (x i)) (matchB (z j) (x j))) (matchB (z k) (x k)))
      dsimp only [a,b,c,P] at *
      by_cases ha : z i = x i <;> by_cases hb : z j = x j <;> by_cases hc : z k = x k <;>
        simp only [ha,hb,hc,ite_true,ite_false,and_true,and_false] at e ⊢ <;>
        linarith only [e]
    _ = _ := by
      simp only [P,N.total w hw,N.meanZero w hw,N.moment w hw,N.tripleZero w hw,mul_zero,add_zero]
      rfl

end Net
end

noncomputable section

theorem scaleConditional {a b c u v r p : ℝ}
    (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1)
    (h : 2*p*(1+b*c*u) = 1+a*b*v+a*c*r+b*c*u) :
    (1-u*u)*p = (1-u*u+a*(b*(v-u*r)+c*(r-u*v)))/2 := by
  have k := congrArg (· * (1-b*c*u)) h
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> linarith only [k]

theorem sign_cases (v : Fin 2) : signB v = 1 ∨ signB v = -1 := by
  unfold signB; split <;> simp

-- After clearing both conditional denominators, sum first over the
-- four sign pairs for A and B. The sign e of Y remains free.
def partVal (u v b s r e i j : ℝ) : ℝ :=
  (1-u*u + (i*(v-u*b)+j*(b-u*v))) * (1-v*v + e*((s-v*r)+i*(r-v*s)))

def blockVal (u v b s r e : ℝ) : ℝ :=
  4*((1-u*u)*(1-v*v+e*(s-v*r)) + (v-u*b)*e*(r-v*s))

theorem blockSum (u v b s r e : ℝ) :
    (partVal u v b s r e 1 1 + partVal u v b s r e (-1) 1) +
    (partVal u v b s r e 1 (-1) + partVal u v b s r e (-1) (-1)) =
      blockVal u v b s r e := by
  unfold partVal blockVal
  ring

theorem blockLaw {u v b s r d : ℝ} (h : blockVal u v b s r 1 =
    (1+d)/2*(blockVal u v b s r 1 + blockVal u v b s r (-1))) :
    Law u v b s r d := by
  unfold blockVal at h
  unfold Law
  linarith only [h]

variable {n : ℕ}

def integrand (P : Bits n → ℝ) (t y a b : Fin n) (z : Bits n) :=
  cond P {a} ∅ z * (cond P {b} ∅ z * (cond P {t} {a,b} z * cond P {y} {t,a} z))

theorem evalShape (P : Bits n → ℝ) (r : Fin 4 → Fin n) :
    (F.map r).eval P (0 : Bits n) =
    (∑ z ∈ off {r 2,r 3} 0, integrand P (r 0) (r 1) (r 2) (r 3) z) /
    (∑ z ∈ off {r 1,r 2,r 3} 0, integrand P (r 0) (r 1) (r 2) (r 3) z) := by
  simp only [F,Formula.map,image_insert,image_singleton,image_empty,Formula.eval_div,
    Formula.eval_sum,Formula.eval_mul,Formula.eval_prob,off,integrand]
  congr 1 <;> refine sum_congr ?_ (fun _ _ => rfl) <;> ext z <;> simp only [mem_filter]

theorem denSplit {a b y : Fin n} (hab : a ≠ b) (hay : a ≠ y) (hby : b ≠ y)
    (f : Bits n → ℝ) :
    ∑ z ∈ off {y,a,b} (0 : Bits n), f z =
      ∑ u : Fin 2, ∑ z ∈ off {a,b} (Function.update (0 : Bits n) y u), f z := by
  have e : ({y,a,b} : Finset (Fin n)) = insert a (insert b (insert y ∅)) := by
    ext i; simp only [mem_insert,mem_singleton,notMem_empty,or_false]; tauto
  rw [e,sum_off_insert (by simp [hab,hay]),sum_off_insert (by simp [hby]),
      sum_off_insert (notMem_empty _), off_empty,sum_singleton]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_off_insert (by simp [hab])]
  change _ = ∑ z ∈ off (insert b ∅) _, _
  rw [sum_off_insert (notMem_empty _),off_empty,sum_singleton]

namespace Net
variable (N : Net n) (w : Tables n) (hw : N.Small w)

theorem mPos (S : Finset (Fin n)) (z : Bits n) :
    0 < marg (N.model w hw).joint S z := by
  simpa only [Model.doJoint_empty] using (N.model w hw).marg_doJoint_pos ∅ S z

theorem condScaled (i j k : Fin n) (x : Bits n) :
    (1 - N.co w j k * N.co w j k) * cond (N.model w hw).joint {i} {j,k} x =
    (1 - N.co w j k * N.co w j k + signB (x i) *
      (signB (x j) * (N.co w i j - N.co w j k * N.co w i k) +
       signB (x k) * (N.co w i k - N.co w j k * N.co w i j))) / 2 := by
  apply scaleConditional (sign_cases _) (sign_cases _)
  rw [← N.mPair w hw,← N.mTriple w hw,cond,← Finset.insert_eq]
  have e := div_mul_cancel₀ (marg (N.model w hw).joint {i,j,k} x) (N.mPos w hw {j,k} x).ne'
  linarith only [e]

def multiplier (t a b : Fin n) :=
  16 * (1 - N.co w a b * N.co w a b) * (1 - N.co w t a * N.co w t a)

theorem piece (t y a b : Fin n) (x : Bits n) (ht : x t = 0) :
    N.multiplier w t a b * integrand (N.model w hw).joint t y a b x =
      partVal (N.co w a b) (N.co w t a) (N.co w t b) (N.co w t y) (N.co w a y)
        (signB (x y)) (signB (x a)) (signB (x b)) := by
  let P := (N.model w hw).joint
  calc
    _ = 4 * ((1-N.co w a b*N.co w a b)*cond P {t} {a,b} x) *
        ((1-N.co w t a*N.co w t a)*cond P {y} {t,a} x) := by
          rw [integrand,N.condOne,N.condOne,multiplier]
          dsimp only [P]
          ring
    _ = _ := by
      dsimp only [P]
      rw [N.condScaled,N.condScaled,ht,plusB,N.sym w y t,N.sym w y a]
      unfold partVal
      ring

variable {t y a b : Fin n}

theorem evalBlock (hta : t ≠ a) (htb : t ≠ b) (hab : a ≠ b) (hay : a ≠ y) (hby : b ≠ y)
    (x : Bits n) (ht : x t = 0) :
    N.multiplier w t a b * (∑ z ∈ off {a,b} x, integrand (N.model w hw).joint t y a b z) =
      blockVal (N.co w a b) (N.co w t a) (N.co w t b) (N.co w t y) (N.co w a y)
        (signB (x y)) := by
  rw [mul_sum,sum_off_insert (by simp [hab])]
  change ∑ z ∈ off (insert b ∅) _, _ = _
  rw [sum_off_insert (notMem_empty _),off_empty,sum_singleton]
  have h (i j : Fin 2) :
      Function.update (Function.update x b j) a i t = 0 := by simp [hta,htb,ht]
  simp only [Fin.sum_univ_two,N.piece w hw _ _ _ _ _ (h _ _),
    Function.update_of_ne hay.symm,Function.update_of_ne hby.symm,
    Function.update_self,Function.update_of_ne hab.symm,plusB,minusB]
  exact blockSum _ _ _ _ _ _

theorem scaledLaw (hta : t ≠ a) (htb : t ≠ b) (hty : t ≠ y)
    (hab : a ≠ b) (hay : a ≠ y) (hby : b ≠ y)
    (h : let f := integrand (N.model w hw).joint t y a b
         (∑ z ∈ off {a,b} 0, f z) / (∑ z ∈ off {y,a,b} 0, f z) = (N.model w hw).effect t y 0) :
    Law (N.co w a b) (N.co w t a) (N.co w t b) (N.co w t y) (N.co w a y) (N.eff w t y) := by
  let f := integrand (N.model w hw).joint t y a b
  have nz : (∑ z ∈ off {y,a,b} 0, f z) ≠ 0 := by
    intro e
    have hp : 0 < (N.model w hw).effect t y 0 := (N.model w hw).marg_doJoint_pos {t} {y} _
    exact hp.ne (by rw [← h]; exact (div_eq_zero_iff.mpr (.inr e)).symm)
  have k := congrArg (N.multiplier w t a b * ·) ((div_eq_iff nz).mp h)
  dsimp only [f] at k
  have hz (u : Fin 2) : Function.update (0 : Bits n) y u t = 0 := by simp [hty]
  rw [N.evalBlock w hw hta htb hab hay hby _ rfl, mul_left_comm,
      denSplit hab hay hby, mul_sum,Fin.sum_univ_two,
      N.evalBlock w hw hta htb hab hay hby _ (hz _),
      N.evalBlock w hw hta htb hab hay hby _ (hz _),N.effectB] at k
  simp only [Function.update_self,Pi.zero_apply,plusB,minusB] at k
  exact blockLaw k

end Net
end

noncomputable section

namespace Net
variable {n : ℕ} (N : Net n)

-- Restrict the identity to the line from zero to an arbitrary table w.
-- A whole interval of this line consists of positive binary models.
theorem extendZero {p : Tables n → ℝ} (hp : Reg p) (e : ∀ w, N.Small w → p w = 0) :
    ∀ w, p w = 0 := by
  intro w
  rcases (hp (fun _ _ => 0) w).alt with h|⟨b,hb,k⟩
  · simpa using h 1
  let d := fun i => ∑ j ∈ N.G i, |w i j|
  let D := (∑ i, d i) + 1
  have dn : ∀ i, 0 ≤ d i := fun i => sum_nonneg fun _ _ => abs_nonneg _
  have hd : 0 < D := add_pos_of_nonneg_of_pos (sum_nonneg fun i _ => dn i) one_pos
  obtain ⟨t,ht,h⟩ := exists_between (lt_min hb (div_pos one_pos hd))
  obtain ⟨h1,h2⟩ := lt_min_iff.mp h
  exfalso
  apply k t ht h1
  apply e
  intro i
  simp only [zero_add,abs_mul,abs_of_pos ht,← mul_sum]
  have a : d i ≤ ∑ j, d j := single_le_sum (f:=d) (fun j _ => dn j) (mem_univ i)
  have l : d i ≤ D := by unfold D; linarith
  exact (mul_le_mul_of_nonneg_left l ht.le).trans_lt ((lt_div_iff₀ hd).mp h2)

theorem fitsAll {t a b y : Fin n} (h : ∀ w, N.Small w →
    Law (N.co w a b) (N.co w t a) (N.co w t b) (N.co w t y) (N.co w a y) (N.eff w t y)) :
    N.Fits t a b y := by
  have u := N.coReg a b
  have v := N.coReg t a
  have c := N.coReg t b
  have s := N.coReg t y
  have r := N.coReg a y
  have d := N.effReg t y
  have l := ((s.sub d).mul ((Reg.const 1).sub (u.mul u))).mul ((Reg.const 1).sub (v.mul v))
  have m := (u.mul (c.sub (u.mul v))).mul (r.sub (v.mul s))
  exact fun w => sub_eq_zero.mp (N.extendZero (l.sub m) (fun q hq => sub_eq_zero.mpr (h q hq)) w)

theorem fromValidity (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : Formula.ValidAll N.G (F.map r) (r 0) (r 1)) : C.Holds N.G r := by
  have hta : r 0 ≠ r 2 := hr.ne (by decide)
  have htb : r 0 ≠ r 3 := hr.ne (by decide)
  have hty : r 0 ≠ r 1 := hr.ne (by decide)
  have hab : r 2 ≠ r 3 := hr.ne (by decide)
  have hay : r 2 ≠ r 1 := hr.ne (by decide)
  have hby : r 3 ≠ r 1 := hr.ne (by decide)
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty,
    insert_empty_eq]
  apply N.criterion hta htb hty hab hay
  apply N.fitsAll
  intro w hw
  apply N.scaledLaw w hw hta htb hty hab hay hby
  have h := hv (fun _ => 2) (N.model w hw) 0
  rw [evalShape] at h
  exact h

end Net

theorem necessary : Formula.Necessary F C := by
  intro n G hG r hr hv
  obtain ⟨q,hq⟩ := hG
  let rank := fun i : Fin n => q i * n + i.val
  have strict : ∀ i j, q i < q j → rank i < rank j := by
    intro i j h
    have e := Nat.mul_le_mul_right n (show q i + 1 ≤ q j from h)
    rw [Nat.add_mul,one_mul] at e
    unfold rank
    omega
  have inj : Function.Injective rank := by
    intro i j e
    rcases lt_trichotomy (q i) (q j) with h|h|h
    · exact ((strict i j h).ne e).elim
    · unfold rank at e
      rw [h] at e
      exact Fin.ext (Nat.add_left_cancel e)
    exact ((strict j i h).ne e.symm).elim
  let N : Net n := ⟨G,rank,inj,fun i j hj => strict _ _ (hq i j hj)⟩
  exact N.fromValidity r hr hv

end

end IdTheory.Discovered.Shape27

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape27.F IdTheory.Discovered.Shape27.C :=
  IdTheory.Discovered.Shape27.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape27.F IdTheory.Discovered.Shape27.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape27.necessary

#print axioms IdTheory.Discovered.Shape27.necessary
