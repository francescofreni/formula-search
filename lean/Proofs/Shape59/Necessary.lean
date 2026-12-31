import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape59

open IdTheory Finset

/-- The shape: (sum_{a} P(a) ((sum_{b} P(b | y) P(t | a, b, y) P(y | a))) / ((sum_{b, y} P(b | y) P(t | a, b, y) P(y | a)))). -/
def F : Formula (Fin 4) := (.sum {2} (.mul (.prob 2 ∅) (.div (.sum {3} (.mul (.prob 3 {1}) (.mul (.prob 0 {1, 2, 3}) (.prob 1 {2})))) (.sum {1, 3} (.mul (.prob 3 {1}) (.mul (.prob 0 {1, 2, 3}) (.prob 1 {2})))))))

/-- The criterion: (((({A} ⊥ {B} | {Y} in G) ∨ ({T} ⊥ {B} | {A, Y} in G)) ∧ ((({T} ⊥ {Y} | {A} in G[under T]) ∧ ({T} ⊥ {A} | {} in G[bar T])) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G)))) ∨ ({Y} ⊥ {T, A, B} | {} in G) ∨ (({A} ⊥ {B, Y} | {} in G[bar A]) ∧ ({A} ⊥ {T} | {B, Y} in G[under A]) ∧ ({T} ⊥ {Y} | {A} in G[bar A]))). -/
def C : Crit 4 := (.or (.and (.or (.dsep ⟨[], []⟩ [2] [3] [1]) (.dsep ⟨[], []⟩ [0] [3] [2, 1])) (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] [2]) (.dsep ⟨[0], []⟩ [0] [2] [])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [0])))) (.or (.dsep ⟨[], []⟩ [1] [0, 2, 3] []) (.and (.dsep ⟨[2], []⟩ [2] [3, 1] []) (.and (.dsep ⟨[], [2]⟩ [2] [0] [3, 1]) (.dsep ⟨[2], []⟩ [0] [1] [2])))))
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

/- All four roles have binary values. Each of the three slots either reads
a directed source, uses a fresh fair bit at a common ancestor, or is unused.
The probability of 1 at a role is one fifth times one plus its input sum. -/
abbrev R := Fin 4
abbrev B := Fin 2
abbrev Z := R → B
abbrev U := B × B × B

inductive Link
| none
| arrow (i j : R)
| fork (i j : R)

structure Test where
  l : Link
  m : Link
  n : Link

def Link.feed (e : Link) (i : R) (v : B) : ℕ :=
  match e with
  | .none => 0
  | .arrow _ j => if i = j then v.val else 0
  | .fork j k => if i = j ∨ i = k then v.val else 0

def Link.bit (e : Link) (z : Z) (a : B) : B :=
  match e with
  | .arrow i _ => z i
  | _ => a

def Test.bits (s : Test) (z : Z) (u : U) : U :=
  (s.l.bit z u.1, s.m.bit z u.2.1, s.n.bit z u.2.2)

def score (s : Test) (i : R) (v : U) : ℕ :=
  1 + s.l.feed i v.1 + s.m.feed i v.2.1 + s.n.feed i v.2.2

def wt (s : Test) (i : R) (v : U) (b : B) : ℕ :=
  if b = 1 then score s i v else 5 - score s i v

def block (s : Test) (d : Bool) (z : Z) (u : U) : ℕ :=
  let w := fun i => wt s i (s.bits z u) (z i)
  (if d then 1 else w 0) * w 1 * w 2 * w 3

def twice (f : B → ℕ) := f 0 + f 1
def mass (s : Test) (d : Bool) (z : Z) : ℕ :=
  twice fun a => twice fun b => twice fun c => block s d z (a,b,c)

def oneZ : Z := fun _ => 1

/- The eight equally weighted bit triples give denominators 8 * 5^4
and 8 * 5^3. The intervention fixes the treatment at 1. -/
def checkTest (s : Test) : Bool :=
  decide (F.eval (V := fun _ => B) (fun z => (mass s false z : ℚ)/5000) oneZ ≠
  marg (V := fun _ => B) (fun z => if z 0 = 1 then (mass s true z : ℚ)/1000 else 0) {1} oneZ)

noncomputable section
open scoped Classical
local instance (priority := high) allDec {k : ℕ} {p : Fin k → Prop} [DecidablePred p] : Decidable (∀ i, p i) := Fintype.decidableForallFintype

theorem feed_le (l : Link) (i : R) (b : B) : l.feed i b ≤ 1 := by
  cases l <;> simp only [Link.feed] <;> (try split_ifs) <;> omega

theorem score_bounds (s : Test) (i : R) (v : U) : 0 < score s i v ∧ score s i v < 5 := by
  have := feed_le s.l i v.1
  have := feed_le s.m i v.2.1
  have := feed_le s.n i v.2.2
  unfold score
  omega

theorem wt_pos (s : Test) (i : R) (v : U) (b : B) : 0 < wt s i v b := by
  have := score_bounds s i v
  unfold wt
  split <;> omega

theorem wt_sum (s : Test) (i : R) (v : U) :
    ∑ b, (wt s i v b : ℝ) / 5 = 1 := by
  rw [Fin.sum_univ_two]
  have h : 5 - score s i v + score s i v = 5 :=
    Nat.sub_add_cancel (score_bounds s i v).2.le
  simp only [wt, ite_eq_right (show (0 : B) ≠ 1 by decide), ite_true, ← add_div, ← Nat.cast_add, h]
  norm_num

theorem mass_pos (s : Test) (z : Z) : 0 < mass s false z := by
  unfold mass twice
  refine Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left ?_ _) _) _
  simp only [block, Bool.false_eq_true, ite_false]
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (wt_pos ..) (wt_pos ..)) (wt_pos ..)) (wt_pos ..)

/- Package the arbitrary DAG, injective role assignment and ranking.
Only intermediate nodes need a product state space. -/
structure Net (n : ℕ) where
  g : Graph (Fin n)
  r : R → Fin n
  inj : Function.Injective r
  rank : Fin n → ℕ
  lt : ∀ i, ∀ j ∈ g i, rank j < rank i

namespace Net
variable {n : ℕ} (N : Net n)

def vis (i : Fin n) := ∃ a, N.r a = i

theorem vr (a : R) : N.vis (N.r a) := ⟨a, rfl⟩

def who : Fin n → R := Function.invFun N.r

@[simp] theorem who_r (a : R) : N.who (N.r a) = a := Function.leftInverse_invFun N.inj a

def size (i : Fin n) := if N.vis i then 2 else Fintype.card U
abbrev V (i : Fin n) := Fin (N.size i)
abbrev X := ∀ i, N.V i

def enc (i : Fin n) (h : N.vis i) : N.V i ≃ B :=
  (Fintype.equivFinOfCardEq (α := B) (by simp [size, h])).symm

def bus (i : Fin n) (h : ¬N.vis i) : N.V i ≃ U :=
  (Fintype.equivFinOfCardEq (α := U) (by simp [size, h])).symm

def view (x : N.X) : Z := fun a => N.enc _ (N.vr a) (x (N.r a))

theorem view_eq (x y : N.X) (a : R) :
    N.view x a = N.view y a ↔ x (N.r a) = y (N.r a) :=
  (N.enc _ (N.vr a)).injective.eq_iff

def pack (z : Z) (w : Fin n → U) : N.X := fun i =>
  if h : N.vis i then (N.enc i h).symm (z (N.who i)) else (N.bus i h).symm (w i)

@[simp] theorem view_pack (z : Z) (w : Fin n → U) : N.view (N.pack z w) = z := by
  funext a
  simp [view, pack, N.vr]

/- Summing out every other node commutes with evaluation, including
rebinding an arbitrary set of roles. -/
def push (p : N.X → ℝ) (z : Z) := ∑ x with N.view x = z, p x

theorem push_marg (p : N.X → ℝ) (S : Finset R) (x : N.X) :
    marg p (S.image N.r) x = marg (V := fun _ => B) (N.push p) S (N.view x) := by
  unfold marg push
  rw [← sum_fiberwise _ N.view, sum_filter (fun z : Z => ∀ i ∈ S, z i = N.view x i)]
  apply sum_congr rfl
  intro z _
  split_ifs with h
  · congr 1
    ext y
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    intro hy j hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    exact (N.view_eq y x a).mp (by rw [hy, h a ha])
  · apply sum_eq_zero
    intro y hy
    obtain ⟨hy1,hy2⟩ := mem_filter.mp hy
    exact (h (fun a ha => by
      rw [← hy2, N.view_eq]
      exact (mem_filter.mp hy1).2 _ (mem_image_of_mem _ ha))).elim

theorem push_eval (p : N.X → ℝ) (f : Formula R) (x : N.X) :
    (f.map N.r).eval p x = f.eval (V := fun _ => B) (N.push p) (N.view x) := by
  induction f generalizing x with
  | prob a S =>
    simp only [Formula.map, Formula.eval_prob, cond, ← image_singleton,
      ← image_union, N.push_marg]
  | mul f g hf hg => simp only [Formula.map, Formula.eval_mul, hf, hg]
  | div f g hf hg => simp only [Formula.map, Formula.eval_div, hf, hg]
  | sum S f hf =>
    simp only [Formula.map, Formula.eval_sum]
    refine sum_bij (fun y _ => N.view y) ?_ ?_ ?_ (fun y _ => hf y)
    · intro y hy
      refine mem_filter.mpr ⟨mem_univ _, fun a ha => (N.view_eq y x a).mpr ?_⟩
      exact (mem_filter.mp hy).2 _ (by simpa [N.inj.eq_iff] using ha)
    · intro y hy w hw e
      funext i
      by_cases hi : i ∈ S.image N.r
      · obtain ⟨a, _, rfl⟩ := mem_image.mp hi
        exact (N.view_eq y w a).mp (congrFun e a)
      · exact ((mem_filter.mp hy).2 i hi).trans ((mem_filter.mp hw).2 i hi).symm
    · intro z hz
      let y : N.X := fun i => if i ∈ S.image N.r then N.pack z (fun _ => (0,0,0)) i else x i
      refine ⟨y, mem_filter.mpr ⟨mem_univ _, fun i hi => ite_eq_right hi⟩, ?_⟩
      funext a
      by_cases ha : a ∈ S
      · have he := congrFun (N.view_pack z (fun _ => (0,0,0))) a
        simpa only [view, y, ite_eq_left (mem_image_of_mem N.r ha)] using he
      · have h : N.r a ∉ S.image N.r := by simpa [N.inj.eq_iff] using ha
        rw [(mem_filter.mp hz).2 a ha, N.view_eq]
        exact ite_eq_right h

end Net

/-- Continuity from the positive side at zero. Only finite sums,
products and ratios with a nonzero denominator are needed. -/
def RightCont (f : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ → |f t - f 0| < ε

namespace RightCont
variable {f g : ℝ → ℝ}

theorem const {x : ℝ} : RightCont (fun _ => x) :=
  fun _ h => ⟨1,zero_lt_one,fun _ _ _ => by simpa using h⟩

theorem arg : RightCont (fun t => t) :=
  fun ε h => ⟨ε,h,fun t ht h' => by simpa [abs_of_pos ht] using h'⟩

theorem om : RightCont (fun t => 1-t) := by
  intro ε h
  refine ⟨ε,h,fun t ht h' => ?_⟩
  rw [show 1-t-(1-0) = -t by ring, abs_neg, abs_of_pos ht]
  exact h'

theorem add (hf : RightCont f) (hg : RightCont g) :
    RightCont (fun t => f t + g t) := by
  intro ε he
  obtain ⟨u,hu,fu⟩ := hf _ (half_pos he)
  obtain ⟨v,hv,gv⟩ := hg _ (half_pos he)
  refine ⟨min u v, lt_min hu hv, ?_⟩
  intro t ht h
  obtain ⟨a,b⟩ := lt_min_iff.mp h
  rw [show f t + g t - (f 0 + g 0) = (f t - f 0) + (g t - g 0) by ring]
  exact lt_of_le_of_lt (abs_add_le ..)
    (by linarith only [fu t ht a, gv t ht b])

theorem mul (hf : RightCont f) (hg : RightCont g) :
    RightCont (fun t => f t * g t) := by
  intro ε he
  have p : 0 < |g 0| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  have q : 0 < |f 0| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  obtain ⟨u,hu,fu⟩ := hf _ (div_pos (half_pos he) p)
  obtain ⟨v,hv,gv⟩ := hg _ (lt_min zero_lt_one (div_pos (half_pos he) q))
  refine ⟨min u v,lt_min hu hv,?_⟩
  intro t ht h
  obtain ⟨a,b⟩ := lt_min_iff.mp h
  obtain ⟨gb,gc⟩ := lt_min_iff.mp (gv t ht b)
  have h1 : |f t - f 0| * |g t| < ε/2 := by
    have bd : |g t| ≤ |g 0| + 1 := by linarith only [gb, abs_sub_abs_le_abs_sub (g t) (g 0)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left bd (abs_nonneg _))
      ((lt_div_iff₀ p).mp (fu t ht a))
  have h2 : |g t - g 0| * |f 0| < ε/2 := by
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (abs_nonneg _)) ((lt_div_iff₀ q).mp gc)
  rw [show f t * g t - f 0 * g 0 = (f t - f 0) * g t + (g t - g 0) * f 0 by ring]
  apply lt_of_le_of_lt (abs_add_le ..)
  rw [abs_mul, abs_mul]
  linarith only [h1,h2]

theorem inv (hf : RightCont f) (h0 : f 0 ≠ 0) : RightCont (fun t => 1 / f t) := by
  intro ε he
  have hp := abs_pos.mpr h0
  obtain ⟨u,hu,fu⟩ := hf _ (lt_min (half_pos hp) (mul_pos he (mul_pos (half_pos hp) hp)))
  refine ⟨u,hu,?_⟩
  intro t ht h
  obtain ⟨a,b⟩ := lt_min_iff.mp (fu t ht h)
  have c : |f 0| / 2 < |f t| := by
    rw [abs_sub_comm] at a
    linarith only [a, abs_sub_abs_le_abs_sub (f 0) (f t)]
  have d := lt_trans (half_pos hp) c
  rw [div_sub_div _ _ (abs_pos.mp d) h0, one_mul, mul_one, abs_div, abs_mul,
    div_lt_iff₀ (mul_pos d hp), abs_sub_comm]
  exact b.trans (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right c hp) he)

theorem div (hf : RightCont f) (hg : RightCont g) (h0 : g 0 ≠ 0) :
    RightCont (fun t => f t / g t) := by
  simpa only [← mul_div_assoc, mul_one] using hf.mul (hg.inv h0)

theorem sum {ι : Type} (S : Finset ι) {p : ι → ℝ → ℝ}
    (h : ∀ i ∈ S, RightCont (p i)) : RightCont (fun t => ∑ i ∈ S, p i t) := by
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem prod {ι : Type} (S : Finset ι) {p : ι → ℝ → ℝ}
    (h : ∀ i ∈ S, RightCont (p i)) : RightCont (fun t => ∏ i ∈ S, p i t) := by
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty]; exact const
  | @insert i S hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem agree (hf : RightCont f) (hg : RightCont g)
    (h : ∀ t, 0 < t ∧ t < 1 → f t = g t) : f 0 = g 0 := by
  by_contra ne
  have p := half_pos (abs_pos.mpr (sub_ne_zero.mpr ne))
  obtain ⟨u,hu,fu⟩ := hf _ p
  obtain ⟨v,hv,gv⟩ := hg _ p
  let t := min (min u v) 1 / 2
  have ht := lt_min (lt_min hu hv) zero_lt_one
  have t0 : 0 < t := half_pos ht
  obtain ⟨tuv,t1⟩ := lt_min_iff.mp (half_lt_self ht)
  obtain ⟨tu,tv⟩ := lt_min_iff.mp tuv
  have a := fu t t0 tu
  rw [h t ⟨t0,t1⟩, abs_sub_comm] at a
  linarith only [a,gv t t0 tv,abs_sub_le (f 0) (g t) (g 0)]

end RightCont

theorem eval_limit (f : Formula R) (p : ℝ → Z → ℝ) (hp : ∀ z, 0 < p 0 z)
    (hc : ∀ z, RightCont (fun t => p t z)) (x : Z) :
    0 < f.eval (V := fun _ => B) (p 0) x ∧
    RightCont (fun t => f.eval (V := fun _ => B) (p t) x) := by
  induction f generalizing x with
  | prob a S =>
    have pos (S : Finset R) : 0 < marg (V := fun _ => B) (p 0) S x :=
      marg_pos (V := fun _ => B) (fun z => (hp z).le) _ (hp x)
    have con (S : Finset R) :
        RightCont (fun t => marg (V := fun _ => B) (p t) S x) := by
      unfold marg
      exact RightCont.sum _ (fun i _ => hc i)
    exact ⟨div_pos (pos _) (pos _), (con _).div (con S) (pos S).ne'⟩
  | mul f g hf hg =>
    exact ⟨mul_pos (hf x).1 (hg x).1, (hf x).2.mul (hg x).2⟩
  | div f g hf hg =>
    exact ⟨div_pos (hf x).1 (hg x).1, (hf x).2.div (hg x).2 (hg x).1.ne'⟩
  | sum S f hf =>
    simp only [Formula.eval_sum]
    exact ⟨sum_pos (fun z _ => (hf z).1) ⟨x, by simp⟩,
      RightCont.sum _ fun i _ => (hf i).2⟩

namespace Net
variable {n : ℕ} (N : Net n)

abbrev Table := ∀ i, N.X → N.V i → ℝ

def law (K : N.Table) (d : Bool) (x : N.X) :=
  ∏ i, if d = true ∧ i = N.r 0 then (if N.view x 0 = 1 then (1:ℝ) else 0) else K i x (x i)

theorem do_law (M : Model N.g N.V) (y : N.X) (hy : N.view y = oneZ) :
    M.doJoint {N.r 0} y = N.law M.cpt true := by
  funext x
  have e : N.view x 0 = 1 ↔ x (N.r 0) = y (N.r 0) := by
    rw [← N.view_eq, hy]; rfl
  unfold Model.doJoint law
  rw [prod_eq_mul_prod_sdiff_singleton (N.r 0) (fun i =>
    if true = true ∧ i = N.r 0 then (if N.view x 0 = 1 then (1:ℝ) else 0) else M.cpt i x (x i))
    (by simp)]
  have hh : (∏ i ∈ univ \ {N.r 0}, if true = true ∧ i = N.r 0 then
        (if N.view x 0 = 1 then (1:ℝ) else 0) else M.cpt i x (x i)) =
      ∏ i ∈ univ \ {N.r 0}, M.cpt i x (x i) := by
    apply prod_congr rfl
    intro i hi
    have : i ≠ N.r 0 := by simpa using hi
    simp [this]
  rw [hh]
  simp [e, ite_mul]

/- Mix each table with a uniform table. For positive mixing weights
below one the assumed identity holds. At zero only the four-role
observational distribution needs to have full support. -/
theorem limiting (hv : Formula.ValidAll N.g (F.map N.r) (N.r 0) (N.r 1))
    (K : N.Table)
    (loc : ∀ i x y, (∀ j ∈ N.g i, x j = y j) → K i x = K i y)
    (nn : ∀ i x v, 0 ≤ K i x v) (norm : ∀ i x, ∑ v, K i x v = 1)
    (pos : ∀ z, 0 < N.push (N.law K false) z) :
    F.eval (V := fun _ => B) (N.push (N.law K false)) oneZ =
      marg (V := fun _ => B) (N.push (N.law K true)) {1} oneZ := by
  let W : ℝ → N.Table := fun t i x v =>
    (1-t) * K i x v + t / (Fintype.card (N.V i) : ℝ)
  have cp (i : Fin n) : 0 < (Fintype.card (N.V i) : ℝ) := by
    have h : Nonempty (N.V i) := ⟨N.pack oneZ (fun _ => (0,0,0)) i⟩
    exact_mod_cast Fintype.card_pos
  have w0 : W 0 = K := by funext i x v; simp [W]
  have con (d : Bool) (z : Z) :
      RightCont (fun t => N.push (N.law (W t) d) z) := by
    unfold push law
    refine RightCont.sum _ fun x _ => RightCont.prod _ fun i _ => ?_
    by_cases h : d = true ∧ i = N.r 0
    · simp only [ite_eq_left h]
      exact RightCont.const
    · simp only [ite_eq_right h, W]
      exact (RightCont.om.mul RightCont.const).add
        (RightCont.arg.div RightCont.const (cp i).ne')
  have hc := (eval_limit F (fun t => N.push (N.law (W t) false))
    (by rw [w0]; exact pos) (con false) oneZ).2
  have hd : RightCont (fun t => marg (V := fun _ => B)
      (N.push (N.law (W t) true)) {1} oneZ) := by
    unfold marg
    exact RightCont.sum _ fun z _ => con true z
  rw [← w0]
  refine hc.agree hd ?_
  intro t ht
  let M : Model N.g N.V := {
    cpt := W t
    local_ := by intro i x y e; funext v; simp only [W, loc i x y e]
    pos := fun i x v => add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr ht.2.le) (nn i x v)) (div_pos ht.1 (cp i))
    norm := by
      intro i x
      simp only [W, sum_add_distrib, ← mul_sum, norm, sum_const, card_univ, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ (cp i).ne']
      ring }
  let y := N.pack oneZ (fun _ => (0,0,0))
  have hy : N.view y = oneZ := N.view_pack ..
  have he := hv N.size M y
  have hj : M.joint = N.law M.cpt false := by funext x; simp [Model.joint, law]
  have hm := N.push_marg (M.doJoint {N.r 0} y) {1} y
  rw [image_singleton] at hm
  change (F.map N.r).eval M.joint y = marg (M.doJoint {N.r 0} y) {N.r 1} y at he
  rw [N.push_eval, hm, hy, hj, N.do_law M y hy] at he
  exact he

/-- A positive length directed path with no internal role. -/
inductive Via (s : Fin n) : Fin n → Prop
| direct {i} : s ∈ N.g i → Via s i
| step {j i} : Via s j → ¬ N.vis j → j ∈ N.g i → Via s i

theorem via_lt {s i : Fin n} (h : N.Via s i) : N.rank s < N.rank i := by
  induction h with
  | direct e => exact N.lt _ _ e
  | step _ _ e ih => exact lt_trans ih (N.lt _ _ e)

theorem prepend {s i j : Fin n} (e : s ∈ N.g j) (hj : ¬ N.vis j) (h : N.Via j i) :
    N.Via s i := by
  induction h with
  | direct f => exact .step (.direct e) hj f
  | step _ a b ih => exact .step ih a b

theorem lastStep {s i : Fin n} (h : N.Via s i) :
    ∃ j ∈ N.g i, j = s ∨ (N.Via s j ∧ ¬ N.vis j) := by
  cases h with
  | direct e => exact ⟨s,e,.inl rfl⟩
  | step a b e => exact ⟨_,e,.inr ⟨a,b⟩⟩

/- Projected arrows and common-source forks. -/
def D (a b : R) := N.Via (N.r a) (N.r b)
def H (a b : R) := ∃ j, ¬ N.vis j ∧ N.Via j (N.r a) ∧ N.Via j (N.r b)

def has : Link → Prop
  | .none => True
  | .arrow a b => N.D a b
  | .fork a b => N.H a b

def supplies (l : Link) (s : Fin n) : Prop :=
  match l with
  | .none => True
  | .arrow a b => s = N.r a ∧ N.Via s (N.r b)
  | .fork a b => ¬ N.vis s ∧ N.Via s (N.r a) ∧ N.Via s (N.r b)

theorem supply (l : Link) (h : N.has l) : ∃ s, N.supplies l s := by
  cases l with
  | none => exact ⟨N.r 0, trivial⟩
  | arrow a b => exact ⟨N.r a, rfl, h⟩
  | fork a b => exact h

structure Plan (t : Test) where
  a : Fin n
  b : Fin n
  c : Fin n
  ha : N.supplies t.l a
  hb : N.supplies t.m b
  hc : N.supplies t.n c

variable {t : Test}
def readBit (x : N.X) (j : Fin n) (k : U → B) : B :=
  if h : N.vis j then N.enc j h (x j) else k (N.bus j h (x j))

/- For each source and reachable destination choose one last parent.
All intermediate nodes transmit the three coordinates separately. -/
def send (s i : Fin n) (k : U → B) (x : N.X) : B :=
  if h : N.Via s i then N.readBit x (N.lastStep h).choose k else 0

theorem send_local (s i : Fin n) (k : U → B) (x y : N.X)
    (e : ∀ j ∈ N.g i, x j = y j) : N.send s i k x = N.send s i k y := by
  unfold send
  split_ifs with h
  · unfold readBit
    rw [e _ (N.lastStep h).choose_spec.1]
  · rfl

def relayBit (s i : Fin n) (k : U → B) (x : N.X) (u : U) : B :=
  if i = s then k u else N.send s i k x

def carried (s i : Fin n) (z : Z) (b : B) : B :=
  if i = s ∨ N.Via s i then (if N.vis s then z (N.who s) else b) else 0

theorem send_pack (s i : Fin n) (k : U → B) (z : Z) (w : Fin n → U) (b : B)
    (hw : ∀ j, k (w j) = N.carried s j z b) (h : N.Via s i) :
    N.send s i k (N.pack z w) = if N.vis s then z (N.who s) else b := by
  rw [send, dite_eq_left h]
  generalize hj : (N.lastStep h).choose = j
  have he := (N.lastStep h).choose_spec.2
  rw [hj] at he
  rcases he with rfl | ⟨hj',hn⟩
  · by_cases hv : N.vis j
    · simp [readBit, pack, hv]
    · simp [readBit, pack, hv, hw, carried]
  · simp [readBit, pack, hn, hw, carried, hj']

theorem relay_pack (s i : Fin n) (k : U → B) (z : Z) (w : Fin n → U) (u : U)
    (hw : ∀ j, k (w j) = N.carried s j z (k u)) (hi : ¬ N.vis i) :
    N.relayBit s i k (N.pack z w) u = N.carried s i z (k u) := by
  by_cases e : i = s
  · subst s; simp [relayBit, carried, hi]
  by_cases h : N.Via s i
  · simp [relayBit, carried, e, h, N.send_pack s i k z w (k u) hw h]
  · simp [relayBit, send, carried, e, h]

theorem feed_pack (l : Link) (s : Fin n) (hl : N.supplies l s)
    (a : R) (k : U → B) (z : Z) (w : Fin n → U) (u : U)
    (hw : ∀ j, k (w j) = N.carried s j z (k u)) :
    l.feed a (N.send s (N.r a) k (N.pack z w)) = l.feed a (l.bit z (k u)) := by
  cases l with
  | none => rfl
  | arrow i j =>
    obtain ⟨rfl,h⟩ := (show s = N.r i ∧ N.Via s (N.r j) from hl)
    by_cases ha : a = j
    · subst a
      simp [Link.bit, N.send_pack _ _ k z w (k u) hw h, N.vr]
    · simp [Link.feed, ha]
  | fork i j =>
    change ¬N.vis s ∧ N.Via s (N.r i) ∧ N.Via s (N.r j) at hl
    by_cases ha : a = i ∨ a = j
    · have h : N.Via s (N.r a) := by rcases ha with rfl | rfl; exact hl.2.1; exact hl.2.2
      simp [Link.bit, N.send_pack _ _ k z w (k u) hw h, hl.1]
    · simp only [Link.feed, ite_eq_right ha]

namespace Plan
variable {N} (P : N.Plan t)

def input (i : Fin n) (x : N.X) : U :=
  (N.send P.a i Prod.fst x, N.send P.b i (fun v => v.2.1) x,
    N.send P.c i (fun v => v.2.2) x)

def relay (i : Fin n) (x : N.X) (u : U) : U :=
  (N.relayBit P.a i Prod.fst x u, N.relayBit P.b i (fun v => v.2.1) x u,
    N.relayBit P.c i (fun v => v.2.2) x u)

def wires (z : Z) (u : U) (i : Fin n) : U :=
  (N.carried P.a i z u.1, N.carried P.b i z u.2.1, N.carried P.c i z u.2.2)

def full (z : Z) (u : U) : N.X := N.pack z (P.wires z u)

@[simp] theorem view_full (z : Z) (u : U) : N.view (P.full z u) = z := N.view_pack ..

theorem relay_full (z : Z) (u : U) (i : Fin n) (hi : ¬N.vis i) :
    P.relay i (P.full z u) u = P.wires z u i := by
  unfold relay full
  rw [N.relay_pack P.a i Prod.fst z (P.wires z u) u (fun _ => rfl) hi,
      N.relay_pack P.b i (fun v => v.2.1) z (P.wires z u) u (fun _ => rfl) hi,
      N.relay_pack P.c i (fun v => v.2.2) z (P.wires z u) u (fun _ => rfl) hi]
  rfl

theorem wt_full (z : Z) (u : U) (a : R) :
    wt t a (P.input (N.r a) (P.full z u)) (z a) = wt t a (t.bits z u) (z a) := by
  have h : score t a (P.input (N.r a) (P.full z u)) = score t a (t.bits z u) := by
    simp only [score, input, full, Test.bits]
    rw [N.feed_pack _ _ P.ha a Prod.fst z (P.wires z u) u (fun _ => rfl),
        N.feed_pack _ _ P.hb a (fun v => v.2.1) z (P.wires z u) u (fun _ => rfl),
        N.feed_pack _ _ P.hc a (fun v => v.2.2) z (P.wires z u) u (fun _ => rfl)]
  rw [wt, h, wt]

def av (f : B → ℝ) : ℝ := (f 0 + f 1) / 2
def mean (f : U → ℝ) : ℝ :=
  av fun a => av fun b => av fun c => f (a,b,c)

theorem av_const (r : ℝ) : av (fun _ => r) = r := by unfold av; ring

theorem mean_const (r : ℝ) : mean (fun _ => r) = r := by simp only [mean, av_const]

theorem sum_av {ι : Type} (S : Finset ι) (f : ι → B → ℝ) :
    (∑ i ∈ S, av (f i)) = av (fun u => ∑ i ∈ S, f i u) := by
  simp only [av, ← sum_div, sum_add_distrib]

theorem sum_mean {ι : Type} (S : Finset ι) (f : ι → U → ℝ) :
    (∑ i ∈ S, mean (f i)) = mean (fun u => ∑ i ∈ S, f i u) := by
  simp only [mean, sum_av]

theorem prod_av (s : Fin n) (f : Fin n → B → ℝ)
    (h : ∀ i, i ≠ s → ∀ a b, f i a = f i b) :
    (∏ i, av (f i)) = av (fun u => ∏ i, f i u) := by
  have e (u : B) : (∏ i, f i u) = f s u * ∏ i ∈ univ \ {s}, av (f i) := by
    rw [prod_eq_mul_prod_sdiff_singleton s (fun i => f i u) (by simp)]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    have hi' : i ≠ s := by simpa using hi
    have hh : f i = fun _ => f i u := funext fun a => h i hi' _ _
    exact (congrArg av hh |>.trans (av_const _)).symm
  rw [prod_eq_mul_prod_sdiff_singleton s (fun i => av (f i)) (by simp)]
  simp only [av, e]
  ring

/- Each coordinate of the noise affects a single local table.
This remains true if several sources coincide. -/
theorem prod_mean (a b c : Fin n) (f : Fin n → U → ℝ)
    (h : ∀ i (u v : U), (i = a → u.1 = v.1) → (i = b → u.2.1 = v.2.1) →
        (i = c → u.2.2 = v.2.2) → f i u = f i v) :
    (∏ i, mean (f i)) = mean (fun u => ∏ i, f i u) := by
  unfold mean
  rw [prod_av a (fun i x => av fun y => av fun z => f i (x,y,z))]
  · apply congrArg av
    funext x
    rw [prod_av b (fun i y => av fun z => f i (x,y,z))]
    · apply congrArg av
      funext y
      exact prod_av c _ (fun i hi _ _ => h i _ _ (fun _ => rfl) (fun _ => rfl)
        (fun e => (hi e).elim))
    · intro i hi y y'
      exact congrArg av (funext fun z => h i (x,y,z) (x,y',z)
        (fun _ => rfl) (fun e => (hi e).elim) (fun _ => rfl))
  · intro i hi x x'
    exact congrArg av (funext fun y => congrArg av (funext fun z => h i (x,y,z) (x',y,z)
      (fun e => (hi e).elim) (fun _ => rfl) (fun _ => rfl)))

def table (i : Fin n) (x : N.X) (v : N.V i) (u : U) : ℝ :=
  if h : N.vis i then (wt t (N.who i) (P.input i x) (N.enc i h v) : ℝ) / 5
  else if v = (N.bus i h).symm (P.relay i x u) then 1 else 0

def K : N.Table := fun i x v => mean (P.table i x v)

theorem relay_local (i : Fin n) (x y : N.X) (e : ∀ j ∈ N.g i, x j = y j) (u : U) :
    P.relay i x u = P.relay i y u := by
  simp only [relay, relayBit, N.send_local _ i _ x y e]

theorem K_local (i : Fin n) (x y : N.X) (e : ∀ j ∈ N.g i, x j = y j) :
    P.K i x = P.K i y := by
  funext v
  unfold K
  apply congrArg mean
  funext u
  simp only [table, input, N.send_local _ i _ x y e, P.relay_local i x y e]

theorem K_nonneg (i : Fin n) (x : N.X) (v : N.V i) : 0 ≤ P.K i x v := by
  have hp (u : U) : 0 ≤ P.table i x v u := by
    unfold table
    split
    · exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
    · split <;> norm_num
  have ha (f : B → ℝ) (h : ∀ a, 0 ≤ f a) : 0 ≤ av f :=
    div_nonneg (add_nonneg (h 0) (h 1)) (by norm_num)
  unfold K mean
  apply ha; intro a; apply ha; intro b; apply ha; intro c
  exact hp (a,b,c)

theorem K_norm (i : Fin n) (x : N.X) : ∑ v, P.K i x v = 1 := by
  unfold K
  rw [sum_mean, ← mean_const 1]
  apply congrArg mean
  funext u
  by_cases hi : N.vis i
  · simp only [table, dite_eq_left hi]
    rw [Equiv.sum_comp (N.enc i hi) (fun b => (wt t (N.who i) (P.input i x) b : ℝ) / 5)]
    exact wt_sum ..
  · simp [table, hi]

def fac (d : Bool) (x : N.X) (i : Fin n) (u : U) : ℝ :=
  if d = true ∧ i = N.r 0 then (if N.view x 0 = 1 then 1 else 0)
  else P.table i x (x i) u

theorem law_mean (d : Bool) (x : N.X) :
    N.law P.K d x = mean (fun u => ∏ i, P.fac d x i u) := by
  rw [← prod_mean P.a P.b P.c (P.fac d x)]
  · apply prod_congr rfl
    intro i _
    change _ = mean (fun u => P.fac d x i u)
    by_cases hi : d = true ∧ i = N.r 0
    · simp only [fac, ite_eq_left hi, mean_const]
    · simp only [fac, ite_eq_right hi, K]
  · intro i u v ea eb ec
    have h : P.relay i x u = P.relay i x v := by
      unfold relay relayBit
      congr 1
      · split <;> simp_all only
      · congr 1 <;> split <;> simp_all only
    simp only [fac, table, h]

theorem fac_hid (d : Bool) (x : N.X) (i : Fin n) (hi : ¬N.vis i) (u : U) :
    P.fac d x i u = if x i = (N.bus i hi).symm (P.relay i x u) then 1 else 0 := by
  have ne : i ≠ N.r 0 := by rintro rfl; exact hi (N.vr _)
  simp [fac, table, hi, ne]

/- At fixed noise and fixed role values the deterministic relays leave
a single joint assignment, by induction on the DAG ranking. -/
theorem unique_full (d : Bool) (x : N.X) (u : U) (z : Z) (hz : N.view x = z)
    (h : (∏ i, P.fac d x i u) ≠ 0) : x = P.full z u := by
  have eq (m : ℕ) (i : Fin n) (hi : N.rank i < m) : x i = P.full z u i := by
    induction m generalizing i with
    | zero => omega
    | succ m ih =>
      by_cases hv : N.vis i
      · obtain ⟨a,rfl⟩ := hv
        exact (N.view_eq _ _ a).mp (by rw [hz, P.view_full])
      · have he : P.fac d x i u ≠ 0 := fun h0 => h (prod_eq_zero (mem_univ i) h0)
        rw [P.fac_hid d x i hv] at he
        have hw : x i = (N.bus i hv).symm (P.relay i x u) := by
          by_contra hh
          simp [hh] at he
        rw [hw, P.relay_local i x (P.full z u) (fun j hj =>
          ih j (lt_of_lt_of_le (N.lt _ _ hj) (Nat.le_of_lt_succ hi))), P.relay_full _ _ _ hv]
        simp [full, pack, hv]
  exact funext fun i => eq _ i (Nat.lt_succ_self _)

theorem fac_role (d : Bool) (z : Z) (a : R) (u : U) :
    P.fac d (P.full z u) (N.r a) u =
    if d = true ∧ a = 0 then (if z 0 = 1 then 1 else 0)
    else (wt t a (t.bits z u) (z a) : ℝ) / 5 := by
  have he : N.enc (N.r a) (N.vr a) (P.full z u (N.r a)) = z a :=
    congrFun (P.view_full z u) a
  simp only [fac, table, P.view_full, N.inj.eq_iff, dite_eq_left (N.vr a), N.who_r, he,
    P.wt_full]

theorem prod_fac (d : Bool) (z : Z) (u : U) :
    (∏ i, P.fac d (P.full z u) i u) =
      if d = true ∧ z 0 ≠ 1 then 0 else (block t d z u : ℝ) / (if d then 125 else 625) := by
  rw [← prod_subset (subset_univ (univ.image N.r)) (f := fun i => P.fac d (P.full z u) i u)]
  · rw [prod_image N.inj.injOn, Fin.prod_univ_four]
    cases d <;> by_cases he : z 0 = 1 <;>
      simp [P.fac_role, block, he, show (2:R) ≠ 0 by decide, show (3:R) ≠ 0 by decide] <;> ring
  · intro i _ hi
    have hh : ¬ N.vis i := fun ⟨a,ha⟩ => hi (mem_image.mpr ⟨a,mem_univ _,ha⟩)
    rw [P.fac_hid _ _ _ hh, P.relay_full _ _ _ hh]
    simp [full, pack, hh]

theorem push_law (d : Bool) (z : Z) :
    N.push (N.law P.K d) z =
      if d = true ∧ z 0 ≠ 1 then 0 else (mass t d z : ℝ) / (if d then 1000 else 5000) := by
  unfold push
  simp only [P.law_mean]
  rw [sum_mean]
  have he (u : U) : (∑ x with N.view x = z, ∏ i, P.fac d x i u) =
      if d = true ∧ z 0 ≠ 1 then 0 else (block t d z u : ℝ) / (if d then 125 else 625) := by
    rw [sum_eq_single (P.full z u)]
    · exact P.prod_fac ..
    · intro x hx hne
      by_contra h
      exact hne (P.unique_full d x u z (mem_filter.mp hx).2 h)
    · simp
  simp only [he]
  cases d <;> by_cases h : z 0 = 1 <;> simp [h, mean, av, mass, twice] <;> ring

end Plan

/- A rational discrepancy for a pattern conflicts with validity on
any DAG realizing its arrows and forks. -/
theorem excludes (hv : Formula.ValidAll N.g (F.map N.r) (N.r 0) (N.r 1))
    (t : Test) (h : checkTest t = true)
    (ha : N.has t.l) (hb : N.has t.m) (hc : N.has t.n) : False := by
  obtain ⟨a,ea⟩ := N.supply _ ha
  obtain ⟨b,eb⟩ := N.supply _ hb
  obtain ⟨c,ec⟩ := N.supply _ hc
  let P : N.Plan t := ⟨a,b,c,ea,eb,ec⟩
  have pos (z : Z) : 0 < N.push (N.law P.K false) z := by
    simp only [P.push_law, Bool.false_eq_true, false_and, ite_false]
    exact div_pos (Nat.cast_pos.mpr (mass_pos t z)) (by norm_num)
  have he := N.limiting hv P.K P.K_local P.K_nonneg P.K_norm pos
  have hj : N.push (N.law P.K false) = fun z => (((mass t false z : ℚ) / 5000 : ℚ) : ℝ) := by
    funext z; simp [P.push_law]
  have hd : N.push (N.law P.K true) =
      fun z => ((if z 0 = 1 then (mass t true z : ℚ) / 1000 else 0 : ℚ) : ℝ) := by
    funext z; by_cases e : z 0 = 1 <;> simp [P.push_law, e]
  rw [hj, hd, Formula.eval_cast, marg_cast] at he
  unfold checkTest at h
  exact (of_decide_eq_true h) (Rat.cast_injective he)

/-- A colour is assigned to each active role's family (the vertex and
its parents). Zero means the family is omitted. -/
structure Cut (m : Mut 4) (Zs : List R) (c : R → ℕ) : Prop where
  dir : ∀ a b, N.D a b → a ∉ m.under → b ∉ m.bar → c b ≠ 0 →
    c a ≠ 0 ∧ (a ∉ Zs → c a = c b)
  fork : ∀ a b, N.H a b → a ∉ m.bar → b ∉ m.bar → c a ≠ 0 → c b ≠ 0 → c a = c b

/- A hidden ancestor inherits the colour of a family it feeds.
Common-source forks force agreement. Conditioning permits different
colours at a parent and its child, while co-parents still agree. -/
def mark (m : Mut 4) (c : R → ℕ) (i : Fin n) (b : R) : Prop :=
  c b ≠ 0 ∧ (i = N.r b ∨ (¬ N.vis i ∧ b ∉ m.bar ∧ N.Via i (N.r b)))

theorem mem_roles (i : Fin n) (L : List R) :
    i ∈ roleSet N.r L ↔ ∃ a ∈ L, N.r a = i := by simp [roleSet]

@[simp] theorem role_mem (a : R) (L : List R) :
    N.r a ∈ roleSet N.r L ↔ a ∈ L := by simp [roleSet, N.inj.eq_iff]

theorem mark_r {m : Mut 4} {c : R → ℕ} {a b : R} (h : N.mark m c (N.r a) b) :
    a = b := by
  rcases h.2 with e | e
  · exact N.inj e
  · exact (e.1 (N.vr a)).elim

namespace Cut
variable {N} {m : Mut 4} {Zs : List R} {c : R → ℕ}

theorem equal (K : N.Cut m Zs c) {i : Fin n} {a b : R}
    (ha : N.mark m c i a) (hb : N.mark m c i b) : c a = c b := by
  by_cases h : N.vis i
  · obtain ⟨j,rfl⟩ := h
    rw [← N.mark_r ha, ← N.mark_r hb]
  · obtain ⟨na,ea | ⟨_,ba,va⟩⟩ := ha
    · exact (h ⟨a,ea.symm⟩).elim
    obtain ⟨nb,eb | ⟨_,bb,vb⟩⟩ := hb
    · exact (h ⟨b,eb.symm⟩).elim
    exact K.fork a b ⟨i,h,va,vb⟩ ba bb na nb

theorem parent (K : N.Cut m Zs c) {i j : Fin n} {b : R}
    (e : i ∈ m.graph N.g N.r j) (h : N.mark m c j b) :
    ∃ a, N.mark m c i a ∧ (i ∉ roleSet N.r Zs → c a = c b) := by
  obtain ⟨e,hu⟩ := mem_sdiff.mp e
  change i ∈ bar N.g (roleSet N.r m.bar) j at e
  have hb : j ∉ roleSet N.r m.bar := by
    intro hh; simp [bar, hh] at e
  rw [bar, ite_eq_right hb] at e
  have he : b ∉ m.bar ∧ N.Via i (N.r b) := by
    rcases h.2 with rfl | ⟨hj,hb',hv⟩
    · exact ⟨mt (N.role_mem _ _).mpr hb, .direct e⟩
    · exact ⟨hb', N.prepend e hj hv⟩
  by_cases hi : N.vis i
  · obtain ⟨a,rfl⟩ := hi
    have hp := K.dir a b he.2 (mt (N.role_mem _ _).mpr hu) he.1 h.1
    exact ⟨a, ⟨hp.1,.inl rfl⟩, fun hn => hp.2 (mt (N.role_mem _ _).mpr hn)⟩
  · exact ⟨b, ⟨h.1,.inr ⟨hi,he⟩⟩, fun _ => rfl⟩

theorem adjacent (K : N.Cut m Zs c) {A : Finset (Fin n)}
    (act : ∀ i ∈ A, ∃ a, N.mark m c i a) {i j : Fin n}
    (e : moralAdj (m.graph N.g N.r) A i j)
    (ni : i ∉ roleSet N.r Zs) (nj : j ∉ roleSet N.r Zs)
    {a b : R} (hi : N.mark m c i a) (hj : N.mark m c j b) : c a = c b := by
  rcases e.2.2 with e | e | ⟨k,hk,ei,ej⟩
  · obtain ⟨_,hm,h⟩ := K.parent e hi
    exact ((K.equal hj hm).trans (h nj)).symm
  · obtain ⟨_,hm,h⟩ := K.parent e hj
    exact (K.equal hi hm).trans (h ni)
  · obtain ⟨d,hd⟩ := act k hk
    obtain ⟨_,mi,fi⟩ := K.parent ei hd
    obtain ⟨_,mj,fj⟩ := K.parent ej hd
    exact ((K.equal hi mi).trans (fi ni)).trans ((K.equal hj mj).trans (fj nj)).symm

theorem sepDir (K : N.Cut m Zs c) {X Y : List R} {l r : ℕ}
    (hx : ∀ a ∈ X, c a = l) (hy : ∀ a ∈ Y, c a = r)
    (hz : ∀ a ∈ Zs, c a ≠ 0) (hl : l ≠ 0) (hr : r ≠ 0) (hne : l ≠ r) :
    DSepDir (m.graph N.g N.r) (roleSet N.r X) (roleSet N.r Y) (roleSet N.r Zs) := by
  let g := m.graph N.g N.r
  let S := roleSet N.r Zs
  let W := roleSet N.r X ∪ roleSet N.r Y ∪ S
  let A := ancestors g W
  have start (i : Fin n) (hi : i ∈ W) : ∃ a, N.mark m c i a := by
    rcases mem_union.mp hi with h | h
    · rcases mem_union.mp h with h | h
      · obtain ⟨a,ha,rfl⟩ := (N.mem_roles _ _).mp h
        exact ⟨a, (hx a ha).symm ▸ hl, .inl rfl⟩
      · obtain ⟨a,ha,rfl⟩ := (N.mem_roles _ _).mp h
        exact ⟨a, (hy a ha).symm ▸ hr, .inl rfl⟩
    · obtain ⟨a,ha,rfl⟩ := (N.mem_roles _ _).mp h
      exact ⟨a, hz a ha, .inl rfl⟩
  have active (k : ℕ) (i : Fin n) (hi : i ∈ (addParents g)^[k] W) :
      ∃ a, N.mark m c i a := by
    induction k generalizing i with
    | zero => exact start i hi
    | succ k ih =>
      rw [Function.iterate_succ_apply'] at hi
      rcases mem_union.mp hi with h | h
      · exact ih i h
      simp only [mem_filter, mem_univ, true_and] at h
      obtain ⟨j,hj,e⟩ := h
      obtain ⟨a,ha⟩ := ih j hj
      obtain ⟨b,hb,_⟩ := K.parent e ha
      exact ⟨b,hb⟩
  have act : ∀ i ∈ A, ∃ a, N.mark m c i a := active _
  have reach (k : ℕ) (i : Fin n)
      (h : i ∈ (addNeighbours g A S)^[k] (roleSet N.r X \ S)) :
      i ∉ S ∧ ∃ a, N.mark m c i a ∧ c a = l := by
    induction k generalizing i with
    | zero =>
      obtain ⟨hi,hn⟩ := mem_sdiff.mp h
      obtain ⟨a,ha,rfl⟩ := (N.mem_roles _ _).mp hi
      exact ⟨hn,a,⟨(hx a ha).symm ▸ hl, .inl rfl⟩, hx a ha⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply'] at h
      rcases mem_union.mp h with hi | hi
      · exact ih i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      obtain ⟨hn,j,hj,e⟩ := hi
      obtain ⟨nj,a,ma,ha⟩ := ih j hj
      obtain ⟨b,mb⟩ := act i e.2.1
      exact ⟨hn,b,mb,(K.adjacent act e nj hn ma mb).symm.trans ha⟩
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨_,a,ma,ha⟩ := reach (Fintype.card (Fin n)) i hi
  obtain ⟨b,hb,rfl⟩ := (N.mem_roles _ _).mp (mem_sdiff.mp hj).1
  exact hne (ha.symm.trans ((congrArg c (N.mark_r ma).symm).trans (hy b hb)))

theorem sep (K : N.Cut m Zs c) {X Y : List R}
    (hx : ∀ a ∈ X, c a = 1) (hy : ∀ a ∈ Y, c a = 2)
    (hz : ∀ a ∈ Zs, c a ≠ 0) :
    DSep (m.graph N.g N.r) (roleSet N.r X) (roleSet N.r Y) (roleSet N.r Zs) :=
  ⟨K.sepDir hx hy hz (by decide) (by decide) (by decide),
   K.sepDir hy hx hz (by decide) (by decide) (by decide)⟩

end Cut

end Net
end

namespace Net

variable {n : ℕ} (N : Net n)

def colour (a b c d : ℕ) (i : R) : ℕ :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d

/- For each separation, certify colour assignments using only lists
of excluded arrows and forks. Each check concerns four labels. -/
def Good (m : Mut 4) (X Y S : List R) (c : R → ℕ) (D0 H0 : List (R × R)) : Prop :=
    (∀ a ∈ X, c a = 1) ∧ (∀ a ∈ Y, c a = 2) ∧ (∀ a ∈ S, c a ≠ 0) ∧
      (∀ a b : R, a ∉ m.under → b ∉ m.bar → c b ≠ 0 →
        (a,b) ∈ D0 ∨ (c a ≠ 0 ∧ (a ∉ S → c a = c b))) ∧
      (∀ a b : R, (a ∉ m.bar ∧ b ∉ m.bar ∧ c a ≠ 0 ∧ c b ≠ 0) →
        (a,b) ∈ H0 ∨ (b,a) ∈ H0 ∨ c a = c b)

instance (m : Mut 4) (X Y S : List R) (c : R → ℕ) (D0 H0 : List (R × R)) :
    Decidable (Good m X Y S c D0 H0) := by
  unfold Good
  repeat' refine @instDecidableAnd _ _ ?_ ?_
  all_goals infer_instance

theorem certificate (m : Mut 4) (X Y S : List R) (c : R → ℕ)
    (D0 H0 : List (R × R))
    (d : ∀ e ∈ D0, ¬ N.D e.1 e.2) (h : ∀ e ∈ H0, ¬ N.H e.1 e.2)
    (valid : Good m X Y S c D0 H0) :
    DSep (m.graph N.g N.r) (roleSet N.r X) (roleSet N.r Y) (roleSet N.r S) := by
  obtain ⟨hx,hy,hs,hd,hh⟩ := valid
  have K : N.Cut m S c := by
    constructor
    · intro a b e u v nz
      exact (hd a b u v nz).resolve_left fun f => d (a,b) f e
    · intro a b e u v na nb
      rcases hh a b ⟨u,v,na,nb⟩ with f | f | f
      · exact (h _ f e).elim
      · obtain ⟨i,hi,va,vb⟩ := e
        exact (h (b,a) f ⟨i,hi,vb,va⟩).elim
      · exact f
  exact K.sep hx hy hs

def sep0 : Prop := DSep ((⟨[], []⟩ : Mut 4).graph N.g N.r) (roleSet N.r [2]) (roleSet N.r [3]) (roleSet N.r [1])

theorem cut0_0 (d01 : ¬ N.D 0 1) (d02 : ¬ N.D 0 2) (d03 : ¬ N.D 0 3) (d21 : ¬ N.D 2 1) (d23 : ¬ N.D 2 3) (d32 : ¬ N.D 3 2) (h12 : ¬ N.H 1 2) (h23 : ¬ N.H 2 3) : N.sep0 := by
  refine N.certificate ⟨[], []⟩ [2] [3] [1] (colour 0 2 1 2)
    [(0, 1), (0, 2), (0, 3), (2, 1), (2, 3), (3, 2)] [(1, 2), (2, 3)] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d01, d02, d03, d21, d23, d32⟩
  · simp
    exact ⟨h12, h23⟩

theorem cut0_1 (d01 : ¬ N.D 0 1) (d02 : ¬ N.D 0 2) (d03 : ¬ N.D 0 3) (d23 : ¬ N.D 2 3) (d31 : ¬ N.D 3 1) (d32 : ¬ N.D 3 2) (h13 : ¬ N.H 1 3) (h23 : ¬ N.H 2 3) : N.sep0 := by
  refine N.certificate ⟨[], []⟩ [2] [3] [1] (colour 0 1 1 2)
    [(0, 1), (0, 2), (0, 3), (2, 3), (3, 1), (3, 2)] [(1, 3), (2, 3)] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d01, d02, d03, d23, d31, d32⟩
  · simp
    exact ⟨h13, h23⟩

theorem cut0_2 (d02 : ¬ N.D 0 2) (d20 : ¬ N.D 2 0) (d21 : ¬ N.D 2 1) (d23 : ¬ N.D 2 3) (d32 : ¬ N.D 3 2) (h02 : ¬ N.H 0 2) (h12 : ¬ N.H 1 2) (h23 : ¬ N.H 2 3) : N.sep0 := by
  refine N.certificate ⟨[], []⟩ [2] [3] [1] (colour 2 2 1 2)
    [(0, 2), (2, 0), (2, 1), (2, 3), (3, 2)] [(0, 2), (1, 2), (2, 3)] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d02, d20, d21, d23, d32⟩
  · simp
    exact ⟨h02, h12, h23⟩

theorem cut0_3 (d03 : ¬ N.D 0 3) (d23 : ¬ N.D 2 3) (d30 : ¬ N.D 3 0) (d31 : ¬ N.D 3 1) (d32 : ¬ N.D 3 2) (h03 : ¬ N.H 0 3) (h13 : ¬ N.H 1 3) (h23 : ¬ N.H 2 3) : N.sep0 := by
  refine N.certificate ⟨[], []⟩ [2] [3] [1] (colour 1 1 1 2)
    [(0, 3), (2, 3), (3, 0), (3, 1), (3, 2)] [(0, 3), (1, 3), (2, 3)] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d03, d23, d30, d31, d32⟩
  · simp
    exact ⟨h03, h13, h23⟩

theorem cut0_4 (d01 : ¬ N.D 0 1) (d02 : ¬ N.D 0 2) (d20 : ¬ N.D 2 0) (d23 : ¬ N.D 2 3) (d31 : ¬ N.D 3 1) (d32 : ¬ N.D 3 2) (h01 : ¬ N.H 0 1) (h02 : ¬ N.H 0 2) (h13 : ¬ N.H 1 3) (h23 : ¬ N.H 2 3) : N.sep0 := by
  refine N.certificate ⟨[], []⟩ [2] [3] [1] (colour 2 1 1 2)
    [(0, 1), (0, 2), (2, 0), (2, 3), (3, 1), (3, 2)] [(0, 1), (0, 2), (1, 3), (2, 3)] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d01, d02, d20, d23, d31, d32⟩
  · simp
    exact ⟨h01, h02, h13, h23⟩

theorem cut0_5 (d01 : ¬ N.D 0 1) (d03 : ¬ N.D 0 3) (d21 : ¬ N.D 2 1) (d23 : ¬ N.D 2 3) (d30 : ¬ N.D 3 0) (d32 : ¬ N.D 3 2) (h01 : ¬ N.H 0 1) (h03 : ¬ N.H 0 3) (h12 : ¬ N.H 1 2) (h23 : ¬ N.H 2 3) : N.sep0 := by
  refine N.certificate ⟨[], []⟩ [2] [3] [1] (colour 1 2 1 2)
    [(0, 1), (0, 3), (2, 1), (2, 3), (3, 0), (3, 2)] [(0, 1), (0, 3), (1, 2), (2, 3)] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d01, d03, d21, d23, d30, d32⟩
  · simp
    exact ⟨h01, h03, h12, h23⟩

def sep1 : Prop := DSep ((⟨[], []⟩ : Mut 4).graph N.g N.r) (roleSet N.r [0]) (roleSet N.r [3]) (roleSet N.r [2, 1])

theorem cut1_0 (d01 : ¬ N.D 0 1) (d02 : ¬ N.D 0 2) (d03 : ¬ N.D 0 3) (d30 : ¬ N.D 3 0) (h01 : ¬ N.H 0 1) (h02 : ¬ N.H 0 2) (h03 : ¬ N.H 0 3) : N.sep1 := by
  refine N.certificate ⟨[], []⟩ [0] [3] [2, 1] (colour 1 2 2 2)
    [(0, 1), (0, 2), (0, 3), (3, 0)] [(0, 1), (0, 2), (0, 3)] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d01, d02, d03, d30⟩
  · simp
    exact ⟨h01, h02, h03⟩

theorem cut1_1 (d03 : ¬ N.D 0 3) (d30 : ¬ N.D 3 0) (d31 : ¬ N.D 3 1) (d32 : ¬ N.D 3 2) (h03 : ¬ N.H 0 3) (h13 : ¬ N.H 1 3) (h23 : ¬ N.H 2 3) : N.sep1 := by
  refine N.certificate ⟨[], []⟩ [0] [3] [2, 1] (colour 1 1 1 2)
    [(0, 3), (3, 0), (3, 1), (3, 2)] [(0, 3), (1, 3), (2, 3)] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d03, d30, d31, d32⟩
  · simp
    exact ⟨h03, h13, h23⟩

theorem cut1_2 (d01 : ¬ N.D 0 1) (d03 : ¬ N.D 0 3) (d30 : ¬ N.D 3 0) (d32 : ¬ N.D 3 2) (h01 : ¬ N.H 0 1) (h03 : ¬ N.H 0 3) (h12 : ¬ N.H 1 2) (h23 : ¬ N.H 2 3) : N.sep1 := by
  refine N.certificate ⟨[], []⟩ [0] [3] [2, 1] (colour 1 2 1 2)
    [(0, 1), (0, 3), (3, 0), (3, 2)] [(0, 1), (0, 3), (1, 2), (2, 3)] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d01, d03, d30, d32⟩
  · simp
    exact ⟨h01, h03, h12, h23⟩

theorem cut1_3 (d02 : ¬ N.D 0 2) (d03 : ¬ N.D 0 3) (d30 : ¬ N.D 3 0) (d31 : ¬ N.D 3 1) (h02 : ¬ N.H 0 2) (h03 : ¬ N.H 0 3) (h12 : ¬ N.H 1 2) (h13 : ¬ N.H 1 3) : N.sep1 := by
  refine N.certificate ⟨[], []⟩ [0] [3] [2, 1] (colour 1 1 2 2)
    [(0, 2), (0, 3), (3, 0), (3, 1)] [(0, 2), (0, 3), (1, 2), (1, 3)] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d02, d03, d30, d31⟩
  · simp
    exact ⟨h02, h03, h12, h13⟩

def sep2 : Prop := DSep ((⟨[], [0]⟩ : Mut 4).graph N.g N.r) (roleSet N.r [0]) (roleSet N.r [1]) (roleSet N.r [2])

theorem cut2_0 (d10 : ¬ N.D 1 0) (d30 : ¬ N.D 3 0) (h01 : ¬ N.H 0 1) (h02 : ¬ N.H 0 2) (h03 : ¬ N.H 0 3) : N.sep2 := by
  refine N.certificate ⟨[], [0]⟩ [0] [1] [2] (colour 1 2 2 2)
    [(1, 0), (3, 0)] [(0, 1), (0, 2), (0, 3)] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d10, d30⟩
  · simp
    exact ⟨h01, h02, h03⟩

theorem cut2_1 (d10 : ¬ N.D 1 0) (d30 : ¬ N.D 3 0) (d31 : ¬ N.D 3 1) (d32 : ¬ N.D 3 2) (h01 : ¬ N.H 0 1) (h02 : ¬ N.H 0 2) : N.sep2 := by
  refine N.certificate ⟨[], [0]⟩ [0] [1] [2] (colour 1 2 2 0)
    [(1, 0), (3, 0), (3, 1), (3, 2)] [(0, 1), (0, 2)] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d10, d30, d31, d32⟩
  · simp
    exact ⟨h01, h02⟩

theorem cut2_2 (d10 : ¬ N.D 1 0) (d12 : ¬ N.D 1 2) (d13 : ¬ N.D 1 3) (d31 : ¬ N.D 3 1) (h01 : ¬ N.H 0 1) (h12 : ¬ N.H 1 2) (h13 : ¬ N.H 1 3) : N.sep2 := by
  refine N.certificate ⟨[], [0]⟩ [0] [1] [2] (colour 1 2 1 1)
    [(1, 0), (1, 2), (1, 3), (3, 1)] [(0, 1), (1, 2), (1, 3)] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d10, d12, d13, d31⟩
  · simp
    exact ⟨h01, h12, h13⟩

theorem cut2_3 (d10 : ¬ N.D 1 0) (d12 : ¬ N.D 1 2) (d30 : ¬ N.D 3 0) (d31 : ¬ N.D 3 1) (d32 : ¬ N.D 3 2) (h01 : ¬ N.H 0 1) (h12 : ¬ N.H 1 2) : N.sep2 := by
  refine N.certificate ⟨[], [0]⟩ [0] [1] [2] (colour 1 2 1 0)
    [(1, 0), (1, 2), (3, 0), (3, 1), (3, 2)] [(0, 1), (1, 2)] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d10, d12, d30, d31, d32⟩
  · simp
    exact ⟨h01, h12⟩

theorem cut2_4 (d10 : ¬ N.D 1 0) (d12 : ¬ N.D 1 2) (d30 : ¬ N.D 3 0) (d32 : ¬ N.D 3 2) (h01 : ¬ N.H 0 1) (h03 : ¬ N.H 0 3) (h12 : ¬ N.H 1 2) (h23 : ¬ N.H 2 3) : N.sep2 := by
  refine N.certificate ⟨[], [0]⟩ [0] [1] [2] (colour 1 2 1 2)
    [(1, 0), (1, 2), (3, 0), (3, 2)] [(0, 1), (0, 3), (1, 2), (2, 3)] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d10, d12, d30, d32⟩
  · simp
    exact ⟨h01, h03, h12, h23⟩

theorem cut2_5 (d10 : ¬ N.D 1 0) (d13 : ¬ N.D 1 3) (d31 : ¬ N.D 3 1) (d32 : ¬ N.D 3 2) (h01 : ¬ N.H 0 1) (h02 : ¬ N.H 0 2) (h13 : ¬ N.H 1 3) (h23 : ¬ N.H 2 3) : N.sep2 := by
  refine N.certificate ⟨[], [0]⟩ [0] [1] [2] (colour 1 2 2 1)
    [(1, 0), (1, 3), (3, 1), (3, 2)] [(0, 1), (0, 2), (1, 3), (2, 3)] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d10, d13, d31, d32⟩
  · simp
    exact ⟨h01, h02, h13, h23⟩

def sep3 : Prop := DSep ((⟨[0], []⟩ : Mut 4).graph N.g N.r) (roleSet N.r [0]) (roleSet N.r [2]) (roleSet N.r [])

theorem cut3_0 (d01 : ¬ N.D 0 1) (d02 : ¬ N.D 0 2) (d03 : ¬ N.D 0 3) : N.sep3 := by
  refine N.certificate ⟨[0], []⟩ [0] [2] [] (colour 1 2 2 2)
    [(0, 1), (0, 2), (0, 3)] [] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d01, d02, d03⟩
  · simp

theorem cut3_1 (d02 : ¬ N.D 0 2) (d12 : ¬ N.D 1 2) (d32 : ¬ N.D 3 2) : N.sep3 := by
  refine N.certificate ⟨[0], []⟩ [0] [2] [] (colour 1 0 2 0)
    [(0, 2), (1, 2), (3, 2)] [] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d02, d12, d32⟩
  · simp

theorem cut3_2 (d01 : ¬ N.D 0 1) (d02 : ¬ N.D 0 2) (d31 : ¬ N.D 3 1) (d32 : ¬ N.D 3 2) : N.sep3 := by
  refine N.certificate ⟨[0], []⟩ [0] [2] [] (colour 1 2 2 0)
    [(0, 1), (0, 2), (3, 1), (3, 2)] [] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d01, d02, d31, d32⟩
  · simp

theorem cut3_3 (d02 : ¬ N.D 0 2) (d03 : ¬ N.D 0 3) (d12 : ¬ N.D 1 2) (d13 : ¬ N.D 1 3) : N.sep3 := by
  refine N.certificate ⟨[0], []⟩ [0] [2] [] (colour 1 0 2 2)
    [(0, 2), (0, 3), (1, 2), (1, 3)] [] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d02, d03, d12, d13⟩
  · simp

def sep4 : Prop := DSep ((⟨[], [0]⟩ : Mut 4).graph N.g N.r) (roleSet N.r [0]) (roleSet N.r [1]) (roleSet N.r [])

theorem cut4_0 (d10 : ¬ N.D 1 0) (d20 : ¬ N.D 2 0) (d21 : ¬ N.D 2 1) (d30 : ¬ N.D 3 0) (d31 : ¬ N.D 3 1) (h01 : ¬ N.H 0 1) : N.sep4 := by
  refine N.certificate ⟨[], [0]⟩ [0] [1] [] (colour 1 2 0 0)
    [(1, 0), (2, 0), (2, 1), (3, 0), (3, 1)] [(0, 1)] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d10, d20, d21, d30, d31⟩
  · simp
    exact h01

theorem cut4_1 (d10 : ¬ N.D 1 0) (d20 : ¬ N.D 2 0) (d30 : ¬ N.D 3 0) (h01 : ¬ N.H 0 1) (h02 : ¬ N.H 0 2) (h03 : ¬ N.H 0 3) : N.sep4 := by
  refine N.certificate ⟨[], [0]⟩ [0] [1] [] (colour 1 2 2 2)
    [(1, 0), (2, 0), (3, 0)] [(0, 1), (0, 2), (0, 3)] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d10, d20, d30⟩
  · simp
    exact ⟨h01, h02, h03⟩

theorem cut4_2 (d10 : ¬ N.D 1 0) (d20 : ¬ N.D 2 0) (d21 : ¬ N.D 2 1) (d23 : ¬ N.D 2 3) (d30 : ¬ N.D 3 0) (h01 : ¬ N.H 0 1) (h03 : ¬ N.H 0 3) : N.sep4 := by
  refine N.certificate ⟨[], [0]⟩ [0] [1] [] (colour 1 2 0 2)
    [(1, 0), (2, 0), (2, 1), (2, 3), (3, 0)] [(0, 1), (0, 3)] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d10, d20, d21, d23, d30⟩
  · simp
    exact ⟨h01, h03⟩

theorem cut4_3 (d10 : ¬ N.D 1 0) (d20 : ¬ N.D 2 0) (d30 : ¬ N.D 3 0) (d31 : ¬ N.D 3 1) (d32 : ¬ N.D 3 2) (h01 : ¬ N.H 0 1) (h02 : ¬ N.H 0 2) : N.sep4 := by
  refine N.certificate ⟨[], [0]⟩ [0] [1] [] (colour 1 2 2 0)
    [(1, 0), (2, 0), (3, 0), (3, 1), (3, 2)] [(0, 1), (0, 2)] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d10, d20, d30, d31, d32⟩
  · simp
    exact ⟨h01, h02⟩

theorem cut4_4 (d10 : ¬ N.D 1 0) (d12 : ¬ N.D 1 2) (d13 : ¬ N.D 1 3) (d21 : ¬ N.D 2 1) (d31 : ¬ N.D 3 1) (h01 : ¬ N.H 0 1) (h12 : ¬ N.H 1 2) (h13 : ¬ N.H 1 3) : N.sep4 := by
  refine N.certificate ⟨[], [0]⟩ [0] [1] [] (colour 1 2 1 1)
    [(1, 0), (1, 2), (1, 3), (2, 1), (3, 1)] [(0, 1), (1, 2), (1, 3)] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d10, d12, d13, d21, d31⟩
  · simp
    exact ⟨h01, h12, h13⟩

theorem cut4_5 (d10 : ¬ N.D 1 0) (d12 : ¬ N.D 1 2) (d21 : ¬ N.D 2 1) (d30 : ¬ N.D 3 0) (d31 : ¬ N.D 3 1) (d32 : ¬ N.D 3 2) (h01 : ¬ N.H 0 1) (h12 : ¬ N.H 1 2) : N.sep4 := by
  refine N.certificate ⟨[], [0]⟩ [0] [1] [] (colour 1 2 1 0)
    [(1, 0), (1, 2), (2, 1), (3, 0), (3, 1), (3, 2)] [(0, 1), (1, 2)] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d10, d12, d21, d30, d31, d32⟩
  · simp
    exact ⟨h01, h12⟩

theorem cut4_6 (d10 : ¬ N.D 1 0) (d13 : ¬ N.D 1 3) (d20 : ¬ N.D 2 0) (d21 : ¬ N.D 2 1) (d23 : ¬ N.D 2 3) (d31 : ¬ N.D 3 1) (h01 : ¬ N.H 0 1) (h13 : ¬ N.H 1 3) : N.sep4 := by
  refine N.certificate ⟨[], [0]⟩ [0] [1] [] (colour 1 2 0 1)
    [(1, 0), (1, 3), (2, 0), (2, 1), (2, 3), (3, 1)] [(0, 1), (1, 3)] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d10, d13, d20, d21, d23, d31⟩
  · simp
    exact ⟨h01, h13⟩

theorem cut4_7 (d10 : ¬ N.D 1 0) (d12 : ¬ N.D 1 2) (d21 : ¬ N.D 2 1) (d23 : ¬ N.D 2 3) (d30 : ¬ N.D 3 0) (d32 : ¬ N.D 3 2) (h01 : ¬ N.H 0 1) (h03 : ¬ N.H 0 3) (h12 : ¬ N.H 1 2) (h23 : ¬ N.H 2 3) : N.sep4 := by
  refine N.certificate ⟨[], [0]⟩ [0] [1] [] (colour 1 2 1 2)
    [(1, 0), (1, 2), (2, 1), (2, 3), (3, 0), (3, 2)] [(0, 1), (0, 3), (1, 2), (2, 3)] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d10, d12, d21, d23, d30, d32⟩
  · simp
    exact ⟨h01, h03, h12, h23⟩

theorem cut4_8 (d10 : ¬ N.D 1 0) (d13 : ¬ N.D 1 3) (d20 : ¬ N.D 2 0) (d23 : ¬ N.D 2 3) (d31 : ¬ N.D 3 1) (d32 : ¬ N.D 3 2) (h01 : ¬ N.H 0 1) (h02 : ¬ N.H 0 2) (h13 : ¬ N.H 1 3) (h23 : ¬ N.H 2 3) : N.sep4 := by
  refine N.certificate ⟨[], [0]⟩ [0] [1] [] (colour 1 2 2 1)
    [(1, 0), (1, 3), (2, 0), (2, 3), (3, 1), (3, 2)] [(0, 1), (0, 2), (1, 3), (2, 3)] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d10, d13, d20, d23, d31, d32⟩
  · simp
    exact ⟨h01, h02, h13, h23⟩

def sep5 : Prop := DSep ((⟨[], []⟩ : Mut 4).graph N.g N.r) (roleSet N.r [2]) (roleSet N.r [1]) (roleSet N.r [0])

theorem cut5_0 (d10 : ¬ N.D 1 0) (d12 : ¬ N.D 1 2) (d13 : ¬ N.D 1 3) (d21 : ¬ N.D 2 1) (d31 : ¬ N.D 3 1) (h01 : ¬ N.H 0 1) (h12 : ¬ N.H 1 2) (h13 : ¬ N.H 1 3) : N.sep5 := by
  refine N.certificate ⟨[], []⟩ [2] [1] [0] (colour 1 2 1 1)
    [(1, 0), (1, 2), (1, 3), (2, 1), (3, 1)] [(0, 1), (1, 2), (1, 3)] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d10, d12, d13, d21, d31⟩
  · simp
    exact ⟨h01, h12, h13⟩

theorem cut5_1 (d10 : ¬ N.D 1 0) (d12 : ¬ N.D 1 2) (d21 : ¬ N.D 2 1) (d30 : ¬ N.D 3 0) (d31 : ¬ N.D 3 1) (d32 : ¬ N.D 3 2) (h01 : ¬ N.H 0 1) (h12 : ¬ N.H 1 2) : N.sep5 := by
  refine N.certificate ⟨[], []⟩ [2] [1] [0] (colour 1 2 1 0)
    [(1, 0), (1, 2), (2, 1), (3, 0), (3, 1), (3, 2)] [(0, 1), (1, 2)] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d10, d12, d21, d30, d31, d32⟩
  · simp
    exact ⟨h01, h12⟩

theorem cut5_2 (d12 : ¬ N.D 1 2) (d20 : ¬ N.D 2 0) (d21 : ¬ N.D 2 1) (d23 : ¬ N.D 2 3) (d32 : ¬ N.D 3 2) (h02 : ¬ N.H 0 2) (h12 : ¬ N.H 1 2) (h23 : ¬ N.H 2 3) : N.sep5 := by
  refine N.certificate ⟨[], []⟩ [2] [1] [0] (colour 2 2 1 2)
    [(1, 2), (2, 0), (2, 1), (2, 3), (3, 2)] [(0, 2), (1, 2), (2, 3)] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d12, d20, d21, d23, d32⟩
  · simp
    exact ⟨h02, h12, h23⟩

theorem cut5_3 (d12 : ¬ N.D 1 2) (d20 : ¬ N.D 2 0) (d21 : ¬ N.D 2 1) (d30 : ¬ N.D 3 0) (d31 : ¬ N.D 3 1) (d32 : ¬ N.D 3 2) (h02 : ¬ N.H 0 2) (h12 : ¬ N.H 1 2) : N.sep5 := by
  refine N.certificate ⟨[], []⟩ [2] [1] [0] (colour 2 2 1 0)
    [(1, 2), (2, 0), (2, 1), (3, 0), (3, 1), (3, 2)] [(0, 2), (1, 2)] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d12, d20, d21, d30, d31, d32⟩
  · simp
    exact ⟨h02, h12⟩

theorem cut5_4 (d10 : ¬ N.D 1 0) (d12 : ¬ N.D 1 2) (d21 : ¬ N.D 2 1) (d23 : ¬ N.D 2 3) (d30 : ¬ N.D 3 0) (d32 : ¬ N.D 3 2) (h01 : ¬ N.H 0 1) (h03 : ¬ N.H 0 3) (h12 : ¬ N.H 1 2) (h23 : ¬ N.H 2 3) : N.sep5 := by
  refine N.certificate ⟨[], []⟩ [2] [1] [0] (colour 1 2 1 2)
    [(1, 0), (1, 2), (2, 1), (2, 3), (3, 0), (3, 2)] [(0, 1), (0, 3), (1, 2), (2, 3)] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d10, d12, d21, d23, d30, d32⟩
  · simp
    exact ⟨h01, h03, h12, h23⟩

theorem cut5_5 (d12 : ¬ N.D 1 2) (d13 : ¬ N.D 1 3) (d20 : ¬ N.D 2 0) (d21 : ¬ N.D 2 1) (d30 : ¬ N.D 3 0) (d31 : ¬ N.D 3 1) (h02 : ¬ N.H 0 2) (h03 : ¬ N.H 0 3) (h12 : ¬ N.H 1 2) (h13 : ¬ N.H 1 3) : N.sep5 := by
  refine N.certificate ⟨[], []⟩ [2] [1] [0] (colour 2 2 1 1)
    [(1, 2), (1, 3), (2, 0), (2, 1), (3, 0), (3, 1)] [(0, 2), (0, 3), (1, 2), (1, 3)] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d12, d13, d20, d21, d30, d31⟩
  · simp
    exact ⟨h02, h03, h12, h13⟩

def sep6 : Prop := DSep ((⟨[], []⟩ : Mut 4).graph N.g N.r) (roleSet N.r [1]) (roleSet N.r [0, 2, 3]) (roleSet N.r [])

theorem cut6_0 (d01 : ¬ N.D 0 1) (d10 : ¬ N.D 1 0) (d12 : ¬ N.D 1 2) (d13 : ¬ N.D 1 3) (d21 : ¬ N.D 2 1) (d31 : ¬ N.D 3 1) (h01 : ¬ N.H 0 1) (h12 : ¬ N.H 1 2) (h13 : ¬ N.H 1 3) : N.sep6 := by
  refine N.certificate ⟨[], []⟩ [1] [0, 2, 3] [] (colour 2 1 2 2)
    [(0, 1), (1, 0), (1, 2), (1, 3), (2, 1), (3, 1)] [(0, 1), (1, 2), (1, 3)] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d01, d10, d12, d13, d21, d31⟩
  · simp
    exact ⟨h01, h12, h13⟩

def sep7 : Prop := DSep ((⟨[2], []⟩ : Mut 4).graph N.g N.r) (roleSet N.r [2]) (roleSet N.r [3, 1]) (roleSet N.r [])

theorem cut7_0 (d20 : ¬ N.D 2 0) (d21 : ¬ N.D 2 1) (d23 : ¬ N.D 2 3) : N.sep7 := by
  refine N.certificate ⟨[2], []⟩ [2] [3, 1] [] (colour 2 2 1 2)
    [(2, 0), (2, 1), (2, 3)] [] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d20, d21, d23⟩
  · simp

theorem cut7_1 (d01 : ¬ N.D 0 1) (d03 : ¬ N.D 0 3) (d21 : ¬ N.D 2 1) (d23 : ¬ N.D 2 3) : N.sep7 := by
  refine N.certificate ⟨[2], []⟩ [2] [3, 1] [] (colour 0 2 1 2)
    [(0, 1), (0, 3), (2, 1), (2, 3)] [] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d01, d03, d21, d23⟩
  · simp

def sep8 : Prop := DSep ((⟨[], [2]⟩ : Mut 4).graph N.g N.r) (roleSet N.r [2]) (roleSet N.r [0]) (roleSet N.r [3, 1])

theorem cut8_0 (d02 : ¬ N.D 0 2) (h02 : ¬ N.H 0 2) (h12 : ¬ N.H 1 2) (h23 : ¬ N.H 2 3) : N.sep8 := by
  refine N.certificate ⟨[], [2]⟩ [2] [0] [3, 1] (colour 2 2 1 2)
    [(0, 2)] [(0, 2), (1, 2), (2, 3)] ?_ ?_ (by decide +kernel)
  · simp
    exact d02
  · simp
    exact ⟨h02, h12, h23⟩

theorem cut8_1 (d01 : ¬ N.D 0 1) (d02 : ¬ N.D 0 2) (d03 : ¬ N.D 0 3) (h01 : ¬ N.H 0 1) (h02 : ¬ N.H 0 2) (h03 : ¬ N.H 0 3) : N.sep8 := by
  refine N.certificate ⟨[], [2]⟩ [2] [0] [3, 1] (colour 2 1 1 1)
    [(0, 1), (0, 2), (0, 3)] [(0, 1), (0, 2), (0, 3)] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d01, d02, d03⟩
  · simp
    exact ⟨h01, h02, h03⟩

theorem cut8_2 (d01 : ¬ N.D 0 1) (d02 : ¬ N.D 0 2) (h01 : ¬ N.H 0 1) (h02 : ¬ N.H 0 2) (h13 : ¬ N.H 1 3) (h23 : ¬ N.H 2 3) : N.sep8 := by
  refine N.certificate ⟨[], [2]⟩ [2] [0] [3, 1] (colour 2 1 1 2)
    [(0, 1), (0, 2)] [(0, 1), (0, 2), (1, 3), (2, 3)] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d01, d02⟩
  · simp
    exact ⟨h01, h02, h13, h23⟩

theorem cut8_3 (d02 : ¬ N.D 0 2) (d03 : ¬ N.D 0 3) (h02 : ¬ N.H 0 2) (h03 : ¬ N.H 0 3) (h12 : ¬ N.H 1 2) (h13 : ¬ N.H 1 3) : N.sep8 := by
  refine N.certificate ⟨[], [2]⟩ [2] [0] [3, 1] (colour 2 2 1 1)
    [(0, 2), (0, 3)] [(0, 2), (0, 3), (1, 2), (1, 3)] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d02, d03⟩
  · simp
    exact ⟨h02, h03, h12, h13⟩

def sep9 : Prop := DSep ((⟨[2], []⟩ : Mut 4).graph N.g N.r) (roleSet N.r [0]) (roleSet N.r [1]) (roleSet N.r [2])

theorem cut9_0 (d01 : ¬ N.D 0 1) (d10 : ¬ N.D 1 0) (d30 : ¬ N.D 3 0) (d31 : ¬ N.D 3 1) (h01 : ¬ N.H 0 1) : N.sep9 := by
  refine N.certificate ⟨[2], []⟩ [0] [1] [2] (colour 1 2 2 0)
    [(0, 1), (1, 0), (3, 0), (3, 1)] [(0, 1)] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d01, d10, d30, d31⟩
  · simp
    exact h01

theorem cut9_1 (d01 : ¬ N.D 0 1) (d03 : ¬ N.D 0 3) (d10 : ¬ N.D 1 0) (d30 : ¬ N.D 3 0) (h01 : ¬ N.H 0 1) (h03 : ¬ N.H 0 3) : N.sep9 := by
  refine N.certificate ⟨[2], []⟩ [0] [1] [2] (colour 1 2 2 2)
    [(0, 1), (0, 3), (1, 0), (3, 0)] [(0, 1), (0, 3)] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d01, d03, d10, d30⟩
  · simp
    exact ⟨h01, h03⟩

theorem cut9_2 (d01 : ¬ N.D 0 1) (d10 : ¬ N.D 1 0) (d13 : ¬ N.D 1 3) (d31 : ¬ N.D 3 1) (h01 : ¬ N.H 0 1) (h13 : ¬ N.H 1 3) : N.sep9 := by
  refine N.certificate ⟨[2], []⟩ [0] [1] [2] (colour 1 2 2 1)
    [(0, 1), (1, 0), (1, 3), (3, 1)] [(0, 1), (1, 3)] ?_ ?_ (by decide +kernel)
  · simp
    exact ⟨d01, d10, d13, d31⟩
  · simp
    exact ⟨h01, h13⟩

/- The remaining implication is propositional. Its positive clauses
are the cut certificates, and its negative clauses are the obstructions. -/
theorem reason (d01 d02 d03 d10 d12 d13 d20 d21 d23 d30 d31 d32 h01 h02 h03 h12 h13 h23 : Prop) (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Prop)
    (ok0_0 : ¬d01 → ¬d02 → ¬d03 → ¬d21 → ¬d23 → ¬d32 → ¬h12 → ¬h23 → p0)
    (ok0_1 : ¬d01 → ¬d02 → ¬d03 → ¬d23 → ¬d31 → ¬d32 → ¬h13 → ¬h23 → p0)
    (ok0_2 : ¬d02 → ¬d20 → ¬d21 → ¬d23 → ¬d32 → ¬h02 → ¬h12 → ¬h23 → p0)
    (ok0_3 : ¬d03 → ¬d23 → ¬d30 → ¬d31 → ¬d32 → ¬h03 → ¬h13 → ¬h23 → p0)
    (ok0_4 : ¬d01 → ¬d02 → ¬d20 → ¬d23 → ¬d31 → ¬d32 → ¬h01 → ¬h02 → ¬h13 → ¬h23 → p0)
    (ok0_5 : ¬d01 → ¬d03 → ¬d21 → ¬d23 → ¬d30 → ¬d32 → ¬h01 → ¬h03 → ¬h12 → ¬h23 → p0)
    (ok1_0 : ¬d01 → ¬d02 → ¬d03 → ¬d30 → ¬h01 → ¬h02 → ¬h03 → p1)
    (ok1_1 : ¬d03 → ¬d30 → ¬d31 → ¬d32 → ¬h03 → ¬h13 → ¬h23 → p1)
    (ok1_2 : ¬d01 → ¬d03 → ¬d30 → ¬d32 → ¬h01 → ¬h03 → ¬h12 → ¬h23 → p1)
    (ok1_3 : ¬d02 → ¬d03 → ¬d30 → ¬d31 → ¬h02 → ¬h03 → ¬h12 → ¬h13 → p1)
    (ok2_0 : ¬d10 → ¬d30 → ¬h01 → ¬h02 → ¬h03 → p2)
    (ok2_1 : ¬d10 → ¬d30 → ¬d31 → ¬d32 → ¬h01 → ¬h02 → p2)
    (ok2_2 : ¬d10 → ¬d12 → ¬d13 → ¬d31 → ¬h01 → ¬h12 → ¬h13 → p2)
    (ok2_3 : ¬d10 → ¬d12 → ¬d30 → ¬d31 → ¬d32 → ¬h01 → ¬h12 → p2)
    (ok2_4 : ¬d10 → ¬d12 → ¬d30 → ¬d32 → ¬h01 → ¬h03 → ¬h12 → ¬h23 → p2)
    (ok2_5 : ¬d10 → ¬d13 → ¬d31 → ¬d32 → ¬h01 → ¬h02 → ¬h13 → ¬h23 → p2)
    (ok3_0 : ¬d01 → ¬d02 → ¬d03 → p3)
    (ok3_1 : ¬d02 → ¬d12 → ¬d32 → p3)
    (ok3_2 : ¬d01 → ¬d02 → ¬d31 → ¬d32 → p3)
    (ok3_3 : ¬d02 → ¬d03 → ¬d12 → ¬d13 → p3)
    (ok4_0 : ¬d10 → ¬d20 → ¬d21 → ¬d30 → ¬d31 → ¬h01 → p4)
    (ok4_1 : ¬d10 → ¬d20 → ¬d30 → ¬h01 → ¬h02 → ¬h03 → p4)
    (ok4_2 : ¬d10 → ¬d20 → ¬d21 → ¬d23 → ¬d30 → ¬h01 → ¬h03 → p4)
    (ok4_3 : ¬d10 → ¬d20 → ¬d30 → ¬d31 → ¬d32 → ¬h01 → ¬h02 → p4)
    (ok4_4 : ¬d10 → ¬d12 → ¬d13 → ¬d21 → ¬d31 → ¬h01 → ¬h12 → ¬h13 → p4)
    (ok4_5 : ¬d10 → ¬d12 → ¬d21 → ¬d30 → ¬d31 → ¬d32 → ¬h01 → ¬h12 → p4)
    (ok4_6 : ¬d10 → ¬d13 → ¬d20 → ¬d21 → ¬d23 → ¬d31 → ¬h01 → ¬h13 → p4)
    (ok4_7 : ¬d10 → ¬d12 → ¬d21 → ¬d23 → ¬d30 → ¬d32 → ¬h01 → ¬h03 → ¬h12 → ¬h23 → p4)
    (ok4_8 : ¬d10 → ¬d13 → ¬d20 → ¬d23 → ¬d31 → ¬d32 → ¬h01 → ¬h02 → ¬h13 → ¬h23 → p4)
    (ok5_0 : ¬d10 → ¬d12 → ¬d13 → ¬d21 → ¬d31 → ¬h01 → ¬h12 → ¬h13 → p5)
    (ok5_1 : ¬d10 → ¬d12 → ¬d21 → ¬d30 → ¬d31 → ¬d32 → ¬h01 → ¬h12 → p5)
    (ok5_2 : ¬d12 → ¬d20 → ¬d21 → ¬d23 → ¬d32 → ¬h02 → ¬h12 → ¬h23 → p5)
    (_ok5_3 : ¬d12 → ¬d20 → ¬d21 → ¬d30 → ¬d31 → ¬d32 → ¬h02 → ¬h12 → p5)
    (ok5_4 : ¬d10 → ¬d12 → ¬d21 → ¬d23 → ¬d30 → ¬d32 → ¬h01 → ¬h03 → ¬h12 → ¬h23 → p5)
    (_ok5_5 : ¬d12 → ¬d13 → ¬d20 → ¬d21 → ¬d30 → ¬d31 → ¬h02 → ¬h03 → ¬h12 → ¬h13 → p5)
    (ok6_0 : ¬d01 → ¬d10 → ¬d12 → ¬d13 → ¬d21 → ¬d31 → ¬h01 → ¬h12 → ¬h13 → p6)
    (ok7_0 : ¬d20 → ¬d21 → ¬d23 → p7)
    (ok7_1 : ¬d01 → ¬d03 → ¬d21 → ¬d23 → p7)
    (ok8_0 : ¬d02 → ¬h02 → ¬h12 → ¬h23 → p8)
    (ok8_1 : ¬d01 → ¬d02 → ¬d03 → ¬h01 → ¬h02 → ¬h03 → p8)
    (ok8_2 : ¬d01 → ¬d02 → ¬h01 → ¬h02 → ¬h13 → ¬h23 → p8)
    (ok8_3 : ¬d02 → ¬d03 → ¬h02 → ¬h03 → ¬h12 → ¬h13 → p8)
    (ok9_0 : ¬d01 → ¬d10 → ¬d30 → ¬d31 → ¬h01 → p9)
    (ok9_1 : ¬d01 → ¬d03 → ¬d10 → ¬d30 → ¬h01 → ¬h03 → p9)
    (ok9_2 : ¬d01 → ¬d10 → ¬d13 → ¬d31 → ¬h01 → ¬h13 → p9)
    (no0 : d10 → False)
    (no1 : h01 → False)
    (no2 : d01 → d12 → False)
    (no3 : d02 → d12 → False)
    (no4 : d02 → d21 → False)
    (no5 : d02 → h12 → False)
    (no6 : d12 → h02 → False)
    (no7 : d13 → d30 → False)
    (no8 : d30 → d31 → False)
    (no9 : d30 → h13 → False)
    (no10 : d31 → h03 → False)
    (no11 : h02 → h12 → False)
    (no12 : d01 → d02 → d03 → False)
    (no13 : d01 → d02 → d30 → False)
    (no14 : d01 → d02 → d31 → False)
    (no15 : d01 → d02 → d32 → False)
    (no16 : d01 → d02 → h03 → False)
    (no17 : d01 → d02 → h13 → False)
    (no18 : d01 → d02 → h23 → False)
    (no19 : d01 → d03 → d20 → False)
    (no20 : d01 → d03 → d21 → False)
    (no21 : d01 → d03 → d23 → False)
    (no22 : d01 → d03 → d32 → False)
    (no23 : d01 → d03 → h02 → False)
    (no24 : d01 → d03 → h12 → False)
    (no25 : d01 → d03 → h23 → False)
    (no26 : d01 → d13 → d32 → False)
    (no27 : d01 → d20 → d30 → False)
    (no28 : d01 → d20 → d31 → False)
    (no29 : d01 → d20 → h03 → False)
    (no30 : d01 → d20 → h13 → False)
    (no31 : d01 → d21 → d30 → False)
    (no32 : d01 → d21 → d31 → False)
    (no33 : d01 → d21 → h03 → False)
    (no34 : d01 → d21 → h13 → False)
    (no35 : d01 → d23 → d30 → False)
    (no36 : d01 → d23 → d31 → False)
    (no37 : d01 → d23 → h03 → False)
    (no38 : d01 → d23 → h13 → False)
    (no39 : d01 → d30 → d32 → False)
    (no40 : d01 → d30 → h02 → False)
    (no41 : d01 → d30 → h12 → False)
    (no42 : d01 → d30 → h23 → False)
    (no43 : d01 → d31 → d32 → False)
    (no44 : d01 → d31 → h02 → False)
    (no45 : d01 → d31 → h12 → False)
    (no46 : d01 → d31 → h23 → False)
    (no47 : d01 → d32 → h02 → False)
    (no48 : d01 → d32 → h03 → False)
    (no49 : d01 → d32 → h12 → False)
    (no50 : d01 → d32 → h13 → False)
    (no51 : d01 → h02 → h03 → False)
    (no52 : d01 → h02 → h13 → False)
    (no53 : d01 → h02 → h23 → False)
    (no54 : d01 → h03 → h12 → False)
    (no55 : d01 → h03 → h23 → False)
    (no56 : d01 → h12 → h13 → False)
    (no57 : d01 → h12 → h23 → False)
    (no58 : d01 → h13 → h23 → False)
    (no59 : d02 → d03 → d13 → False)
    (no60 : d02 → d03 → d31 → False)
    (no61 : d02 → d03 → h13 → False)
    (no62 : d02 → d13 → d32 → False)
    (no63 : d02 → d13 → h03 → False)
    (no64 : d02 → d13 → h23 → False)
    (no65 : d02 → d23 → d31 → False)
    (no66 : d02 → d31 → d32 → False)
    (no67 : d02 → d31 → h23 → False)
    (no68 : d02 → d32 → h13 → False)
    (no69 : d02 → h03 → h13 → False)
    (no70 : d02 → h13 → h23 → False)
    (no71 : d03 → d12 → d20 → False)
    (no72 : d03 → d12 → d23 → False)
    (no73 : d03 → d12 → d31 → False)
    (no74 : d03 → d12 → h23 → False)
    (no75 : d03 → d13 → d20 → False)
    (no76 : d03 → d13 → d23 → False)
    (no77 : d03 → d13 → h02 → False)
    (no78 : d03 → d13 → h23 → False)
    (no79 : d03 → d20 → d21 → False)
    (no80 : d03 → d20 → d31 → False)
    (no81 : d03 → d20 → h12 → False)
    (no82 : d03 → d20 → h13 → False)
    (no83 : d03 → d21 → d23 → False)
    (no84 : d03 → d21 → d31 → False)
    (no85 : d03 → d21 → d32 → False)
    (no86 : d03 → d21 → h02 → False)
    (no87 : d03 → d21 → h13 → False)
    (no88 : d03 → d21 → h23 → False)
    (no89 : d03 → d23 → d31 → False)
    (no90 : d03 → d23 → h12 → False)
    (no91 : d03 → d23 → h13 → False)
    (no92 : d03 → d31 → d32 → False)
    (no93 : d03 → d31 → h02 → False)
    (no94 : d03 → d31 → h12 → False)
    (no95 : d03 → d31 → h23 → False)
    (no96 : d03 → h02 → h13 → False)
    (no97 : d03 → h12 → h13 → False)
    (no98 : d03 → h12 → h23 → False)
    (no99 : d03 → h13 → h23 → False)
    (no100 : d12 → d23 → d30 → False)
    (no101 : d12 → d23 → h03 → False)
    (no102 : d12 → h03 → h23 → False)
    (no103 : d13 → d23 → h03 → False)
    (no104 : d13 → d32 → h02 → False)
    (no105 : d13 → h02 → h23 → False)
    (no106 : d13 → h03 → h23 → False)
    (no107 : d21 → d23 → d30 → False)
    (no108 : d21 → d23 → h03 → False)
    (no109 : d21 → d30 → d32 → False)
    (no110 : d21 → d30 → h23 → False)
    (no111 : d21 → d32 → h02 → False)
    (no112 : d21 → d32 → h03 → False)
    (no113 : d21 → h02 → h23 → False)
    (no114 : d21 → h03 → h13 → False)
    (no115 : d21 → h03 → h23 → False)
    (no116 : d23 → d30 → h12 → False)
    (no117 : d23 → h03 → h12 → False)
    (no118 : d23 → h03 → h13 → False)
    (no119 : d31 → d32 → h02 → False)
    (no120 : d31 → h02 → h23 → False)
    (no121 : d32 → h02 → h13 → False)
    (no122 : h02 → h13 → h23 → False)
    (no123 : h03 → h12 → h13 → False)
    (no124 : h03 → h12 → h23 → False)
    (no125 : h03 → h13 → h23 → False)
    : (((p0 ∨ p1) ∧ ((p2 ∧ p3) ∨ (p4 ∧ p5))) ∨ (p6 ∨ (p7 ∧ p8 ∧ p9))) := by
  grind +splitImp (branches := 10000) only

/- Rational witnesses checked by reduction in the kernel. -/
theorem reject0 : checkTest ⟨.arrow 1 0, .none, .none⟩ = true := by decide +kernel
theorem reject1 : checkTest ⟨.fork 0 1, .none, .none⟩ = true := by decide +kernel
theorem reject2 : checkTest ⟨.arrow 0 1, .arrow 1 2, .none⟩ = true := by decide +kernel
theorem reject3 : checkTest ⟨.arrow 0 2, .arrow 1 2, .none⟩ = true := by decide +kernel
theorem reject4 : checkTest ⟨.arrow 0 2, .arrow 2 1, .none⟩ = true := by decide +kernel
theorem reject5 : checkTest ⟨.arrow 0 2, .fork 1 2, .none⟩ = true := by decide +kernel
theorem reject6 : checkTest ⟨.arrow 1 2, .fork 0 2, .none⟩ = true := by decide +kernel
theorem reject7 : checkTest ⟨.arrow 1 3, .arrow 3 0, .none⟩ = true := by decide +kernel
theorem reject8 : checkTest ⟨.arrow 3 0, .arrow 3 1, .none⟩ = true := by decide +kernel
theorem reject9 : checkTest ⟨.arrow 3 0, .fork 1 3, .none⟩ = true := by decide +kernel
theorem reject10 : checkTest ⟨.arrow 3 1, .fork 0 3, .none⟩ = true := by decide +kernel
theorem reject11 : checkTest ⟨.fork 0 2, .fork 1 2, .none⟩ = true := by decide +kernel
theorem reject12 : checkTest ⟨.arrow 0 1, .arrow 0 2, .arrow 0 3⟩ = true := by decide +kernel
theorem reject13 : checkTest ⟨.arrow 0 1, .arrow 0 2, .arrow 3 0⟩ = true := by decide +kernel
theorem reject14 : checkTest ⟨.arrow 0 1, .arrow 0 2, .arrow 3 1⟩ = true := by decide +kernel
theorem reject15 : checkTest ⟨.arrow 0 1, .arrow 0 2, .arrow 3 2⟩ = true := by decide +kernel
theorem reject16 : checkTest ⟨.arrow 0 1, .arrow 0 2, .fork 0 3⟩ = true := by decide +kernel
theorem reject17 : checkTest ⟨.arrow 0 1, .arrow 0 2, .fork 1 3⟩ = true := by decide +kernel
theorem reject18 : checkTest ⟨.arrow 0 1, .arrow 0 2, .fork 2 3⟩ = true := by decide +kernel
theorem reject19 : checkTest ⟨.arrow 0 1, .arrow 0 3, .arrow 2 0⟩ = true := by decide +kernel
theorem reject20 : checkTest ⟨.arrow 0 1, .arrow 0 3, .arrow 2 1⟩ = true := by decide +kernel
theorem reject21 : checkTest ⟨.arrow 0 1, .arrow 0 3, .arrow 2 3⟩ = true := by decide +kernel
theorem reject22 : checkTest ⟨.arrow 0 1, .arrow 0 3, .arrow 3 2⟩ = true := by decide +kernel
theorem reject23 : checkTest ⟨.arrow 0 1, .arrow 0 3, .fork 0 2⟩ = true := by decide +kernel
theorem reject24 : checkTest ⟨.arrow 0 1, .arrow 0 3, .fork 1 2⟩ = true := by decide +kernel
theorem reject25 : checkTest ⟨.arrow 0 1, .arrow 0 3, .fork 2 3⟩ = true := by decide +kernel
theorem reject26 : checkTest ⟨.arrow 0 1, .arrow 1 3, .arrow 3 2⟩ = true := by decide +kernel
theorem reject27 : checkTest ⟨.arrow 0 1, .arrow 2 0, .arrow 3 0⟩ = true := by decide +kernel
theorem reject28 : checkTest ⟨.arrow 0 1, .arrow 2 0, .arrow 3 1⟩ = true := by decide +kernel
theorem reject29 : checkTest ⟨.arrow 0 1, .arrow 2 0, .fork 0 3⟩ = true := by decide +kernel
theorem reject30 : checkTest ⟨.arrow 0 1, .arrow 2 0, .fork 1 3⟩ = true := by decide +kernel
theorem reject31 : checkTest ⟨.arrow 0 1, .arrow 2 1, .arrow 3 0⟩ = true := by decide +kernel
theorem reject32 : checkTest ⟨.arrow 0 1, .arrow 2 1, .arrow 3 1⟩ = true := by decide +kernel
theorem reject33 : checkTest ⟨.arrow 0 1, .arrow 2 1, .fork 0 3⟩ = true := by decide +kernel
theorem reject34 : checkTest ⟨.arrow 0 1, .arrow 2 1, .fork 1 3⟩ = true := by decide +kernel
theorem reject35 : checkTest ⟨.arrow 0 1, .arrow 2 3, .arrow 3 0⟩ = true := by decide +kernel
theorem reject36 : checkTest ⟨.arrow 0 1, .arrow 2 3, .arrow 3 1⟩ = true := by decide +kernel
theorem reject37 : checkTest ⟨.arrow 0 1, .arrow 2 3, .fork 0 3⟩ = true := by decide +kernel
theorem reject38 : checkTest ⟨.arrow 0 1, .arrow 2 3, .fork 1 3⟩ = true := by decide +kernel
theorem reject39 : checkTest ⟨.arrow 0 1, .arrow 3 0, .arrow 3 2⟩ = true := by decide +kernel
theorem reject40 : checkTest ⟨.arrow 0 1, .arrow 3 0, .fork 0 2⟩ = true := by decide +kernel
theorem reject41 : checkTest ⟨.arrow 0 1, .arrow 3 0, .fork 1 2⟩ = true := by decide +kernel
theorem reject42 : checkTest ⟨.arrow 0 1, .arrow 3 0, .fork 2 3⟩ = true := by decide +kernel
theorem reject43 : checkTest ⟨.arrow 0 1, .arrow 3 1, .arrow 3 2⟩ = true := by decide +kernel
theorem reject44 : checkTest ⟨.arrow 0 1, .arrow 3 1, .fork 0 2⟩ = true := by decide +kernel
theorem reject45 : checkTest ⟨.arrow 0 1, .arrow 3 1, .fork 1 2⟩ = true := by decide +kernel
theorem reject46 : checkTest ⟨.arrow 0 1, .arrow 3 1, .fork 2 3⟩ = true := by decide +kernel
theorem reject47 : checkTest ⟨.arrow 0 1, .arrow 3 2, .fork 0 2⟩ = true := by decide +kernel
theorem reject48 : checkTest ⟨.arrow 0 1, .arrow 3 2, .fork 0 3⟩ = true := by decide +kernel
theorem reject49 : checkTest ⟨.arrow 0 1, .arrow 3 2, .fork 1 2⟩ = true := by decide +kernel
theorem reject50 : checkTest ⟨.arrow 0 1, .arrow 3 2, .fork 1 3⟩ = true := by decide +kernel
theorem reject51 : checkTest ⟨.arrow 0 1, .fork 0 2, .fork 0 3⟩ = true := by decide +kernel
theorem reject52 : checkTest ⟨.arrow 0 1, .fork 0 2, .fork 1 3⟩ = true := by decide +kernel
theorem reject53 : checkTest ⟨.arrow 0 1, .fork 0 2, .fork 2 3⟩ = true := by decide +kernel
theorem reject54 : checkTest ⟨.arrow 0 1, .fork 0 3, .fork 1 2⟩ = true := by decide +kernel
theorem reject55 : checkTest ⟨.arrow 0 1, .fork 0 3, .fork 2 3⟩ = true := by decide +kernel
theorem reject56 : checkTest ⟨.arrow 0 1, .fork 1 2, .fork 1 3⟩ = true := by decide +kernel
theorem reject57 : checkTest ⟨.arrow 0 1, .fork 1 2, .fork 2 3⟩ = true := by decide +kernel
theorem reject58 : checkTest ⟨.arrow 0 1, .fork 1 3, .fork 2 3⟩ = true := by decide +kernel
theorem reject59 : checkTest ⟨.arrow 0 2, .arrow 0 3, .arrow 1 3⟩ = true := by decide +kernel
theorem reject60 : checkTest ⟨.arrow 0 2, .arrow 0 3, .arrow 3 1⟩ = true := by decide +kernel
theorem reject61 : checkTest ⟨.arrow 0 2, .arrow 0 3, .fork 1 3⟩ = true := by decide +kernel
theorem reject62 : checkTest ⟨.arrow 0 2, .arrow 1 3, .arrow 3 2⟩ = true := by decide +kernel
theorem reject63 : checkTest ⟨.arrow 0 2, .arrow 1 3, .fork 0 3⟩ = true := by decide +kernel
theorem reject64 : checkTest ⟨.arrow 0 2, .arrow 1 3, .fork 2 3⟩ = true := by decide +kernel
theorem reject65 : checkTest ⟨.arrow 0 2, .arrow 2 3, .arrow 3 1⟩ = true := by decide +kernel
theorem reject66 : checkTest ⟨.arrow 0 2, .arrow 3 1, .arrow 3 2⟩ = true := by decide +kernel
theorem reject67 : checkTest ⟨.arrow 0 2, .arrow 3 1, .fork 2 3⟩ = true := by decide +kernel
theorem reject68 : checkTest ⟨.arrow 0 2, .arrow 3 2, .fork 1 3⟩ = true := by decide +kernel
theorem reject69 : checkTest ⟨.arrow 0 2, .fork 0 3, .fork 1 3⟩ = true := by decide +kernel
theorem reject70 : checkTest ⟨.arrow 0 2, .fork 1 3, .fork 2 3⟩ = true := by decide +kernel
theorem reject71 : checkTest ⟨.arrow 0 3, .arrow 1 2, .arrow 2 0⟩ = true := by decide +kernel
theorem reject72 : checkTest ⟨.arrow 0 3, .arrow 1 2, .arrow 2 3⟩ = true := by decide +kernel
theorem reject73 : checkTest ⟨.arrow 0 3, .arrow 1 2, .arrow 3 1⟩ = true := by decide +kernel
theorem reject74 : checkTest ⟨.arrow 0 3, .arrow 1 2, .fork 2 3⟩ = true := by decide +kernel
theorem reject75 : checkTest ⟨.arrow 0 3, .arrow 1 3, .arrow 2 0⟩ = true := by decide +kernel
theorem reject76 : checkTest ⟨.arrow 0 3, .arrow 1 3, .arrow 2 3⟩ = true := by decide +kernel
theorem reject77 : checkTest ⟨.arrow 0 3, .arrow 1 3, .fork 0 2⟩ = true := by decide +kernel
theorem reject78 : checkTest ⟨.arrow 0 3, .arrow 1 3, .fork 2 3⟩ = true := by decide +kernel
theorem reject79 : checkTest ⟨.arrow 0 3, .arrow 2 0, .arrow 2 1⟩ = true := by decide +kernel
theorem reject80 : checkTest ⟨.arrow 0 3, .arrow 2 0, .arrow 3 1⟩ = true := by decide +kernel
theorem reject81 : checkTest ⟨.arrow 0 3, .arrow 2 0, .fork 1 2⟩ = true := by decide +kernel
theorem reject82 : checkTest ⟨.arrow 0 3, .arrow 2 0, .fork 1 3⟩ = true := by decide +kernel
theorem reject83 : checkTest ⟨.arrow 0 3, .arrow 2 1, .arrow 2 3⟩ = true := by decide +kernel
theorem reject84 : checkTest ⟨.arrow 0 3, .arrow 2 1, .arrow 3 1⟩ = true := by decide +kernel
theorem reject85 : checkTest ⟨.arrow 0 3, .arrow 2 1, .arrow 3 2⟩ = true := by decide +kernel
theorem reject86 : checkTest ⟨.arrow 0 3, .arrow 2 1, .fork 0 2⟩ = true := by decide +kernel
theorem reject87 : checkTest ⟨.arrow 0 3, .arrow 2 1, .fork 1 3⟩ = true := by decide +kernel
theorem reject88 : checkTest ⟨.arrow 0 3, .arrow 2 1, .fork 2 3⟩ = true := by decide +kernel
theorem reject89 : checkTest ⟨.arrow 0 3, .arrow 2 3, .arrow 3 1⟩ = true := by decide +kernel
theorem reject90 : checkTest ⟨.arrow 0 3, .arrow 2 3, .fork 1 2⟩ = true := by decide +kernel
theorem reject91 : checkTest ⟨.arrow 0 3, .arrow 2 3, .fork 1 3⟩ = true := by decide +kernel
theorem reject92 : checkTest ⟨.arrow 0 3, .arrow 3 1, .arrow 3 2⟩ = true := by decide +kernel
theorem reject93 : checkTest ⟨.arrow 0 3, .arrow 3 1, .fork 0 2⟩ = true := by decide +kernel
theorem reject94 : checkTest ⟨.arrow 0 3, .arrow 3 1, .fork 1 2⟩ = true := by decide +kernel
theorem reject95 : checkTest ⟨.arrow 0 3, .arrow 3 1, .fork 2 3⟩ = true := by decide +kernel
theorem reject96 : checkTest ⟨.arrow 0 3, .fork 0 2, .fork 1 3⟩ = true := by decide +kernel
theorem reject97 : checkTest ⟨.arrow 0 3, .fork 1 2, .fork 1 3⟩ = true := by decide +kernel
theorem reject98 : checkTest ⟨.arrow 0 3, .fork 1 2, .fork 2 3⟩ = true := by decide +kernel
theorem reject99 : checkTest ⟨.arrow 0 3, .fork 1 3, .fork 2 3⟩ = true := by decide +kernel
theorem reject100 : checkTest ⟨.arrow 1 2, .arrow 2 3, .arrow 3 0⟩ = true := by decide +kernel
theorem reject101 : checkTest ⟨.arrow 1 2, .arrow 2 3, .fork 0 3⟩ = true := by decide +kernel
theorem reject102 : checkTest ⟨.arrow 1 2, .fork 0 3, .fork 2 3⟩ = true := by decide +kernel
theorem reject103 : checkTest ⟨.arrow 1 3, .arrow 2 3, .fork 0 3⟩ = true := by decide +kernel
theorem reject104 : checkTest ⟨.arrow 1 3, .arrow 3 2, .fork 0 2⟩ = true := by decide +kernel
theorem reject105 : checkTest ⟨.arrow 1 3, .fork 0 2, .fork 2 3⟩ = true := by decide +kernel
theorem reject106 : checkTest ⟨.arrow 1 3, .fork 0 3, .fork 2 3⟩ = true := by decide +kernel
theorem reject107 : checkTest ⟨.arrow 2 1, .arrow 2 3, .arrow 3 0⟩ = true := by decide +kernel
theorem reject108 : checkTest ⟨.arrow 2 1, .arrow 2 3, .fork 0 3⟩ = true := by decide +kernel
theorem reject109 : checkTest ⟨.arrow 2 1, .arrow 3 0, .arrow 3 2⟩ = true := by decide +kernel
theorem reject110 : checkTest ⟨.arrow 2 1, .arrow 3 0, .fork 2 3⟩ = true := by decide +kernel
theorem reject111 : checkTest ⟨.arrow 2 1, .arrow 3 2, .fork 0 2⟩ = true := by decide +kernel
theorem reject112 : checkTest ⟨.arrow 2 1, .arrow 3 2, .fork 0 3⟩ = true := by decide +kernel
theorem reject113 : checkTest ⟨.arrow 2 1, .fork 0 2, .fork 2 3⟩ = true := by decide +kernel
theorem reject114 : checkTest ⟨.arrow 2 1, .fork 0 3, .fork 1 3⟩ = true := by decide +kernel
theorem reject115 : checkTest ⟨.arrow 2 1, .fork 0 3, .fork 2 3⟩ = true := by decide +kernel
theorem reject116 : checkTest ⟨.arrow 2 3, .arrow 3 0, .fork 1 2⟩ = true := by decide +kernel
theorem reject117 : checkTest ⟨.arrow 2 3, .fork 0 3, .fork 1 2⟩ = true := by decide +kernel
theorem reject118 : checkTest ⟨.arrow 2 3, .fork 0 3, .fork 1 3⟩ = true := by decide +kernel
theorem reject119 : checkTest ⟨.arrow 3 1, .arrow 3 2, .fork 0 2⟩ = true := by decide +kernel
theorem reject120 : checkTest ⟨.arrow 3 1, .fork 0 2, .fork 2 3⟩ = true := by decide +kernel
theorem reject121 : checkTest ⟨.arrow 3 2, .fork 0 2, .fork 1 3⟩ = true := by decide +kernel
theorem reject122 : checkTest ⟨.fork 0 2, .fork 1 3, .fork 2 3⟩ = true := by decide +kernel
theorem reject123 : checkTest ⟨.fork 0 3, .fork 1 2, .fork 1 3⟩ = true := by decide +kernel
theorem reject124 : checkTest ⟨.fork 0 3, .fork 1 2, .fork 2 3⟩ = true := by decide +kernel
theorem reject125 : checkTest ⟨.fork 0 3, .fork 1 3, .fork 2 3⟩ = true := by decide +kernel

/- Instantiate the propositional implication in the original DAG. -/
theorem conclusion (hv : Formula.ValidAll N.g (F.map N.r) (N.r 0) (N.r 1)) :
    C.Holds N.g N.r := by
  change (((N.sep0 ∨ N.sep1) ∧ ((N.sep2 ∧ N.sep3) ∨ (N.sep4 ∧ N.sep5))) ∨ (N.sep6 ∨ (N.sep7 ∧ N.sep8 ∧ N.sep9)))
  exact reason
    (N.D 0 1) (N.D 0 2) (N.D 0 3) (N.D 1 0) (N.D 1 2) (N.D 1 3)
    (N.D 2 0) (N.D 2 1) (N.D 2 3) (N.D 3 0) (N.D 3 1) (N.D 3 2)
    (N.H 0 1) (N.H 0 2) (N.H 0 3) (N.H 1 2) (N.H 1 3) (N.H 2 3)
    N.sep0 N.sep1 N.sep2 N.sep3 N.sep4
    N.sep5 N.sep6 N.sep7 N.sep8 N.sep9
    N.cut0_0 N.cut0_1 N.cut0_2 N.cut0_3 N.cut0_4
    N.cut0_5 N.cut1_0 N.cut1_1 N.cut1_2 N.cut1_3
    N.cut2_0 N.cut2_1 N.cut2_2 N.cut2_3 N.cut2_4
    N.cut2_5 N.cut3_0 N.cut3_1 N.cut3_2 N.cut3_3
    N.cut4_0 N.cut4_1 N.cut4_2 N.cut4_3 N.cut4_4
    N.cut4_5 N.cut4_6 N.cut4_7 N.cut4_8 N.cut5_0
    N.cut5_1 N.cut5_2 N.cut5_3 N.cut5_4 N.cut5_5
    N.cut6_0 N.cut7_0 N.cut7_1 N.cut8_0 N.cut8_1
    N.cut8_2 N.cut8_3 N.cut9_0 N.cut9_1 N.cut9_2
    (fun d10 => N.excludes hv _ reject0 d10 trivial trivial)
    (fun h01 => N.excludes hv _ reject1 h01 trivial trivial)
    (fun d01 d12 => N.excludes hv _ reject2 d01 d12 trivial)
    (fun d02 d12 => N.excludes hv _ reject3 d02 d12 trivial)
    (fun d02 d21 => N.excludes hv _ reject4 d02 d21 trivial)
    (fun d02 h12 => N.excludes hv _ reject5 d02 h12 trivial)
    (fun d12 h02 => N.excludes hv _ reject6 d12 h02 trivial)
    (fun d13 d30 => N.excludes hv _ reject7 d13 d30 trivial)
    (fun d30 d31 => N.excludes hv _ reject8 d30 d31 trivial)
    (fun d30 h13 => N.excludes hv _ reject9 d30 h13 trivial)
    (fun d31 h03 => N.excludes hv _ reject10 d31 h03 trivial)
    (fun h02 h12 => N.excludes hv _ reject11 h02 h12 trivial)
    (N.excludes hv _ reject12)
    (N.excludes hv _ reject13)
    (N.excludes hv _ reject14)
    (N.excludes hv _ reject15)
    (N.excludes hv _ reject16)
    (N.excludes hv _ reject17)
    (N.excludes hv _ reject18)
    (N.excludes hv _ reject19)
    (N.excludes hv _ reject20)
    (N.excludes hv _ reject21)
    (N.excludes hv _ reject22)
    (N.excludes hv _ reject23)
    (N.excludes hv _ reject24)
    (N.excludes hv _ reject25)
    (N.excludes hv _ reject26)
    (N.excludes hv _ reject27)
    (N.excludes hv _ reject28)
    (N.excludes hv _ reject29)
    (N.excludes hv _ reject30)
    (N.excludes hv _ reject31)
    (N.excludes hv _ reject32)
    (N.excludes hv _ reject33)
    (N.excludes hv _ reject34)
    (N.excludes hv _ reject35)
    (N.excludes hv _ reject36)
    (N.excludes hv _ reject37)
    (N.excludes hv _ reject38)
    (N.excludes hv _ reject39)
    (N.excludes hv _ reject40)
    (N.excludes hv _ reject41)
    (N.excludes hv _ reject42)
    (N.excludes hv _ reject43)
    (N.excludes hv _ reject44)
    (N.excludes hv _ reject45)
    (N.excludes hv _ reject46)
    (N.excludes hv _ reject47)
    (N.excludes hv _ reject48)
    (N.excludes hv _ reject49)
    (N.excludes hv _ reject50)
    (N.excludes hv _ reject51)
    (N.excludes hv _ reject52)
    (N.excludes hv _ reject53)
    (N.excludes hv _ reject54)
    (N.excludes hv _ reject55)
    (N.excludes hv _ reject56)
    (N.excludes hv _ reject57)
    (N.excludes hv _ reject58)
    (N.excludes hv _ reject59)
    (N.excludes hv _ reject60)
    (N.excludes hv _ reject61)
    (N.excludes hv _ reject62)
    (N.excludes hv _ reject63)
    (N.excludes hv _ reject64)
    (N.excludes hv _ reject65)
    (N.excludes hv _ reject66)
    (N.excludes hv _ reject67)
    (N.excludes hv _ reject68)
    (N.excludes hv _ reject69)
    (N.excludes hv _ reject70)
    (N.excludes hv _ reject71)
    (N.excludes hv _ reject72)
    (N.excludes hv _ reject73)
    (N.excludes hv _ reject74)
    (N.excludes hv _ reject75)
    (N.excludes hv _ reject76)
    (N.excludes hv _ reject77)
    (N.excludes hv _ reject78)
    (N.excludes hv _ reject79)
    (N.excludes hv _ reject80)
    (N.excludes hv _ reject81)
    (N.excludes hv _ reject82)
    (N.excludes hv _ reject83)
    (N.excludes hv _ reject84)
    (N.excludes hv _ reject85)
    (N.excludes hv _ reject86)
    (N.excludes hv _ reject87)
    (N.excludes hv _ reject88)
    (N.excludes hv _ reject89)
    (N.excludes hv _ reject90)
    (N.excludes hv _ reject91)
    (N.excludes hv _ reject92)
    (N.excludes hv _ reject93)
    (N.excludes hv _ reject94)
    (N.excludes hv _ reject95)
    (N.excludes hv _ reject96)
    (N.excludes hv _ reject97)
    (N.excludes hv _ reject98)
    (N.excludes hv _ reject99)
    (N.excludes hv _ reject100)
    (N.excludes hv _ reject101)
    (N.excludes hv _ reject102)
    (N.excludes hv _ reject103)
    (N.excludes hv _ reject104)
    (N.excludes hv _ reject105)
    (N.excludes hv _ reject106)
    (N.excludes hv _ reject107)
    (N.excludes hv _ reject108)
    (N.excludes hv _ reject109)
    (N.excludes hv _ reject110)
    (N.excludes hv _ reject111)
    (N.excludes hv _ reject112)
    (N.excludes hv _ reject113)
    (N.excludes hv _ reject114)
    (N.excludes hv _ reject115)
    (N.excludes hv _ reject116)
    (N.excludes hv _ reject117)
    (N.excludes hv _ reject118)
    (N.excludes hv _ reject119)
    (N.excludes hv _ reject120)
    (N.excludes hv _ reject121)
    (N.excludes hv _ reject122)
    (N.excludes hv _ reject123)
    (N.excludes hv _ reject124)
    (N.excludes hv _ reject125)

end Net

theorem necessary : Formula.Necessary F C := by
  intro n G hG r hr hv
  obtain ⟨rank, lt⟩ := hG
  exact Net.conclusion ⟨G,r,hr,rank,lt⟩ hv

end IdTheory.Discovered.Shape59

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape59.F IdTheory.Discovered.Shape59.C :=
  IdTheory.Discovered.Shape59.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape59.F IdTheory.Discovered.Shape59.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape59.necessary

#print axioms IdTheory.Discovered.Shape59.necessary
