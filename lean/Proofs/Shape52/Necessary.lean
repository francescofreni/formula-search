import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape52

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b) (sum_{t} P(t | a, b) P(y | a, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 ∅) (.sum {0} (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2}))))))

/-- The criterion: ((({Y} ⊥ {T} | {A} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {} in G) ∨ ({A} ⊥ {Y} | {} in G)) ∧ (({A} ⊥ {B} | {} in G) ∨ ({T} ⊥ {B} | {A} in G))) ∨ (({T} ⊥ {A} | {B} in G) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [0] [3] [2])))) (.and (.dsep ⟨[], []⟩ [0] [2] [3]) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], [2]⟩ [2] [1] [0]))))))

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

/-
The proof works backwards from validity.

* Draw.invalid compares exact integer weights at t = y = true. The
  four role kernels use denominator 25 and each extra bit is fair.
* Net.draw realizes these weights on any DAG containing the required
  paths. The auxiliary vertices carry tuples of bits. The theorem
  weak_valid justifies deterministic routing by perturbing the tables.
* The ban lemmas rule out specific conjunctions of paths. In their
  names XY means a directed wire from X to Y and xy a hidden fork.
* The last part starts from moral separation. It bounds the possible
  directed paths and shared ancestors by disjunctions of conjunctions
  of wires and forks. Theorem reduction combines the bounds for C.
-/

abbrev R := Fin 4
abbrev J (m : ℕ) := R ⊕ Fin m
abbrev Bits (m : ℕ) := J m → Bool
abbrev Kit (m : ℕ) := R → List (J m)
variable {m n : ℕ}

def config (t y a b : Bool) (z : Fin m → Bool) : Bits m :=
  Sum.elim (fun i => if i = 0 then t else if i = 1 then y else if i = 2 then a else b) z

-- The cap keeps both outcomes positive for any list of inputs.
def wt (K : Kit m) (z : Bits m) (i : R) (v : Bool) : ℕ :=
  let q := min 24 ((1 + ((K i).map fun j => (z j).toNat).sum)^2)
  if v then q else 25 - q

def obs (K : Kit m) (z : Bits m) (d : Bool) : ℕ :=
  (if d then 1 else wt K z 0 (z (.inl 0))) * wt K z 1 (z (.inl 1)) *
   wt K z 2 (z (.inl 2)) * wt K z 3 (z (.inl 3))

def total : (l : ℕ) → ((Fin l → Bool) → ℕ) → ℕ
  | 0, f => f (fun _ => false)
  | l+1, f => total l (fun v => f (Fin.cons true v)) +
              total l (fun v => f (Fin.cons false v))

def cell (K : Kit m) (d t y a b : Bool) : ℕ :=
  total m (fun z => obs K (config t y a b z) d)

def pick (v : Option Bool) (f : Bool → ℕ) : ℕ :=
  match v with
  | none => f true + f false
  | some b => f b

def mass (K : Kit m) (t y a b : Option Bool) : ℕ :=
  pick t fun i => pick y fun j => pick a fun k => pick b fun l =>
    cell K false i j k l

-- Numerator and denominator pairs need no cancellation. Represents
-- proves the interpretation of the arithmetic used by differs.
abbrev Fr := ℕ × ℕ
def times (x y : Fr) : Fr := (x.1*y.1, x.2*y.2)
def plus (x y : Fr) : Fr := (x.1*y.2 + y.1*x.2, x.2*y.2)
def both (f : Bool → Fr) : Fr := plus (f true) (f false)

def lhs (K : Kit m) : Fr :=
  let p := mass K
  both fun b => both fun a =>
    times (p true none a none, p true none none none)
    (times (p none none none b, p none none none none)
      (both fun t => times (p t none a b, p none none a b)
                           (p t true a none, p t none a none)))

def rhs (K : Kit m) : Fr :=
  (pick none fun a => pick none fun b => cell K true true true a b, 25^3*2^m)

def differs (K : Kit m) : Bool :=
  (lhs K).1 * (rhs K).2 != (rhs K).1 * (lhs K).2

noncomputable section

-- Right limits at zero for finite expressions.
def Lim (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, 0 < x → x < δ → |f x - a| < ε

variable {f g : ℝ → ℝ} {a b : ℝ}

theorem lc (x : ℝ) : Lim (fun _ => x) x := by
  intro e he
  exact ⟨1, one_pos, fun _ _ _ => by simpa⟩

theorem lid : Lim (fun x => x) 0 := by
  intro e he
  exact ⟨e, he, fun x hx h => by simpa [abs_of_pos hx]⟩

theorem Lim.add (h : Lim f a) (k : Lim g b) : Lim (fun x => f x + g x) (a+b) := by
  intro e he
  obtain ⟨d,hd,H⟩ := h (e/2) (by linarith)
  obtain ⟨c,hc,K⟩ := k (e/2) (by linarith)
  refine ⟨min d c, lt_min hd hc, fun x hx h' => ?_⟩
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans_lt (by linarith [H x hx (lt_min_iff.mp h').1, K x hx (lt_min_iff.mp h').2])

theorem Lim.mul (h : Lim f a) (k : Lim g b) : Lim (fun x => f x * g x) (a*b) := by
  intro e he
  have pa : 0 < |a| + 1 := by linarith [abs_nonneg a]
  have pb : 0 < |b| + 1 := by linarith [abs_nonneg b]
  obtain ⟨d,hd,H⟩ := h (min 1 (e/2/(|b|+1))) (lt_min one_pos (div_pos (by linarith) pb))
  obtain ⟨c,hc,K⟩ := k (e/2/(|a|+1)) (div_pos (by linarith) pa)
  refine ⟨min d c, lt_min hd hc, fun x hx h' => ?_⟩
  obtain ⟨u,v⟩ := lt_min_iff.mp (H x hx (lt_min_iff.mp h').1)
  have w := K x hx (lt_min_iff.mp h').2
  rw [show f x * g x - a*b = (g x - b)*f x + (f x - a)*b by ring]
  apply (abs_add_le _ _).trans_lt
  rw [abs_mul, abs_mul]
  have h₁ := mul_le_mul_of_nonneg_left
    (show |f x| ≤ |a| + 1 by linarith [abs_sub_abs_le_abs_sub (f x) a]) (abs_nonneg (g x-b))
  have h₂ := mul_le_mul_of_nonneg_left (show |b| ≤ |b|+1 by linarith) (abs_nonneg (f x-a))
  linarith [(lt_div_iff₀ pa).mp w, (lt_div_iff₀ pb).mp v]

theorem Lim.inv (h : Lim f a) (p : 0 < a) : Lim (fun x => (f x)⁻¹) a⁻¹ := by
  intro e he
  have u : 0 < a/2 := by linarith
  obtain ⟨d,hd,H⟩ := h (min (a/2) (e*(a/2*a))) (lt_min u (mul_pos he (mul_pos u p)))
  refine ⟨d,hd,fun x hx xd => ?_⟩
  obtain ⟨s,t⟩ := lt_min_iff.mp (H x hx xd)
  have v : a/2 < f x := by linarith [(abs_lt.mp s).1]
  have q := u.trans v
  change |(f x)⁻¹ - a⁻¹| < e
  rw [inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ q.ne' p.ne', one_mul, mul_one,
    abs_div, abs_sub_comm, abs_of_pos (mul_pos q p)]
  exact (div_lt_iff₀ (mul_pos q p)).mpr (t.trans (mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_right v p) he))

theorem Lim.div (h : Lim f a) (k : Lim g b) (p : 0 < b) :
    Lim (fun x => f x / g x) (a/b) := by
  simp only [div_eq_mul_inv]
  exact h.mul (k.inv p)

theorem Lim.eq (h : Lim f a) (k : Lim g b) (E : ∀ x, 0 < x → x < 1 → f x = g x) : a = b := by
  by_contra hn
  have he := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨d,hd,H⟩ := h (|a-b|/2) (by linarith)
  obtain ⟨c,hc,K⟩ := k (|a-b|/2) (by linarith)
  obtain ⟨x,hx,h'⟩ := exists_between (lt_min one_pos (lt_min hd hc))
  obtain ⟨x1,x2⟩ := lt_min_iff.mp h'
  specialize H x hx (lt_min_iff.mp x2).1
  rw [E x hx x1, abs_sub_comm] at H
  linarith [abs_sub_le a (g x) b, K x hx (lt_min_iff.mp x2).2]

theorem lsum {I : Type} (s : Finset I) {u : ℝ → I → ℝ} {v : I → ℝ}
    (h : ∀ i, Lim (fun x => u x i) (v i)) : Lim (fun x => ∑ i ∈ s, u x i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact lc _
  | @insert i s hi ih => simp only [sum_insert hi]; exact (h i).add ih

theorem lprod {I : Type} (s : Finset I) {u : ℝ → I → ℝ} {v : I → ℝ}
    (h : ∀ i, Lim (fun x => u x i) (v i)) : Lim (fun x => ∏ i ∈ s, u x i) (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact lc _
  | @insert i s hi ih => simp only [prod_insert hi]; exact (h i).mul ih

variable {G : Graph (Fin n)} {r : R → Fin n} {c : Fin n → ℕ}
abbrev Val (c : Fin n → ℕ) (i : Fin n) := Fin (c i)
abbrev State (c : Fin n → ℕ) := ∀ i, Val c i

structure Weak (G : Graph (Fin n)) (c : Fin n → ℕ) where
  tab : ∀ i, State c → Val c i → ℝ
  loc : ∀ i x x', (∀ j ∈ G i, x j = x' j) → tab i x = tab i x'
  nn : ∀ i x v, 0 ≤ tab i x v
  norm : ∀ i x, ∑ v, tab i x v = 1

def Weak.law (M : Weak G c) (x : State c) := ∏ i, M.tab i x (x i)
def Weak.act (M : Weak G c) (t : Fin n) (x₀ x : State c) :=
  if x t = x₀ t then ∏ i ∈ univ \ {t}, M.tab i x (x i) else 0

def mix (M : Weak G c) (e : ℝ) (i : Fin n) (x : State c) (v : Val c i) :=
  (1 + e * (-1)) * M.tab i x v + e * (c i : ℝ)⁻¹

def approx (M : Weak G c) (e : ℝ) (h : 0 < e) (h' : e < 1) : Model G (Val c) where
  cpt := mix M e
  local_ i x x' u := by funext v; simp only [mix, M.loc i x x' u]
  pos i x v := by
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (M.nn ..))
      (mul_pos h (inv_pos.mpr (Nat.cast_pos.mpr (Fin.pos v))))
  norm i x := by
    have p : (c i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Fin.pos (x i))).ne'
    simp only [mix, sum_add_distrib, ← mul_sum, M.norm, sum_const, card_univ,
      Val, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_inv_cancel₀ p]
    ring

-- Positivity is needed only for the margins in the denominators.
-- All of these are margins on roles, even inside the sum over T.
theorem weak_valid (M : Weak G c) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hp : ∀ S ⊆ univ.image r, ∀ x, 0 < marg M.law S x)
    (x : State c) :
    (F.map r).eval M.law x = marg (M.act (r 0) x) {r 1} x := by
  let P := fun e z => ∏ i, mix M e i z (z i)
  let D := fun e (z : State c) => if z (r 0) = x (r 0) then
    ∏ i ∈ univ \ {r 0}, mix M e i z (z i) else 0
  have ht : ∀ i (z : State c), Lim (fun e => mix M e i z (z i)) (M.tab i z (z i)) := by
    intro i z
    have h := (((lc 1).add (lid.mul (lc (-1)))).mul (lc (M.tab i z (z i)))).add
      (lid.mul (lc (c i : ℝ)⁻¹))
    simpa only [mix, zero_mul, add_zero, one_mul] using h
  have lm : ∀ S (z : State c), Lim (fun e => marg (P e) S z) (marg M.law S z) := by
    intro S z
    unfold marg P Weak.law
    apply lsum
    intro w
    apply lprod
    exact fun i => ht i w
  have lcond : ∀ s (U : Finset R) z, Lim
      (fun e => cond (P e) {r s} (U.image r) z) (cond M.law {r s} (U.image r) z) :=
    fun s U z => (lm _ _).div (lm _ _) (hp _ (image_mono r (subset_univ _)) _)
  have lf : Lim (fun e => (F.map r).eval (P e) x) ((F.map r).eval M.law x) := by
    simp only [F, Formula.map, Formula.eval_mul, Formula.eval_sum, Formula.eval_prob]
    apply lsum
    intro z
    apply (lcond _ _ _).mul
    apply (lcond _ _ _).mul
    apply lsum
    intro w
    exact (lcond _ _ _).mul (lcond _ _ _)
  have ld : Lim (fun e => marg (D e) {r 1} x) (marg (M.act (r 0) x) {r 1} x) := by
    unfold marg D Weak.act
    apply lsum
    intro w
    by_cases hw : w (r 0) = x (r 0)
    · simp only [ite_eq_left hw]
      apply lprod
      exact fun i => ht i w
    · simp only [ite_eq_right hw]; exact lc _
  apply lf.eq ld
  intro e h h'
  have eq : D e = (approx M e h h').doJoint {r 0} x := by
    funext z
    simp [D, Model.doJoint, approx]
  rw [eq]
  exact hv c (approx M e h h') x

theorem splitBit {l : ℕ} (f : (Fin (l+1) → Bool) → ℕ) :
    ∑ z, f z = ∑ b : Bool, ∑ z : Fin l → Bool, f (Fin.cons b z) := by
  rw [← (Fin.consEquiv (fun _ : Fin (l+1) => Bool)).sum_comp f, Fintype.sum_prod_type]
  rfl

theorem total_eq (l : ℕ) (f : (Fin l → Bool) → ℕ) : total l f = ∑ z, f z := by
  induction l with
  | zero => rw [Fintype.sum_unique, total]; exact congrArg f (Subsingleton.elim _ _)
  | succ l ih => rw [total, ih, ih, splitBit f, Fintype.sum_bool]

theorem bitsum (f : Bits m → ℕ) :
    ∑ z, f z = ∑ t, ∑ y, ∑ a, ∑ b, ∑ z, f (config t y a b z) := by
  rw [← (Equiv.sumArrowEquivProdArrow R (Fin m) Bool).symm.sum_comp f, Fintype.sum_prod_type]
  simp only [R, splitBit, Fintype.sum_unique]
  iterate 5 (apply sum_congr rfl; intro i _)
  congr 1
  funext i
  cases i with
  | inl i => revert i; simp only [Fin.forall_fin_succ]; exact ⟨rfl,rfl,rfl,rfl,fun i => Fin.elim0 i⟩
  | inr i => rfl

theorem wt_pos (K : Kit m) (z : Bits m) (i : R) (v : Bool) : 0 < wt K z i v := by
  simp only [wt]
  have : 0 < (1+((K i).map fun j => (z j).toNat).sum)^2 := Nat.pow_pos (by omega)
  split <;> omega

theorem obs_pos (K : Kit m) (z : Bits m) (d : Bool) : 0 < obs K z d := by
  unfold obs
  apply Nat.mul_pos _ (wt_pos ..)
  apply Nat.mul_pos _ (wt_pos ..)
  apply Nat.mul_pos _ (wt_pos ..)
  split
  · exact Nat.zero_lt_one
  · exact wt_pos ..

theorem pick_pos (v : Option Bool) (f : Bool → ℕ) (h : ∀ i, 0 < f i) : 0 < pick v f := by
  cases v
  · exact add_pos (h _) (h _)
  · exact h _

theorem mass_pos (K : Kit m) (t y a b : Option Bool) : 0 < mass K t y a b := by
  unfold mass
  iterate 4 (apply pick_pos; intro)
  unfold cell
  rw [total_eq]
  exact sum_pos (fun _ _ => obs_pos ..) univ_nonempty

def accepts (v : Option Bool) (b : Bool) : Prop := ∀ i, v = some i → b = i
instance (v : Option Bool) (b : Bool) : Decidable (accepts v b) := by unfold accepts; infer_instance

def hit (t y a b : Option Bool) (z : Bits m) :=
  accepts t (z (.inl 0)) ∧ accepts y (z (.inl 1)) ∧
  accepts a (z (.inl 2)) ∧ accepts b (z (.inl 3))
instance (t y a b : Option Bool) (z : Bits m) : Decidable (hit t y a b z) := by
  unfold hit; infer_instance

theorem sum_pick (v : Option Bool) (f : Bool → ℕ) :
    (∑ x, if accepts v x then f x else 0) = pick v f := by
  cases v <;> simp [pick, accepts]

theorem count (K : Kit m) (d : Bool) (t y a b : Option Bool) :
    (∑ z, if hit t y a b z then obs K z d else 0) =
    pick t fun i => pick y fun j => pick a fun k => pick b fun l => cell K d i j k l := by
  rw [bitsum]
  have hh : ∀ i j k l (z : Fin m → Bool), hit t y a b (config i j k l z) ↔
    accepts t i ∧ accepts y j ∧ accepts a k ∧ accepts b l := by
    intros; rfl
  simp only [hh, ite_and, ← ite_sum_zero, sum_pick, cell, total_eq]

def Represents (p : Fr) (x : ℝ) := 0 < p.2 ∧ (p.1 : ℝ) / p.2 = x

theorem Represents.mul {p q : Fr} {x y : ℝ} (h : Represents p x) (k : Represents q y) :
    Represents (times p q) (x*y) := by
  refine ⟨Nat.mul_pos h.1 k.1, ?_⟩
  simp only [times, Nat.cast_mul, ← h.2, ← k.2, div_mul_div_comm]

theorem Represents.sum {p : Bool → Fr} {x : Bool → ℝ} (h : ∀ i, Represents (p i) (x i)) :
    Represents (both p) (∑ i, x i) := by
  refine ⟨Nat.mul_pos (h true).1 (h false).1, ?_⟩
  simp only [both, plus, Nat.cast_add, Nat.cast_mul, Fintype.sum_bool, ← (h true).2, ← (h false).2]
  rw [div_add_div _ _ (Nat.cast_pos.mpr (h true).1).ne' (Nat.cast_pos.mpr (h false).1).ne',
    mul_comm ((p false).1 : ℝ)]

theorem same {p q : Fr} {x : ℝ} (h : Represents p x) (k : Represents q x) :
    p.1 * q.2 = q.1 * p.2 := by
  have u := (div_eq_div_iff (Nat.cast_pos.mpr h.1 : (0:ℝ) < _).ne'
    (Nat.cast_pos.mpr k.1).ne').mp (h.2.trans k.2.symm)
  exact_mod_cast u

def den (m : ℕ) (d : Bool) : ℕ := (if d then 25^3 else 25^4) * 2^m

theorem den_pos (m : ℕ) (d : Bool) : 0 < den m d := by
  unfold den
  exact Nat.mul_pos (by split <;> decide) (Nat.pow_pos (by decide))

def price (K : Kit m) (d : Bool) (z : Bits m) : ℝ :=
  if d = true → z (.inl 0) = true then (obs K z d : ℝ) / den m d else 0

-- A realization on the original graph, including the law after
-- intervention. The push identity accounts for every full assignment.
structure Draw (G : Graph (Fin n)) (r : R → Fin n) (c : Fin n → ℕ) (K : Kit m) where
  M : Weak G c
  read : ∀ i, Bool ≃ Val c (r i)
  enc : Bits m → State c
  atR : ∀ z i, enc z (r i) = read i (z (.inl i))
  push : ∀ (d : Bool) (x₀ : State c), x₀ (r 0) = read 0 true →
    ∀ x, (if d then M.act (r 0) x₀ x else M.law x) =
      ∑ z, if enc z = x then price K d z else 0

variable {K : Kit m}

theorem Draw.margin (D : Draw G r c K) (d : Bool) (x₀ : State c)
    (h : x₀ (r 0) = D.read 0 true) (x : State c) (S : Finset (Fin n))
    (t y a b : Option Bool) (e : ∀ z, ((∀ i ∈ S, D.enc z i = x i) ∧
      (d = true → z (.inl 0) = true)) ↔ hit t y a b z) :
    marg (if d then D.M.act (r 0) x₀ else D.M.law) S x =
      (↑(pick t fun i => pick y fun j => pick a fun k => pick b fun l =>
        cell K d i j k l) : ℝ) / den m d := by
  rw [← count, Nat.cast_sum, sum_div]
  unfold marg
  simp only [ite_apply, D.push d x₀ h]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  simp only [sum_ite_eq, mem_filter, mem_univ, true_and]
  simp only [price, ← ite_and, e, Nat.cast_ite, Nat.cast_zero, ite_div, zero_div]

theorem Draw.positive (D : Draw G r c K) (S : Finset (Fin n)) (hs : S ⊆ univ.image r)
    (x : State c) : 0 < marg D.M.law S x := by
  let x₀ := D.enc (fun _ => true)
  have e : x₀ (r 0) = D.read 0 true := D.atR _ _
  let z : Bits m := Sum.elim (fun i => (D.read i).symm (x (r i))) (fun _ => false)
  have ht : ∀ i, D.enc z (r i) = x (r i) := fun i => by
    rw [D.atR]; exact (D.read i).apply_symm_apply _
  apply sum_pos' (fun w _ => prod_nonneg (fun i _ => D.M.nn i w _))
  refine ⟨D.enc z, ?_, ?_⟩
  · simp only [mem_filter, mem_univ, true_and]
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp (hs hi)
    exact ht j
  · change 0 < D.M.law _
    rw [show D.M.law (D.enc z) = _ from D.push false x₀ e (D.enc z)]
    apply sum_pos'
    · intro w _
      simp [price]; split <;> first | exact le_rfl | exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact ⟨z,mem_univ _, by simp [price]; exact div_pos (Nat.cast_pos.mpr (obs_pos ..)) (Nat.cast_pos.mpr (den_pos ..))⟩

theorem Draw.leftSide (D : Draw G r c K) (hr : Function.Injective r)
    (x : State c) (h : x (r 0) = D.read 0 true) (g : x (r 1) = D.read 1 true) :
    Represents (lhs K) ((F.map r).eval D.M.law x) := by
  have hc : ∀ (s u : Finset (Fin n)) (w : State c) t y a b T Y A B,
      (∀ z, (∀ i ∈ s ∪ u, D.enc z i = w i) ↔ hit t y a b z) →
      (∀ z, (∀ i ∈ u, D.enc z i = w i) ↔ hit T Y A B z) →
      Represents (mass K t y a b, mass K T Y A B) (cond D.M.law s u w) := by
    intro s u w t y a b T Y A B hu hv
    have mm : ∀ s t y a b, (∀ z, (∀ i ∈ s, D.enc z i = w i) ↔ hit t y a b z) →
        marg D.M.law s w = (mass K t y a b : ℝ) / den m false := fun s t y a b he =>
      D.margin false x h w s t y a b (by simp [he])
    refine ⟨mass_pos .., ?_⟩
    rw [cond, mm _ _ _ _ _ hu, mm _ _ _ _ _ hv, div_div_div_cancel_right₀
      (Nat.cast_pos.mpr (den_pos ..)).ne']
  have ne : r 2 ∉ ({r 3} : Finset _) := by simp [hr.eq_iff]
  have one : ∀ i (w : State c) (f : State c → ℝ), (∑ z ∈ off {r i} w, f z) =
      ∑ b, f (Function.update w (r i) (D.read i b)) := by
    intro i w f
    rw [← insert_empty_eq, sum_off_insert (notMem_empty _), off_empty, sum_singleton]
    exact ((D.read i).sum_comp _).symm
  simp only [F, Formula.map, image_insert, image_singleton, image_empty, Formula.eval_mul,
    Formula.eval_prob, Formula.eval_sum, ← off.eq_def, sum_off_insert ne, one, lhs]
  apply Represents.sum
  intro b
  rw [← (D.read 2).sum_comp]
  apply Represents.sum
  intro a
  apply Represents.mul
  · apply hc <;> intro z <;>
      simp [hit, accepts, D.atR, Function.update_of_ne, hr.eq_iff, h, and_comm]
  apply Represents.mul
  · apply hc <;> intro z <;>
      simp [hit, accepts, D.atR, Function.update_of_ne, hr.eq_iff]
  apply Represents.sum
  intro t
  apply Represents.mul <;> apply hc <;> intro z <;>
    simp [hit, accepts, D.atR, Function.update_of_ne, hr.eq_iff, g, and_comm, and_left_comm]

theorem Draw.invalid (D : Draw G r c K) (hr : Function.Injective r)
    (hd : differs K = true) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : False := by
  let x := D.enc (fun _ => true)
  have h : x (r 0) = D.read 0 true := D.atR _ _
  have g : x (r 1) = D.read 1 true := D.atR _ _
  have he := D.leftSide hr x h g
  rw [weak_valid D.M hv D.positive x] at he
  have hh : Represents (rhs K) (marg (D.M.act (r 0) x) {r 1} x) := by
    refine ⟨den_pos m true, ?_⟩
    exact (D.margin true x h x {r 1} true true none none (by
      intro z; simp [hit, accepts, D.atR, g, and_comm])).symm
  simp [differs, same he hh] at hd

-- Paths with no role in their interior.
def Hidden (r : R → Fin n) (u : Fin n) := ∀ i, u ≠ r i

inductive Wire (G : Graph (Fin n)) (r : R → Fin n) (u : Fin n) : Fin n → Prop
  | edge {v} : u ∈ G v → Wire G r u v
  | step {v w} : Wire G r u v → Hidden r v → v ∈ G w → Wire G r u w

def Arrow (G : Graph (Fin n)) (r : R → Fin n) (i j : R) := Wire G r (r i) (r j)
def Fork (G : Graph (Fin n)) (r : R → Fin n) (i j : R) :=
  ∃ u, Hidden r u ∧ Wire G r u (r i) ∧ Wire G r u (r j)

structure Net (G : Graph (Fin n)) (r : R → Fin n) (K : Kit m) where
  inj : Function.Injective r
  src : Fin m → Fin n
  hid : ∀ j, Hidden r (src j)
  inputs : ∀ i, ∀ j ∈ K i, Wire G r (Sum.elim r src j) (r i)

namespace Net
variable {K : Kit m} (N : Net G r K)

def root := Sum.elim r N.src

theorem root_eq (j : J m) (i : R) : N.root j = r i ↔ j = .inl i := by
  cases j with
  | inl k => simp [root, N.inj.eq_iff]
  | inr k => simp [root, N.hid k i]

-- Each coordinate is indexed by its source bit. A role keeps its
-- own bit alone. Other nodes also carry every bit that can reach
-- them without passing through another role.
def slots (i : Fin n) : Finset (J m) := by
  classical
  exact univ.filter fun j => N.root j = i ∨ Hidden r i ∧ Wire G r (N.root j) i

theorem mem (i : Fin n) (j : J m) :
    j ∈ N.slots i ↔ N.root j = i ∨ Hidden r i ∧ Wire G r (N.root j) i := by
  classical
  simp [slots]

theorem unique (i : R) (j : ↥(N.slots (r i))) : j.val = .inl i := by
  rcases (N.mem _ _).mp j.property with h | h
  · exact (N.root_eq _ _).mp h
  · exact (h.1 i rfl).elim

def size (i : Fin n) := Fintype.card (↥(N.slots i) → Bool)
def pack (i : Fin n) : (↥(N.slots i) → Bool) ≃ Val N.size i := Fintype.equivFin _
def code (z : Bits m) : State N.size := fun i => N.pack i (fun j => z j.val)
def bit (x : State N.size) (i : Fin n) (j : J m) (h : j ∈ N.slots i) :=
  (N.pack i).symm (x i) ⟨j,h⟩

theorem bit_code (z : Bits m) (i : Fin n) (j : J m) (h : j ∈ N.slots i) :
    N.bit (N.code z) i j h = z j := by simp [bit, code]

def atRoot (j : J m) : ↥(N.slots (N.root j)) := ⟨j,(N.mem _ _).mpr (.inl rfl)⟩

def decode (x : State N.size) : Bits m := fun j =>
  N.bit x (N.root j) j (N.atRoot j).property

theorem decode_code (z : Bits m) : N.decode (N.code z) = z := by
  funext j; exact N.bit_code ..

def reader (i : R) : Bool ≃ Val N.size (r i) where
  toFun b := N.pack (r i) (fun _ => b)
  invFun v := (N.pack (r i)).symm v (N.atRoot (.inl i))
  left_inv b := by simp
  right_inv v := by
    apply (N.pack (r i)).symm.injective
    rw [Equiv.symm_apply_apply]
    funext j
    exact congrArg ((N.pack (r i)).symm v) (Subtype.ext (N.unique i j).symm)

theorem reader_code (z : Bits m) (i : R) :
    N.code z (r i) = N.reader i (z (.inl i)) := by
  apply congrArg (N.pack (r i))
  funext j
  exact congrArg z (N.unique i j)

theorem avail {j : J m} {i : Fin n} (h : Wire G r (N.root j) i) :
    ∃ p, p ∈ G i ∧ j ∈ N.slots p := by
  cases h with
  | edge e => exact ⟨_, e, (N.atRoot j).property⟩
  | step w a e => exact ⟨_, e, (N.mem _ _).mpr (.inr ⟨a,w⟩)⟩

def grab (i : Fin n) (x : State N.size) : Bits m := by
  classical
  exact fun j => if h : Wire G r (N.root j) i then
    N.bit x (N.avail h).choose j (N.avail h).choose_spec.2 else false

theorem grab_local (i : Fin n) (x y : State N.size) (e : ∀ p ∈ G i, x p = y p) :
    N.grab i x = N.grab i y := by
  classical
  funext j
  unfold grab
  split
  · rename_i h
    unfold bit
    rw [e _ (N.avail h).choose_spec.1]
  · rfl

theorem grab_code {i : Fin n} {j : J m} (z : Bits m) (h : Wire G r (N.root j) i) :
    N.grab i (N.code z) j = z j := by
  classical
  simp [grab, h, bit_code]

def fresh (K : Kit m) (z : Bits m) (j : J m) (v : Bool) : ℝ :=
  Sum.elim (fun i => (wt K z i v : ℝ) / 25) (fun _ => 1 / 2) j

def slotLaw (i : Fin n) (x : State N.size) (j : ↥(N.slots i)) (v : Bool) : ℝ :=
  if N.root j.val = i then fresh K (N.grab i x) j.val v
  else if v = N.grab i x j.val then 1 else 0

theorem slot_norm (i : Fin n) (x : State N.size) (j : ↥(N.slots i)) :
    ∑ v, N.slotLaw i x j v = 1 := by
  unfold slotLaw
  by_cases h : N.root j.val = i
  · simp only [h, ↓reduceIte, Fintype.sum_bool]
    cases j.val with
    | inr k => norm_num [fresh]
    | inl k =>
      simp only [fresh, Sum.elim_inl, wt, ↓reduceIte, Bool.false_eq_true, Nat.cast_sub
        (min_le_left (24 : ℕ) _ |>.trans (show 24 ≤ 25 by decide))]
      push_cast
      ring
  · simp [h]

def model : Weak G N.size where
  tab i x v := ∏ j, N.slotLaw i x j ((N.pack i).symm v j)
  loc i x y h := by funext v; simp only [slotLaw, N.grab_local i x y h]
  nn i x v := by
    apply prod_nonneg
    intro j _
    unfold slotLaw
    split
    · cases j.val with
      | inl k => exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
      | inr k => norm_num [fresh]
    · split <;> norm_num
  norm i x := by
    rw [← (N.pack i).sum_comp]
    simp only [Equiv.symm_apply_apply]
    rw [← Fintype.prod_sum (N.slotLaw i x)]
    simp only [slot_norm, prod_const_one]

-- Topological induction forces every nonzero assignment to be
-- the encoding of its source bits, even if the T table is omitted.
theorem consistent (hG : Acyclic G) (x : State N.size)
    (h : ∀ i, Hidden r i → N.model.tab i x (x i) ≠ 0) : N.code (N.decode x) = x := by
  obtain ⟨rank,hr⟩ := hG
  suffices ∀ i, N.code (N.decode x) i = x i from funext this
  intro i
  induction i using (measure rank).wf.induction with
  | h i ih =>
    apply (N.pack i).eq_symm_apply.mp
    funext j
    change N.decode x j.val = N.bit x i j.val j.property
    rcases j with ⟨j,hj⟩
    by_cases e : N.root j = i
    · subst i; rfl
    have u := ((N.mem _ _).mp hj).resolve_left e
    have hbit : N.bit x i j hj = N.grab i x j := by
      by_contra hn
      apply h i u.1
      apply prod_eq_zero (mem_univ (⟨j,hj⟩ : ↥(N.slots i)))
      change N.slotLaw i x ⟨j,hj⟩ (N.bit x i j hj) = 0
      simp [slotLaw, e, hn]
    rw [hbit, ← N.grab_local i (N.code (N.decode x)) x (fun p hp => ih p (hr i p hp))]
    exact (N.grab_code _ u.2).symm

theorem fresh_code (z : Bits m) (j : J m) (v : Bool) :
    fresh K (N.grab (N.root j) (N.code z)) j v = fresh K z j v := by
  cases j with
  | inr j => rfl
  | inl i =>
    have e : (K i).map (fun j => (N.grab (r i) (N.code z) j).toNat) =
        (K i).map (fun j => (z j).toNat) :=
      List.map_congr_left fun j hj => congrArg Bool.toNat (N.grab_code z (N.inputs i j hj))
    simp only [fresh, Sum.elim_inl, root, wt, e]

theorem tab_code (z : Bits m) (i : Fin n) :
    N.model.tab i (N.code z) (N.code z i) =
      ∏ j, if N.root j = i then fresh K z j (z j) else 1 := by
  let f := fun j => if N.root j = i then fresh K z j (z j) else 1
  have u : ∏ j ∈ N.slots i, f j = ∏ j, f j := by
    apply prod_subset (subset_univ _)
    intro j _ hn
    exact ite_eq_right (fun h => hn ((N.mem _ _).mpr (.inl h)))
  rw [← u, prod_subtype (N.slots i) (fun _ => Iff.rfl)]
  simp only [model]
  apply prod_congr rfl
  intro j _
  change N.slotLaw i (N.code z) j (N.bit (N.code z) i j.val j.property) = f _
  rw [N.bit_code]
  by_cases e : N.root j.val = i
  · simp only [slotLaw, f, e, ↓reduceIte]
    have h := N.fresh_code z j.val (z j.val)
    rw [e] at h
    exact h
  · have w := ((N.mem _ _).mp j.property).resolve_left e
    simp [slotLaw, f, e, N.grab_code z w.2]

def keep (d : Bool) (i : Fin n) (t : Fin n) := d = false ∨ i ≠ t
instance (d : Bool) (i t : Fin n) : Decidable (keep d i t) := by unfold keep; infer_instance

theorem prod_code (d : Bool) (z : Bits m) :
    (∏ i ∈ univ.filter (fun i => keep d i (r 0)), N.model.tab i (N.code z) (N.code z i)) =
      (obs K z d : ℝ) / den m d := by
  simp only [tab_code]
  rw [prod_comm]
  have h : ∀ j : J m,
      (∏ i ∈ univ.filter (fun i => keep d i (r 0)),
        if N.root j = i then fresh K z j (z j) else 1) =
      if d = false ∨ j ≠ .inl 0 then fresh K z j (z j) else 1 := by
    intro j
    rw [prod_ite_eq]
    have e : N.root j ∈ univ.filter (fun i => keep d i (r 0)) ↔ d = false ∨ j ≠ .inl 0 := by
      rw [mem_filter, and_iff_right (mem_univ _)]
      simp only [keep, ne_eq, N.root_eq]
    exact if_congr e rfl rfl
  simp only [h]
  rw [Fintype.prod_sum_type, Fin.prod_univ_four]
  cases d <;> norm_num [fresh, obs, den, prod_const, one_div, div_eq_mul_inv, mul_inv_rev,
    ← inv_pow] <;> ring

theorem output (d : Bool) (x₀ : State N.size) (hx : x₀ (r 0) = N.reader 0 true) (z : Bits m) :
    (if d then N.model.act (r 0) x₀ (N.code z) else N.model.law (N.code z)) = price K d z := by
  have e := N.prod_code d z
  cases d
  · simpa [Weak.law, price, keep] using e
  · have u : univ.filter (fun i => keep true i (r 0)) = univ \ {r 0} := by
      ext; simp [keep]
    rw [u] at e
    simp [Weak.act, N.reader_code, hx, price, e]

def draw (hG : Acyclic G) : Draw G r N.size K where
  M := N.model
  read := N.reader
  enc := N.code
  atR := N.reader_code
  push d x₀ hx x := by
    have hh : ∀ z, N.code z = x → z = N.decode x := by
      rintro z rfl
      exact (N.decode_code z).symm
    rw [sum_eq_single (N.decode x)]
    · by_cases e : N.code (N.decode x) = x
      · rw [ite_eq_left e]
        exact (show ∀ z, N.code z = x →
          (if d then N.model.act (r 0) x₀ x else N.model.law x) = price K d z by
            rintro z rfl; exact N.output d x₀ hx z) _ e
      · rw [ite_eq_right e]
        by_contra hn
        apply e
        apply N.consistent hG
        intro i hi hzero
        apply hn
        cases d
        · exact prod_eq_zero (mem_univ i) hzero
        · simp only [↓reduceIte, Weak.act]
          split
          · exact prod_eq_zero (mem_sdiff.mpr ⟨mem_univ i, by simp [hi 0]⟩) hzero
          · rfl
    · intro z _ hz
      exact ite_eq_right (fun eq => hz (hh z eq))
    · simp

end Net

-- Individual obstruction lemmas. Each input list specifies the bits
-- a role reads. The numerical inequalities are checked in the kernel.
theorem ban_TY (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hTY : Arrow G r 0 1) : False := by
  let K : Kit 0 := (fun i : R => if i = 0 then [] else if i = 1 then [.inl 0] else if i = 2 then [] else [])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => Fin.elim0 i, ?_, ?_⟩⟩
  · intro i; exact Fin.elim0 i
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    exact hTY

theorem ban_TA_YT (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hTA : Arrow G r 0 2) (hYT : Arrow G r 1 0) : False := by
  let K : Kit 0 := (fun i : R => if i = 0 then [.inl 1] else if i = 1 then [] else if i = 2 then [.inl 0] else [])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => Fin.elim0 i, ?_, ?_⟩⟩
  · intro i; exact Fin.elim0 i
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hTA | exact hYT

theorem ban_TA_YA (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hTA : Arrow G r 0 2) (hYA : Arrow G r 1 2) : False := by
  let K : Kit 0 := (fun i : R => if i = 0 then [] else if i = 1 then [] else if i = 2 then [.inl 0, .inl 1] else [])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => Fin.elim0 i, ?_, ?_⟩⟩
  · intro i; exact Fin.elim0 i
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]; repeat' apply And.intro
    all_goals first | exact hTA | exact hYA

theorem ban_TA_ty (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hTA : Arrow G r 0 2) (hty : Fork G r 0 1) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hty
  let K : Kit 1 := (fun i : R => if i = 0 then [.inr 0] else if i = 1 then [.inr 0] else if i = 2 then [.inl 0] else [])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hTA | exact l0 | exact r0

theorem ban_TA_ya (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hTA : Arrow G r 0 2) (hya : Fork G r 1 2) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hya
  let K : Kit 1 := (fun i : R => if i = 0 then [] else if i = 1 then [.inr 0] else if i = 2 then [.inl 0, .inr 0] else [])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hTA | exact l0 | exact r0

theorem ban_BY_TB (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBY : Arrow G r 3 1) (hTB : Arrow G r 0 3) : False := by
  let K : Kit 0 := (fun i : R => if i = 0 then [] else if i = 1 then [.inl 3] else if i = 2 then [] else [.inl 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => Fin.elim0 i, ?_, ?_⟩⟩
  · intro i; exact Fin.elim0 i
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hBY | exact hTB

theorem ban_YA_YT (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hYA : Arrow G r 1 2) (hYT : Arrow G r 1 0) : False := by
  let K : Kit 0 := (fun i : R => if i = 0 then [.inl 1] else if i = 1 then [] else if i = 2 then [.inl 1] else [])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => Fin.elim0 i, ?_, ?_⟩⟩
  · intro i; exact Fin.elim0 i
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hYA | exact hYT

theorem ban_AY_YT (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAY : Arrow G r 2 1) (hYT : Arrow G r 1 0) : False := by
  let K : Kit 0 := (fun i : R => if i = 0 then [.inl 1] else if i = 1 then [.inl 2] else if i = 2 then [] else [])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => Fin.elim0 i, ?_, ?_⟩⟩
  · intro i; exact Fin.elim0 i
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hAY | exact hYT

theorem ban_YT_ya (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hYT : Arrow G r 1 0) (hya : Fork G r 1 2) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hya
  let K : Kit 1 := (fun i : R => if i = 0 then [.inl 1] else if i = 1 then [.inr 0] else if i = 2 then [.inr 0] else [])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hYT | exact l0 | exact r0

theorem ban_AT_YA (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAT : Arrow G r 2 0) (hYA : Arrow G r 1 2) : False := by
  let K : Kit 0 := (fun i : R => if i = 0 then [.inl 2] else if i = 1 then [] else if i = 2 then [.inl 1] else [])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => Fin.elim0 i, ?_, ?_⟩⟩
  · intro i; exact Fin.elim0 i
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hAT | exact hYA

theorem ban_YA_ty (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hYA : Arrow G r 1 2) (hty : Fork G r 0 1) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hty
  let K : Kit 1 := (fun i : R => if i = 0 then [.inr 0] else if i = 1 then [.inr 0] else if i = 2 then [.inl 1] else [])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hYA | exact l0 | exact r0

theorem ban_YA_ta (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hYA : Arrow G r 1 2) (hta : Fork G r 0 2) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hta
  let K : Kit 1 := (fun i : R => if i = 0 then [.inr 0] else if i = 1 then [] else if i = 2 then [.inl 1, .inr 0] else [])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hYA | exact l0 | exact r0

theorem ban_AT_AY (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAT : Arrow G r 2 0) (hAY : Arrow G r 2 1) : False := by
  let K : Kit 0 := (fun i : R => if i = 0 then [.inl 2] else if i = 1 then [.inl 2] else if i = 2 then [] else [])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => Fin.elim0 i, ?_, ?_⟩⟩
  · intro i; exact Fin.elim0 i
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hAT | exact hAY

theorem ban_AT_ya (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAT : Arrow G r 2 0) (hya : Fork G r 1 2) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hya
  let K : Kit 1 := (fun i : R => if i = 0 then [.inl 2] else if i = 1 then [.inr 0] else if i = 2 then [.inr 0] else [])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hAT | exact l0 | exact r0

theorem ban_AY_ta (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAY : Arrow G r 2 1) (hta : Fork G r 0 2) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hta
  let K : Kit 1 := (fun i : R => if i = 0 then [.inr 0] else if i = 1 then [.inl 2] else if i = 2 then [.inr 0] else [])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hAY | exact l0 | exact r0

theorem ban_ta_ya (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hta : Fork G r 0 2) (hya : Fork G r 1 2) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hta
  obtain ⟨u1,z1,l1,r1⟩ := hya
  let K : Kit 2 := (fun i : R => if i = 0 then [.inr 0] else if i = 1 then [.inr 1] else if i = 2 then [.inr 0, .inr 1] else [])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => if i = 0 then u0 else u1, ?_, ?_⟩⟩
  · intro i; have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact z0
    · exact z1
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact l0 | exact r0 | exact l1 | exact r1

theorem ban_BT_TA_YB (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBT : Arrow G r 3 0) (hTA : Arrow G r 0 2) (hYB : Arrow G r 1 3) : False := by
  let K : Kit 0 := (fun i : R => if i = 0 then [.inl 3] else if i = 1 then [] else if i = 2 then [.inl 0] else [.inl 1])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => Fin.elim0 i, ?_, ?_⟩⟩
  · intro i; exact Fin.elim0 i
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hBT | exact hTA | exact hYB

theorem ban_BA_TA_YB (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arrow G r 3 2) (hTA : Arrow G r 0 2) (hYB : Arrow G r 1 3) : False := by
  let K : Kit 0 := (fun i : R => if i = 0 then [] else if i = 1 then [] else if i = 2 then [.inl 3, .inl 0] else [.inl 1])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => Fin.elim0 i, ?_, ?_⟩⟩
  · intro i; exact Fin.elim0 i
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hBA | exact hTA | exact hYB

theorem ban_BT_BY_TA (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBT : Arrow G r 3 0) (hBY : Arrow G r 3 1) (hTA : Arrow G r 0 2) : False := by
  let K : Kit 0 := (fun i : R => if i = 0 then [.inl 3] else if i = 1 then [.inl 3] else if i = 2 then [.inl 0] else [])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => Fin.elim0 i, ?_, ?_⟩⟩
  · intro i; exact Fin.elim0 i
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hBT | exact hBY | exact hTA

theorem ban_BT_TA_yb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBT : Arrow G r 3 0) (hTA : Arrow G r 0 2) (hyb : Fork G r 1 3) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hyb
  let K : Kit 1 := (fun i : R => if i = 0 then [.inl 3] else if i = 1 then [.inr 0] else if i = 2 then [.inl 0] else [.inr 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hBT | exact hTA | exact l0 | exact r0

theorem ban_BA_BY_TA (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arrow G r 3 2) (hBY : Arrow G r 3 1) (hTA : Arrow G r 0 2) : False := by
  let K : Kit 0 := (fun i : R => if i = 0 then [] else if i = 1 then [.inl 3] else if i = 2 then [.inl 3, .inl 0] else [])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => Fin.elim0 i, ?_, ?_⟩⟩
  · intro i; exact Fin.elim0 i
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hBA | exact hBY | exact hTA

theorem ban_BY_TA_tb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBY : Arrow G r 3 1) (hTA : Arrow G r 0 2) (htb : Fork G r 0 3) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := htb
  let K : Kit 1 := (fun i : R => if i = 0 then [.inr 0] else if i = 1 then [.inl 3] else if i = 2 then [.inl 0] else [.inr 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hBY | exact hTA | exact l0 | exact r0

theorem ban_BY_TA_ab (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBY : Arrow G r 3 1) (hTA : Arrow G r 0 2) (hab : Fork G r 2 3) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hab
  let K : Kit 1 := (fun i : R => if i = 0 then [] else if i = 1 then [.inl 3] else if i = 2 then [.inl 0, .inr 0] else [.inr 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hBY | exact hTA | exact l0 | exact r0

theorem ban_BA_TA_yb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arrow G r 3 2) (hTA : Arrow G r 0 2) (hyb : Fork G r 1 3) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hyb
  let K : Kit 1 := (fun i : R => if i = 0 then [] else if i = 1 then [.inr 0] else if i = 2 then [.inl 3, .inl 0] else [.inr 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hBA | exact hTA | exact l0 | exact r0

theorem ban_AT_TB_YT (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAT : Arrow G r 2 0) (hTB : Arrow G r 0 3) (hYT : Arrow G r 1 0) : False := by
  let K : Kit 0 := (fun i : R => if i = 0 then [.inl 2, .inl 1] else if i = 1 then [] else if i = 2 then [] else [.inl 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => Fin.elim0 i, ?_, ?_⟩⟩
  · intro i; exact Fin.elim0 i
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hAT | exact hTB | exact hYT

theorem ban_AB_TB_YT (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Arrow G r 2 3) (hTB : Arrow G r 0 3) (hYT : Arrow G r 1 0) : False := by
  let K : Kit 0 := (fun i : R => if i = 0 then [.inl 1] else if i = 1 then [] else if i = 2 then [] else [.inl 2, .inl 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => Fin.elim0 i, ?_, ?_⟩⟩
  · intro i; exact Fin.elim0 i
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hAB | exact hTB | exact hYT

theorem ban_TB_YT_ta (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hTB : Arrow G r 0 3) (hYT : Arrow G r 1 0) (hta : Fork G r 0 2) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hta
  let K : Kit 1 := (fun i : R => if i = 0 then [.inl 1, .inr 0] else if i = 1 then [] else if i = 2 then [.inr 0] else [.inl 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hTB | exact hYT | exact l0 | exact r0

theorem ban_TB_YT_ab (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hTB : Arrow G r 0 3) (hYT : Arrow G r 1 0) (hab : Fork G r 2 3) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hab
  let K : Kit 1 := (fun i : R => if i = 0 then [.inl 1] else if i = 1 then [] else if i = 2 then [.inr 0] else [.inl 0, .inr 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hTB | exact hYT | exact l0 | exact r0

theorem ban_BA_TB_YA (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arrow G r 3 2) (hTB : Arrow G r 0 3) (hYA : Arrow G r 1 2) : False := by
  let K : Kit 0 := (fun i : R => if i = 0 then [] else if i = 1 then [] else if i = 2 then [.inl 3, .inl 1] else [.inl 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => Fin.elim0 i, ?_, ?_⟩⟩
  · intro i; exact Fin.elim0 i
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hBA | exact hTB | exact hYA

theorem ban_BA_TB_YB (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arrow G r 3 2) (hTB : Arrow G r 0 3) (hYB : Arrow G r 1 3) : False := by
  let K : Kit 0 := (fun i : R => if i = 0 then [] else if i = 1 then [] else if i = 2 then [.inl 3] else [.inl 0, .inl 1])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => Fin.elim0 i, ?_, ?_⟩⟩
  · intro i; exact Fin.elim0 i
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hBA | exact hTB | exact hYB

theorem ban_AT_TB_ty (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAT : Arrow G r 2 0) (hTB : Arrow G r 0 3) (hty : Fork G r 0 1) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hty
  let K : Kit 1 := (fun i : R => if i = 0 then [.inl 2, .inr 0] else if i = 1 then [.inr 0] else if i = 2 then [] else [.inl 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hAT | exact hTB | exact l0 | exact r0

theorem ban_AB_TB_ty (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Arrow G r 2 3) (hTB : Arrow G r 0 3) (hty : Fork G r 0 1) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hty
  let K : Kit 1 := (fun i : R => if i = 0 then [.inr 0] else if i = 1 then [.inr 0] else if i = 2 then [] else [.inl 2, .inl 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hAB | exact hTB | exact l0 | exact r0

theorem ban_BA_TB_ya (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arrow G r 3 2) (hTB : Arrow G r 0 3) (hya : Fork G r 1 2) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hya
  let K : Kit 1 := (fun i : R => if i = 0 then [] else if i = 1 then [.inr 0] else if i = 2 then [.inl 3, .inr 0] else [.inl 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hBA | exact hTB | exact l0 | exact r0

theorem ban_BA_TB_yb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arrow G r 3 2) (hTB : Arrow G r 0 3) (hyb : Fork G r 1 3) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hyb
  let K : Kit 1 := (fun i : R => if i = 0 then [] else if i = 1 then [.inr 0] else if i = 2 then [.inl 3] else [.inl 0, .inr 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hBA | exact hTB | exact l0 | exact r0

theorem ban_TB_ta_ty (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hTB : Arrow G r 0 3) (hta : Fork G r 0 2) (hty : Fork G r 0 1) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hta
  obtain ⟨u1,z1,l1,r1⟩ := hty
  let K : Kit 2 := (fun i : R => if i = 0 then [.inr 0, .inr 1] else if i = 1 then [.inr 1] else if i = 2 then [.inr 0] else [.inl 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => if i = 0 then u0 else u1, ?_, ?_⟩⟩
  · intro i; have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact z0
    · exact z1
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hTB | exact l0 | exact r0 | exact l1 | exact r1

theorem ban_TB_ab_ty (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hTB : Arrow G r 0 3) (hab : Fork G r 2 3) (hty : Fork G r 0 1) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hab
  obtain ⟨u1,z1,l1,r1⟩ := hty
  let K : Kit 2 := (fun i : R => if i = 0 then [.inr 1] else if i = 1 then [.inr 1] else if i = 2 then [.inr 0] else [.inl 0, .inr 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => if i = 0 then u0 else u1, ?_, ?_⟩⟩
  · intro i; have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact z0
    · exact z1
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hTB | exact l0 | exact r0 | exact l1 | exact r1

theorem ban_AB_YB_YT (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Arrow G r 2 3) (hYB : Arrow G r 1 3) (hYT : Arrow G r 1 0) : False := by
  let K : Kit 0 := (fun i : R => if i = 0 then [.inl 1] else if i = 1 then [] else if i = 2 then [] else [.inl 2, .inl 1])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => Fin.elim0 i, ?_, ?_⟩⟩
  · intro i; exact Fin.elim0 i
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hAB | exact hYB | exact hYT

theorem ban_BA_YB_YT (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arrow G r 3 2) (hYB : Arrow G r 1 3) (hYT : Arrow G r 1 0) : False := by
  let K : Kit 0 := (fun i : R => if i = 0 then [.inl 1] else if i = 1 then [] else if i = 2 then [.inl 3] else [.inl 1])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => Fin.elim0 i, ?_, ?_⟩⟩
  · intro i; exact Fin.elim0 i
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hBA | exact hYB | exact hYT

theorem ban_YB_YT_ab (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hYB : Arrow G r 1 3) (hYT : Arrow G r 1 0) (hab : Fork G r 2 3) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hab
  let K : Kit 1 := (fun i : R => if i = 0 then [.inl 1] else if i = 1 then [] else if i = 2 then [.inr 0] else [.inl 1, .inr 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hYB | exact hYT | exact l0 | exact r0

theorem ban_AB_BT_YT (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Arrow G r 2 3) (hBT : Arrow G r 3 0) (hYT : Arrow G r 1 0) : False := by
  let K : Kit 0 := (fun i : R => if i = 0 then [.inl 3, .inl 1] else if i = 1 then [] else if i = 2 then [] else [.inl 2])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => Fin.elim0 i, ?_, ?_⟩⟩
  · intro i; exact Fin.elim0 i
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hAB | exact hBT | exact hYT

theorem ban_AB_BY_YT (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Arrow G r 2 3) (hBY : Arrow G r 3 1) (hYT : Arrow G r 1 0) : False := by
  let K : Kit 0 := (fun i : R => if i = 0 then [.inl 1] else if i = 1 then [.inl 3] else if i = 2 then [] else [.inl 2])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => Fin.elim0 i, ?_, ?_⟩⟩
  · intro i; exact Fin.elim0 i
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hAB | exact hBY | exact hYT

theorem ban_AB_YT_tb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Arrow G r 2 3) (hYT : Arrow G r 1 0) (htb : Fork G r 0 3) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := htb
  let K : Kit 1 := (fun i : R => if i = 0 then [.inl 1, .inr 0] else if i = 1 then [] else if i = 2 then [] else [.inl 2, .inr 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hAB | exact hYT | exact l0 | exact r0

theorem ban_AB_YT_yb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Arrow G r 2 3) (hYT : Arrow G r 1 0) (hyb : Fork G r 1 3) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hyb
  let K : Kit 1 := (fun i : R => if i = 0 then [.inl 1] else if i = 1 then [.inr 0] else if i = 2 then [] else [.inl 2, .inr 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hAB | exact hYT | exact l0 | exact r0

theorem ban_BA_BT_YT (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arrow G r 3 2) (hBT : Arrow G r 3 0) (hYT : Arrow G r 1 0) : False := by
  let K : Kit 0 := (fun i : R => if i = 0 then [.inl 3, .inl 1] else if i = 1 then [] else if i = 2 then [.inl 3] else [])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => Fin.elim0 i, ?_, ?_⟩⟩
  · intro i; exact Fin.elim0 i
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hBA | exact hBT | exact hYT

theorem ban_BT_YT_ab (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBT : Arrow G r 3 0) (hYT : Arrow G r 1 0) (hab : Fork G r 2 3) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hab
  let K : Kit 1 := (fun i : R => if i = 0 then [.inl 3, .inl 1] else if i = 1 then [] else if i = 2 then [.inr 0] else [.inr 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hBT | exact hYT | exact l0 | exact r0

theorem ban_BA_BY_YT (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arrow G r 3 2) (hBY : Arrow G r 3 1) (hYT : Arrow G r 1 0) : False := by
  let K : Kit 0 := (fun i : R => if i = 0 then [.inl 1] else if i = 1 then [.inl 3] else if i = 2 then [.inl 3] else [])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => Fin.elim0 i, ?_, ?_⟩⟩
  · intro i; exact Fin.elim0 i
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hBA | exact hBY | exact hYT

theorem ban_BY_YT_ab (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBY : Arrow G r 3 1) (hYT : Arrow G r 1 0) (hab : Fork G r 2 3) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hab
  let K : Kit 1 := (fun i : R => if i = 0 then [.inl 1] else if i = 1 then [.inl 3] else if i = 2 then [.inr 0] else [.inr 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hBY | exact hYT | exact l0 | exact r0

theorem ban_BA_YT_ta (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arrow G r 3 2) (hYT : Arrow G r 1 0) (hta : Fork G r 0 2) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hta
  let K : Kit 1 := (fun i : R => if i = 0 then [.inl 1, .inr 0] else if i = 1 then [] else if i = 2 then [.inl 3, .inr 0] else [])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hBA | exact hYT | exact l0 | exact r0

theorem ban_BA_YT_tb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arrow G r 3 2) (hYT : Arrow G r 1 0) (htb : Fork G r 0 3) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := htb
  let K : Kit 1 := (fun i : R => if i = 0 then [.inl 1, .inr 0] else if i = 1 then [] else if i = 2 then [.inl 3] else [.inr 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hBA | exact hYT | exact l0 | exact r0

theorem ban_BA_YT_yb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arrow G r 3 2) (hYT : Arrow G r 1 0) (hyb : Fork G r 1 3) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hyb
  let K : Kit 1 := (fun i : R => if i = 0 then [.inl 1] else if i = 1 then [.inr 0] else if i = 2 then [.inl 3] else [.inr 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hBA | exact hYT | exact l0 | exact r0

theorem ban_YT_ab_ta (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hYT : Arrow G r 1 0) (hab : Fork G r 2 3) (hta : Fork G r 0 2) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hab
  obtain ⟨u1,z1,l1,r1⟩ := hta
  let K : Kit 2 := (fun i : R => if i = 0 then [.inl 1, .inr 1] else if i = 1 then [] else if i = 2 then [.inr 0, .inr 1] else [.inr 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => if i = 0 then u0 else u1, ?_, ?_⟩⟩
  · intro i; have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact z0
    · exact z1
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hYT | exact l0 | exact r0 | exact l1 | exact r1

theorem ban_YT_ab_tb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hYT : Arrow G r 1 0) (hab : Fork G r 2 3) (htb : Fork G r 0 3) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hab
  obtain ⟨u1,z1,l1,r1⟩ := htb
  let K : Kit 2 := (fun i : R => if i = 0 then [.inl 1, .inr 1] else if i = 1 then [] else if i = 2 then [.inr 0] else [.inr 0, .inr 1])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => if i = 0 then u0 else u1, ?_, ?_⟩⟩
  · intro i; have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact z0
    · exact z1
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hYT | exact l0 | exact r0 | exact l1 | exact r1

theorem ban_YT_ab_yb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hYT : Arrow G r 1 0) (hab : Fork G r 2 3) (hyb : Fork G r 1 3) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hab
  obtain ⟨u1,z1,l1,r1⟩ := hyb
  let K : Kit 2 := (fun i : R => if i = 0 then [.inl 1] else if i = 1 then [.inr 1] else if i = 2 then [.inr 0] else [.inr 0, .inr 1])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => if i = 0 then u0 else u1, ?_, ?_⟩⟩
  · intro i; have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact z0
    · exact z1
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hYT | exact l0 | exact r0 | exact l1 | exact r1

theorem ban_BT_YA_YB (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBT : Arrow G r 3 0) (hYA : Arrow G r 1 2) (hYB : Arrow G r 1 3) : False := by
  let K : Kit 0 := (fun i : R => if i = 0 then [.inl 3] else if i = 1 then [] else if i = 2 then [.inl 1] else [.inl 1])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => Fin.elim0 i, ?_, ?_⟩⟩
  · intro i; exact Fin.elim0 i
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hBT | exact hYA | exact hYB

theorem ban_AB_BT_YA (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Arrow G r 2 3) (hBT : Arrow G r 3 0) (hYA : Arrow G r 1 2) : False := by
  let K : Kit 0 := (fun i : R => if i = 0 then [.inl 3] else if i = 1 then [] else if i = 2 then [.inl 1] else [.inl 2])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => Fin.elim0 i, ?_, ?_⟩⟩
  · intro i; exact Fin.elim0 i
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hAB | exact hBT | exact hYA

theorem ban_BT_BY_YA (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBT : Arrow G r 3 0) (hBY : Arrow G r 3 1) (hYA : Arrow G r 1 2) : False := by
  let K : Kit 0 := (fun i : R => if i = 0 then [.inl 3] else if i = 1 then [.inl 3] else if i = 2 then [.inl 1] else [])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => Fin.elim0 i, ?_, ?_⟩⟩
  · intro i; exact Fin.elim0 i
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hBT | exact hBY | exact hYA

theorem ban_BA_BT_YA (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arrow G r 3 2) (hBT : Arrow G r 3 0) (hYA : Arrow G r 1 2) : False := by
  let K : Kit 0 := (fun i : R => if i = 0 then [.inl 3] else if i = 1 then [] else if i = 2 then [.inl 3, .inl 1] else [])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => Fin.elim0 i, ?_, ?_⟩⟩
  · intro i; exact Fin.elim0 i
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hBA | exact hBT | exact hYA

theorem ban_BT_YA_yb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBT : Arrow G r 3 0) (hYA : Arrow G r 1 2) (hyb : Fork G r 1 3) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hyb
  let K : Kit 1 := (fun i : R => if i = 0 then [.inl 3] else if i = 1 then [.inr 0] else if i = 2 then [.inl 1] else [.inr 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hBT | exact hYA | exact l0 | exact r0

theorem ban_BT_YA_ab (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBT : Arrow G r 3 0) (hYA : Arrow G r 1 2) (hab : Fork G r 2 3) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hab
  let K : Kit 1 := (fun i : R => if i = 0 then [.inl 3] else if i = 1 then [] else if i = 2 then [.inl 1, .inr 0] else [.inr 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hBT | exact hYA | exact l0 | exact r0

theorem ban_BY_YA_tb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBY : Arrow G r 3 1) (hYA : Arrow G r 1 2) (htb : Fork G r 0 3) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := htb
  let K : Kit 1 := (fun i : R => if i = 0 then [.inr 0] else if i = 1 then [.inl 3] else if i = 2 then [.inl 1] else [.inr 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hBY | exact hYA | exact l0 | exact r0

theorem ban_BA_YA_tb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arrow G r 3 2) (hYA : Arrow G r 1 2) (htb : Fork G r 0 3) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := htb
  let K : Kit 1 := (fun i : R => if i = 0 then [.inr 0] else if i = 1 then [] else if i = 2 then [.inl 3, .inl 1] else [.inr 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hBA | exact hYA | exact l0 | exact r0

theorem ban_AT_BA_YB (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAT : Arrow G r 2 0) (hBA : Arrow G r 3 2) (hYB : Arrow G r 1 3) : False := by
  let K : Kit 0 := (fun i : R => if i = 0 then [.inl 2] else if i = 1 then [] else if i = 2 then [.inl 3] else [.inl 1])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => Fin.elim0 i, ?_, ?_⟩⟩
  · intro i; exact Fin.elim0 i
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hAT | exact hBA | exact hYB

theorem ban_AY_BT_YB (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAY : Arrow G r 2 1) (hBT : Arrow G r 3 0) (hYB : Arrow G r 1 3) : False := by
  let K : Kit 0 := (fun i : R => if i = 0 then [.inl 3] else if i = 1 then [.inl 2] else if i = 2 then [] else [.inl 1])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => Fin.elim0 i, ?_, ?_⟩⟩
  · intro i; exact Fin.elim0 i
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hAY | exact hBT | exact hYB

theorem ban_AY_YB_ty (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAY : Arrow G r 2 1) (hYB : Arrow G r 1 3) (hty : Fork G r 0 1) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hty
  let K : Kit 1 := (fun i : R => if i = 0 then [.inr 0] else if i = 1 then [.inl 2, .inr 0] else if i = 2 then [] else [.inl 1])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hAY | exact hYB | exact l0 | exact r0

theorem ban_AB_BT_YB (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Arrow G r 2 3) (hBT : Arrow G r 3 0) (hYB : Arrow G r 1 3) : False := by
  let K : Kit 0 := (fun i : R => if i = 0 then [.inl 3] else if i = 1 then [] else if i = 2 then [] else [.inl 2, .inl 1])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => Fin.elim0 i, ?_, ?_⟩⟩
  · intro i; exact Fin.elim0 i
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hAB | exact hBT | exact hYB

theorem ban_AB_YB_ty (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Arrow G r 2 3) (hYB : Arrow G r 1 3) (hty : Fork G r 0 1) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hty
  let K : Kit 1 := (fun i : R => if i = 0 then [.inr 0] else if i = 1 then [.inr 0] else if i = 2 then [] else [.inl 2, .inl 1])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hAB | exact hYB | exact l0 | exact r0

theorem ban_BA_BT_YB (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arrow G r 3 2) (hBT : Arrow G r 3 0) (hYB : Arrow G r 1 3) : False := by
  let K : Kit 0 := (fun i : R => if i = 0 then [.inl 3] else if i = 1 then [] else if i = 2 then [.inl 3] else [.inl 1])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => Fin.elim0 i, ?_, ?_⟩⟩
  · intro i; exact Fin.elim0 i
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hBA | exact hBT | exact hYB

theorem ban_BT_YB_ya (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBT : Arrow G r 3 0) (hYB : Arrow G r 1 3) (hya : Fork G r 1 2) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hya
  let K : Kit 1 := (fun i : R => if i = 0 then [.inl 3] else if i = 1 then [.inr 0] else if i = 2 then [.inr 0] else [.inl 1])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hBT | exact hYB | exact l0 | exact r0

theorem ban_BT_YB_ab (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBT : Arrow G r 3 0) (hYB : Arrow G r 1 3) (hab : Fork G r 2 3) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hab
  let K : Kit 1 := (fun i : R => if i = 0 then [.inl 3] else if i = 1 then [] else if i = 2 then [.inr 0] else [.inl 1, .inr 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hBT | exact hYB | exact l0 | exact r0

theorem ban_BA_YB_ty (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arrow G r 3 2) (hYB : Arrow G r 1 3) (hty : Fork G r 0 1) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hty
  let K : Kit 1 := (fun i : R => if i = 0 then [.inr 0] else if i = 1 then [.inr 0] else if i = 2 then [.inl 3] else [.inl 1])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hBA | exact hYB | exact l0 | exact r0

theorem ban_BA_YB_ta (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arrow G r 3 2) (hYB : Arrow G r 1 3) (hta : Fork G r 0 2) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hta
  let K : Kit 1 := (fun i : R => if i = 0 then [.inr 0] else if i = 1 then [] else if i = 2 then [.inl 3, .inr 0] else [.inl 1])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hBA | exact hYB | exact l0 | exact r0

theorem ban_BA_YB_tb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arrow G r 3 2) (hYB : Arrow G r 1 3) (htb : Fork G r 0 3) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := htb
  let K : Kit 1 := (fun i : R => if i = 0 then [.inr 0] else if i = 1 then [] else if i = 2 then [.inl 3] else [.inl 1, .inr 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hBA | exact hYB | exact l0 | exact r0

theorem ban_YB_ty_ya (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hYB : Arrow G r 1 3) (hty : Fork G r 0 1) (hya : Fork G r 1 2) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hty
  obtain ⟨u1,z1,l1,r1⟩ := hya
  let K : Kit 2 := (fun i : R => if i = 0 then [.inr 0] else if i = 1 then [.inr 0, .inr 1] else if i = 2 then [.inr 1] else [.inl 1])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => if i = 0 then u0 else u1, ?_, ?_⟩⟩
  · intro i; have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact z0
    · exact z1
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hYB | exact l0 | exact r0 | exact l1 | exact r1

theorem ban_YB_ab_ty (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hYB : Arrow G r 1 3) (hab : Fork G r 2 3) (hty : Fork G r 0 1) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hab
  obtain ⟨u1,z1,l1,r1⟩ := hty
  let K : Kit 2 := (fun i : R => if i = 0 then [.inr 1] else if i = 1 then [.inr 1] else if i = 2 then [.inr 0] else [.inl 1, .inr 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => if i = 0 then u0 else u1, ?_, ?_⟩⟩
  · intro i; have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact z0
    · exact z1
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hYB | exact l0 | exact r0 | exact l1 | exact r1

theorem ban_AB_AT_BY (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Arrow G r 2 3) (hAT : Arrow G r 2 0) (hBY : Arrow G r 3 1) : False := by
  let K : Kit 0 := (fun i : R => if i = 0 then [.inl 2] else if i = 1 then [.inl 3] else if i = 2 then [] else [.inl 2])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => Fin.elim0 i, ?_, ?_⟩⟩
  · intro i; exact Fin.elim0 i
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hAB | exact hAT | exact hBY

theorem ban_AT_BA_BY (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAT : Arrow G r 2 0) (hBA : Arrow G r 3 2) (hBY : Arrow G r 3 1) : False := by
  let K : Kit 0 := (fun i : R => if i = 0 then [.inl 2] else if i = 1 then [.inl 3] else if i = 2 then [.inl 3] else [])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => Fin.elim0 i, ?_, ?_⟩⟩
  · intro i; exact Fin.elim0 i
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hAT | exact hBA | exact hBY

theorem ban_AT_BY_ab (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAT : Arrow G r 2 0) (hBY : Arrow G r 3 1) (hab : Fork G r 2 3) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hab
  let K : Kit 1 := (fun i : R => if i = 0 then [.inl 2] else if i = 1 then [.inl 3] else if i = 2 then [.inr 0] else [.inr 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hAT | exact hBY | exact l0 | exact r0

theorem ban_AT_BA_yb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAT : Arrow G r 2 0) (hBA : Arrow G r 3 2) (hyb : Fork G r 1 3) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hyb
  let K : Kit 1 := (fun i : R => if i = 0 then [.inl 2] else if i = 1 then [.inr 0] else if i = 2 then [.inl 3] else [.inr 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hAT | exact hBA | exact l0 | exact r0

theorem ban_AB_AY_BT (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Arrow G r 2 3) (hAY : Arrow G r 2 1) (hBT : Arrow G r 3 0) : False := by
  let K : Kit 0 := (fun i : R => if i = 0 then [.inl 3] else if i = 1 then [.inl 2] else if i = 2 then [] else [.inl 2])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => Fin.elim0 i, ?_, ?_⟩⟩
  · intro i; exact Fin.elim0 i
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hAB | exact hAY | exact hBT

theorem ban_AY_BA_BT (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAY : Arrow G r 2 1) (hBA : Arrow G r 3 2) (hBT : Arrow G r 3 0) : False := by
  let K : Kit 0 := (fun i : R => if i = 0 then [.inl 3] else if i = 1 then [.inl 2] else if i = 2 then [.inl 3] else [])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => Fin.elim0 i, ?_, ?_⟩⟩
  · intro i; exact Fin.elim0 i
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hAY | exact hBA | exact hBT

theorem ban_AY_BT_ab (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAY : Arrow G r 2 1) (hBT : Arrow G r 3 0) (hab : Fork G r 2 3) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hab
  let K : Kit 1 := (fun i : R => if i = 0 then [.inl 3] else if i = 1 then [.inl 2] else if i = 2 then [.inr 0] else [.inr 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hAY | exact hBT | exact l0 | exact r0

theorem ban_AY_BA_tb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAY : Arrow G r 2 1) (hBA : Arrow G r 3 2) (htb : Fork G r 0 3) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := htb
  let K : Kit 1 := (fun i : R => if i = 0 then [.inr 0] else if i = 1 then [.inl 2] else if i = 2 then [.inl 3] else [.inr 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hAY | exact hBA | exact l0 | exact r0

theorem ban_AB_BT_BY (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Arrow G r 2 3) (hBT : Arrow G r 3 0) (hBY : Arrow G r 3 1) : False := by
  let K : Kit 0 := (fun i : R => if i = 0 then [.inl 3] else if i = 1 then [.inl 3] else if i = 2 then [] else [.inl 2])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => Fin.elim0 i, ?_, ?_⟩⟩
  · intro i; exact Fin.elim0 i
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hAB | exact hBT | exact hBY

theorem ban_AB_BT_ty (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Arrow G r 2 3) (hBT : Arrow G r 3 0) (hty : Fork G r 0 1) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hty
  let K : Kit 1 := (fun i : R => if i = 0 then [.inl 3, .inr 0] else if i = 1 then [.inr 0] else if i = 2 then [] else [.inl 2])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hAB | exact hBT | exact l0 | exact r0

theorem ban_AB_BT_ya (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Arrow G r 2 3) (hBT : Arrow G r 3 0) (hya : Fork G r 1 2) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hya
  let K : Kit 1 := (fun i : R => if i = 0 then [.inl 3] else if i = 1 then [.inr 0] else if i = 2 then [.inr 0] else [.inl 2])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hAB | exact hBT | exact l0 | exact r0

theorem ban_AB_BT_yb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Arrow G r 2 3) (hBT : Arrow G r 3 0) (hyb : Fork G r 1 3) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hyb
  let K : Kit 1 := (fun i : R => if i = 0 then [.inl 3] else if i = 1 then [.inr 0] else if i = 2 then [] else [.inl 2, .inr 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hAB | exact hBT | exact l0 | exact r0

theorem ban_AB_BY_ta (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Arrow G r 2 3) (hBY : Arrow G r 3 1) (hta : Fork G r 0 2) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hta
  let K : Kit 1 := (fun i : R => if i = 0 then [.inr 0] else if i = 1 then [.inl 3] else if i = 2 then [.inr 0] else [.inl 2])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hAB | exact hBY | exact l0 | exact r0

theorem ban_AB_BY_tb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Arrow G r 2 3) (hBY : Arrow G r 3 1) (htb : Fork G r 0 3) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := htb
  let K : Kit 1 := (fun i : R => if i = 0 then [.inr 0] else if i = 1 then [.inl 3] else if i = 2 then [] else [.inl 2, .inr 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hAB | exact hBY | exact l0 | exact r0

theorem ban_AB_tb_ty (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Arrow G r 2 3) (htb : Fork G r 0 3) (hty : Fork G r 0 1) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := htb
  obtain ⟨u1,z1,l1,r1⟩ := hty
  let K : Kit 2 := (fun i : R => if i = 0 then [.inr 0, .inr 1] else if i = 1 then [.inr 1] else if i = 2 then [] else [.inl 2, .inr 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => if i = 0 then u0 else u1, ?_, ?_⟩⟩
  · intro i; have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact z0
    · exact z1
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hAB | exact l0 | exact r0 | exact l1 | exact r1

theorem ban_BA_BT_BY (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arrow G r 3 2) (hBT : Arrow G r 3 0) (hBY : Arrow G r 3 1) : False := by
  let K : Kit 0 := (fun i : R => if i = 0 then [.inl 3] else if i = 1 then [.inl 3] else if i = 2 then [.inl 3] else [])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => Fin.elim0 i, ?_, ?_⟩⟩
  · intro i; exact Fin.elim0 i
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hBA | exact hBT | exact hBY

theorem ban_BT_BY_ab (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBT : Arrow G r 3 0) (hBY : Arrow G r 3 1) (hab : Fork G r 2 3) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hab
  let K : Kit 1 := (fun i : R => if i = 0 then [.inl 3] else if i = 1 then [.inl 3] else if i = 2 then [.inr 0] else [.inr 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hBT | exact hBY | exact l0 | exact r0

theorem ban_BA_BT_ty (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arrow G r 3 2) (hBT : Arrow G r 3 0) (hty : Fork G r 0 1) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hty
  let K : Kit 1 := (fun i : R => if i = 0 then [.inl 3, .inr 0] else if i = 1 then [.inr 0] else if i = 2 then [.inl 3] else [])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hBA | exact hBT | exact l0 | exact r0

theorem ban_BA_BT_ya (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arrow G r 3 2) (hBT : Arrow G r 3 0) (hya : Fork G r 1 2) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hya
  let K : Kit 1 := (fun i : R => if i = 0 then [.inl 3] else if i = 1 then [.inr 0] else if i = 2 then [.inl 3, .inr 0] else [])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hBA | exact hBT | exact l0 | exact r0

theorem ban_BA_BT_yb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arrow G r 3 2) (hBT : Arrow G r 3 0) (hyb : Fork G r 1 3) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hyb
  let K : Kit 1 := (fun i : R => if i = 0 then [.inl 3] else if i = 1 then [.inr 0] else if i = 2 then [.inl 3] else [.inr 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hBA | exact hBT | exact l0 | exact r0

theorem ban_BT_ab_ty (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBT : Arrow G r 3 0) (hab : Fork G r 2 3) (hty : Fork G r 0 1) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hab
  obtain ⟨u1,z1,l1,r1⟩ := hty
  let K : Kit 2 := (fun i : R => if i = 0 then [.inl 3, .inr 1] else if i = 1 then [.inr 1] else if i = 2 then [.inr 0] else [.inr 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => if i = 0 then u0 else u1, ?_, ?_⟩⟩
  · intro i; have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact z0
    · exact z1
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hBT | exact l0 | exact r0 | exact l1 | exact r1

theorem ban_BT_ab_ya (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBT : Arrow G r 3 0) (hab : Fork G r 2 3) (hya : Fork G r 1 2) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hab
  obtain ⟨u1,z1,l1,r1⟩ := hya
  let K : Kit 2 := (fun i : R => if i = 0 then [.inl 3] else if i = 1 then [.inr 1] else if i = 2 then [.inr 0, .inr 1] else [.inr 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => if i = 0 then u0 else u1, ?_, ?_⟩⟩
  · intro i; have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact z0
    · exact z1
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hBT | exact l0 | exact r0 | exact l1 | exact r1

theorem ban_BT_ab_yb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBT : Arrow G r 3 0) (hab : Fork G r 2 3) (hyb : Fork G r 1 3) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hab
  obtain ⟨u1,z1,l1,r1⟩ := hyb
  let K : Kit 2 := (fun i : R => if i = 0 then [.inl 3] else if i = 1 then [.inr 1] else if i = 2 then [.inr 0] else [.inr 0, .inr 1])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => if i = 0 then u0 else u1, ?_, ?_⟩⟩
  · intro i; have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact z0
    · exact z1
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hBT | exact l0 | exact r0 | exact l1 | exact r1

theorem ban_BA_BY_ta (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arrow G r 3 2) (hBY : Arrow G r 3 1) (hta : Fork G r 0 2) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hta
  let K : Kit 1 := (fun i : R => if i = 0 then [.inr 0] else if i = 1 then [.inl 3] else if i = 2 then [.inl 3, .inr 0] else [])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hBA | exact hBY | exact l0 | exact r0

theorem ban_BA_BY_tb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arrow G r 3 2) (hBY : Arrow G r 3 1) (htb : Fork G r 0 3) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := htb
  let K : Kit 1 := (fun i : R => if i = 0 then [.inr 0] else if i = 1 then [.inl 3] else if i = 2 then [.inl 3] else [.inr 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => u0, ?_, ?_⟩⟩
  · intro i; have : i = 0 := by omega
    rcases this with rfl
    · exact z0
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K]
    all_goals first | exact hBA | exact hBY | exact l0 | exact r0

theorem ban_BY_ab_ta (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBY : Arrow G r 3 1) (hab : Fork G r 2 3) (hta : Fork G r 0 2) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hab
  obtain ⟨u1,z1,l1,r1⟩ := hta
  let K : Kit 2 := (fun i : R => if i = 0 then [.inr 1] else if i = 1 then [.inl 3] else if i = 2 then [.inr 0, .inr 1] else [.inr 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => if i = 0 then u0 else u1, ?_, ?_⟩⟩
  · intro i; have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact z0
    · exact z1
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hBY | exact l0 | exact r0 | exact l1 | exact r1

theorem ban_BY_ab_tb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBY : Arrow G r 3 1) (hab : Fork G r 2 3) (htb : Fork G r 0 3) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hab
  obtain ⟨u1,z1,l1,r1⟩ := htb
  let K : Kit 2 := (fun i : R => if i = 0 then [.inr 1] else if i = 1 then [.inl 3] else if i = 2 then [.inr 0] else [.inr 0, .inr 1])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => if i = 0 then u0 else u1, ?_, ?_⟩⟩
  · intro i; have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact z0
    · exact z1
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hBY | exact l0 | exact r0 | exact l1 | exact r1

theorem ban_BA_ta_ty (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arrow G r 3 2) (hta : Fork G r 0 2) (hty : Fork G r 0 1) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hta
  obtain ⟨u1,z1,l1,r1⟩ := hty
  let K : Kit 2 := (fun i : R => if i = 0 then [.inr 0, .inr 1] else if i = 1 then [.inr 1] else if i = 2 then [.inl 3, .inr 0] else [])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => if i = 0 then u0 else u1, ?_, ?_⟩⟩
  · intro i; have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact z0
    · exact z1
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hBA | exact l0 | exact r0 | exact l1 | exact r1

theorem ban_BA_tb_ty (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arrow G r 3 2) (htb : Fork G r 0 3) (hty : Fork G r 0 1) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := htb
  obtain ⟨u1,z1,l1,r1⟩ := hty
  let K : Kit 2 := (fun i : R => if i = 0 then [.inr 0, .inr 1] else if i = 1 then [.inr 1] else if i = 2 then [.inl 3] else [.inr 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => if i = 0 then u0 else u1, ?_, ?_⟩⟩
  · intro i; have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact z0
    · exact z1
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hBA | exact l0 | exact r0 | exact l1 | exact r1

theorem ban_BA_ta_yb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arrow G r 3 2) (hta : Fork G r 0 2) (hyb : Fork G r 1 3) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hta
  obtain ⟨u1,z1,l1,r1⟩ := hyb
  let K : Kit 2 := (fun i : R => if i = 0 then [.inr 0] else if i = 1 then [.inr 1] else if i = 2 then [.inl 3, .inr 0] else [.inr 1])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => if i = 0 then u0 else u1, ?_, ?_⟩⟩
  · intro i; have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact z0
    · exact z1
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hBA | exact l0 | exact r0 | exact l1 | exact r1

theorem ban_BA_tb_ya (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arrow G r 3 2) (htb : Fork G r 0 3) (hya : Fork G r 1 2) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := htb
  obtain ⟨u1,z1,l1,r1⟩ := hya
  let K : Kit 2 := (fun i : R => if i = 0 then [.inr 0] else if i = 1 then [.inr 1] else if i = 2 then [.inl 3, .inr 1] else [.inr 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => if i = 0 then u0 else u1, ?_, ?_⟩⟩
  · intro i; have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact z0
    · exact z1
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hBA | exact l0 | exact r0 | exact l1 | exact r1

theorem ban_BA_tb_yb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arrow G r 3 2) (htb : Fork G r 0 3) (hyb : Fork G r 1 3) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := htb
  obtain ⟨u1,z1,l1,r1⟩ := hyb
  let K : Kit 2 := (fun i : R => if i = 0 then [.inr 0] else if i = 1 then [.inr 1] else if i = 2 then [.inl 3] else [.inr 0, .inr 1])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => if i = 0 then u0 else u1, ?_, ?_⟩⟩
  · intro i; have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact z0
    · exact z1
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact hBA | exact l0 | exact r0 | exact l1 | exact r1

theorem ban_ab_ta_ty (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : Fork G r 2 3) (hta : Fork G r 0 2) (hty : Fork G r 0 1) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hab
  obtain ⟨u1,z1,l1,r1⟩ := hta
  obtain ⟨u2,z2,l2,r2⟩ := hty
  let K : Kit 3 := (fun i : R => if i = 0 then [.inr 1, .inr 2] else if i = 1 then [.inr 2] else if i = 2 then [.inr 0, .inr 1] else [.inr 0])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => if i = 0 then u0 else if i = 1 then u1 else u2, ?_, ?_⟩⟩
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact z0
    · exact z1
    · exact z2
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact l0 | exact r0 | exact l1 | exact r1 | exact l2 | exact r2

theorem ban_ab_tb_ty (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : Fork G r 2 3) (htb : Fork G r 0 3) (hty : Fork G r 0 1) : False := by
  obtain ⟨u0,z0,l0,r0⟩ := hab
  obtain ⟨u1,z1,l1,r1⟩ := htb
  obtain ⟨u2,z2,l2,r2⟩ := hty
  let K : Kit 3 := (fun i : R => if i = 0 then [.inr 1, .inr 2] else if i = 1 then [.inr 2] else if i = 2 then [.inr 0] else [.inr 0, .inr 1])
  have hd : differs K = true := by unfold K; decide +kernel
  suffices Nonempty (Net G r K) from (Classical.choice this |>.draw hG).invalid hr hd hv
  refine ⟨⟨hr, fun i => if i = 0 then u0 else if i = 1 then u1 else u2, ?_, ?_⟩⟩
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact z0
    · exact z1
    · exact z2
  · intro i; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases this with rfl | rfl | rfl | rfl <;> simp [K] <;> repeat' apply And.intro
    all_goals first | exact l0 | exact r0 | exact l1 | exact r1 | exact l2 | exact r2

-- The ancestral moral graph can be separated by coloring the
-- ancestors up to the first conditioned vertex.
inductive Path (G : Graph (Fin n)) (v : Fin n) : Fin n → Prop
  | here : Path G v v
  | back {i j} : i ∈ G j → Path G v j → Path G v i

def Share (G : Graph (Fin n)) (x y : Fin n) := ∃ u, Path G x u ∧ Path G y u

theorem allAnc {P : Fin n → Prop} {S : Finset (Fin n)}
    (s : ∀ i ∈ S, P i) (h : ∀ i j, i ∈ G j → P j → P i) :
    ∀ i ∈ ancestors G S, P i := by
  unfold ancestors
  generalize Fintype.card (Fin n) = k
  induction k with
  | zero => exact s
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro i hi
    rcases mem_union.mp hi with h' | h'
    · exact ih _ h'
    simp only [mem_filter, mem_univ, true_and] at h'
    obtain ⟨j,hj,e⟩ := h'
    exact h _ _ e (ih _ hj)

theorem color_dir {P Q : Fin n → Prop} {x y : Fin n} {Z : Finset (Fin n)}
    (hx : P x) (hy : Q y) (hz : ∀ i ∈ Z, P i ∨ Q i)
    (p : ∀ i j, i ∈ G j → i ∉ Z → P j → P i)
    (q : ∀ i j, i ∈ G j → i ∉ Z → Q j → Q i)
    (dis : ∀ i, P i → Q i → False) :
    DSepDir G {x} {y} Z := by
  let A := ancestors G ({x} ∪ {y} ∪ Z)
  have cover : ∀ i ∈ A, P i ∨ Q i := by
    apply allAnc
    · intro i hi
      simp only [mem_union, mem_singleton] at hi
      rcases hi with (rfl | rfl) | h
      · exact .inl hx
      · exact .inr hy
      · exact hz _ h
    · intro i j e h
      by_cases a : i ∈ Z
      · exact hz _ a
      exact h.imp (p i j e a) (q i j e a)
  have fwd : ∀ i j, i ∈ G j → i ∉ Z → P i → j ∈ A → P j := by
    intro i j e a h b
    exact (cover j b).resolve_right (fun u => dis i h (q i j e a u))
  have col : ∀ k, ∀ i ∈ (addNeighbours G A Z)^[k] ({x} \ Z), i ∉ Z ∧ P i := by
    intro k
    induction k with
    | zero =>
      intro i hi
      obtain ⟨h,u⟩ := mem_sdiff.mp hi
      exact ⟨u, (mem_singleton.mp h).symm ▸ hx⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with h | h
      · exact ih _ h
      simp only [mem_filter, mem_univ, true_and] at h
      obtain ⟨nj,i,hi,_,aj,m⟩ := h
      obtain ⟨ni,pi⟩ := ih i hi
      refine ⟨nj, ?_⟩
      rcases m with e | e | ⟨c,ac,ic,jc⟩
      · exact p _ _ e nj pi
      · exact fwd _ _ e ni pi aj
      · exact p _ _ jc nj (fwd _ _ ic ni pi ac)
  apply disjoint_left.mpr
  intro i hi hi'
  have e := mem_singleton.mp (mem_sdiff.mp hi').1
  exact dis i (col _ _ hi).2 (e.symm ▸ hy)

theorem color_sep {P Q : Fin n → Prop} {x y : Fin n} {Z : Finset (Fin n)}
    (hx : P x) (hy : Q y) (hz : ∀ i ∈ Z, P i ∨ Q i)
    (p : ∀ i j, i ∈ G j → i ∉ Z → P j → P i)
    (q : ∀ i j, i ∈ G j → i ∉ Z → Q j → Q i)
    (dis : ∀ i, P i → Q i → False) : DSep G {x} {y} Z :=
  ⟨color_dir hx hy hz p q dis, color_dir hy hx (fun i h => (hz i h).symm) q p
    (fun i a b => dis i b a)⟩

theorem split0 {x y : Fin n} (h : ¬Share G x y) : DSep G {x} {y} ∅ :=
  color_sep (P := Path G x) (Q := Path G y) .here .here (by simp)
    (fun _ _ e _ => .back e) (fun _ _ e _ => .back e) (fun u a b => h ⟨u,a,b⟩)

theorem split1a {x y z : Fin n} (h : ¬Share (under G {z}) x y)
    (k : ¬Share (under G {z}) x z) : DSep G {x} {y} {z} := by
  let H := under G {z}
  refine color_sep (P := Path H x) (Q := fun i => Path H y i ∨ Path H z i) .here
    (.inl .here) ?_ (fun _ _ e a => .back (mem_sdiff.mpr ⟨e,a⟩)) ?_ ?_
  · simp only [mem_singleton, forall_eq]
    exact .inr (.inr .here)
  · intro i j e a w
    exact w.imp (.back (mem_sdiff.mpr ⟨e,a⟩)) (.back (mem_sdiff.mpr ⟨e,a⟩))
  · intro i u v
    exact v.elim (fun p => h ⟨i,u,p⟩) (fun p => k ⟨i,u,p⟩)

theorem split1 {x y z : Fin n} (h : ¬Share (under G {z}) x y)
    (k : Share (under G {z}) x z → Share (under G {z}) y z → False) :
    DSep G {x} {y} {z} := by
  by_cases u : Share (under G {z}) x z
  · exact (split1a (fun ⟨i,a,b⟩ => h ⟨i,b,a⟩) (k u)).symm
  exact split1a h u

theorem ancestor_path {x y : Fin n} (h : x ∈ ancestors G {y}) : Path G y x :=
  allAnc (P := Path G y) (S := {y}) (by simp only [mem_singleton, forall_eq]; exact .here)
    (fun _ _ => Path.back) x h

theorem barred {x y z : Fin n} (hx : x ≠ z) (hy : y ≠ z) (h : Path (bar G {z}) y x) :
    Path (under G {z}) y x := by
  induction h with
  | here => exact .here
  | @back i j e _ ih =>
    have hj : j ≠ z := by rintro rfl; simp [bar] at e
    simp [bar, hj] at e
    exact .back (mem_sdiff.mpr ⟨e,by simp [hx]⟩) (ih hj)

-- Project a path to its first role. P is any set of roles closed
-- under the allowed incoming projected arrows.
def Closed (G : Graph (Fin n)) (r : R → Fin n) (U : Finset R) (y : R) (P : R → Prop) :=
  P y ∧ ∀ i j, i ∉ U → Arrow G r i j → P j → P i

theorem Wire.extend {u v w : Fin n} (e : u ∈ G v) (hv : Hidden r v)
    (h : Wire G r v w) : Wire G r u w := by
  induction h with
  | edge a => exact .step (.edge e) hv a
  | step _ b a ih => exact .step ih b a

theorem first_role {U : Finset R} {y : R} {P : R → Prop} (h : Closed G r U y P)
    {v : Fin n} (p : Path (under G (U.image r)) (r y) v) :
    ∃ i, P i ∧ (v = r i ∨ Hidden r v ∧ Wire G r v (r i)) := by
  induction p with
  | here => exact ⟨y,h.1,.inl rfl⟩
  | @back u v e _ ih =>
    obtain ⟨i,pi,w⟩ := ih
    obtain ⟨uv,nu⟩ := mem_sdiff.mp e
    have wi : Wire G r u (r i) := by
      rcases w with rfl | ⟨hv,wv⟩
      · exact .edge uv
      exact Wire.extend uv hv wv
    by_cases hu : Hidden r u
    · exact ⟨i,pi,.inr ⟨hu,wi⟩⟩
    unfold Hidden at hu
    push Not at hu
    obtain ⟨j,rfl⟩ := hu
    exact ⟨j,h.2 j i (fun a => nu (mem_image_of_mem r a)) wi pi,.inl rfl⟩

theorem role_path {U : Finset R} {x y : R} {P : R → Prop} (hr : Function.Injective r)
    (h : Closed G r U y P) (p : Path (under G (U.image r)) (r y) (r x)) : P x := by
  obtain ⟨i,pi,e | e⟩ := first_role h p
  · exact hr e ▸ pi
  · exact (e.1 x rfl).elim

theorem shared_roles {U : Finset R} {x y : R} {P Q : R → Prop} (hr : Function.Injective r)
    (h : Closed G r U x P) (k : Closed G r U y Q)
    (s : Share (under G (U.image r)) (r x) (r y)) :
    ∃ i j, P i ∧ Q j ∧ (i = j ∨ Fork G r i j) := by
  obtain ⟨v,p,q⟩ := s
  obtain ⟨i,pi,wi⟩ := first_role h p
  obtain ⟨j,qj,wj⟩ := first_role k q
  refine ⟨i,j,pi,qj,?_⟩
  rcases wi with a | ⟨u,a⟩ <;> rcases wj with b | ⟨w,b⟩
  · exact .inl (hr (a.symm.trans b))
  · exact (w i a).elim
  · exact (u j b).elim
  · exact .inr ⟨v,u,a,b⟩

-- A mask is a conjunction of projected edge hypotheses. A list of
-- masks is a disjunction. Inclusion checks below are subsumption
-- proofs on terms, with no search over assignments of the edges.
def da (i j : R) := 4*i.val + j.val
def db (i j : R) := 16 + 4*min i.val j.val + max i.val j.val

def Realized (G : Graph (Fin n)) (r : R → Fin n) (a : ℕ) :=
  (∀ i j, a.testBit (da i j) = true → Arrow G r i j) ∧
  (∀ i j, a.testBit (db i j) = true → Fork G r i j)

theorem Realized.join {a b : ℕ} (h : Realized G r a) (k : Realized G r b) :
    Realized G r (a ||| b) := by
  constructor
  · intro i j e
    rw [Nat.testBit_or, Bool.or_eq_true] at e
    exact e.elim (h.1 i j) (k.1 i j)
  · intro i j e
    rw [Nat.testBit_or, Bool.or_eq_true] at e
    exact e.elim (h.2 i j) (k.2 i j)

theorem Realized.weaken {a b : ℕ} (h : Realized G r a) (e : a &&& b = b) :
    Realized G r b := by
  have u : ∀ i, b.testBit i = true → a.testBit i = true := by
    intro i k
    have t := congrArg (fun v : ℕ => v.testBit i) e
    simp [Nat.testBit_and, k] at t
    exact t
  exact ⟨fun i j p => h.1 _ _ (u _ p), fun i j p => h.2 _ _ (u _ p)⟩

theorem rzero : Realized G r 0 := by simp [Realized]

theorem rarrow {i j : R} (h : Arrow G r i j) : Realized G r (2^da i j) := by
  constructor <;> intro x y e <;> simp only [Nat.testBit_two_pow, decide_eq_true_eq, da, db] at e
  · obtain ⟨rfl,rfl⟩ : i = x ∧ j = y := by unfold R at *; omega
    exact h
  · unfold R at *; omega

def link (i j : R) : ℕ := if i = j then 0 else 2^db i j

theorem rlink {i j : R} (h : i = j ∨ Fork G r i j) : Realized G r (link i j) := by
  unfold link
  split
  · exact rzero
  rename_i ne
  obtain ⟨v,hv,a,b⟩ := h.resolve_left ne
  constructor <;> intro x y e <;> simp only [Nat.testBit_two_pow, decide_eq_true_eq, da, db] at e
  · unfold R at *; omega
  · have u : (i = x ∧ j = y) ∨ (i = y ∧ j = x) := by unfold R at *; omega
    rcases u with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨v,hv,a,b⟩
    · exact ⟨v,hv,b,a⟩

abbrev Terms := List ℕ
def Has (G : Graph (Fin n)) (r : R → Fin n) (L : Terms) :=
  ∃ a ∈ L, Realized G r a

def entails (L M : Terms) : Bool := L.all fun a => M.any fun b => a &&& b == b
def cross (L M : Terms) : Terms := L.flatMap fun a => M.map fun b => a ||| b

theorem Has.imp {L M : Terms} (h : Has G r L) (e : entails L M = true) : Has G r M := by
  obtain ⟨a,ha,p⟩ := h
  obtain ⟨b,hb,u⟩ := List.any_eq_true.mp (List.all_eq_true.mp e a ha)
  exact ⟨b,hb,p.weaken (beq_iff_eq.mp u)⟩

theorem Has.and {L M : Terms} (h : Has G r L) (k : Has G r M) : Has G r (cross L M) := by
  obtain ⟨a,ha,p⟩ := h
  obtain ⟨b,hb,q⟩ := k
  exact ⟨_,List.mem_flatMap.mpr ⟨_,ha,List.mem_map.mpr ⟨_,hb,rfl⟩⟩,p.join q⟩

theorem single {a : ℕ} (h : Realized G r a) : Has G r [a] := ⟨a,by simp,h⟩

def closeCheck (U : Finset R) (y : R) (Q : R → Terms) : Prop :=
  0 ∈ Q y ∧ ∀ i j, i ∉ U → entails (cross [2^da i j] (Q j)) (Q i) = true
instance (U : Finset R) (y : R) (Q : R → Terms) : Decidable (closeCheck U y Q) := by
  unfold closeCheck; infer_instance

theorem makeClosed {U : Finset R} {y : R} {Q : R → Terms} (h : closeCheck U y Q) :
    Closed G r U y (fun i => Has G r (Q i)) :=
  ⟨⟨_,h.1,rzero⟩, fun i j u e p => ((single (rarrow e)).and p).imp (h.2 i j u)⟩

def meetCheck (P Q : R → Terms) (L : Terms) : Prop :=
  ∀ i j, entails (cross [link i j] (cross (P i) (Q j))) L = true
instance (P Q : R → Terms) (L : Terms) : Decidable (meetCheck P Q L) := by
  unfold meetCheck; infer_instance

theorem meet {U : Finset R} {x y : R} {P Q : R → Terms} {L : Terms}
    (hr : Function.Injective r) (p : closeCheck U x P) (q : closeCheck U y Q)
    (e : meetCheck P Q L) (h : Share (under G (U.image r)) (r x) (r y)) : Has G r L := by
  obtain ⟨i,j,pi,qj,hij⟩ := shared_roles hr (makeClosed p) (makeClosed q) h
  exact ((single (rlink hij)).and (pi.and qj)).imp (e i j)

theorem Wire.lt {rank : Fin n → ℕ} (h : ∀ i, ∀ j ∈ G i, rank j < rank i)
    {i j : Fin n} (w : Wire G r i j) : rank i < rank j := by
  induction w with
  | edge e => exact h _ _ e
  | step _ _ e ih => exact ih.trans (h _ _ e)

theorem no2 (hG : Acyclic G) {i j : R} (a : Arrow G r i j) (b : Arrow G r j i) : False := by
  obtain ⟨rank,h⟩ := hG
  exact (Wire.lt h a).not_ge (Wire.lt h b).le

-- In toX_U the entry for i lists sufficient terms to cover all
-- paths from i to X with outgoing edges at U cut. The closeCheck
-- proofs certify closure even if a projected path takes many steps.
def toA_ (i : R) : Terms :=
  if i = 0 then [4, 66, 8264, 16392, 16514] else if i = 1 then [20, 4228, 64, 16408, 16512]
  else if i = 2 then [0] else [8212, 4100, 4162, 8256, 16384]
theorem closeA_ : closeCheck ∅ 2 toA_ := by decide +kernel

def toA_A (i : R) : Terms :=
  if i = 0 then [4, 66, 8264, 16392, 16514] else if i = 1 then [20, 4228, 64, 16408, 16512]
  else if i = 2 then [0] else [8212, 4100, 4162, 8256, 16384]
theorem closeA_A : closeCheck {2} 2 toA_A := by decide +kernel

def toA_B (i : R) : Terms :=
  if i = 0 then [4, 66] else if i = 1 then [20, 64]
  else if i = 2 then [0] else []
theorem closeA_B : closeCheck {3} 2 toA_B := by decide +kernel

def toA_T (i : R) : Terms :=
  if i = 0 then [] else if i = 1 then [64, 16512]
  else if i = 2 then [0] else [8256, 16384]
theorem closeA_T : closeCheck {0} 2 toA_T := by decide +kernel

def toA_TA (i : R) : Terms :=
  if i = 0 then [] else if i = 1 then [64, 16512]
  else if i = 2 then [0] else [8256, 16384]
theorem closeA_TA : closeCheck {0, 2} 2 toA_TA := by decide +kernel

def toB_ (i : R) : Terms :=
  if i = 0 then [8, 130, 644, 2052, 2114] else if i = 1 then [24, 328, 128, 2068, 2112]
  else if i = 2 then [536, 264, 386, 640, 2048] else [0]
theorem closeB_ : closeCheck ∅ 3 toB_ := by decide +kernel

def toB_A (i : R) : Terms :=
  if i = 0 then [8, 130] else if i = 1 then [24, 128]
  else if i = 2 then [] else [0]
theorem closeB_A : closeCheck {2} 3 toB_A := by decide +kernel

def toB_B (i : R) : Terms :=
  if i = 0 then [8, 130, 644, 2052, 2114] else if i = 1 then [24, 328, 128, 2068, 2112]
  else if i = 2 then [536, 264, 386, 640, 2048] else [0]
theorem closeB_B : closeCheck {3} 3 toB_B := by decide +kernel

def toT_ (i : R) : Terms :=
  if i = 0 then [0] else if i = 1 then [16, 320, 16768, 4224, 6208]
  else if i = 2 then [528, 10256, 256, 4736, 6144] else [16912, 8208, 8512, 16640, 4096]
theorem closeT_ : closeCheck ∅ 0 toT_ := by decide +kernel

def toT_A (i : R) : Terms :=
  if i = 0 then [0] else if i = 1 then [16, 4224]
  else if i = 2 then [] else [8208, 4096]
theorem closeT_A : closeCheck {2} 0 toT_A := by decide +kernel

def toT_B (i : R) : Terms :=
  if i = 0 then [0] else if i = 1 then [16, 320]
  else if i = 2 then [528, 256] else []
theorem closeT_B : closeCheck {3} 0 toT_B := by decide +kernel

def toT_T (i : R) : Terms :=
  if i = 0 then [0] else if i = 1 then [16, 320, 16768, 4224, 6208]
  else if i = 2 then [528, 10256, 256, 4736, 6144] else [16912, 8208, 8512, 16640, 4096]
theorem closeT_T : closeCheck {0} 0 toT_T := by decide +kernel

def toT_TA (i : R) : Terms :=
  if i = 0 then [0] else if i = 1 then [16, 4224]
  else if i = 2 then [] else [8208, 4096]
theorem closeT_TA : closeCheck {0, 2} 0 toT_TA := by decide +kernel

def toY_ (i : R) : Terms :=
  if i = 0 then [2, 516, 16904, 8200, 10244] else if i = 1 then [0]
  else if i = 2 then [258, 6146, 512, 8456, 10240] else [16642, 4098, 4612, 16896, 8192]
theorem closeY_ : closeCheck ∅ 1 toY_ := by decide +kernel

def toY_A (i : R) : Terms :=
  if i = 0 then [2, 8200] else if i = 1 then [0]
  else if i = 2 then [] else [4098, 8192]
theorem closeY_A : closeCheck {2} 1 toY_A := by decide +kernel

def toY_T (i : R) : Terms :=
  if i = 0 then [] else if i = 1 then [0]
  else if i = 2 then [512, 10240] else [16896, 8192]
theorem closeY_T : closeCheck {0} 1 toY_T := by decide +kernel

def toY_TA (i : R) : Terms :=
  if i = 0 then [] else if i = 1 then [0]
  else if i = 2 then [] else [8192]
theorem closeY_TA : closeCheck {0, 2} 1 toY_TA := by decide +kernel

-- trXY_U covers treks to X and Y with the same cuts. The first
-- roles reached on the two arms either coincide or share a fork.
def trAB_ : Terms :=
  [2048, 16384, 134217728, 264, 640, 4100, 8256, 12, 524292, 262152, 192, 8388672, 4194432, 386,
   536, 4162, 8212, 134, 148, 131204, 8388628, 74, 88, 131144, 4194328, 524354, 262274]
theorem getAB_ (hr : Function.Injective r)
    (h : Share (under G ((∅ : Finset R).image r)) (r 2) (r 3)) : Has G r trAB_ :=
  meet hr closeA_ closeB_ (by decide +kernel) h

def trAB_A : Terms :=
  [16384, 134217728, 4100, 8256, 12, 524292, 262152, 192, 8388672, 4194432, 4162, 8212, 134,
   148, 131204, 8388628, 74, 88, 131144, 4194328, 524354, 262274]
theorem getAB_A (hr : Function.Injective r)
    (h : Share (under G (({2} : Finset R).image r)) (r 2) (r 3)) : Has G r trAB_A :=
  meet hr closeA_A closeB_A (by decide +kernel) h

def trAB_B : Terms :=
  [2048, 134217728, 264, 640, 12, 524292, 262152, 192, 8388672, 4194432, 386, 536, 134, 148,
   131204, 8388628, 74, 88, 131144, 4194328, 524354, 262274]
theorem getAB_B (hr : Function.Injective r)
    (h : Share (under G (({3} : Finset R).image r)) (r 2) (r 3)) : Has G r trAB_B :=
  meet hr closeA_B closeB_B (by decide +kernel) h

def trTA_ : Terms :=
  [256, 4, 262144, 6144, 528, 20480, 16392, 540672, 134221824, 66, 80, 131136, 4194320, 10256,
   4736, 24592, 16514, 16528, 147584, 8405008, 12352, 4288, 8392768, 4198528, 8264, 532544,
   134225936]
theorem getTA_ (hr : Function.Injective r)
    (h : Share (under G ((∅ : Finset R).image r)) (r 0) (r 2)) : Has G r trTA_ :=
  meet hr closeT_ closeA_ (by decide +kernel) h

def trTA_A : Terms :=
  [4, 262144, 20480, 16392, 540672, 134221824, 66, 80, 131136, 4194320, 24592, 16514, 16528,
   147584, 8405008, 12352, 4288, 8392768, 4198528, 8264, 532544, 134225936]
theorem getTA_A (hr : Function.Injective r)
    (h : Share (under G (({2} : Finset R).image r)) (r 0) (r 2)) : Has G r trTA_A :=
  meet hr closeT_A closeA_A (by decide +kernel) h

def trTA_B : Terms :=
  [256, 4, 262144, 528, 66, 80, 131136, 4194320]
theorem getTA_B (hr : Function.Injective r)
    (h : Share (under G (({3} : Finset R).image r)) (r 0) (r 2)) : Has G r trTA_B :=
  meet hr closeT_B closeA_B (by decide +kernel) h

def trTA_T : Terms :=
  [256, 262144, 6144, 528, 20480, 540672, 134221824, 80, 131136, 4194320, 10256, 4736, 24592,
   16528, 147584, 8405008, 12352, 4288, 8392768, 4198528, 532544, 134225936]
theorem getTA_T (hr : Function.Injective r)
    (h : Share (under G (({0} : Finset R).image r)) (r 0) (r 2)) : Has G r trTA_T :=
  meet hr closeT_T closeA_T (by decide +kernel) h

def trTA_TA : Terms :=
  [262144, 20480, 540672, 134221824, 80, 131136, 4194320, 24592, 16528, 147584, 8405008, 12352,
   4288, 8392768, 4198528, 532544, 134225936]
theorem getTA_TA (hr : Function.Injective r)
    (h : Share (under G (({0, 2} : Finset R).image r)) (r 0) (r 2)) : Has G r trTA_TA :=
  meet hr closeT_TA closeA_TA (by decide +kernel) h

def trTB_A : Terms :=
  [4096, 8, 524288, 8208, 130, 144, 131200, 8388624]
theorem getTB_A (hr : Function.Injective r)
    (h : Share (under G (({2} : Finset R).image r)) (r 0) (r 3)) : Has G r trTB_A :=
  meet hr closeT_A closeB_A (by decide +kernel) h

def trTB_B : Terms :=
  [8, 524288, 2304, 2052, 264192, 134217984, 130, 144, 131200, 8388624, 2576, 2114, 2128,
   133184, 4196368, 896, 448, 8388928, 4194688, 644, 262784, 134218256]
theorem getTB_B (hr : Function.Injective r)
    (h : Share (under G (({3} : Finset R).image r)) (r 0) (r 3)) : Has G r trTB_B :=
  meet hr closeT_B closeB_B (by decide +kernel) h

def trTY_A : Terms :=
  [2, 16, 131072, 12288, 4224, 8392704, 8200, 532480]
theorem getTY_A (hr : Function.Injective r)
    (h : Share (under G (({2} : Finset R).image r)) (r 0) (r 1)) : Has G r trTY_A :=
  meet hr closeT_A closeY_A (by decide +kernel) h

def trTY_T : Terms :=
  [16, 131072, 768, 320, 4194560, 262656, 12288, 4224, 8392704, 532480, 10496, 6656, 6208,
   4200448, 272384, 24832, 16768, 8405248, 134226176, 20992, 541184, 134222336]
theorem getTY_T (hr : Function.Injective r)
    (h : Share (under G (({0} : Finset R).image r)) (r 0) (r 1)) : Has G r trTY_T :=
  meet hr closeT_T closeY_T (by decide +kernel) h

def trTY_TA : Terms :=
  [16, 131072, 12288, 4224, 8392704, 532480]
theorem getTY_TA (hr : Function.Injective r)
    (h : Share (under G (({0, 2} : Finset R).image r)) (r 0) (r 1)) : Has G r trTY_TA :=
  meet hr closeT_TA closeY_TA (by decide +kernel) h

def trYA_ : Terms :=
  [512, 64, 4194304, 10240, 258, 24576, 16512, 8404992, 134225920, 6, 20, 131076, 262146, 6146,
   8456, 20482, 16394, 16408, 147464, 540674, 12292, 4228, 8392708, 134221826, 8204, 532484,
   270344]
theorem getYA_ (hr : Function.Injective r)
    (h : Share (under G ((∅ : Finset R).image r)) (r 1) (r 2)) : Has G r trYA_ :=
  meet hr closeY_ closeA_ (by decide +kernel) h

def trYA_A : Terms :=
  [64, 4194304, 24576, 16512, 8404992, 134225920, 6, 20, 131076, 262146, 20482, 16394, 16408,
   147464, 540674, 12292, 4228, 8392708, 134221826, 8204, 532484, 270344]
theorem getYA_A (hr : Function.Injective r)
    (h : Share (under G (({2} : Finset R).image r)) (r 1) (r 2)) : Has G r trYA_A :=
  meet hr closeY_A closeA_A (by decide +kernel) h

def trYA_TA : Terms :=
  [64, 4194304, 24576, 16512, 8404992, 134225920]
theorem getYA_TA (hr : Function.Injective r)
    (h : Share (under G (({0, 2} : Finset R).image r)) (r 1) (r 2)) : Has G r trYA_TA :=
  meet hr closeY_TA closeA_TA (by decide +kernel) h
-- s0 through s10 correspond to the atoms of C in reading order.
-- They cover failure of each separation or non-ancestry statement.
def s0 : Terms :=
  [2, 16, 131072, 12288, 4224, 8392704, 8200, 532480, 68, 4194308, 262208, 4456448, 20544,
   4214784, 24580, 286720, 16516, 8404996, 16456, 16520, 4210696, 8405000, 540736, 278656,
   540800, 8667136, 4734976, 8929280, 134221888, 138416128, 134225924, 134488064]
def s1 : Terms :=
  [16, 131072, 768, 320, 4194560, 262656, 12288, 4224, 8392704, 532480, 10496, 6656, 6208,
   4200448, 272384, 24832, 16768, 8405248, 134226176, 20992, 541184, 134222336]
def s2 : Terms :=
  [2, 516, 16904, 8200, 10244]
def s3 : Terms :=
  [256, 4, 262144, 6144, 528, 20480, 16392, 540672, 134221824, 66, 80, 131136, 4194320, 10256,
   4736, 24592, 16514, 16528, 147584, 8405008, 12352, 4288, 8392768, 4198528, 8264, 532544,
   134225936]
def s4 : Terms :=
  [512, 64, 4194304, 10240, 258, 24576, 16512, 8404992, 134225920, 6, 20, 131076, 262146, 6146,
   8456, 20482, 16394, 16408, 147464, 540674, 12292, 4228, 8392708, 134221826, 8204, 532484,
   270344]
def s5 : Terms :=
  [2048, 16384, 134217728, 264, 640, 4100, 8256, 12, 524292, 262152, 192, 8388672, 4194432, 386,
   536, 4162, 8212, 134, 148, 131204, 8388628, 74, 88, 131144, 4194328, 524354, 262274]
def s6 : Terms :=
  [4096, 8, 524288, 16388, 278528, 8208, 134217732, 130, 144, 131200, 8388624, 134479872, 16450,
   16464, 147520, 4210704, 8260, 8258, 270400, 139328, 196, 8388676, 4194436, 134217794,
   8388674, 262336, 134217808, 134348864, 8650816, 8519744, 4456576, 138412048]
def s7 : Terms :=
  [256, 4, 262144, 2056, 526336, 528, 134217736, 66, 80, 131136, 4194320, 134742016, 2178, 2192,
   133248, 8390672, 648, 642, 524928, 131712, 200, 8388680, 4194440, 134217858, 4194434, 524480,
   8912960, 134217872, 134348928, 4718720, 4325504, 142606352]
def s8 : Terms :=
  [2, 8200]
def s9 : Terms :=
  [256, 262144, 6144, 528, 20480, 540672, 134221824, 80, 131136, 4194320, 10256, 4736, 24592,
   16528, 147584, 8405008, 12352, 4288, 8392768, 4198528, 532544, 134225936]
def s10 : Terms :=
  [64, 4194304, 24576, 16512, 8404992, 134225920, 262160, 393216, 20496, 151552, 540688, 671744,
   274432, 134221952, 266368, 134221840, 134352896, 142610432, 8654848, 794624]
-- X, Y and Z cover failure of the respective three disjuncts.
-- W covers simultaneous failure of the second and third. The final
-- list collects the obstructions and two impossible directed cycles.
def listX : Terms :=
  [2, 16, 131072, 768, 320, 4194560, 262656, 12288, 4224, 8392704, 8200, 532480, 68, 4194308,
   262208, 4456448, 10496, 6656, 6208, 4200448, 272384, 24832, 16768, 8405248, 134226176, 20992,
   541184, 134222336, 20544, 4214784, 24580, 286720, 16516, 8404996, 16456, 16520, 4210696,
   8405000, 540736, 278656, 540800, 8667136, 4734976, 8929280, 134221888, 138416128, 134225924,
   134488064]
def listY : Terms :=
  [2, 6144, 2056, 526336, 768, 264, 320, 4194560, 516, 528, 262656, 20480, 16388, 16392, 278528,
   540672, 4100, 134221824, 8200, 12, 68, 20, 134217732, 524292, 131076, 4194308, 134217736,
   262152, 80, 262208, 131136, 4194320, 134479872, 134742016, 4456448, 10496, 10244, 10256,
   272384, 2192, 133248, 8390672, 24832, 16768, 8405248, 134226176, 4736, 648, 524928, 131712,
   24592, 16528, 147584, 8405008, 12352, 4288, 8392768, 4198528, 532544, 134225936, 200,
   8388680, 4194440, 524480, 8912960, 134217872, 134348928, 4718720, 4325504, 142606352]
def listZ : Terms :=
  [256, 4, 2, 64, 262144, 4194304, 6144, 2056, 526336, 528, 20480, 24576, 16512, 540672,
   8404992, 134221824, 8200, 134225920, 134217736, 134742016, 10256, 2192, 133248, 8390672,
   4736, 648, 524928, 131712, 134217872, 134348928, 142606352]
def listW : Terms :=
  [2, 6144, 2056, 526336, 768, 264, 320, 4194560, 516, 528, 262656, 20480, 16388, 278528,
   540672, 4100, 134221824, 8200, 12, 68, 20, 134217732, 524292, 131076, 4194308, 134217736,
   262152, 80, 262208, 131136, 4194320, 134479872, 134742016, 4456448, 10496, 10244, 10256,
   272384, 2192, 133248, 8390672, 24832, 16768, 8405248, 134226176, 4736, 648, 524928, 131712,
   24592, 16456, 16520, 4210696, 8405000, 16528, 147584, 8405008, 12352, 4288, 8392768, 4198528,
   532544, 134225936, 200, 8388680, 4194440, 524480, 8912960, 134217872, 134348928, 4718720,
   4325504, 142606352]
def blocks : Terms :=
  [2, 20, 68, 131076, 4194308, 8200, 80, 528, 4194320, 320, 131136, 262208, 768, 4194560,
   262656, 4456448, 4228, 16516, 12292, 8392708, 24580, 532484, 134225924, 8404996, 280, 2072,
   262168, 134217752, 16456, 16520, 131336, 133128, 4210696, 8405000, 393224, 134348808, 2192,
   16528, 134217872, 6160, 10256, 526352, 8390672, 20496, 134221840, 24592, 134225936, 278544,
   540688, 8405008, 134479888, 134742032, 142606352, 4288, 6208, 12352, 20544, 8392768,
   134221888, 532544, 540736, 16768, 4736, 131712, 6272, 133248, 20608, 4198528, 134221952,
   147584, 278656, 540800, 4325504, 134348928, 10496, 24832, 134226176, 8405248, 6656, 20992,
   134222336, 541184, 14336, 137216, 4200448, 8394752, 272384, 534528, 657408, 28672, 134230016,
   151552, 4214784, 8409088, 134352896, 138416128, 142610432, 286720, 548864, 134488064,
   134750208, 409600, 671744, 8667136, 4734976, 8929280, 134610944, 134873088, 4104, 8320]
theorem subs0 : entails s0 listX = true := by decide +kernel
theorem subs1 : entails s1 listX = true := by decide +kernel
theorem subs2 : entails s2 listY = true := by decide +kernel
theorem subs3 : entails (cross s3 s4) listY = true := by decide +kernel
theorem subs4 : entails (cross s5 s6) listY = true := by decide +kernel
theorem subs5 : entails s7 listZ = true := by decide +kernel
theorem subs6 : entails s8 listZ = true := by decide +kernel
theorem subs7 : entails s9 listZ = true := by decide +kernel
theorem subs8 : entails s10 listZ = true := by decide +kernel
theorem subs9 : entails (cross listY listZ) listW = true := by decide +kernel
theorem subs10 : entails (cross listX listW) blocks = true := by decide +kernel

theorem Share.swap {x y : Fin n} : Share G x y → Share G y x :=
  fun ⟨i,h,k⟩ => ⟨i,k,h⟩

theorem cuts (G : Graph (Fin n)) (r : R → Fin n) :
    under (under G {r 2}) {r 0} = under G (({0,2} : Finset R).image r) := by
  funext i
  ext j
  simp [under, and_comm, and_left_comm]

theorem cond0 (hr : Function.Injective r) (h : ¬ Has G r s0) : DSep G {r 1} {r 0} {r 2} := by
  apply DSep.symm
  apply split1
  · intro s
    exact h ((getTY_A hr (by simpa using s)).imp (by decide +kernel))
  · intro s t
    exact h (((getTA_A hr (by simpa using s)).and (getYA_A hr (by simpa using t))).imp
      (by decide +kernel))

theorem cond1 (hr : Function.Injective r) (h : ¬ Has G r s1) :
    DSep (under G {r 0}) {r 0} {r 1} ∅ :=
  split0 fun s => h (getTY_T hr (by simpa using s))

theorem cond2 (hr : Function.Injective r) (h : ¬ Has G r s2) :
    r 0 ∉ ancestors G {r 1} := by
  intro e
  have u := role_path (G := G) (x := 0) hr (makeClosed closeY_)
    (by simpa using ancestor_path e)
  exact h (u.imp (by decide +kernel))

theorem cond3 (hr : Function.Injective r) (h : ¬ Has G r s3) : DSep G {r 0} {r 2} ∅ :=
  split0 fun s => h (getTA_ hr (by simpa using s))

theorem cond4 (hr : Function.Injective r) (h : ¬ Has G r s4) : DSep G {r 2} {r 1} ∅ :=
  split0 fun s => h (getYA_ hr (by simpa using s.swap))

theorem cond5 (hr : Function.Injective r) (h : ¬ Has G r s5) : DSep G {r 2} {r 3} ∅ :=
  split0 fun s => h (getAB_ hr (by simpa using s))

theorem cond6 (hr : Function.Injective r) (h : ¬ Has G r s6) : DSep G {r 0} {r 3} {r 2} := by
  apply split1
  · intro s
    exact h ((getTB_A hr (by simpa using s)).imp (by decide +kernel))
  · intro s t
    exact h (((getTA_A hr (by simpa using s)).and (getAB_A hr (by simpa using t.swap))).imp
      (by decide +kernel))

theorem cond7 (hr : Function.Injective r) (h : ¬ Has G r s7) : DSep G {r 0} {r 2} {r 3} := by
  apply split1
  · intro s
    exact h ((getTA_B hr (by simpa using s)).imp (by decide +kernel))
  · intro s t
    exact h (((getTB_B hr (by simpa using s)).and (getAB_B hr (by simpa using t))).imp
      (by decide +kernel))

theorem cond8 (hr : Function.Injective r) (h : ¬ Has G r s8) :
    r 0 ∉ ancestors (bar G {r 2}) {r 1} := by
  intro e
  have b := barred (by simp [hr.eq_iff]) (by simp [hr.eq_iff]) (ancestor_path e)
  have u := role_path (G := G) (x := 0) hr (makeClosed closeY_A) (by simpa using b)
  exact h (u.imp (by decide +kernel))

theorem cond9 (hr : Function.Injective r) (h : ¬ Has G r s9) :
    DSep (under G {r 0}) {r 0} {r 2} ∅ :=
  split0 fun s => h (getTA_T hr (by simpa using s))

theorem cond10 (hr : Function.Injective r) (h : ¬ Has G r s10) :
    DSep (under G {r 2}) {r 2} {r 1} {r 0} := by
  apply DSep.symm
  apply split1
  · intro s
    rw [cuts] at s
    exact h ((getYA_TA hr s).imp (by decide +kernel))
  · intro s t
    rw [cuts] at s t
    exact h (((getTY_TA hr s.swap).and (getTA_TA hr t.swap)).imp (by decide +kernel))

theorem reduction (hr : Function.Injective r) (h : ¬Has G r blocks) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, insert_empty_eq, bar_empty,
    under_empty]
  by_cases hx : Has G r listX
  · right
    by_cases hy : Has G r listY
    · right
      have hz : ¬Has G r listZ := fun z => h ((hx.and ((hy.and z).imp subs9)).imp subs10)
      exact ⟨cond7 hr (fun u => hz (u.imp subs5)), cond8 hr (fun u => hz (u.imp subs6)),
        cond9 hr (fun u => hz (u.imp subs7)), cond10 hr (fun u => hz (u.imp subs8))⟩
    · left
      refine ⟨cond2 hr (fun u => hy (u.imp subs2)), ?_, ?_⟩
      · by_cases h3 : Has G r s3
        · exact .inr (cond4 hr (fun u => hy ((h3.and u).imp subs3)))
        · exact .inl (cond3 hr h3)
      · by_cases h5 : Has G r s5
        · exact .inr (cond6 hr (fun u => hy ((h5.and u).imp subs4)))
        · exact .inl (cond5 hr h5)
  · exact .inl ⟨cond0 hr (fun u => hx (u.imp subs0)), cond1 hr (fun u => hx (u.imp subs1))⟩

theorem reject {a : ℕ} {L : Terms} (h : Realized G r a → False)
    (k : ¬Has G r L) : ¬Has G r (a :: L) := by
  rintro ⟨b,e,w⟩
  rcases List.mem_cons.mp e with rfl | u
  · exact h w
  · exact k ⟨b,u,w⟩

theorem necessary : Formula.Necessary F C := by
  intro n G hG r hr hv
  apply reduction hr
  unfold blocks
  refine reject (fun u => ban_TY hG hr hv (u.1 0 1 (by decide))) ?_
  refine reject (fun u => ban_TA_YT hG hr hv (u.1 0 2 (by decide)) (u.1 1 0 (by decide))) ?_
  refine reject (fun u => ban_TA_YA hG hr hv (u.1 0 2 (by decide)) (u.1 1 2 (by decide))) ?_
  refine reject (fun u => ban_TA_ty hG hr hv (u.1 0 2 (by decide)) (u.2 0 1 (by decide))) ?_
  refine reject (fun u => ban_TA_ya hG hr hv (u.1 0 2 (by decide)) (u.2 1 2 (by decide))) ?_
  refine reject (fun u => ban_BY_TB hG hr hv (u.1 3 1 (by decide)) (u.1 0 3 (by decide))) ?_
  refine reject (fun u => ban_YA_YT hG hr hv (u.1 1 2 (by decide)) (u.1 1 0 (by decide))) ?_
  refine reject (fun u => ban_AY_YT hG hr hv (u.1 2 1 (by decide)) (u.1 1 0 (by decide))) ?_
  refine reject (fun u => ban_YT_ya hG hr hv (u.1 1 0 (by decide)) (u.2 1 2 (by decide))) ?_
  refine reject (fun u => ban_AT_YA hG hr hv (u.1 2 0 (by decide)) (u.1 1 2 (by decide))) ?_
  refine reject (fun u => ban_YA_ty hG hr hv (u.1 1 2 (by decide)) (u.2 0 1 (by decide))) ?_
  refine reject (fun u => ban_YA_ta hG hr hv (u.1 1 2 (by decide)) (u.2 0 2 (by decide))) ?_
  refine reject (fun u => ban_AT_AY hG hr hv (u.1 2 0 (by decide)) (u.1 2 1 (by decide))) ?_
  refine reject (fun u => ban_AT_ya hG hr hv (u.1 2 0 (by decide)) (u.2 1 2 (by decide))) ?_
  refine reject (fun u => ban_AY_ta hG hr hv (u.1 2 1 (by decide)) (u.2 0 2 (by decide))) ?_
  refine reject (fun u => ban_ta_ya hG hr hv (u.2 0 2 (by decide)) (u.2 1 2 (by decide))) ?_
  refine reject (fun u => ban_BT_TA_YB hG hr hv (u.1 3 0 (by decide)) (u.1 0 2 (by decide)) (u.1 1 3 (by decide))) ?_
  refine reject (fun u => ban_BA_TA_YB hG hr hv (u.1 3 2 (by decide)) (u.1 0 2 (by decide)) (u.1 1 3 (by decide))) ?_
  refine reject (fun u => ban_BT_BY_TA hG hr hv (u.1 3 0 (by decide)) (u.1 3 1 (by decide)) (u.1 0 2 (by decide))) ?_
  refine reject (fun u => ban_BT_TA_yb hG hr hv (u.1 3 0 (by decide)) (u.1 0 2 (by decide)) (u.2 1 3 (by decide))) ?_
  refine reject (fun u => ban_BA_BY_TA hG hr hv (u.1 3 2 (by decide)) (u.1 3 1 (by decide)) (u.1 0 2 (by decide))) ?_
  refine reject (fun u => ban_BY_TA_tb hG hr hv (u.1 3 1 (by decide)) (u.1 0 2 (by decide)) (u.2 0 3 (by decide))) ?_
  refine reject (fun u => ban_BY_TA_ab hG hr hv (u.1 3 1 (by decide)) (u.1 0 2 (by decide)) (u.2 2 3 (by decide))) ?_
  refine reject (fun u => ban_BA_TA_yb hG hr hv (u.1 3 2 (by decide)) (u.1 0 2 (by decide)) (u.2 1 3 (by decide))) ?_
  refine reject (fun u => ban_AT_TB_YT hG hr hv (u.1 2 0 (by decide)) (u.1 0 3 (by decide)) (u.1 1 0 (by decide))) ?_
  refine reject (fun u => ban_AB_TB_YT hG hr hv (u.1 2 3 (by decide)) (u.1 0 3 (by decide)) (u.1 1 0 (by decide))) ?_
  refine reject (fun u => ban_TB_YT_ta hG hr hv (u.1 0 3 (by decide)) (u.1 1 0 (by decide)) (u.2 0 2 (by decide))) ?_
  refine reject (fun u => ban_TB_YT_ab hG hr hv (u.1 0 3 (by decide)) (u.1 1 0 (by decide)) (u.2 2 3 (by decide))) ?_
  refine reject (fun u => ban_BA_TB_YA hG hr hv (u.1 3 2 (by decide)) (u.1 0 3 (by decide)) (u.1 1 2 (by decide))) ?_
  refine reject (fun u => ban_BA_TB_YB hG hr hv (u.1 3 2 (by decide)) (u.1 0 3 (by decide)) (u.1 1 3 (by decide))) ?_
  refine reject (fun u => ban_AT_TB_ty hG hr hv (u.1 2 0 (by decide)) (u.1 0 3 (by decide)) (u.2 0 1 (by decide))) ?_
  refine reject (fun u => ban_AB_TB_ty hG hr hv (u.1 2 3 (by decide)) (u.1 0 3 (by decide)) (u.2 0 1 (by decide))) ?_
  refine reject (fun u => ban_BA_TB_ya hG hr hv (u.1 3 2 (by decide)) (u.1 0 3 (by decide)) (u.2 1 2 (by decide))) ?_
  refine reject (fun u => ban_BA_TB_yb hG hr hv (u.1 3 2 (by decide)) (u.1 0 3 (by decide)) (u.2 1 3 (by decide))) ?_
  refine reject (fun u => ban_TB_ta_ty hG hr hv (u.1 0 3 (by decide)) (u.2 0 2 (by decide)) (u.2 0 1 (by decide))) ?_
  refine reject (fun u => ban_TB_ab_ty hG hr hv (u.1 0 3 (by decide)) (u.2 2 3 (by decide)) (u.2 0 1 (by decide))) ?_
  refine reject (fun u => ban_AB_YB_YT hG hr hv (u.1 2 3 (by decide)) (u.1 1 3 (by decide)) (u.1 1 0 (by decide))) ?_
  refine reject (fun u => ban_BA_YB_YT hG hr hv (u.1 3 2 (by decide)) (u.1 1 3 (by decide)) (u.1 1 0 (by decide))) ?_
  refine reject (fun u => ban_YB_YT_ab hG hr hv (u.1 1 3 (by decide)) (u.1 1 0 (by decide)) (u.2 2 3 (by decide))) ?_
  refine reject (fun u => ban_AB_BT_YT hG hr hv (u.1 2 3 (by decide)) (u.1 3 0 (by decide)) (u.1 1 0 (by decide))) ?_
  refine reject (fun u => ban_AB_BY_YT hG hr hv (u.1 2 3 (by decide)) (u.1 3 1 (by decide)) (u.1 1 0 (by decide))) ?_
  refine reject (fun u => ban_AB_YT_tb hG hr hv (u.1 2 3 (by decide)) (u.1 1 0 (by decide)) (u.2 0 3 (by decide))) ?_
  refine reject (fun u => ban_AB_YT_yb hG hr hv (u.1 2 3 (by decide)) (u.1 1 0 (by decide)) (u.2 1 3 (by decide))) ?_
  refine reject (fun u => ban_BA_BT_YT hG hr hv (u.1 3 2 (by decide)) (u.1 3 0 (by decide)) (u.1 1 0 (by decide))) ?_
  refine reject (fun u => ban_BT_YT_ab hG hr hv (u.1 3 0 (by decide)) (u.1 1 0 (by decide)) (u.2 2 3 (by decide))) ?_
  refine reject (fun u => ban_BA_BY_YT hG hr hv (u.1 3 2 (by decide)) (u.1 3 1 (by decide)) (u.1 1 0 (by decide))) ?_
  refine reject (fun u => ban_BY_YT_ab hG hr hv (u.1 3 1 (by decide)) (u.1 1 0 (by decide)) (u.2 2 3 (by decide))) ?_
  refine reject (fun u => ban_BA_YT_ta hG hr hv (u.1 3 2 (by decide)) (u.1 1 0 (by decide)) (u.2 0 2 (by decide))) ?_
  refine reject (fun u => ban_BA_YT_tb hG hr hv (u.1 3 2 (by decide)) (u.1 1 0 (by decide)) (u.2 0 3 (by decide))) ?_
  refine reject (fun u => ban_BA_YT_yb hG hr hv (u.1 3 2 (by decide)) (u.1 1 0 (by decide)) (u.2 1 3 (by decide))) ?_
  refine reject (fun u => ban_YT_ab_ta hG hr hv (u.1 1 0 (by decide)) (u.2 2 3 (by decide)) (u.2 0 2 (by decide))) ?_
  refine reject (fun u => ban_YT_ab_tb hG hr hv (u.1 1 0 (by decide)) (u.2 2 3 (by decide)) (u.2 0 3 (by decide))) ?_
  refine reject (fun u => ban_YT_ab_yb hG hr hv (u.1 1 0 (by decide)) (u.2 2 3 (by decide)) (u.2 1 3 (by decide))) ?_
  refine reject (fun u => ban_BT_YA_YB hG hr hv (u.1 3 0 (by decide)) (u.1 1 2 (by decide)) (u.1 1 3 (by decide))) ?_
  refine reject (fun u => ban_AB_BT_YA hG hr hv (u.1 2 3 (by decide)) (u.1 3 0 (by decide)) (u.1 1 2 (by decide))) ?_
  refine reject (fun u => ban_BT_BY_YA hG hr hv (u.1 3 0 (by decide)) (u.1 3 1 (by decide)) (u.1 1 2 (by decide))) ?_
  refine reject (fun u => ban_BA_BT_YA hG hr hv (u.1 3 2 (by decide)) (u.1 3 0 (by decide)) (u.1 1 2 (by decide))) ?_
  refine reject (fun u => ban_BT_YA_yb hG hr hv (u.1 3 0 (by decide)) (u.1 1 2 (by decide)) (u.2 1 3 (by decide))) ?_
  refine reject (fun u => ban_BT_YA_ab hG hr hv (u.1 3 0 (by decide)) (u.1 1 2 (by decide)) (u.2 2 3 (by decide))) ?_
  refine reject (fun u => ban_BY_YA_tb hG hr hv (u.1 3 1 (by decide)) (u.1 1 2 (by decide)) (u.2 0 3 (by decide))) ?_
  refine reject (fun u => ban_BA_YA_tb hG hr hv (u.1 3 2 (by decide)) (u.1 1 2 (by decide)) (u.2 0 3 (by decide))) ?_
  refine reject (fun u => ban_AT_BA_YB hG hr hv (u.1 2 0 (by decide)) (u.1 3 2 (by decide)) (u.1 1 3 (by decide))) ?_
  refine reject (fun u => ban_AY_BT_YB hG hr hv (u.1 2 1 (by decide)) (u.1 3 0 (by decide)) (u.1 1 3 (by decide))) ?_
  refine reject (fun u => ban_AY_YB_ty hG hr hv (u.1 2 1 (by decide)) (u.1 1 3 (by decide)) (u.2 0 1 (by decide))) ?_
  refine reject (fun u => ban_AB_BT_YB hG hr hv (u.1 2 3 (by decide)) (u.1 3 0 (by decide)) (u.1 1 3 (by decide))) ?_
  refine reject (fun u => ban_AB_YB_ty hG hr hv (u.1 2 3 (by decide)) (u.1 1 3 (by decide)) (u.2 0 1 (by decide))) ?_
  refine reject (fun u => ban_BA_BT_YB hG hr hv (u.1 3 2 (by decide)) (u.1 3 0 (by decide)) (u.1 1 3 (by decide))) ?_
  refine reject (fun u => ban_BT_YB_ya hG hr hv (u.1 3 0 (by decide)) (u.1 1 3 (by decide)) (u.2 1 2 (by decide))) ?_
  refine reject (fun u => ban_BT_YB_ab hG hr hv (u.1 3 0 (by decide)) (u.1 1 3 (by decide)) (u.2 2 3 (by decide))) ?_
  refine reject (fun u => ban_BA_YB_ty hG hr hv (u.1 3 2 (by decide)) (u.1 1 3 (by decide)) (u.2 0 1 (by decide))) ?_
  refine reject (fun u => ban_BA_YB_ta hG hr hv (u.1 3 2 (by decide)) (u.1 1 3 (by decide)) (u.2 0 2 (by decide))) ?_
  refine reject (fun u => ban_BA_YB_tb hG hr hv (u.1 3 2 (by decide)) (u.1 1 3 (by decide)) (u.2 0 3 (by decide))) ?_
  refine reject (fun u => ban_YB_ty_ya hG hr hv (u.1 1 3 (by decide)) (u.2 0 1 (by decide)) (u.2 1 2 (by decide))) ?_
  refine reject (fun u => ban_YB_ab_ty hG hr hv (u.1 1 3 (by decide)) (u.2 2 3 (by decide)) (u.2 0 1 (by decide))) ?_
  refine reject (fun u => ban_AB_AT_BY hG hr hv (u.1 2 3 (by decide)) (u.1 2 0 (by decide)) (u.1 3 1 (by decide))) ?_
  refine reject (fun u => ban_AT_BA_BY hG hr hv (u.1 2 0 (by decide)) (u.1 3 2 (by decide)) (u.1 3 1 (by decide))) ?_
  refine reject (fun u => ban_AT_BY_ab hG hr hv (u.1 2 0 (by decide)) (u.1 3 1 (by decide)) (u.2 2 3 (by decide))) ?_
  refine reject (fun u => ban_AT_BA_yb hG hr hv (u.1 2 0 (by decide)) (u.1 3 2 (by decide)) (u.2 1 3 (by decide))) ?_
  refine reject (fun u => ban_AB_AY_BT hG hr hv (u.1 2 3 (by decide)) (u.1 2 1 (by decide)) (u.1 3 0 (by decide))) ?_
  refine reject (fun u => ban_AY_BA_BT hG hr hv (u.1 2 1 (by decide)) (u.1 3 2 (by decide)) (u.1 3 0 (by decide))) ?_
  refine reject (fun u => ban_AY_BT_ab hG hr hv (u.1 2 1 (by decide)) (u.1 3 0 (by decide)) (u.2 2 3 (by decide))) ?_
  refine reject (fun u => ban_AY_BA_tb hG hr hv (u.1 2 1 (by decide)) (u.1 3 2 (by decide)) (u.2 0 3 (by decide))) ?_
  refine reject (fun u => ban_AB_BT_BY hG hr hv (u.1 2 3 (by decide)) (u.1 3 0 (by decide)) (u.1 3 1 (by decide))) ?_
  refine reject (fun u => ban_AB_BT_ty hG hr hv (u.1 2 3 (by decide)) (u.1 3 0 (by decide)) (u.2 0 1 (by decide))) ?_
  refine reject (fun u => ban_AB_BT_ya hG hr hv (u.1 2 3 (by decide)) (u.1 3 0 (by decide)) (u.2 1 2 (by decide))) ?_
  refine reject (fun u => ban_AB_BT_yb hG hr hv (u.1 2 3 (by decide)) (u.1 3 0 (by decide)) (u.2 1 3 (by decide))) ?_
  refine reject (fun u => ban_AB_BY_ta hG hr hv (u.1 2 3 (by decide)) (u.1 3 1 (by decide)) (u.2 0 2 (by decide))) ?_
  refine reject (fun u => ban_AB_BY_tb hG hr hv (u.1 2 3 (by decide)) (u.1 3 1 (by decide)) (u.2 0 3 (by decide))) ?_
  refine reject (fun u => ban_AB_tb_ty hG hr hv (u.1 2 3 (by decide)) (u.2 0 3 (by decide)) (u.2 0 1 (by decide))) ?_
  refine reject (fun u => ban_BA_BT_BY hG hr hv (u.1 3 2 (by decide)) (u.1 3 0 (by decide)) (u.1 3 1 (by decide))) ?_
  refine reject (fun u => ban_BT_BY_ab hG hr hv (u.1 3 0 (by decide)) (u.1 3 1 (by decide)) (u.2 2 3 (by decide))) ?_
  refine reject (fun u => ban_BA_BT_ty hG hr hv (u.1 3 2 (by decide)) (u.1 3 0 (by decide)) (u.2 0 1 (by decide))) ?_
  refine reject (fun u => ban_BA_BT_ya hG hr hv (u.1 3 2 (by decide)) (u.1 3 0 (by decide)) (u.2 1 2 (by decide))) ?_
  refine reject (fun u => ban_BA_BT_yb hG hr hv (u.1 3 2 (by decide)) (u.1 3 0 (by decide)) (u.2 1 3 (by decide))) ?_
  refine reject (fun u => ban_BT_ab_ty hG hr hv (u.1 3 0 (by decide)) (u.2 2 3 (by decide)) (u.2 0 1 (by decide))) ?_
  refine reject (fun u => ban_BT_ab_ya hG hr hv (u.1 3 0 (by decide)) (u.2 2 3 (by decide)) (u.2 1 2 (by decide))) ?_
  refine reject (fun u => ban_BT_ab_yb hG hr hv (u.1 3 0 (by decide)) (u.2 2 3 (by decide)) (u.2 1 3 (by decide))) ?_
  refine reject (fun u => ban_BA_BY_ta hG hr hv (u.1 3 2 (by decide)) (u.1 3 1 (by decide)) (u.2 0 2 (by decide))) ?_
  refine reject (fun u => ban_BA_BY_tb hG hr hv (u.1 3 2 (by decide)) (u.1 3 1 (by decide)) (u.2 0 3 (by decide))) ?_
  refine reject (fun u => ban_BY_ab_ta hG hr hv (u.1 3 1 (by decide)) (u.2 2 3 (by decide)) (u.2 0 2 (by decide))) ?_
  refine reject (fun u => ban_BY_ab_tb hG hr hv (u.1 3 1 (by decide)) (u.2 2 3 (by decide)) (u.2 0 3 (by decide))) ?_
  refine reject (fun u => ban_BA_ta_ty hG hr hv (u.1 3 2 (by decide)) (u.2 0 2 (by decide)) (u.2 0 1 (by decide))) ?_
  refine reject (fun u => ban_BA_tb_ty hG hr hv (u.1 3 2 (by decide)) (u.2 0 3 (by decide)) (u.2 0 1 (by decide))) ?_
  refine reject (fun u => ban_BA_ta_yb hG hr hv (u.1 3 2 (by decide)) (u.2 0 2 (by decide)) (u.2 1 3 (by decide))) ?_
  refine reject (fun u => ban_BA_tb_ya hG hr hv (u.1 3 2 (by decide)) (u.2 0 3 (by decide)) (u.2 1 2 (by decide))) ?_
  refine reject (fun u => ban_BA_tb_yb hG hr hv (u.1 3 2 (by decide)) (u.2 0 3 (by decide)) (u.2 1 3 (by decide))) ?_
  refine reject (fun u => ban_ab_ta_ty hG hr hv (u.2 2 3 (by decide)) (u.2 0 2 (by decide)) (u.2 0 1 (by decide))) ?_
  refine reject (fun u => ban_ab_tb_ty hG hr hv (u.2 2 3 (by decide)) (u.2 0 3 (by decide)) (u.2 0 1 (by decide))) ?_
  refine reject (fun u => no2 hG (u.1 3 0 (by decide)) (u.1 0 3 (by decide))) ?_
  refine reject (fun u => no2 hG (u.1 3 1 (by decide)) (u.1 1 3 (by decide))) ?_
  simp [Has]

end

end IdTheory.Discovered.Shape52

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape52.F IdTheory.Discovered.Shape52.C :=
  IdTheory.Discovered.Shape52.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape52.F IdTheory.Discovered.Shape52.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape52.necessary

#print axioms IdTheory.Discovered.Shape52.necessary
