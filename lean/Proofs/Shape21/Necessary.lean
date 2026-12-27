import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape21

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b) (sum_{t} P(t) P(y | a, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.sum {0} (.mul (.prob 0 ∅) (.prob 1 {0, 2}))))))

/-- The criterion: (¬(T ∈ An(Y) in G[bar A]) ∧ (({A} ⊥ {Y} | {T} in G) ∨ (((({T} ⊥ {A} | {B} in G[under T]) ∧ ¬(T ∈ An(B) in G)) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G))) ∧ ((({A} ⊥ {Y} | {T} in G[under A]) ∧ ¬(A ∈ An(T) in G)) ∨ ({T} ⊥ {A} | {} in G) ∨ (¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G)))))). -/
def C : Crit 4 := (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [2] [1] [0]) (.and (.or (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.not (.anc ⟨[], []⟩ 0 3))) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], []⟩ [2] [3] [0]))) (.or (.and (.dsep ⟨[], [2]⟩ [2] [1] [0]) (.not (.anc ⟨[], []⟩ 2 0))) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], []⟩ [0] [1] [2])))))))
/- Proof outline
D i j and B i j describe hidden-interior directed paths and hidden common
sources. First we show that validity excludes certain small conjunctions
of these path facts. We then use colorings of the ancestral moral graph
to deduce the required separations from missing path facts. The last
theorem combines these implications by propositional case splits.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

abbrev R := Fin 4
abbrev Bits := R → Bool
def vec (t y a b : Bool) : Bits := ![t,y,a,b]

def both {K : Type} [Add K] (f : Bool → K) : K := f false + f true

def calcF {K : Type} [Field K] (P : Bits → K) : K :=
  let tab := fun t a b => both fun y => P (vec t y a b)
  let tb := fun t b => both fun a => tab t a b
  let ta := fun t a => both fun b => tab t a b
  let bt := fun b => both fun t => tb t b
  let pt := fun t => both fun b => tb t b
  let all := both pt
  both fun b => both fun a =>
    tab true a b / tb true b * (bt b / all *
      both fun t => pt t / all * ((both fun b' => P (vec t true a b')) / ta t a))

def calcD {K : Type} [Add K] (P : Bits → K) : K :=
  both fun a => both fun b => P (vec true true a b)

-- The independent fair bits indexed by Fin h are the hidden sources.
-- A rule counts active parents. Each test has at most three per role,
-- so reducing modulo four only serves to bound arbitrary rules.
abbrev Seed (h : ℕ) := Fin h → Bool
abbrev Rule (h : ℕ) := R → Bits → Seed h → ℕ

def toss (m : ℕ) (b : Bool) : ℕ := if b then m%4+1 else 4-m%4

-- With d true the treatment factor is replaced by one, and calcD
-- restricts the sum to the treatment value true.
def cnt {h : ℕ} (f : Rule h) (d : Bool) (w : Bits) (z : Seed h) :=
  let p := fun i => toss (f i w z) (w i)
  (if d then 5 else p 0) * p 1 * p 2 * p 3

def tot : (h : ℕ) → (Seed h → ℕ) → ℕ
  | 0, g => g (fun _ => false)
  | k+1, g => both fun b => tot k fun z => g (Fin.cons b z)

def small {h : ℕ} (f : Rule h) (d : Bool) (w : Bits) : ℚ :=
  (tot h (cnt f d w) : ℚ) / (625 * 2^h)

noncomputable section

theorem tot_eq (h : ℕ) (g : Seed h → ℕ) : tot h g = ∑ z, g z := by
  induction h with
  | zero =>
    rw [tot, Fintype.sum_unique]
    congr
    exact Subsingleton.elim _ _
  | succ h ih =>
    rw [tot, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (h+1) => Bool)) g,
      Fintype.sum_prod_type, Fintype.sum_bool, add_comm (∑ y, g ((Fin.consEquiv (fun _ : Fin (h+1) => Bool)) (true, y)))]
    simp only [both, ih]
    rfl

theorem num_cast (p : Bits → ℚ) :
    calcF (fun w => (p w : ℝ)) = ((calcF p : ℚ) : ℝ) ∧
    calcD (fun w => (p w : ℝ)) = ((calcD p : ℚ) : ℝ) := by
  simp only [calcF, calcD, both, Rat.cast_add, Rat.cast_mul, Rat.cast_div, and_self]

theorem small_pos {h : ℕ} (f : Rule h) (d : Bool) (w : Bits) :
    0 < (small f d w : ℝ) := by
  have hp (x : ℕ) (b : Bool) : 0 < toss x b := by unfold toss; split <;> omega
  have hc (z : Seed h) : 0 < cnt f d w z := by
    unfold cnt
    dsimp
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by split <;> first | exact hp _ _ | decide)
      (hp _ _)) (hp _ _)) (hp _ _)
  have hs := Finset.sum_pos (s := univ) (fun z _ => hc z) univ_nonempty
  rw [small, tot_eq]
  exact Rat.cast_pos.mpr (div_pos (Nat.cast_pos.mpr hs)
    (mul_pos (by norm_num) (pow_pos (by norm_num) _)))

-- Limits through positive parameters. This allows deterministic relays
-- while requiring positivity of every marginal used as a denominator.
def Lim (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, 0 < x → x < δ → |f x - a| < ε

namespace Lim
variable {f g : ℝ → ℝ} {a b : ℝ}

theorem const (a : ℝ) : Lim (fun _ => a) a :=
  fun ε e => ⟨1, by norm_num, fun _ _ _ => by simpa⟩

theorem param : Lim (fun x => x) 0 :=
  fun ε e => ⟨ε,e,fun _ h k => by simpa [abs_of_pos h]⟩

theorem add (u : Lim f a) (v : Lim g b) : Lim (fun x => f x + g x) (a + b) := by
  intro ε e
  obtain ⟨s,hs,us⟩ := u (ε/2) (half_pos e)
  obtain ⟨t,ht,vt⟩ := v (ε/2) (half_pos e)
  refine ⟨min s t, lt_min hs ht, fun x h k => ?_⟩
  rw [add_sub_add_comm]
  apply lt_of_le_of_lt (abs_add_le _ _)
  obtain ⟨m,n⟩ := lt_min_iff.mp k
  linarith [us x h m, vt x h n]

theorem mul (u : Lim f a) (v : Lim g b) : Lim (fun x => f x * g x) (a * b) := by
  intro ε e
  have ha : 0 < |a| + 1 := by linarith [abs_nonneg a]
  have hb : 0 < |b| + 1 := by linarith [abs_nonneg b]
  obtain ⟨s,hs,us⟩ := u (min 1 (ε/2 / (|b|+1))) (lt_min (by norm_num) (div_pos (half_pos e) hb))
  obtain ⟨t,ht,vt⟩ := v (ε/2 / (|a|+1)) (div_pos (half_pos e) ha)
  refine ⟨min s t, lt_min hs ht, fun x h k => ?_⟩
  obtain ⟨m,n⟩ := lt_min_iff.mp k
  obtain ⟨p,q⟩ := lt_min_iff.mp (us x h m)
  rw [show f x * g x - a * b = (g x - b) * f x + (f x - a) * b by ring]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul, abs_mul]
  have hf : |f x| ≤ |a|+1 := by linarith [abs_sub_abs_le_abs_sub (f x) a]
  have hx := mul_le_mul_of_nonneg_left hf (abs_nonneg (g x-b))
  have hy := mul_le_mul_of_nonneg_left (show |b| ≤ |b|+1 by linarith) (abs_nonneg (f x-a))
  linarith [(lt_div_iff₀ ha).mp (vt x h n), (lt_div_iff₀ hb).mp q]

theorem inv (v : Lim g b) (hb : 0 < b) : Lim (fun x => (g x)⁻¹) b⁻¹ := by
  intro ε e
  obtain ⟨t,ht,vt⟩ := v (min (b/2) (ε*(b/2*b))) (lt_min (half_pos hb)
    (mul_pos e (mul_pos (half_pos hb) hb)))
  refine ⟨t,ht, fun x h k => ?_⟩
  obtain ⟨p,q⟩ := lt_min_iff.mp (vt x h k)
  have hp : b/2 < g x := by linarith [(abs_lt.mp p).1]
  have hg := lt_trans (half_pos hb) hp
  rw [inv_sub_inv (ne_of_gt hg) (ne_of_gt hb), abs_div, abs_sub_comm,
    abs_of_pos (mul_pos hg hb)]
  exact (div_lt_iff₀ (mul_pos hg hb)).mpr
    (lt_trans q (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hp hb) e))

theorem div (u : Lim f a) (v : Lim g b) (hb : 0 < b) : Lim (fun x => f x / g x) (a/b) := by
  simp only [div_eq_mul_inv]
  exact u.mul (v.inv hb)

theorem sum {α : Type} (s : Finset α) {F : ℝ → α → ℝ} {A : α → ℝ}
    (h : ∀ i ∈ s, Lim (fun x => F x i) (A i)) :
    Lim (fun x => ∑ i ∈ s, F x i) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const _
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem prod {α : Type} (s : Finset α) {F : ℝ → α → ℝ} {A : α → ℝ}
    (h : ∀ i ∈ s, Lim (fun x => F x i) (A i)) :
    Lim (fun x => ∏ i ∈ s, F x i) (∏ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact const _
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem eq (u : Lim f a) (v : Lim g b) (h : ∀ x, 0 < x → f x = g x) : a = b := by
  by_contra hn
  have e := half_pos (abs_pos.mpr (sub_ne_zero.mpr hn))
  obtain ⟨s,hs,us⟩ := u _ e
  obtain ⟨t,ht,vt⟩ := v _ e
  obtain ⟨x,p,q⟩ := exists_between (lt_min hs ht)
  obtain ⟨m,n⟩ := lt_min_iff.mp q
  have hx := us x p m
  rw [h x p, abs_sub_comm] at hx
  linarith [abs_sub_le a (g x) b, vt x p n]
end Lim

variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}
variable {V : Fin n → Type}
section Probability
variable [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

structure Table (G : Graph (Fin n)) (V : Fin n → Type) [∀ i, Fintype (V i)] where
  p : ∀ i, (∀ j, V j) → V i → ℝ
  loc : ∀ i x x', (∀ j ∈ G i, x j = x' j) → p i x = p i x'
  nn : ∀ i x v, 0 ≤ p i x v
  norm : ∀ i x, ∑ v, p i x v = 1

abbrev CPT (V : Fin n → Type) := ∀ i, (∀ j, V j) → V i → ℝ

def law (p : CPT V) (T : Fin n) (d : Bool) (x : ∀ j, V j) : ℝ :=
  ∏ i, if d = true ∧ i = T then 1 else p i x (x i)

def smooth (M : Table G V) (s : ℝ) : CPT V := fun i x v =>
  (M.p i x v + s) / (1 + Fintype.card (V i) * s)

def positive (M : Table G V) (s : ℝ) (hs : 0 < s) : Model G V where
  cpt := smooth M s
  local_ i x x' hx := by unfold smooth; rw [M.loc i x x' hx]
  pos i x v := div_pos (add_pos_of_nonneg_of_pos (M.nn i x v) hs)
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (Nat.cast_nonneg _) hs.le))
  norm i x := by
    simp only [smooth, ← Finset.sum_div, sum_add_distrib, M.norm, sum_const, card_univ, nsmul_eq_mul]
    exact div_self (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (Nat.cast_nonneg _) hs.le)))

omit [∀ i, DecidableEq (V i)] in
theorem law_lim (M : Table G V) (T : Fin n) (d : Bool) (x : ∀ j, V j) :
    Lim (fun s => law (smooth M s) T d x) (law M.p T d x) := by
  apply Lim.prod
  intro i _
  split
  · exact Lim.const _
  · have k := (Lim.const 1).add ((Lim.const (Fintype.card (V i) : ℝ)).mul Lim.param)
    simpa [smooth] using (((Lim.const (M.p i x (x i))).add Lim.param).div k (by simp))

theorem Lim.pair {p : ℝ → Bool → ℝ} {q : Bool → ℝ}
    (h : ∀ b, Lim (fun x => p x b) (q b)) :
    Lim (fun x => both (p x)) (both q) := (h false).add (h true)

theorem both_pos {p : Bool → ℝ} (h : ∀ b, 0 < p b) : 0 < both p := add_pos (h false) (h true)

theorem calc_lim {p : ℝ → Bits → ℝ} {q : Bits → ℝ}
    (h : ∀ w, Lim (fun x => p x w) (q w)) (hq : ∀ w, 0 < q w) :
    Lim (fun x => calcF (p x)) (calcF q) ∧ Lim (fun x => calcD (p x)) (calcD q) := by
  have tab (t a b : Bool) := Lim.pair (p := fun x y => p x (vec t y a b))
    (q := fun y => q (vec t y a b)) (fun y => h _)
  have tb (t b : Bool) := Lim.pair (p := fun x a => both fun y => p x (vec t y a b))
    (q := fun a => both fun y => q (vec t y a b)) (fun a => tab t a b)
  have pt (t : Bool) := Lim.pair (p := fun x b => both fun a => both fun y => p x (vec t y a b))
    (q := fun b => both fun a => both fun y => q (vec t y a b)) (fun b => tb t b)
  have all := Lim.pair (p := fun x t => both fun b => both fun a => both fun y => p x (vec t y a b))
    (q := fun t => both fun b => both fun a => both fun y => q (vec t y a b)) pt
  have ap := both_pos (p := fun t => both fun b => both fun a => both fun y => q (vec t y a b))
    (fun _ => both_pos fun _ => both_pos fun _ => both_pos fun _ => hq _)
  constructor
  · unfold calcF
    apply Lim.pair; intro b
    apply Lim.pair; intro a
    apply Lim.mul
    · exact (tab true a b).div (tb true b) (both_pos fun _ => both_pos fun _ => hq _)
    apply Lim.mul
    · apply Lim.div _ all ap
      apply Lim.pair; intro t
      exact tb t b
    apply Lim.pair; intro t
    apply Lim.mul ((pt t).div all ap)
    apply Lim.div
    · apply Lim.pair; intro b'
      exact h _
    · apply Lim.pair; intro b'
      exact tab t a b'
    · exact both_pos fun _ => both_pos fun _ => hq _
  · unfold calcD
    apply Lim.pair; intro a
    apply Lim.pair; intro b
    exact h _
abbrev Read (V : Fin n → Type) (r : R → Fin n) := ∀ i, V (r i) ≃ Bool
def view (e : Read V r) (x : ∀ j, V j) : Bits := fun i => e i (x (r i))
def slice (e : Read V r) (p : (∀ j, V j) → ℝ) (w : Bits) :=
  ∑ x ∈ univ.filter (fun x => view e x = w), p x

theorem close_valid {card : Fin n → ℕ} (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (M : Table G (fun i => Fin (card i))) (e : Read (fun i => Fin (card i)) r)
    (hp : ∀ w, 0 < slice e (law M.p (r 0) false) w)
    (step : ∀ N : Model G (fun i => Fin (card i)), Formula.Valid G (fun i => Fin (card i))
      (F.map r) (r 0) (r 1) →
      calcF (slice e (law N.cpt (r 0) false)) = calcD (slice e (law N.cpt (r 0) true))) :
    calcF (slice e (law M.p (r 0) false)) = calcD (slice e (law M.p (r 0) true)) := by
  have hl (d : Bool) (w : Bits) :
      Lim (fun s => slice e (law (smooth M s) (r 0) d) w) (slice e (law M.p (r 0) d) w) :=
    Lim.sum _ (fun x _ => law_lim M _ _ x)
  refine (calc_lim (hl false) hp).1.eq (g := fun s => calcD (slice e (law (smooth M s) (r 0) true)))
    ?_ (fun s hs => step (positive M s hs) (hv card))
  unfold calcD
  apply Lim.pair; intro a
  apply Lim.pair; intro b
  apply hl

-- Express the nested formula and effect in terms of the four-bit marginal.

section Margins
variable (hr : Function.Injective r) (e : Read V r) (p : (∀ j, V j) → ℝ)
include hr

theorem expand (i : R) (S U : Finset (Fin n)) (hi : r i ∉ S) (he : insert (r i) S = U)
    (f : Bits → ℝ) (hf : ∀ x, marg p U x = f (view e x)) (x : ∀ j, V j) :
    marg p S x = both (fun b => f (Function.update (view e x) i b)) := by
  rw [← sum_marg_insert p hi, he, ← Equiv.sum_comp (e i).symm,
    Fintype.sum_bool, add_comm, both]
  have hu (b : Bool) : view e (Function.update x (r i) ((e i).symm b)) =
      Function.update (view e x) i b := by
    funext j
    by_cases h : j = i
    · subst j; simp [view]
    · simp [view, Function.update_of_ne h, Function.update_of_ne (hr.ne h)]
  simp only [hf, hu]

omit hr in
theorem full (x : ∀ j, V j) :
    marg p {r 0,r 1,r 2,r 3} x =
      slice e p (vec (view e x 0) (view e x 1) (view e x 2) (view e x 3)) := by
  unfold marg slice
  congr 1
  ext z
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, forall_eq_or_imp,
    forall_eq, funext_iff, R, Fin.forall_fin_succ]
  simp [vec, view]

theorem margins :
  let P := slice e p
  let tab := fun t a b => both fun y => P (vec t y a b)
  let tb := fun t b => both fun a => tab t a b
  let ta := fun t a => both fun b => tab t a b
  let bt := fun b => both fun t => tb t b
  let pt := fun t => both fun b => tb t b
  let all := both pt
  ∀ x, let w := view e x
       cond p {r 2} {r 0,r 3} x = tab (w 0) (w 2) (w 3) / tb (w 0) (w 3) ∧
       cond p {r 3} ∅ x = bt (w 3) / all ∧
       cond p {r 0} ∅ x = pt (w 0) / all ∧
       cond p {r 1} {r 0,r 2} x = (both fun b => P (vec (w 0) (w 1) (w 2) b)) / ta (w 0) (w 2) := by
  have h0123 := full e p
  have h023 : ∀ x, marg p {r 0,r 2,r 3} x = (fun w : Bits => (both fun b1 => slice e p (vec (w 0) b1 (w 2) (w 3)))) (view e x) := by
    intro x
    rw [expand hr e p 1 _ {r 0,r 1,r 2,r 3} (by simp [hr.eq_iff]) (by ext; simp; tauto)
      (fun w : Bits => slice e p (vec (w 0) (w 1) (w 2) (w 3))) h0123 x]
    simp
  have h03 : ∀ x, marg p {r 0,r 3} x = (fun w : Bits => (both fun b2 => (both fun b1 => slice e p (vec (w 0) b1 b2 (w 3))))) (view e x) := by
    intro x
    rw [expand hr e p 2 _ {r 0,r 2,r 3} (by simp [hr.eq_iff]) (by ext; simp; tauto)
      (fun w : Bits => (both fun b1 => slice e p (vec (w 0) b1 (w 2) (w 3)))) h023 x]
    simp
  have h02 : ∀ x, marg p {r 0,r 2} x = (fun w : Bits => (both fun b3 => (both fun b1 => slice e p (vec (w 0) b1 (w 2) b3)))) (view e x) := by
    intro x
    rw [expand hr e p 3 _ {r 0,r 2,r 3} (by simp [hr.eq_iff]) (by ext; simp; tauto)
      (fun w : Bits => (both fun b1 => slice e p (vec (w 0) b1 (w 2) (w 3)))) h023 x]
    simp
  have h3 : ∀ x, marg p {r 3} x = (fun w : Bits => (both fun b0 => (both fun b2 => (both fun b1 => slice e p (vec b0 b1 b2 (w 3)))))) (view e x) := by
    intro x
    rw [expand hr e p 0 _ {r 0,r 3} (by simp [hr.eq_iff]) (by ext; simp)
      (fun w : Bits => (both fun b2 => (both fun b1 => slice e p (vec (w 0) b1 b2 (w 3))))) h03 x]
    simp
  have h0 : ∀ x, marg p {r 0} x = (fun w : Bits => (both fun b3 => (both fun b2 => (both fun b1 => slice e p (vec (w 0) b1 b2 b3))))) (view e x) := by
    intro x
    rw [expand hr e p 3 _ {r 0,r 3} (by simp [hr.eq_iff]) (by ext; simp; tauto)
      (fun w : Bits => (both fun b2 => (both fun b1 => slice e p (vec (w 0) b1 b2 (w 3))))) h03 x]
    simp
  have he : ∀ x, marg p ∅ x = (fun w : Bits => (both fun b0 => (both fun b3 => (both fun b2 => (both fun b1 => slice e p (vec b0 b1 b2 b3)))))) (view e x) := by
    intro x
    rw [expand hr e p 0 _ {r 0} (by simp) (by ext; simp)
      (fun w : Bits => (both fun b3 => (both fun b2 => (both fun b1 => slice e p (vec (w 0) b1 b2 b3))))) h0 x]
    simp
  have h012 : ∀ x, marg p {r 0,r 1,r 2} x = (fun w : Bits => (both fun b3 => slice e p (vec (w 0) (w 1) (w 2) b3))) (view e x) := by
    intro x
    rw [expand hr e p 3 _ {r 0,r 1,r 2,r 3} (by simp [hr.eq_iff]) (by ext; simp; tauto)
      (fun w : Bits => slice e p (vec (w 0) (w 1) (w 2) (w 3))) h0123 x]
    simp
  intro P tab tb ta bt pt all x w
  have a : ({r 2} ∪ {r 0,r 3} : Finset _) = {r 0,r 2,r 3} := by ext; simp
  have b : ({r 1} ∪ {r 0,r 2} : Finset _) = {r 0,r 1,r 2} := by ext; simp
  simp only [cond, a,b,union_empty,h023,h03,h02,h3,h0,he,h012]
  exact ⟨rfl,rfl,rfl,rfl⟩
theorem marginD (x : ∀ j, V j) (ht : view e x 0 = true) (hy : view e x 1 = true) :
    marg p {r 0,r 1} x = calcD (slice e p) := by
  have h0123 := full e p
  have h012 : ∀ x, marg p {r 0,r 1,r 2} x = (fun w : Bits => (both fun b3 => slice e p (vec (w 0) (w 1) (w 2) b3))) (view e x) := by
    intro x
    rw [expand hr e p 3 _ {r 0,r 1,r 2,r 3} (by simp [hr.eq_iff]) (by ext; simp; tauto)
      (fun w : Bits => slice e p (vec (w 0) (w 1) (w 2) (w 3))) h0123 x]
    simp
  have h01 : ∀ x, marg p {r 0,r 1} x = (fun w : Bits => (both fun b2 => (both fun b3 => slice e p (vec (w 0) (w 1) b2 b3)))) (view e x) := by
    intro x
    rw [expand hr e p 2 _ {r 0,r 1,r 2} (by simp [hr.eq_iff]) (by ext; simp; tauto)
      (fun w : Bits => (both fun b3 => slice e p (vec (w 0) (w 1) (w 2) b3))) h012 x]
    simp
  rw [h01]
  simp only [ht,hy,calcD]

omit hr in
theorem off_insert_bit (i : R) {S : Finset (Fin n)} (hi : r i ∉ S)
    (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off (insert (r i) S) x, f z =
      ∑ z ∈ off S x, both fun b => f (Function.update z (r i) ((e i).symm b)) := by
  rw [sum_off_insert hi]
  refine sum_congr rfl fun z _ => ?_
  rw [← Equiv.sum_comp (e i).symm, Fintype.sum_bool, add_comm]
  rfl

theorem eval_calc (x : ∀ j, V j) (ht : view e x 0 = true) (hy : view e x 1 = true) :
    (F.map r).eval p x = calcF (slice e p) := by
  have h := margins hr e p
  have single (i : R) (z : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
      ∑ w ∈ off {r i} z, f w = both fun b => f (Function.update z (r i) ((e i).symm b)) := by
    simpa [off_empty] using off_insert_bit e i (notMem_empty _) z f
  simp only [F, Formula.map, image_insert, image_empty, image_singleton, Formula.eval_sum,
    Formula.eval_mul, Formula.eval_prob, ← off.eq_def, off_insert_bit e 2 (by simp [hr.eq_iff] : r 2 ∉ ({r 3} : Finset _)),
    single]
  have hu (i j : R) (b : Bool) (z : ∀ j, V j) :
      view e (Function.update z (r i) ((e i).symm b)) j = if j = i then b else view e z j := by
    by_cases h' : j = i
    · subst j; simp [view]
    · simp [view, Function.update_of_ne (hr.ne h'), h']
  simp only [(fun z => (h z).1), (fun z => (h z).2.1), (fun z => (h z).2.2.1),
    (fun z => (h z).2.2.2), hu, ht, hy, ite_true, calcF]
  rfl

theorem effect_calc (M : Model G V) (x : ∀ j, V j)
    (ht : view e x 0 = true) (hy : view e x 1 = true) :
    M.effect (r 0) (r 1) x = calcD (slice e (law M.cpt (r 0) true)) := by
  rw [← marginD hr e _ x ht hy]
  unfold Model.effect marg
  simp only [sum_filter, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq,
    Model.doJoint, law, true_and]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : z (r 0) = x (r 0) <;> by_cases k : z (r 1) = x (r 1) <;> simp [h,k]
  rw [prod_ite]
  simp [sdiff_singleton_eq_erase, filter_ne']

theorem binary_valid (x : ∀ j, V j) (ht : view e x 0 = true) (hy : view e x 1 = true)
    (M : Model G V) (h : Formula.Valid G V (F.map r) (r 0) (r 1)) :
    calcF (slice e (law M.cpt (r 0) false)) = calcD (slice e (law M.cpt (r 0) true)) := by
  have he : law M.cpt (r 0) false = M.joint := by funext; simp [law, Model.joint]
  rw [he, ← eval_calc hr e _ x ht hy, h M x, effect_calc hr e M x ht hy]
end Margins
end Probability

def Hidden (r : R → Fin n) (i : Fin n) := ∀ j, r j ≠ i

-- A nonempty directed path with hidden interior.
inductive Link (G : Graph (Fin n)) (r : R → Fin n) : Fin n → Fin n → Prop where
  | edge {i j} : i ∈ G j → Link G r i j
  | step {i j k} : i ∈ G j → Hidden r j → Link G r j k → Link G r i k

def D (G : Graph (Fin n)) (r : R → Fin n) (i j : R) := Link G r (r i) (r j)
def B (G : Graph (Fin n)) (r : R → Fin n) (i j : R) :=
  ∃ l, Hidden r l ∧ Link G r l (r i) ∧ Link G r l (r j)

theorem Link.last {i j} (h : Link G r i j) :
    ∃ k ∈ G j, i = k ∨ Hidden r k ∧ Link G r i k := by
  induction h with
  | edge e => exact ⟨_,e,Or.inl rfl⟩
  | step e hu _ ih =>
    obtain ⟨k,hk,hk'⟩ := ih
    rcases hk' with rfl | ⟨hh,l⟩
    · exact ⟨_,hk,Or.inr ⟨hu,.edge e⟩⟩
    · exact ⟨k,hk,Or.inr ⟨hh,.step e hu l⟩⟩

theorem Link.lt {i j} (h : Link G r i j) {rank : Fin n → ℕ}
    (hk : ∀ i, ∀ j ∈ G i, rank j < rank i) : rank i < rank j := by
  induction h with
  | edge e => exact hk _ _ e
  | step e _ _ ih => exact lt_trans (hk _ _ e) ih

variable {h : ℕ}
abbrev Packet (h : ℕ) := R ⊕ Fin h → Bool

-- Each hidden vertex can carry a separate bit for every signal.
structure Net (G : Graph (Fin n)) (r : R → Fin n) (h : ℕ) (V : Fin n → Type) where
  inj : Function.Injective r
  ac : Acyclic G
  src : Fin h → Fin n
  hs : ∀ k, Hidden r (src k)
  e : Read V r
  box : ∀ i, Hidden r i → V i ≃ Packet h

namespace Net
open Classical
variable (N : Net G r h V)

def orig : R ⊕ Fin h → Fin n := Sum.elim r N.src

def build (w : Bits) (z : Seed h) (i : Fin n) : V i :=
  if hi : ∃ j, r j = i then
    hi.choose_spec ▸ (N.e hi.choose).symm (w hi.choose)
  else
    (N.box i (fun j hj => hi ⟨j,hj⟩)).symm
      (fun s => if N.orig s = i ∨ Link G r (N.orig s) i then Sum.elim w z s else false)

theorem view_build (w : Bits) (z : Seed h) : view N.e (N.build w z) = w := by
  funext j
  have hj : ∃ k, r k = r j := ⟨j,rfl⟩
  unfold view build
  rw [dite_eq_left hj]
  have g (a : R) (ha : r a = r j) : N.e j (ha ▸ (N.e a).symm (w a)) = w j := by
    obtain rfl := N.inj ha
    simp
  exact g _ hj.choose_spec

theorem box_build (w : Bits) (z : Seed h) (i) (hi : Hidden r i) :
    N.box i hi (N.build w z i) =
      fun s => if N.orig s = i ∨ Link G r (N.orig s) i then Sum.elim w z s else false := by
  have hn : ¬ ∃ j, r j = i := fun ⟨j,hj⟩ => hi j hj
  simp [build,hn]

def readAt (x : ∀ j, V j) (i : Fin n) (s : R ⊕ Fin h) : Bool :=
  if hi : Hidden r i then N.box i hi (x i) s
  else match s with
    | .inl j => if hj : r j = i then N.e j (hj.symm ▸ x i) else false
    | .inr _ => false

theorem read_build (w : Bits) (z : Seed h) (i) (s)
    (hi : N.orig s = i ∨ Hidden r i ∧ Link G r (N.orig s) i) :
    N.readAt (N.build w z) i s = Sum.elim w z s := by
  unfold readAt
  split
  next h' =>
    simp only [N.box_build w z i h', ite_eq_left (hi.imp_right And.right)]
  next hn =>
    have he := hi.resolve_right (fun h => hn h.1)
    subst i
    cases s with
    | inr k => exact (hn (N.hs k)).elim
    | inl j =>
      simpa [orig,view] using congrFun (N.view_build w z) j

def get (x : ∀ j, V j) (i : Fin n) (s : R ⊕ Fin h) : Bool :=
  if hl : Link G r (N.orig s) i then N.readAt x hl.last.choose s else false

theorem get_build (w : Bits) (z : Seed h) (i) (s) (hl : Link G r (N.orig s) i) :
    N.get (N.build w z) i s = Sum.elim w z s := by
  rw [get, dite_eq_left hl]
  exact N.read_build w z _ _ hl.last.choose_spec.2

theorem get_local (i) (x x' : ∀ j, V j) (hx : ∀ j ∈ G i, x j = x' j) :
    N.get x i = N.get x' i := by
  funext s
  unfold get
  split
  next hl =>
    unfold readAt
    rw [hx _ hl.last.choose_spec.1]
  rfl

abbrev Fresh (i : Fin n) := {k // N.src k = i} → Bool

def fill (i : Fin n) (x : ∀ j, V j) (u : N.Fresh i) : Packet h
  | .inl j => N.get x i (.inl j)
  | .inr k => if hk : N.src k = i then u ⟨k,hk⟩ else N.get x i (.inr k)

def part (z : Seed h) (i : Fin n) : N.Fresh i := fun k => z k.val

theorem fill_build (w : Bits) (z : Seed h) (i) (hi : Hidden r i) :
    N.fill i (N.build w z) (N.part z i) = N.box i hi (N.build w z i) := by
  rw [N.box_build w z i hi]
  funext s
  cases s with
  | inl j =>
    have h' : N.orig (.inl j) ≠ i := hi j
    simp only [fill,h',false_or]
    split
    next hl => exact N.get_build w z _ _ hl
    next hl => simp [get,hl]
  | inr k =>
    by_cases hk : N.src k = i
    · have h' : N.orig (.inr k) = i := hk
      simp [fill,hk,h',part]
    · have h' : N.orig (.inr k) ≠ i := hk
      simp only [fill,dite_eq_right hk,h',false_or]
      split
      next hl => exact N.get_build w z _ _ hl
      next hl => simp [get,hl]

def agrees (i : Fin n) (x : ∀ j, V j) (u : N.Fresh i) (v : V i) : Prop :=
  ∀ hi : Hidden r i, N.fill i x u = N.box i hi v

theorem consistent (z : Seed h) (x : ∀ j, V j) (w : Bits) (hx : view N.e x = w) :
    (∀ i, N.agrees i x (N.part z i) (x i)) ↔ x = N.build w z := by
  constructor
  · intro ha
    obtain ⟨rank,hr⟩ := N.ac
    funext i
    induction i using (measure rank).wf.induction with
    | h i ih =>
      by_cases hi : Hidden r i
      · apply (N.box i hi).injective
        rw [← ha i hi, ← N.fill_build w z i hi]
        have he := N.get_local i x (N.build w z) (fun j hj => ih j (hr i j hj))
        funext s
        cases s <;> simp only [fill,he]
      · unfold Hidden at hi
        obtain ⟨j,rfl⟩ := not_forall.mp hi |>.imp fun _ h => not_not.mp h
        exact (N.e j).injective (congrFun (hx.trans (N.view_build w z).symm) j)
  · rintro rfl i hi
    exact N.fill_build w z i hi

def prob (f : Rule h) (j : R) (x : ∀ j, V j) (b : Bool) : ℝ :=
  (toss (f j (fun k => N.get x (r j) (.inl k)) (fun k => N.get x (r j) (.inr k))) b : ℝ) / 5

def val (f : Rule h) (i : Fin n) (x : ∀ j, V j) (v : V i) : ℝ :=
  if hi : ∃ j, r j = i then
    N.prob f hi.choose x (N.e hi.choose (hi.choose_spec.symm ▸ v))
  else 1

theorem val_role (f : Rule h) (j : R) (x : ∀ j, V j) (v : V (r j)) :
    N.val f (r j) x v = N.prob f j x (N.e j v) := by
  have hj : ∃ k, r k = r j := ⟨j,rfl⟩
  rw [val, dite_eq_left hj]
  have g (k : R) (hk : r k = r j) :
      N.prob f k x (N.e k (hk.symm ▸ v)) = N.prob f j x (N.e j v) := by
    obtain rfl := N.inj hk
    rfl
  exact g _ hj.choose_spec

theorem val_hidden (f : Rule h) (i : Fin n) (hi : Hidden r i) (x : ∀ j, V j) (v : V i) :
    N.val f i x v = 1 := by
  exact dite_eq_right (show ¬ ∃ j, r j = i from fun ⟨j,hj⟩ => hi j hj)

variable [∀ i, Fintype (V i)]

def table (f : Rule h) : Table G V where
  p i x v := (∑ u : N.Fresh i, if N.agrees i x u v then N.val f i x v else 0) /
    Fintype.card (N.Fresh i)
  loc i x x' hx := by
    have hg := N.get_local i x x' hx
    have ht (u : N.Fresh i) : N.fill i x u = N.fill i x' u := by
      funext s
      cases s <;> simp only [fill,hg]
    funext v
    by_cases hi : Hidden r i
    · simp only [agrees,ht,N.val_hidden f i hi]
    · unfold Hidden at hi
      obtain ⟨j,rfl⟩ := (not_forall.mp hi).imp fun _ h => not_not.mp h
      simp only [agrees,ht,N.val_role,prob,hg]
  nn i x v := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply sum_nonneg
    intro u _
    split
    · unfold val
      split
      · exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
      · exact zero_le_one
    exact le_rfl
  norm i x := by
    have hu (u : N.Fresh i) : (∑ v, if N.agrees i x u v then N.val f i x v else 0) = 1 := by
      by_cases hi : Hidden r i
      · have he (v : V i) : N.agrees i x u v ↔ v = (N.box i hi).symm (N.fill i x u) :=
          ⟨fun a => (N.box i hi).injective (by rw [Equiv.apply_symm_apply, a hi]),
          fun a _ => by rw [a,Equiv.apply_symm_apply]⟩
        simp [he,N.val_hidden f i hi]
      · unfold Hidden at hi
        obtain ⟨j,rfl⟩ := (not_forall.mp hi).imp fun _ h => not_not.mp h
        have ha (u : N.Fresh (r j)) (v : V (r j)) : N.agrees (r j) x u v :=
          fun h => (h j rfl).elim
        simp only [ha,ite_true,N.val_role]
        rw [← Equiv.sum_comp (N.e j).symm, Fintype.sum_bool]
        simp only [Equiv.apply_symm_apply,prob,toss,ite_true,Bool.false_eq_true,ite_false,
          (fun m : ℕ => Nat.cast_sub (R := ℝ) (show m % 4 ≤ 4 by omega))]
        push_cast
        ring
    rw [← Finset.sum_div, sum_comm]
    simp only [hu, sum_const,card_univ,nsmul_eq_mul,mul_one]
    exact div_self (ne_of_gt (Nat.cast_pos.mpr (Fintype.card_pos)))

end Net

def Uses {h : ℕ} (G : Graph (Fin n)) (r : R → Fin n) (l : Fin h → Fin n) (f : Rule h) :=
  ∀ (j : R) (w w' : Bits) (z z' : Seed h), (∀ k, D G r k j → w k = w' k) →
    (∀ k, Link G r (l k) (r j) → z k = z' k) → f j w z = f j w' z'

namespace Net
open Classical
variable {h : ℕ} (N : Net G r h V)

def partition : Seed h ≃ (∀ i, N.Fresh i) :=
  ((Equiv.piCongrLeft (fun _ => Bool) (Equiv.sigmaFiberEquiv N.src)).symm).trans
    (Equiv.piCurry (fun _ _ => Bool))

theorem pcard : (∏ i, (Fintype.card (N.Fresh i) : ℝ)) = 2^h := by
  have hc := Fintype.card_congr N.partition
  conv_rhs at hc => rw [Fintype.card_pi]
  rw [← Nat.cast_prod, ← hc]
  simp [Seed]

def weight (f : Rule h) (d : Bool) (x : ∀ j, V j) (i : Fin n) :=
  if d = true ∧ i = r 0 then (1:ℝ) else N.val f i x (x i)

variable [∀ i, Fintype (V i)]

theorem expand_law (f : Rule h) (d : Bool) (x : ∀ j, V j) :
    law (N.table f).p (r 0) d x =
      ∑ z : Seed h, if ∀ i, N.agrees i x (N.part z i) (x i)
        then (∏ i, N.weight f d x i) / 2^h else 0 := by
  let a := fun (i : Fin n) (u : N.Fresh i) =>
    if N.agrees i x u (x i) then N.weight f d x i else 0
  have he (i : Fin n) :
      (if d = true ∧ i = r 0 then (1:ℝ) else (N.table f).p i x (x i)) =
        (∑ u, a i u) / Fintype.card (N.Fresh i) := by
    by_cases hi : d = true ∧ i = r 0
    · have ha (u : N.Fresh i) : N.agrees i x u (x i) := fun k => (k 0 hi.2.symm).elim
      simp only [ite_eq_left hi,a,ha,ite_true,weight,sum_const,card_univ,nsmul_eq_mul,mul_one]
      exact (div_self (ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos))).symm
    · simp only [hi,ite_false,table,a,weight]
  unfold law
  simp only [he]
  rw [prod_div_distrib, N.pcard, Fintype.prod_sum a, ← Equiv.sum_comp N.partition, Finset.sum_div]
  refine sum_congr rfl fun z _ => ?_
  change (∏ i, if N.agrees i x (N.part z i) (x i) then N.weight f d x i else 0) / _ = _
  rw [prod_ite_zero]
  simp only [mem_univ,forall_const]
  split <;> simp

omit [∀ i, Fintype (V i)] in
theorem product_law (f : Rule h) (hf : Uses G r N.src f) (d : Bool) (w : Bits) (z : Seed h) :
    (∏ i, N.weight f d (N.build w z) i) = (cnt f d w z : ℝ) / 625 := by
  let x := N.build w z
  have he (j : R) : N.weight f d x (r j) =
      if d = true ∧ j = 0 then 1 else (toss (f j w z) (w j) : ℝ) / 5 := by
    have hv : N.e j (x (r j)) = w j := congrFun (N.view_build w z) j
    have hh := hf j (fun k => N.get x (r j) (.inl k)) w (fun k => N.get x (r j) (.inr k)) z
      (fun k hk => N.get_build w z _ (.inl k) hk) (fun k hk => N.get_build w z _ (.inr k) hk)
    rw [weight,N.val_role,prob,hv,hh]
    simp only [N.inj.eq_iff]
  have hp : (∏ i, N.weight f d x i) = ∏ j, N.weight f d x (r j) := by
    rw [← prod_image (f := N.weight f d x) N.inj.injOn]
    symm
    apply prod_subset (subset_univ _)
    intro i _ hi
    have hn : Hidden r i := fun j hj => hi (mem_image.mpr ⟨j,mem_univ _,hj⟩)
    simp [weight,N.val_hidden f i hn,Ne.symm (hn 0)]
  rw [hp]
  simp only [he,Fin.prod_univ_four,cnt]
  cases d <;> norm_num <;> ring


theorem slice_law (f : Rule h) (hf : Uses G r N.src f) (d : Bool) :
    slice N.e (law (N.table f).p (r 0) d) = fun w => (small f d w : ℝ) := by
  funext w
  unfold slice
  simp only [N.expand_law]
  rw [sum_comm, small, tot_eq]
  have hh (k : ℕ) : ((2^k : ℚ) : ℝ) = 2^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Rat.cast_mul, ih, Rat.cast_ofNat, pow_succ]
  push_cast
  rw [hh]
  rw [Finset.sum_div]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single_of_mem (N.build w z) (by simp [N.view_build])]
  · rw [ite_eq_left ((N.consistent z _ w (N.view_build w z)).mpr rfl), N.product_law f hf,
      div_div]
  · intro x hx hn
    rw [ite_eq_right (mt (N.consistent z x w (mem_filter.mp hx).2).mp hn)]

end Net

theorem exclude {h : ℕ} (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (l : Fin h → Fin n) (hl : ∀ i, Hidden r (l i))
    (f : Rule h) (hf : Uses G r l f) (ne : calcF (small f false) ≠ calcD (small f true)) : False := by
  classical
  let card (i : Fin n) := if Hidden r i then Fintype.card (Packet h) else 2
  let N : Net G r h (fun i => Fin (card i)) := {
    inj := hr, ac := hG, src := l, hs := hl
    e := fun j => Fintype.equivOfCardEq (by simp [card, show ¬ Hidden r (r j) from fun k => k j rfl])
    box := fun i hi => Fintype.equivOfCardEq (by simp [card,hi])
  }
  have hx := N.view_build (fun _ => true) (fun _ => false)
  have step := binary_valid (G := G) hr N.e _ (congrFun hx 0) (congrFun hx 1)
  have eq := close_valid hv (N.table f) N.e (by rw [N.slice_law f hf]; exact small_pos f false) step
  rw [N.slice_law f hf, N.slice_law f hf, (num_cast _).1, (num_cast _).2] at eq
  exact ne (Rat.cast_injective eq)

/- Each test below requires only the displayed paths in G. In the names,
two letters indicate a directed path in that order, and a trailing x
indicates a common source. The gap lemmas compute rational numbers.
The ban lemmas prove that the rule reads only signals available in G. -/

theorem cases4 : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide

def test_ty : Rule 0 := ![fun _ _ => 0, fun w _ => (w 0).toNat, fun _ _ => 0, fun _ _ => 0]
theorem gap_ty : calcF (small test_ty false) ≠ calcD (small test_ty true) := by decide +kernel
theorem ban_ty (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hty : D G r 0 1) : False := by
  refine exclude hG hr hv ![] ?_ test_ty ?_ gap_ty
  · exact fun i => Fin.elim0 i
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · rfl
    · change (w 0).toNat = (w' 0).toNat
      rw [hw 0 hty]
    · rfl
    · rfl

def test_at_ay : Rule 0 := ![fun w _ => (w 2).toNat, fun w _ => (w 2).toNat, fun _ _ => 0, fun _ _ => 0]
theorem gap_at_ay : calcF (small test_at_ay false) ≠ calcD (small test_at_ay true) := by decide +kernel
theorem ban_at_ay (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hat : D G r 2 0) (hay : D G r 2 1) : False := by
  refine exclude hG hr hv ![] ?_ test_at_ay ?_ gap_at_ay
  · exact fun i => Fin.elim0 i
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 2).toNat = (w' 2).toNat
      rw [hw 2 hat]
    · change (w 2).toNat = (w' 2).toNat
      rw [hw 2 hay]
    · rfl
    · rfl

def test_at_tyx : Rule 1 := ![fun w z => (w 2).toNat + (z 0).toNat, fun _ z => (z 0).toNat, fun _ _ => 0, fun _ _ => 0]
theorem gap_at_tyx : calcF (small test_at_tyx false) ≠ calcD (small test_at_tyx true) := by decide +kernel
theorem ban_at_tyx (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hat : D G r 2 0) (htyx : B G r 0 1) : False := by
  obtain ⟨l0, k0, l0t, l0y⟩ := htyx
  refine exclude hG hr hv ![l0] ?_ test_at_tyx ?_ gap_at_tyx
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 2).toNat + (z 0).toNat = (w' 2).toNat + (z' 0).toNat
      rw [hw 2 hat, hz 0 l0t]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0y]
    · rfl
    · rfl

def test_at_ya : Rule 0 := ![fun w _ => (w 2).toNat, fun _ _ => 0, fun w _ => (w 1).toNat, fun _ _ => 0]
theorem gap_at_ya : calcF (small test_at_ya false) ≠ calcD (small test_at_ya true) := by decide +kernel
theorem ban_at_ya (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hat : D G r 2 0) (hya : D G r 1 2) : False := by
  refine exclude hG hr hv ![] ?_ test_at_ya ?_ gap_at_ya
  · exact fun i => Fin.elim0 i
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 2).toNat = (w' 2).toNat
      rw [hw 2 hat]
    · rfl
    · change (w 1).toNat = (w' 1).toNat
      rw [hw 1 hya]
    · rfl

def test_at_yax : Rule 1 := ![fun w _ => (w 2).toNat, fun _ z => (z 0).toNat, fun _ z => (z 0).toNat, fun _ _ => 0]
theorem gap_at_yax : calcF (small test_at_yax false) ≠ calcD (small test_at_yax true) := by decide +kernel
theorem ban_at_yax (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hat : D G r 2 0) (hyax : B G r 1 2) : False := by
  obtain ⟨l0, k0, l0y, l0a⟩ := hyax
  refine exclude hG hr hv ![l0] ?_ test_at_yax ?_ gap_at_yax
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 2).toNat = (w' 2).toNat
      rw [hw 2 hat]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0y]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0a]
    · rfl

def test_at_yt : Rule 0 := ![fun w _ => (w 1).toNat + (w 2).toNat, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0]
theorem gap_at_yt : calcF (small test_at_yt false) ≠ calcD (small test_at_yt true) := by decide +kernel
theorem ban_at_yt (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hat : D G r 2 0) (hyt : D G r 1 0) : False := by
  refine exclude hG hr hv ![] ?_ test_at_yt ?_ gap_at_yt
  · exact fun i => Fin.elim0 i
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 1).toNat + (w 2).toNat = (w' 1).toNat + (w' 2).toNat
      rw [hw 1 hyt, hw 2 hat]
    · rfl
    · rfl
    · rfl

def test_ay_tax : Rule 1 := ![fun _ z => (z 0).toNat, fun w _ => (w 2).toNat, fun _ z => (z 0).toNat, fun _ _ => 0]
theorem gap_ay_tax : calcF (small test_ay_tax false) ≠ calcD (small test_ay_tax true) := by decide +kernel
theorem ban_ay_tax (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hay : D G r 2 1) (htax : B G r 0 2) : False := by
  obtain ⟨l0, k0, l0t, l0a⟩ := htax
  refine exclude hG hr hv ![l0] ?_ test_ay_tax ?_ gap_ay_tax
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0t]
    · change (w 2).toNat = (w' 2).toNat
      rw [hw 2 hay]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0a]
    · rfl

def test_ay_yt : Rule 0 := ![fun w _ => (w 1).toNat, fun w _ => (w 2).toNat, fun _ _ => 0, fun _ _ => 0]
theorem gap_ay_yt : calcF (small test_ay_yt false) ≠ calcD (small test_ay_yt true) := by decide +kernel
theorem ban_ay_yt (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hay : D G r 2 1) (hyt : D G r 1 0) : False := by
  refine exclude hG hr hv ![] ?_ test_ay_yt ?_ gap_ay_yt
  · exact fun i => Fin.elim0 i
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 1).toNat = (w' 1).toNat
      rw [hw 1 hyt]
    · change (w 2).toNat = (w' 2).toNat
      rw [hw 2 hay]
    · rfl
    · rfl

def test_by_tb : Rule 0 := ![fun _ _ => 0, fun w _ => (w 3).toNat, fun _ _ => 0, fun w _ => (w 0).toNat]
theorem gap_by_tb : calcF (small test_by_tb false) ≠ calcD (small test_by_tb true) := by decide +kernel
theorem ban_by_tb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hby : D G r 3 1) (htb : D G r 0 3) : False := by
  refine exclude hG hr hv ![] ?_ test_by_tb ?_ gap_by_tb
  · exact fun i => Fin.elim0 i
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · rfl
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hby]
    · rfl
    · change (w 0).toNat = (w' 0).toNat
      rw [hw 0 htb]

def test_ta_ya : Rule 0 := ![fun _ _ => 0, fun _ _ => 0, fun w _ => (w 0).toNat + (w 1).toNat, fun _ _ => 0]
theorem gap_ta_ya : calcF (small test_ta_ya false) ≠ calcD (small test_ta_ya true) := by decide +kernel
theorem ban_ta_ya (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hta : D G r 0 2) (hya : D G r 1 2) : False := by
  refine exclude hG hr hv ![] ?_ test_ta_ya ?_ gap_ta_ya
  · exact fun i => Fin.elim0 i
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · change (w 0).toNat + (w 1).toNat = (w' 0).toNat + (w' 1).toNat
      rw [hw 0 hta, hw 1 hya]
    · rfl

def test_ta_yax : Rule 1 := ![fun _ _ => 0, fun _ z => (z 0).toNat, fun w z => (w 0).toNat + (z 0).toNat, fun _ _ => 0]
theorem gap_ta_yax : calcF (small test_ta_yax false) ≠ calcD (small test_ta_yax true) := by decide +kernel
theorem ban_ta_yax (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hta : D G r 0 2) (hyax : B G r 1 2) : False := by
  obtain ⟨l0, k0, l0y, l0a⟩ := hyax
  refine exclude hG hr hv ![l0] ?_ test_ta_yax ?_ gap_ta_yax
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · rfl
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0y]
    · change (w 0).toNat + (z 0).toNat = (w' 0).toNat + (z' 0).toNat
      rw [hw 0 hta, hz 0 l0a]
    · rfl

def test_tax_tyx : Rule 2 := ![fun _ z => (z 0).toNat + (z 1).toNat, fun _ z => (z 1).toNat, fun _ z => (z 0).toNat, fun _ _ => 0]
theorem gap_tax_tyx : calcF (small test_tax_tyx false) ≠ calcD (small test_tax_tyx true) := by decide +kernel
theorem ban_tax_tyx (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (htax : B G r 0 2) (htyx : B G r 0 1) : False := by
  obtain ⟨l0, k0, l0t, l0a⟩ := htax
  obtain ⟨l1, k1, l1t, l1y⟩ := htyx
  refine exclude hG hr hv ![l0, l1] ?_ test_tax_tyx ?_ gap_tax_tyx
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨k0,k1⟩
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (z 0).toNat + (z 1).toNat = (z' 0).toNat + (z' 1).toNat
      rw [hz 0 l0t, hz 1 l1t]
    · change (z 1).toNat = (z' 1).toNat
      rw [hz 1 l1y]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0a]
    · rfl

def test_tax_ya : Rule 1 := ![fun _ z => (z 0).toNat, fun _ _ => 0, fun w z => (w 1).toNat + (z 0).toNat, fun _ _ => 0]
theorem gap_tax_ya : calcF (small test_tax_ya false) ≠ calcD (small test_tax_ya true) := by decide +kernel
theorem ban_tax_ya (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (htax : B G r 0 2) (hya : D G r 1 2) : False := by
  obtain ⟨l0, k0, l0t, l0a⟩ := htax
  refine exclude hG hr hv ![l0] ?_ test_tax_ya ?_ gap_tax_ya
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0t]
    · rfl
    · change (w 1).toNat + (z 0).toNat = (w' 1).toNat + (z' 0).toNat
      rw [hw 1 hya, hz 0 l0a]
    · rfl

def test_tax_yax : Rule 2 := ![fun _ z => (z 0).toNat, fun _ z => (z 1).toNat, fun _ z => (z 0).toNat + (z 1).toNat, fun _ _ => 0]
theorem gap_tax_yax : calcF (small test_tax_yax false) ≠ calcD (small test_tax_yax true) := by decide +kernel
theorem ban_tax_yax (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (htax : B G r 0 2) (hyax : B G r 1 2) : False := by
  obtain ⟨l0, k0, l0t, l0a⟩ := htax
  obtain ⟨l1, k1, l1y, l1a⟩ := hyax
  refine exclude hG hr hv ![l0, l1] ?_ test_tax_yax ?_ gap_tax_yax
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨k0,k1⟩
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0t]
    · change (z 1).toNat = (z' 1).toNat
      rw [hz 1 l1y]
    · change (z 0).toNat + (z 1).toNat = (z' 0).toNat + (z' 1).toNat
      rw [hz 0 l0a, hz 1 l1a]
    · rfl

def test_tax_yt : Rule 1 := ![fun w z => (w 1).toNat + (z 0).toNat, fun _ _ => 0, fun _ z => (z 0).toNat, fun _ _ => 0]
theorem gap_tax_yt : calcF (small test_tax_yt false) ≠ calcD (small test_tax_yt true) := by decide +kernel
theorem ban_tax_yt (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (htax : B G r 0 2) (hyt : D G r 1 0) : False := by
  obtain ⟨l0, k0, l0t, l0a⟩ := htax
  refine exclude hG hr hv ![l0] ?_ test_tax_yt ?_ gap_tax_yt
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 1).toNat + (z 0).toNat = (w' 1).toNat + (z' 0).toNat
      rw [hw 1 hyt, hz 0 l0t]
    · rfl
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0a]
    · rfl

def test_tyx_ya : Rule 1 := ![fun _ z => (z 0).toNat, fun _ z => (z 0).toNat, fun w _ => (w 1).toNat, fun _ _ => 0]
theorem gap_tyx_ya : calcF (small test_tyx_ya false) ≠ calcD (small test_tyx_ya true) := by decide +kernel
theorem ban_tyx_ya (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (htyx : B G r 0 1) (hya : D G r 1 2) : False := by
  obtain ⟨l0, k0, l0t, l0y⟩ := htyx
  refine exclude hG hr hv ![l0] ?_ test_tyx_ya ?_ gap_tyx_ya
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0t]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0y]
    · change (w 1).toNat = (w' 1).toNat
      rw [hw 1 hya]
    · rfl

def test_ya_yt : Rule 0 := ![fun w _ => (w 1).toNat, fun _ _ => 0, fun w _ => (w 1).toNat, fun _ _ => 0]
theorem gap_ya_yt : calcF (small test_ya_yt false) ≠ calcD (small test_ya_yt true) := by decide +kernel
theorem ban_ya_yt (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hya : D G r 1 2) (hyt : D G r 1 0) : False := by
  refine exclude hG hr hv ![] ?_ test_ya_yt ?_ gap_ya_yt
  · exact fun i => Fin.elim0 i
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 1).toNat = (w' 1).toNat
      rw [hw 1 hyt]
    · rfl
    · change (w 1).toNat = (w' 1).toNat
      rw [hw 1 hya]
    · rfl

def test_yax_yt : Rule 1 := ![fun w _ => (w 1).toNat, fun _ z => (z 0).toNat, fun _ z => (z 0).toNat, fun _ _ => 0]
theorem gap_yax_yt : calcF (small test_yax_yt false) ≠ calcD (small test_yax_yt true) := by decide +kernel
theorem ban_yax_yt (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hyax : B G r 1 2) (hyt : D G r 1 0) : False := by
  obtain ⟨l0, k0, l0y, l0a⟩ := hyax
  refine exclude hG hr hv ![l0] ?_ test_yax_yt ?_ gap_yax_yt
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 1).toNat = (w' 1).toNat
      rw [hw 1 hyt]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0y]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0a]
    · rfl

def test_ab_at_by : Rule 0 := ![fun w _ => (w 2).toNat, fun w _ => (w 3).toNat, fun _ _ => 0, fun w _ => (w 2).toNat]
theorem gap_ab_at_by : calcF (small test_ab_at_by false) ≠ calcD (small test_ab_at_by true) := by decide +kernel
theorem ban_ab_at_by (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : D G r 2 3) (hat : D G r 2 0) (hby : D G r 3 1) : False := by
  refine exclude hG hr hv ![] ?_ test_ab_at_by ?_ gap_ab_at_by
  · exact fun i => Fin.elim0 i
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 2).toNat = (w' 2).toNat
      rw [hw 2 hat]
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hby]
    · rfl
    · change (w 2).toNat = (w' 2).toNat
      rw [hw 2 hab]

def test_ab_ay_ta : Rule 0 := ![fun _ _ => 0, fun w _ => (w 2).toNat, fun w _ => (w 0).toNat, fun w _ => (w 2).toNat]
theorem gap_ab_ay_ta : calcF (small test_ab_ay_ta false) ≠ calcD (small test_ab_ay_ta true) := by decide +kernel
theorem ban_ab_ay_ta (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : D G r 2 3) (hay : D G r 2 1) (hta : D G r 0 2) : False := by
  refine exclude hG hr hv ![] ?_ test_ab_ay_ta ?_ gap_ab_ay_ta
  · exact fun i => Fin.elim0 i
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · rfl
    · change (w 2).toNat = (w' 2).toNat
      rw [hw 2 hay]
    · change (w 0).toNat = (w' 0).toNat
      rw [hw 0 hta]
    · change (w 2).toNat = (w' 2).toNat
      rw [hw 2 hab]

def test_ab_ay_tb : Rule 0 := ![fun _ _ => 0, fun w _ => (w 2).toNat, fun _ _ => 0, fun w _ => (w 0).toNat + (w 2).toNat]
theorem gap_ab_ay_tb : calcF (small test_ab_ay_tb false) ≠ calcD (small test_ab_ay_tb true) := by decide +kernel
theorem ban_ab_ay_tb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : D G r 2 3) (hay : D G r 2 1) (htb : D G r 0 3) : False := by
  refine exclude hG hr hv ![] ?_ test_ab_ay_tb ?_ gap_ab_ay_tb
  · exact fun i => Fin.elim0 i
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · rfl
    · change (w 2).toNat = (w' 2).toNat
      rw [hw 2 hay]
    · rfl
    · change (w 0).toNat + (w 2).toNat = (w' 0).toNat + (w' 2).toNat
      rw [hw 0 htb, hw 2 hab]

def test_ab_ay_tbx : Rule 1 := ![fun _ z => (z 0).toNat, fun w _ => (w 2).toNat, fun _ _ => 0, fun w z => (w 2).toNat + (z 0).toNat]
theorem gap_ab_ay_tbx : calcF (small test_ab_ay_tbx false) ≠ calcD (small test_ab_ay_tbx true) := by decide +kernel
theorem ban_ab_ay_tbx (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : D G r 2 3) (hay : D G r 2 1) (htbx : B G r 0 3) : False := by
  obtain ⟨l0, k0, l0t, l0b⟩ := htbx
  refine exclude hG hr hv ![l0] ?_ test_ab_ay_tbx ?_ gap_ab_ay_tbx
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0t]
    · change (w 2).toNat = (w' 2).toNat
      rw [hw 2 hay]
    · rfl
    · change (w 2).toNat + (z 0).toNat = (w' 2).toNat + (z' 0).toNat
      rw [hw 2 hab, hz 0 l0b]

def test_ab_bt_by : Rule 0 := ![fun w _ => (w 3).toNat, fun w _ => (w 3).toNat, fun _ _ => 0, fun w _ => (w 2).toNat]
theorem gap_ab_bt_by : calcF (small test_ab_bt_by false) ≠ calcD (small test_ab_bt_by true) := by decide +kernel
theorem ban_ab_bt_by (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : D G r 2 3) (hbt : D G r 3 0) (hby : D G r 3 1) : False := by
  refine exclude hG hr hv ![] ?_ test_ab_bt_by ?_ gap_ab_bt_by
  · exact fun i => Fin.elim0 i
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hbt]
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hby]
    · rfl
    · change (w 2).toNat = (w' 2).toNat
      rw [hw 2 hab]

def test_ab_bt_tyx : Rule 1 := ![fun w z => (w 3).toNat + (z 0).toNat, fun _ z => (z 0).toNat, fun _ _ => 0, fun w _ => (w 2).toNat]
theorem gap_ab_bt_tyx : calcF (small test_ab_bt_tyx false) ≠ calcD (small test_ab_bt_tyx true) := by decide +kernel
theorem ban_ab_bt_tyx (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : D G r 2 3) (hbt : D G r 3 0) (htyx : B G r 0 1) : False := by
  obtain ⟨l0, k0, l0t, l0y⟩ := htyx
  refine exclude hG hr hv ![l0] ?_ test_ab_bt_tyx ?_ gap_ab_bt_tyx
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 3).toNat + (z 0).toNat = (w' 3).toNat + (z' 0).toNat
      rw [hw 3 hbt, hz 0 l0t]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0y]
    · rfl
    · change (w 2).toNat = (w' 2).toNat
      rw [hw 2 hab]

def test_ab_bt_yb : Rule 0 := ![fun w _ => (w 3).toNat, fun _ _ => 0, fun _ _ => 0, fun w _ => (w 1).toNat + (w 2).toNat]
theorem gap_ab_bt_yb : calcF (small test_ab_bt_yb false) ≠ calcD (small test_ab_bt_yb true) := by decide +kernel
theorem ban_ab_bt_yb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : D G r 2 3) (hbt : D G r 3 0) (hyb : D G r 1 3) : False := by
  refine exclude hG hr hv ![] ?_ test_ab_bt_yb ?_ gap_ab_bt_yb
  · exact fun i => Fin.elim0 i
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hbt]
    · rfl
    · rfl
    · change (w 1).toNat + (w 2).toNat = (w' 1).toNat + (w' 2).toNat
      rw [hw 1 hyb, hw 2 hab]

def test_ab_bt_ybx : Rule 1 := ![fun w _ => (w 3).toNat, fun _ z => (z 0).toNat, fun _ _ => 0, fun w z => (w 2).toNat + (z 0).toNat]
theorem gap_ab_bt_ybx : calcF (small test_ab_bt_ybx false) ≠ calcD (small test_ab_bt_ybx true) := by decide +kernel
theorem ban_ab_bt_ybx (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : D G r 2 3) (hbt : D G r 3 0) (hybx : B G r 1 3) : False := by
  obtain ⟨l0, k0, l0y, l0b⟩ := hybx
  refine exclude hG hr hv ![l0] ?_ test_ab_bt_ybx ?_ gap_ab_bt_ybx
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hbt]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0y]
    · rfl
    · change (w 2).toNat + (z 0).toNat = (w' 2).toNat + (z' 0).toNat
      rw [hw 2 hab, hz 0 l0b]

def test_ab_bt_yt : Rule 0 := ![fun w _ => (w 1).toNat + (w 3).toNat, fun _ _ => 0, fun _ _ => 0, fun w _ => (w 2).toNat]
theorem gap_ab_bt_yt : calcF (small test_ab_bt_yt false) ≠ calcD (small test_ab_bt_yt true) := by decide +kernel
theorem ban_ab_bt_yt (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : D G r 2 3) (hbt : D G r 3 0) (hyt : D G r 1 0) : False := by
  refine exclude hG hr hv ![] ?_ test_ab_bt_yt ?_ gap_ab_bt_yt
  · exact fun i => Fin.elim0 i
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 1).toNat + (w 3).toNat = (w' 1).toNat + (w' 3).toNat
      rw [hw 1 hyt, hw 3 hbt]
    · rfl
    · rfl
    · change (w 2).toNat = (w' 2).toNat
      rw [hw 2 hab]

def test_ab_by_ta : Rule 0 := ![fun _ _ => 0, fun w _ => (w 3).toNat, fun w _ => (w 0).toNat, fun w _ => (w 2).toNat]
theorem gap_ab_by_ta : calcF (small test_ab_by_ta false) ≠ calcD (small test_ab_by_ta true) := by decide +kernel
theorem ban_ab_by_ta (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : D G r 2 3) (hby : D G r 3 1) (hta : D G r 0 2) : False := by
  refine exclude hG hr hv ![] ?_ test_ab_by_ta ?_ gap_ab_by_ta
  · exact fun i => Fin.elim0 i
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · rfl
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hby]
    · change (w 0).toNat = (w' 0).toNat
      rw [hw 0 hta]
    · change (w 2).toNat = (w' 2).toNat
      rw [hw 2 hab]

def test_ab_by_tax : Rule 1 := ![fun _ z => (z 0).toNat, fun w _ => (w 3).toNat, fun _ z => (z 0).toNat, fun w _ => (w 2).toNat]
theorem gap_ab_by_tax : calcF (small test_ab_by_tax false) ≠ calcD (small test_ab_by_tax true) := by decide +kernel
theorem ban_ab_by_tax (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : D G r 2 3) (hby : D G r 3 1) (htax : B G r 0 2) : False := by
  obtain ⟨l0, k0, l0t, l0a⟩ := htax
  refine exclude hG hr hv ![l0] ?_ test_ab_by_tax ?_ gap_ab_by_tax
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0t]
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hby]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0a]
    · change (w 2).toNat = (w' 2).toNat
      rw [hw 2 hab]

def test_ab_by_tbx : Rule 1 := ![fun _ z => (z 0).toNat, fun w _ => (w 3).toNat, fun _ _ => 0, fun w z => (w 2).toNat + (z 0).toNat]
theorem gap_ab_by_tbx : calcF (small test_ab_by_tbx false) ≠ calcD (small test_ab_by_tbx true) := by decide +kernel
theorem ban_ab_by_tbx (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : D G r 2 3) (hby : D G r 3 1) (htbx : B G r 0 3) : False := by
  obtain ⟨l0, k0, l0t, l0b⟩ := htbx
  refine exclude hG hr hv ![l0] ?_ test_ab_by_tbx ?_ gap_ab_by_tbx
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0t]
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hby]
    · rfl
    · change (w 2).toNat + (z 0).toNat = (w' 2).toNat + (z' 0).toNat
      rw [hw 2 hab, hz 0 l0b]

def test_ab_by_yt : Rule 0 := ![fun w _ => (w 1).toNat, fun w _ => (w 3).toNat, fun _ _ => 0, fun w _ => (w 2).toNat]
theorem gap_ab_by_yt : calcF (small test_ab_by_yt false) ≠ calcD (small test_ab_by_yt true) := by decide +kernel
theorem ban_ab_by_yt (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : D G r 2 3) (hby : D G r 3 1) (hyt : D G r 1 0) : False := by
  refine exclude hG hr hv ![] ?_ test_ab_by_yt ?_ gap_ab_by_yt
  · exact fun i => Fin.elim0 i
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 1).toNat = (w' 1).toNat
      rw [hw 1 hyt]
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hby]
    · rfl
    · change (w 2).toNat = (w' 2).toNat
      rw [hw 2 hab]

def test_ab_tb_ya : Rule 0 := ![fun _ _ => 0, fun _ _ => 0, fun w _ => (w 1).toNat, fun w _ => (w 0).toNat + (w 2).toNat]
theorem gap_ab_tb_ya : calcF (small test_ab_tb_ya false) ≠ calcD (small test_ab_tb_ya true) := by decide +kernel
theorem ban_ab_tb_ya (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : D G r 2 3) (htb : D G r 0 3) (hya : D G r 1 2) : False := by
  refine exclude hG hr hv ![] ?_ test_ab_tb_ya ?_ gap_ab_tb_ya
  · exact fun i => Fin.elim0 i
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · change (w 1).toNat = (w' 1).toNat
      rw [hw 1 hya]
    · change (w 0).toNat + (w 2).toNat = (w' 0).toNat + (w' 2).toNat
      rw [hw 0 htb, hw 2 hab]

def test_ab_tb_yax : Rule 1 := ![fun _ _ => 0, fun _ z => (z 0).toNat, fun _ z => (z 0).toNat, fun w _ => (w 0).toNat + (w 2).toNat]
theorem gap_ab_tb_yax : calcF (small test_ab_tb_yax false) ≠ calcD (small test_ab_tb_yax true) := by decide +kernel
theorem ban_ab_tb_yax (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : D G r 2 3) (htb : D G r 0 3) (hyax : B G r 1 2) : False := by
  obtain ⟨l0, k0, l0y, l0a⟩ := hyax
  refine exclude hG hr hv ![l0] ?_ test_ab_tb_yax ?_ gap_ab_tb_yax
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · rfl
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0y]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0a]
    · change (w 0).toNat + (w 2).toNat = (w' 0).toNat + (w' 2).toNat
      rw [hw 0 htb, hw 2 hab]

def test_ab_tbx_ya : Rule 1 := ![fun _ z => (z 0).toNat, fun _ _ => 0, fun w _ => (w 1).toNat, fun w z => (w 2).toNat + (z 0).toNat]
theorem gap_ab_tbx_ya : calcF (small test_ab_tbx_ya false) ≠ calcD (small test_ab_tbx_ya true) := by decide +kernel
theorem ban_ab_tbx_ya (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : D G r 2 3) (htbx : B G r 0 3) (hya : D G r 1 2) : False := by
  obtain ⟨l0, k0, l0t, l0b⟩ := htbx
  refine exclude hG hr hv ![l0] ?_ test_ab_tbx_ya ?_ gap_ab_tbx_ya
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0t]
    · rfl
    · change (w 1).toNat = (w' 1).toNat
      rw [hw 1 hya]
    · change (w 2).toNat + (z 0).toNat = (w' 2).toNat + (z' 0).toNat
      rw [hw 2 hab, hz 0 l0b]

def test_ab_tbx_yax : Rule 2 := ![fun _ z => (z 0).toNat, fun _ z => (z 1).toNat, fun _ z => (z 1).toNat, fun w z => (w 2).toNat + (z 0).toNat]
theorem gap_ab_tbx_yax : calcF (small test_ab_tbx_yax false) ≠ calcD (small test_ab_tbx_yax true) := by decide +kernel
theorem ban_ab_tbx_yax (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : D G r 2 3) (htbx : B G r 0 3) (hyax : B G r 1 2) : False := by
  obtain ⟨l0, k0, l0t, l0b⟩ := htbx
  obtain ⟨l1, k1, l1y, l1a⟩ := hyax
  refine exclude hG hr hv ![l0, l1] ?_ test_ab_tbx_yax ?_ gap_ab_tbx_yax
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨k0,k1⟩
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0t]
    · change (z 1).toNat = (z' 1).toNat
      rw [hz 1 l1y]
    · change (z 1).toNat = (z' 1).toNat
      rw [hz 1 l1a]
    · change (w 2).toNat + (z 0).toNat = (w' 2).toNat + (z' 0).toNat
      rw [hw 2 hab, hz 0 l0b]

def test_abx_at_by : Rule 1 := ![fun w _ => (w 2).toNat, fun w _ => (w 3).toNat, fun _ z => (z 0).toNat, fun _ z => (z 0).toNat]
theorem gap_abx_at_by : calcF (small test_abx_at_by false) ≠ calcD (small test_abx_at_by true) := by decide +kernel
theorem ban_abx_at_by (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (habx : B G r 2 3) (hat : D G r 2 0) (hby : D G r 3 1) : False := by
  obtain ⟨l0, k0, l0a, l0b⟩ := habx
  refine exclude hG hr hv ![l0] ?_ test_abx_at_by ?_ gap_abx_at_by
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 2).toNat = (w' 2).toNat
      rw [hw 2 hat]
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hby]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0a]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0b]

def test_abx_ay_tb : Rule 1 := ![fun _ _ => 0, fun w _ => (w 2).toNat, fun _ z => (z 0).toNat, fun w z => (w 0).toNat + (z 0).toNat]
theorem gap_abx_ay_tb : calcF (small test_abx_ay_tb false) ≠ calcD (small test_abx_ay_tb true) := by decide +kernel
theorem ban_abx_ay_tb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (habx : B G r 2 3) (hay : D G r 2 1) (htb : D G r 0 3) : False := by
  obtain ⟨l0, k0, l0a, l0b⟩ := habx
  refine exclude hG hr hv ![l0] ?_ test_abx_ay_tb ?_ gap_abx_ay_tb
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · rfl
    · change (w 2).toNat = (w' 2).toNat
      rw [hw 2 hay]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0a]
    · change (w 0).toNat + (z 0).toNat = (w' 0).toNat + (z' 0).toNat
      rw [hw 0 htb, hz 0 l0b]

def test_abx_ay_tbx : Rule 2 := ![fun _ z => (z 1).toNat, fun w _ => (w 2).toNat, fun _ z => (z 0).toNat, fun _ z => (z 0).toNat + (z 1).toNat]
theorem gap_abx_ay_tbx : calcF (small test_abx_ay_tbx false) ≠ calcD (small test_abx_ay_tbx true) := by decide +kernel
theorem ban_abx_ay_tbx (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (habx : B G r 2 3) (hay : D G r 2 1) (htbx : B G r 0 3) : False := by
  obtain ⟨l0, k0, l0a, l0b⟩ := habx
  obtain ⟨l1, k1, l1t, l1b⟩ := htbx
  refine exclude hG hr hv ![l0, l1] ?_ test_abx_ay_tbx ?_ gap_abx_ay_tbx
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨k0,k1⟩
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (z 1).toNat = (z' 1).toNat
      rw [hz 1 l1t]
    · change (w 2).toNat = (w' 2).toNat
      rw [hw 2 hay]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0a]
    · change (z 0).toNat + (z 1).toNat = (z' 0).toNat + (z' 1).toNat
      rw [hz 0 l0b, hz 1 l1b]

def test_abx_bt_by : Rule 1 := ![fun w _ => (w 3).toNat, fun w _ => (w 3).toNat, fun _ z => (z 0).toNat, fun _ z => (z 0).toNat]
theorem gap_abx_bt_by : calcF (small test_abx_bt_by false) ≠ calcD (small test_abx_bt_by true) := by decide +kernel
theorem ban_abx_bt_by (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (habx : B G r 2 3) (hbt : D G r 3 0) (hby : D G r 3 1) : False := by
  obtain ⟨l0, k0, l0a, l0b⟩ := habx
  refine exclude hG hr hv ![l0] ?_ test_abx_bt_by ?_ gap_abx_bt_by
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hbt]
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hby]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0a]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0b]

def test_abx_bt_tyx : Rule 2 := ![fun w z => (w 3).toNat + (z 1).toNat, fun _ z => (z 1).toNat, fun _ z => (z 0).toNat, fun _ z => (z 0).toNat]
theorem gap_abx_bt_tyx : calcF (small test_abx_bt_tyx false) ≠ calcD (small test_abx_bt_tyx true) := by decide +kernel
theorem ban_abx_bt_tyx (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (habx : B G r 2 3) (hbt : D G r 3 0) (htyx : B G r 0 1) : False := by
  obtain ⟨l0, k0, l0a, l0b⟩ := habx
  obtain ⟨l1, k1, l1t, l1y⟩ := htyx
  refine exclude hG hr hv ![l0, l1] ?_ test_abx_bt_tyx ?_ gap_abx_bt_tyx
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨k0,k1⟩
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 3).toNat + (z 1).toNat = (w' 3).toNat + (z' 1).toNat
      rw [hw 3 hbt, hz 1 l1t]
    · change (z 1).toNat = (z' 1).toNat
      rw [hz 1 l1y]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0a]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0b]

def test_abx_bt_ya : Rule 1 := ![fun w _ => (w 3).toNat, fun _ _ => 0, fun w z => (w 1).toNat + (z 0).toNat, fun _ z => (z 0).toNat]
theorem gap_abx_bt_ya : calcF (small test_abx_bt_ya false) ≠ calcD (small test_abx_bt_ya true) := by decide +kernel
theorem ban_abx_bt_ya (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (habx : B G r 2 3) (hbt : D G r 3 0) (hya : D G r 1 2) : False := by
  obtain ⟨l0, k0, l0a, l0b⟩ := habx
  refine exclude hG hr hv ![l0] ?_ test_abx_bt_ya ?_ gap_abx_bt_ya
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hbt]
    · rfl
    · change (w 1).toNat + (z 0).toNat = (w' 1).toNat + (z' 0).toNat
      rw [hw 1 hya, hz 0 l0a]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0b]

def test_abx_bt_yax : Rule 2 := ![fun w _ => (w 3).toNat, fun _ z => (z 1).toNat, fun _ z => (z 0).toNat + (z 1).toNat, fun _ z => (z 0).toNat]
theorem gap_abx_bt_yax : calcF (small test_abx_bt_yax false) ≠ calcD (small test_abx_bt_yax true) := by decide +kernel
theorem ban_abx_bt_yax (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (habx : B G r 2 3) (hbt : D G r 3 0) (hyax : B G r 1 2) : False := by
  obtain ⟨l0, k0, l0a, l0b⟩ := habx
  obtain ⟨l1, k1, l1y, l1a⟩ := hyax
  refine exclude hG hr hv ![l0, l1] ?_ test_abx_bt_yax ?_ gap_abx_bt_yax
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨k0,k1⟩
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hbt]
    · change (z 1).toNat = (z' 1).toNat
      rw [hz 1 l1y]
    · change (z 0).toNat + (z 1).toNat = (z' 0).toNat + (z' 1).toNat
      rw [hz 0 l0a, hz 1 l1a]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0b]

def test_abx_bt_yb : Rule 1 := ![fun w _ => (w 3).toNat, fun _ _ => 0, fun _ z => (z 0).toNat, fun w z => (w 1).toNat + (z 0).toNat]
theorem gap_abx_bt_yb : calcF (small test_abx_bt_yb false) ≠ calcD (small test_abx_bt_yb true) := by decide +kernel
theorem ban_abx_bt_yb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (habx : B G r 2 3) (hbt : D G r 3 0) (hyb : D G r 1 3) : False := by
  obtain ⟨l0, k0, l0a, l0b⟩ := habx
  refine exclude hG hr hv ![l0] ?_ test_abx_bt_yb ?_ gap_abx_bt_yb
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hbt]
    · rfl
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0a]
    · change (w 1).toNat + (z 0).toNat = (w' 1).toNat + (z' 0).toNat
      rw [hw 1 hyb, hz 0 l0b]

def test_abx_bt_ybx : Rule 2 := ![fun w _ => (w 3).toNat, fun _ z => (z 1).toNat, fun _ z => (z 0).toNat, fun _ z => (z 0).toNat + (z 1).toNat]
theorem gap_abx_bt_ybx : calcF (small test_abx_bt_ybx false) ≠ calcD (small test_abx_bt_ybx true) := by decide +kernel
theorem ban_abx_bt_ybx (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (habx : B G r 2 3) (hbt : D G r 3 0) (hybx : B G r 1 3) : False := by
  obtain ⟨l0, k0, l0a, l0b⟩ := habx
  obtain ⟨l1, k1, l1y, l1b⟩ := hybx
  refine exclude hG hr hv ![l0, l1] ?_ test_abx_bt_ybx ?_ gap_abx_bt_ybx
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨k0,k1⟩
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hbt]
    · change (z 1).toNat = (z' 1).toNat
      rw [hz 1 l1y]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0a]
    · change (z 0).toNat + (z 1).toNat = (z' 0).toNat + (z' 1).toNat
      rw [hz 0 l0b, hz 1 l1b]

def test_abx_bt_yt : Rule 1 := ![fun w _ => (w 1).toNat + (w 3).toNat, fun _ _ => 0, fun _ z => (z 0).toNat, fun _ z => (z 0).toNat]
theorem gap_abx_bt_yt : calcF (small test_abx_bt_yt false) ≠ calcD (small test_abx_bt_yt true) := by decide +kernel
theorem ban_abx_bt_yt (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (habx : B G r 2 3) (hbt : D G r 3 0) (hyt : D G r 1 0) : False := by
  obtain ⟨l0, k0, l0a, l0b⟩ := habx
  refine exclude hG hr hv ![l0] ?_ test_abx_bt_yt ?_ gap_abx_bt_yt
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 1).toNat + (w 3).toNat = (w' 1).toNat + (w' 3).toNat
      rw [hw 1 hyt, hw 3 hbt]
    · rfl
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0a]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0b]

def test_abx_by_ta : Rule 1 := ![fun _ _ => 0, fun w _ => (w 3).toNat, fun w z => (w 0).toNat + (z 0).toNat, fun _ z => (z 0).toNat]
theorem gap_abx_by_ta : calcF (small test_abx_by_ta false) ≠ calcD (small test_abx_by_ta true) := by decide +kernel
theorem ban_abx_by_ta (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (habx : B G r 2 3) (hby : D G r 3 1) (hta : D G r 0 2) : False := by
  obtain ⟨l0, k0, l0a, l0b⟩ := habx
  refine exclude hG hr hv ![l0] ?_ test_abx_by_ta ?_ gap_abx_by_ta
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · rfl
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hby]
    · change (w 0).toNat + (z 0).toNat = (w' 0).toNat + (z' 0).toNat
      rw [hw 0 hta, hz 0 l0a]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0b]

def test_abx_by_tax : Rule 2 := ![fun _ z => (z 1).toNat, fun w _ => (w 3).toNat, fun _ z => (z 0).toNat + (z 1).toNat, fun _ z => (z 0).toNat]
theorem gap_abx_by_tax : calcF (small test_abx_by_tax false) ≠ calcD (small test_abx_by_tax true) := by decide +kernel
theorem ban_abx_by_tax (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (habx : B G r 2 3) (hby : D G r 3 1) (htax : B G r 0 2) : False := by
  obtain ⟨l0, k0, l0a, l0b⟩ := habx
  obtain ⟨l1, k1, l1t, l1a⟩ := htax
  refine exclude hG hr hv ![l0, l1] ?_ test_abx_by_tax ?_ gap_abx_by_tax
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨k0,k1⟩
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (z 1).toNat = (z' 1).toNat
      rw [hz 1 l1t]
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hby]
    · change (z 0).toNat + (z 1).toNat = (z' 0).toNat + (z' 1).toNat
      rw [hz 0 l0a, hz 1 l1a]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0b]

def test_abx_by_tbx : Rule 2 := ![fun _ z => (z 1).toNat, fun w _ => (w 3).toNat, fun _ z => (z 0).toNat, fun _ z => (z 0).toNat + (z 1).toNat]
theorem gap_abx_by_tbx : calcF (small test_abx_by_tbx false) ≠ calcD (small test_abx_by_tbx true) := by decide +kernel
theorem ban_abx_by_tbx (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (habx : B G r 2 3) (hby : D G r 3 1) (htbx : B G r 0 3) : False := by
  obtain ⟨l0, k0, l0a, l0b⟩ := habx
  obtain ⟨l1, k1, l1t, l1b⟩ := htbx
  refine exclude hG hr hv ![l0, l1] ?_ test_abx_by_tbx ?_ gap_abx_by_tbx
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨k0,k1⟩
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (z 1).toNat = (z' 1).toNat
      rw [hz 1 l1t]
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hby]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0a]
    · change (z 0).toNat + (z 1).toNat = (z' 0).toNat + (z' 1).toNat
      rw [hz 0 l0b, hz 1 l1b]

def test_abx_by_yt : Rule 1 := ![fun w _ => (w 1).toNat, fun w _ => (w 3).toNat, fun _ z => (z 0).toNat, fun _ z => (z 0).toNat]
theorem gap_abx_by_yt : calcF (small test_abx_by_yt false) ≠ calcD (small test_abx_by_yt true) := by decide +kernel
theorem ban_abx_by_yt (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (habx : B G r 2 3) (hby : D G r 3 1) (hyt : D G r 1 0) : False := by
  obtain ⟨l0, k0, l0a, l0b⟩ := habx
  refine exclude hG hr hv ![l0] ?_ test_abx_by_yt ?_ gap_abx_by_yt
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 1).toNat = (w' 1).toNat
      rw [hw 1 hyt]
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hby]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0a]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0b]

def test_abx_tb_ya : Rule 1 := ![fun _ _ => 0, fun _ _ => 0, fun w z => (w 1).toNat + (z 0).toNat, fun w z => (w 0).toNat + (z 0).toNat]
theorem gap_abx_tb_ya : calcF (small test_abx_tb_ya false) ≠ calcD (small test_abx_tb_ya true) := by decide +kernel
theorem ban_abx_tb_ya (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (habx : B G r 2 3) (htb : D G r 0 3) (hya : D G r 1 2) : False := by
  obtain ⟨l0, k0, l0a, l0b⟩ := habx
  refine exclude hG hr hv ![l0] ?_ test_abx_tb_ya ?_ gap_abx_tb_ya
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · change (w 1).toNat + (z 0).toNat = (w' 1).toNat + (z' 0).toNat
      rw [hw 1 hya, hz 0 l0a]
    · change (w 0).toNat + (z 0).toNat = (w' 0).toNat + (z' 0).toNat
      rw [hw 0 htb, hz 0 l0b]

def test_abx_tb_yax : Rule 2 := ![fun _ _ => 0, fun _ z => (z 1).toNat, fun _ z => (z 0).toNat + (z 1).toNat, fun w z => (w 0).toNat + (z 0).toNat]
theorem gap_abx_tb_yax : calcF (small test_abx_tb_yax false) ≠ calcD (small test_abx_tb_yax true) := by decide +kernel
theorem ban_abx_tb_yax (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (habx : B G r 2 3) (htb : D G r 0 3) (hyax : B G r 1 2) : False := by
  obtain ⟨l0, k0, l0a, l0b⟩ := habx
  obtain ⟨l1, k1, l1y, l1a⟩ := hyax
  refine exclude hG hr hv ![l0, l1] ?_ test_abx_tb_yax ?_ gap_abx_tb_yax
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨k0,k1⟩
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · rfl
    · change (z 1).toNat = (z' 1).toNat
      rw [hz 1 l1y]
    · change (z 0).toNat + (z 1).toNat = (z' 0).toNat + (z' 1).toNat
      rw [hz 0 l0a, hz 1 l1a]
    · change (w 0).toNat + (z 0).toNat = (w' 0).toNat + (z' 0).toNat
      rw [hw 0 htb, hz 0 l0b]

def test_abx_tbx_ya : Rule 2 := ![fun _ z => (z 1).toNat, fun _ _ => 0, fun w z => (w 1).toNat + (z 0).toNat, fun _ z => (z 0).toNat + (z 1).toNat]
theorem gap_abx_tbx_ya : calcF (small test_abx_tbx_ya false) ≠ calcD (small test_abx_tbx_ya true) := by decide +kernel
theorem ban_abx_tbx_ya (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (habx : B G r 2 3) (htbx : B G r 0 3) (hya : D G r 1 2) : False := by
  obtain ⟨l0, k0, l0a, l0b⟩ := habx
  obtain ⟨l1, k1, l1t, l1b⟩ := htbx
  refine exclude hG hr hv ![l0, l1] ?_ test_abx_tbx_ya ?_ gap_abx_tbx_ya
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨k0,k1⟩
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (z 1).toNat = (z' 1).toNat
      rw [hz 1 l1t]
    · rfl
    · change (w 1).toNat + (z 0).toNat = (w' 1).toNat + (z' 0).toNat
      rw [hw 1 hya, hz 0 l0a]
    · change (z 0).toNat + (z 1).toNat = (z' 0).toNat + (z' 1).toNat
      rw [hz 0 l0b, hz 1 l1b]

def test_abx_tbx_yax : Rule 3 := ![fun _ z => (z 1).toNat, fun _ z => (z 2).toNat, fun _ z => (z 0).toNat + (z 2).toNat, fun _ z => (z 0).toNat + (z 1).toNat]
theorem gap_abx_tbx_yax : calcF (small test_abx_tbx_yax false) ≠ calcD (small test_abx_tbx_yax true) := by decide +kernel
theorem ban_abx_tbx_yax (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (habx : B G r 2 3) (htbx : B G r 0 3) (hyax : B G r 1 2) : False := by
  obtain ⟨l0, k0, l0a, l0b⟩ := habx
  obtain ⟨l1, k1, l1t, l1b⟩ := htbx
  obtain ⟨l2, k2, l2y, l2a⟩ := hyax
  refine exclude hG hr hv ![l0, l1, l2] ?_ test_abx_tbx_yax ?_ gap_abx_tbx_yax
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨k0,k1,k2⟩
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (z 1).toNat = (z' 1).toNat
      rw [hz 1 l1t]
    · change (z 2).toNat = (z' 2).toNat
      rw [hz 2 l2y]
    · change (z 0).toNat + (z 2).toNat = (z' 0).toNat + (z' 2).toNat
      rw [hz 0 l0a, hz 2 l2a]
    · change (z 0).toNat + (z 1).toNat = (z' 0).toNat + (z' 1).toNat
      rw [hz 0 l0b, hz 1 l1b]

def test_at_ba_by : Rule 0 := ![fun w _ => (w 2).toNat, fun w _ => (w 3).toNat, fun w _ => (w 3).toNat, fun _ _ => 0]
theorem gap_at_ba_by : calcF (small test_at_ba_by false) ≠ calcD (small test_at_ba_by true) := by decide +kernel
theorem ban_at_ba_by (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hat : D G r 2 0) (hba : D G r 3 2) (hby : D G r 3 1) : False := by
  refine exclude hG hr hv ![] ?_ test_at_ba_by ?_ gap_at_ba_by
  · exact fun i => Fin.elim0 i
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 2).toNat = (w' 2).toNat
      rw [hw 2 hat]
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hby]
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hba]
    · rfl

def test_at_ba_yb : Rule 0 := ![fun w _ => (w 2).toNat, fun _ _ => 0, fun w _ => (w 3).toNat, fun w _ => (w 1).toNat]
theorem gap_at_ba_yb : calcF (small test_at_ba_yb false) ≠ calcD (small test_at_ba_yb true) := by decide +kernel
theorem ban_at_ba_yb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hat : D G r 2 0) (hba : D G r 3 2) (hyb : D G r 1 3) : False := by
  refine exclude hG hr hv ![] ?_ test_at_ba_yb ?_ gap_at_ba_yb
  · exact fun i => Fin.elim0 i
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 2).toNat = (w' 2).toNat
      rw [hw 2 hat]
    · rfl
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hba]
    · change (w 1).toNat = (w' 1).toNat
      rw [hw 1 hyb]

def test_at_ba_ybx : Rule 1 := ![fun w _ => (w 2).toNat, fun _ z => (z 0).toNat, fun w _ => (w 3).toNat, fun _ z => (z 0).toNat]
theorem gap_at_ba_ybx : calcF (small test_at_ba_ybx false) ≠ calcD (small test_at_ba_ybx true) := by decide +kernel
theorem ban_at_ba_ybx (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hat : D G r 2 0) (hba : D G r 3 2) (hybx : B G r 1 3) : False := by
  obtain ⟨l0, k0, l0y, l0b⟩ := hybx
  refine exclude hG hr hv ![l0] ?_ test_at_ba_ybx ?_ gap_at_ba_ybx
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 2).toNat = (w' 2).toNat
      rw [hw 2 hat]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0y]
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hba]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0b]

def test_at_bt_by : Rule 0 := ![fun w _ => (w 2).toNat + (w 3).toNat, fun w _ => (w 3).toNat, fun _ _ => 0, fun _ _ => 0]
theorem gap_at_bt_by : calcF (small test_at_bt_by false) ≠ calcD (small test_at_bt_by true) := by decide +kernel
theorem ban_at_bt_by (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hat : D G r 2 0) (hbt : D G r 3 0) (hby : D G r 3 1) : False := by
  refine exclude hG hr hv ![] ?_ test_at_bt_by ?_ gap_at_bt_by
  · exact fun i => Fin.elim0 i
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 2).toNat + (w 3).toNat = (w' 2).toNat + (w' 3).toNat
      rw [hw 2 hat, hw 3 hbt]
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hby]
    · rfl
    · rfl

def test_at_bt_yb : Rule 0 := ![fun w _ => (w 2).toNat + (w 3).toNat, fun _ _ => 0, fun _ _ => 0, fun w _ => (w 1).toNat]
theorem gap_at_bt_yb : calcF (small test_at_bt_yb false) ≠ calcD (small test_at_bt_yb true) := by decide +kernel
theorem ban_at_bt_yb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hat : D G r 2 0) (hbt : D G r 3 0) (hyb : D G r 1 3) : False := by
  refine exclude hG hr hv ![] ?_ test_at_bt_yb ?_ gap_at_bt_yb
  · exact fun i => Fin.elim0 i
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 2).toNat + (w 3).toNat = (w' 2).toNat + (w' 3).toNat
      rw [hw 2 hat, hw 3 hbt]
    · rfl
    · rfl
    · change (w 1).toNat = (w' 1).toNat
      rw [hw 1 hyb]

def test_at_bt_ybx : Rule 1 := ![fun w _ => (w 2).toNat + (w 3).toNat, fun _ z => (z 0).toNat, fun _ _ => 0, fun _ z => (z 0).toNat]
theorem gap_at_bt_ybx : calcF (small test_at_bt_ybx false) ≠ calcD (small test_at_bt_ybx true) := by decide +kernel
theorem ban_at_bt_ybx (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hat : D G r 2 0) (hbt : D G r 3 0) (hybx : B G r 1 3) : False := by
  obtain ⟨l0, k0, l0y, l0b⟩ := hybx
  refine exclude hG hr hv ![l0] ?_ test_at_bt_ybx ?_ gap_at_bt_ybx
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 2).toNat + (w 3).toNat = (w' 2).toNat + (w' 3).toNat
      rw [hw 2 hat, hw 3 hbt]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0y]
    · rfl
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0b]

def test_at_by_tbx : Rule 1 := ![fun w z => (w 2).toNat + (z 0).toNat, fun w _ => (w 3).toNat, fun _ _ => 0, fun _ z => (z 0).toNat]
theorem gap_at_by_tbx : calcF (small test_at_by_tbx false) ≠ calcD (small test_at_by_tbx true) := by decide +kernel
theorem ban_at_by_tbx (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hat : D G r 2 0) (hby : D G r 3 1) (htbx : B G r 0 3) : False := by
  obtain ⟨l0, k0, l0t, l0b⟩ := htbx
  refine exclude hG hr hv ![l0] ?_ test_at_by_tbx ?_ gap_at_by_tbx
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 2).toNat + (z 0).toNat = (w' 2).toNat + (z' 0).toNat
      rw [hw 2 hat, hz 0 l0t]
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hby]
    · rfl
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0b]

def test_ay_ba_tb : Rule 0 := ![fun _ _ => 0, fun w _ => (w 2).toNat, fun w _ => (w 3).toNat, fun w _ => (w 0).toNat]
theorem gap_ay_ba_tb : calcF (small test_ay_ba_tb false) ≠ calcD (small test_ay_ba_tb true) := by decide +kernel
theorem ban_ay_ba_tb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hay : D G r 2 1) (hba : D G r 3 2) (htb : D G r 0 3) : False := by
  refine exclude hG hr hv ![] ?_ test_ay_ba_tb ?_ gap_ay_ba_tb
  · exact fun i => Fin.elim0 i
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · rfl
    · change (w 2).toNat = (w' 2).toNat
      rw [hw 2 hay]
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hba]
    · change (w 0).toNat = (w' 0).toNat
      rw [hw 0 htb]

def test_ay_bt_yb : Rule 0 := ![fun w _ => (w 3).toNat, fun w _ => (w 2).toNat, fun _ _ => 0, fun w _ => (w 1).toNat]
theorem gap_ay_bt_yb : calcF (small test_ay_bt_yb false) ≠ calcD (small test_ay_bt_yb true) := by decide +kernel
theorem ban_ay_bt_yb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hay : D G r 2 1) (hbt : D G r 3 0) (hyb : D G r 1 3) : False := by
  refine exclude hG hr hv ![] ?_ test_ay_bt_yb ?_ gap_ay_bt_yb
  · exact fun i => Fin.elim0 i
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hbt]
    · change (w 2).toNat = (w' 2).toNat
      rw [hw 2 hay]
    · rfl
    · change (w 1).toNat = (w' 1).toNat
      rw [hw 1 hyb]

def test_ay_ta_yb : Rule 0 := ![fun _ _ => 0, fun w _ => (w 2).toNat, fun w _ => (w 0).toNat, fun w _ => (w 1).toNat]
theorem gap_ay_ta_yb : calcF (small test_ay_ta_yb false) ≠ calcD (small test_ay_ta_yb true) := by decide +kernel
theorem ban_ay_ta_yb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hay : D G r 2 1) (hta : D G r 0 2) (hyb : D G r 1 3) : False := by
  refine exclude hG hr hv ![] ?_ test_ay_ta_yb ?_ gap_ay_ta_yb
  · exact fun i => Fin.elim0 i
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · rfl
    · change (w 2).toNat = (w' 2).toNat
      rw [hw 2 hay]
    · change (w 0).toNat = (w' 0).toNat
      rw [hw 0 hta]
    · change (w 1).toNat = (w' 1).toNat
      rw [hw 1 hyb]

def test_ay_tb_yb : Rule 0 := ![fun _ _ => 0, fun w _ => (w 2).toNat, fun _ _ => 0, fun w _ => (w 0).toNat + (w 1).toNat]
theorem gap_ay_tb_yb : calcF (small test_ay_tb_yb false) ≠ calcD (small test_ay_tb_yb true) := by decide +kernel
theorem ban_ay_tb_yb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hay : D G r 2 1) (htb : D G r 0 3) (hyb : D G r 1 3) : False := by
  refine exclude hG hr hv ![] ?_ test_ay_tb_yb ?_ gap_ay_tb_yb
  · exact fun i => Fin.elim0 i
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · rfl
    · change (w 2).toNat = (w' 2).toNat
      rw [hw 2 hay]
    · rfl
    · change (w 0).toNat + (w 1).toNat = (w' 0).toNat + (w' 1).toNat
      rw [hw 0 htb, hw 1 hyb]

def test_ay_tbx_yb : Rule 1 := ![fun _ z => (z 0).toNat, fun w _ => (w 2).toNat, fun _ _ => 0, fun w z => (w 1).toNat + (z 0).toNat]
theorem gap_ay_tbx_yb : calcF (small test_ay_tbx_yb false) ≠ calcD (small test_ay_tbx_yb true) := by decide +kernel
theorem ban_ay_tbx_yb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hay : D G r 2 1) (htbx : B G r 0 3) (hyb : D G r 1 3) : False := by
  obtain ⟨l0, k0, l0t, l0b⟩ := htbx
  refine exclude hG hr hv ![l0] ?_ test_ay_tbx_yb ?_ gap_ay_tbx_yb
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0t]
    · change (w 2).toNat = (w' 2).toNat
      rw [hw 2 hay]
    · rfl
    · change (w 1).toNat + (z 0).toNat = (w' 1).toNat + (z' 0).toNat
      rw [hw 1 hyb, hz 0 l0b]

def test_ay_tyx_yb : Rule 1 := ![fun _ z => (z 0).toNat, fun w z => (w 2).toNat + (z 0).toNat, fun _ _ => 0, fun w _ => (w 1).toNat]
theorem gap_ay_tyx_yb : calcF (small test_ay_tyx_yb false) ≠ calcD (small test_ay_tyx_yb true) := by decide +kernel
theorem ban_ay_tyx_yb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hay : D G r 2 1) (htyx : B G r 0 1) (hyb : D G r 1 3) : False := by
  obtain ⟨l0, k0, l0t, l0y⟩ := htyx
  refine exclude hG hr hv ![l0] ?_ test_ay_tyx_yb ?_ gap_ay_tyx_yb
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0t]
    · change (w 2).toNat + (z 0).toNat = (w' 2).toNat + (z' 0).toNat
      rw [hw 2 hay, hz 0 l0y]
    · rfl
    · change (w 1).toNat = (w' 1).toNat
      rw [hw 1 hyb]

def test_ba_bt_by : Rule 0 := ![fun w _ => (w 3).toNat, fun w _ => (w 3).toNat, fun w _ => (w 3).toNat, fun _ _ => 0]
theorem gap_ba_bt_by : calcF (small test_ba_bt_by false) ≠ calcD (small test_ba_bt_by true) := by decide +kernel
theorem ban_ba_bt_by (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : D G r 3 2) (hbt : D G r 3 0) (hby : D G r 3 1) : False := by
  refine exclude hG hr hv ![] ?_ test_ba_bt_by ?_ gap_ba_bt_by
  · exact fun i => Fin.elim0 i
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hbt]
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hby]
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hba]
    · rfl

def test_ba_bt_tyx : Rule 1 := ![fun w z => (w 3).toNat + (z 0).toNat, fun _ z => (z 0).toNat, fun w _ => (w 3).toNat, fun _ _ => 0]
theorem gap_ba_bt_tyx : calcF (small test_ba_bt_tyx false) ≠ calcD (small test_ba_bt_tyx true) := by decide +kernel
theorem ban_ba_bt_tyx (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : D G r 3 2) (hbt : D G r 3 0) (htyx : B G r 0 1) : False := by
  obtain ⟨l0, k0, l0t, l0y⟩ := htyx
  refine exclude hG hr hv ![l0] ?_ test_ba_bt_tyx ?_ gap_ba_bt_tyx
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 3).toNat + (z 0).toNat = (w' 3).toNat + (z' 0).toNat
      rw [hw 3 hbt, hz 0 l0t]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0y]
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hba]
    · rfl

def test_ba_bt_ya : Rule 0 := ![fun w _ => (w 3).toNat, fun _ _ => 0, fun w _ => (w 1).toNat + (w 3).toNat, fun _ _ => 0]
theorem gap_ba_bt_ya : calcF (small test_ba_bt_ya false) ≠ calcD (small test_ba_bt_ya true) := by decide +kernel
theorem ban_ba_bt_ya (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : D G r 3 2) (hbt : D G r 3 0) (hya : D G r 1 2) : False := by
  refine exclude hG hr hv ![] ?_ test_ba_bt_ya ?_ gap_ba_bt_ya
  · exact fun i => Fin.elim0 i
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hbt]
    · rfl
    · change (w 1).toNat + (w 3).toNat = (w' 1).toNat + (w' 3).toNat
      rw [hw 1 hya, hw 3 hba]
    · rfl

def test_ba_bt_yax : Rule 1 := ![fun w _ => (w 3).toNat, fun _ z => (z 0).toNat, fun w z => (w 3).toNat + (z 0).toNat, fun _ _ => 0]
theorem gap_ba_bt_yax : calcF (small test_ba_bt_yax false) ≠ calcD (small test_ba_bt_yax true) := by decide +kernel
theorem ban_ba_bt_yax (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : D G r 3 2) (hbt : D G r 3 0) (hyax : B G r 1 2) : False := by
  obtain ⟨l0, k0, l0y, l0a⟩ := hyax
  refine exclude hG hr hv ![l0] ?_ test_ba_bt_yax ?_ gap_ba_bt_yax
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hbt]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0y]
    · change (w 3).toNat + (z 0).toNat = (w' 3).toNat + (z' 0).toNat
      rw [hw 3 hba, hz 0 l0a]
    · rfl

def test_ba_bt_yb : Rule 0 := ![fun w _ => (w 3).toNat, fun _ _ => 0, fun w _ => (w 3).toNat, fun w _ => (w 1).toNat]
theorem gap_ba_bt_yb : calcF (small test_ba_bt_yb false) ≠ calcD (small test_ba_bt_yb true) := by decide +kernel
theorem ban_ba_bt_yb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : D G r 3 2) (hbt : D G r 3 0) (hyb : D G r 1 3) : False := by
  refine exclude hG hr hv ![] ?_ test_ba_bt_yb ?_ gap_ba_bt_yb
  · exact fun i => Fin.elim0 i
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hbt]
    · rfl
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hba]
    · change (w 1).toNat = (w' 1).toNat
      rw [hw 1 hyb]

def test_ba_bt_ybx : Rule 1 := ![fun w _ => (w 3).toNat, fun _ z => (z 0).toNat, fun w _ => (w 3).toNat, fun _ z => (z 0).toNat]
theorem gap_ba_bt_ybx : calcF (small test_ba_bt_ybx false) ≠ calcD (small test_ba_bt_ybx true) := by decide +kernel
theorem ban_ba_bt_ybx (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : D G r 3 2) (hbt : D G r 3 0) (hybx : B G r 1 3) : False := by
  obtain ⟨l0, k0, l0y, l0b⟩ := hybx
  refine exclude hG hr hv ![l0] ?_ test_ba_bt_ybx ?_ gap_ba_bt_ybx
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hbt]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0y]
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hba]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0b]

def test_ba_bt_yt : Rule 0 := ![fun w _ => (w 1).toNat + (w 3).toNat, fun _ _ => 0, fun w _ => (w 3).toNat, fun _ _ => 0]
theorem gap_ba_bt_yt : calcF (small test_ba_bt_yt false) ≠ calcD (small test_ba_bt_yt true) := by decide +kernel
theorem ban_ba_bt_yt (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : D G r 3 2) (hbt : D G r 3 0) (hyt : D G r 1 0) : False := by
  refine exclude hG hr hv ![] ?_ test_ba_bt_yt ?_ gap_ba_bt_yt
  · exact fun i => Fin.elim0 i
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 1).toNat + (w 3).toNat = (w' 1).toNat + (w' 3).toNat
      rw [hw 1 hyt, hw 3 hbt]
    · rfl
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hba]
    · rfl

def test_ba_by_ta : Rule 0 := ![fun _ _ => 0, fun w _ => (w 3).toNat, fun w _ => (w 0).toNat + (w 3).toNat, fun _ _ => 0]
theorem gap_ba_by_ta : calcF (small test_ba_by_ta false) ≠ calcD (small test_ba_by_ta true) := by decide +kernel
theorem ban_ba_by_ta (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : D G r 3 2) (hby : D G r 3 1) (hta : D G r 0 2) : False := by
  refine exclude hG hr hv ![] ?_ test_ba_by_ta ?_ gap_ba_by_ta
  · exact fun i => Fin.elim0 i
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · rfl
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hby]
    · change (w 0).toNat + (w 3).toNat = (w' 0).toNat + (w' 3).toNat
      rw [hw 0 hta, hw 3 hba]
    · rfl

def test_ba_by_tax : Rule 1 := ![fun _ z => (z 0).toNat, fun w _ => (w 3).toNat, fun w z => (w 3).toNat + (z 0).toNat, fun _ _ => 0]
theorem gap_ba_by_tax : calcF (small test_ba_by_tax false) ≠ calcD (small test_ba_by_tax true) := by decide +kernel
theorem ban_ba_by_tax (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : D G r 3 2) (hby : D G r 3 1) (htax : B G r 0 2) : False := by
  obtain ⟨l0, k0, l0t, l0a⟩ := htax
  refine exclude hG hr hv ![l0] ?_ test_ba_by_tax ?_ gap_ba_by_tax
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0t]
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hby]
    · change (w 3).toNat + (z 0).toNat = (w' 3).toNat + (z' 0).toNat
      rw [hw 3 hba, hz 0 l0a]
    · rfl

def test_ba_by_tbx : Rule 1 := ![fun _ z => (z 0).toNat, fun w _ => (w 3).toNat, fun w _ => (w 3).toNat, fun _ z => (z 0).toNat]
theorem gap_ba_by_tbx : calcF (small test_ba_by_tbx false) ≠ calcD (small test_ba_by_tbx true) := by decide +kernel
theorem ban_ba_by_tbx (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : D G r 3 2) (hby : D G r 3 1) (htbx : B G r 0 3) : False := by
  obtain ⟨l0, k0, l0t, l0b⟩ := htbx
  refine exclude hG hr hv ![l0] ?_ test_ba_by_tbx ?_ gap_ba_by_tbx
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0t]
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hby]
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hba]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0b]

def test_ba_by_yt : Rule 0 := ![fun w _ => (w 1).toNat, fun w _ => (w 3).toNat, fun w _ => (w 3).toNat, fun _ _ => 0]
theorem gap_ba_by_yt : calcF (small test_ba_by_yt false) ≠ calcD (small test_ba_by_yt true) := by decide +kernel
theorem ban_ba_by_yt (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : D G r 3 2) (hby : D G r 3 1) (hyt : D G r 1 0) : False := by
  refine exclude hG hr hv ![] ?_ test_ba_by_yt ?_ gap_ba_by_yt
  · exact fun i => Fin.elim0 i
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 1).toNat = (w' 1).toNat
      rw [hw 1 hyt]
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hby]
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hba]
    · rfl

def test_ba_ta_yb : Rule 0 := ![fun _ _ => 0, fun _ _ => 0, fun w _ => (w 0).toNat + (w 3).toNat, fun w _ => (w 1).toNat]
theorem gap_ba_ta_yb : calcF (small test_ba_ta_yb false) ≠ calcD (small test_ba_ta_yb true) := by decide +kernel
theorem ban_ba_ta_yb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : D G r 3 2) (hta : D G r 0 2) (hyb : D G r 1 3) : False := by
  refine exclude hG hr hv ![] ?_ test_ba_ta_yb ?_ gap_ba_ta_yb
  · exact fun i => Fin.elim0 i
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · change (w 0).toNat + (w 3).toNat = (w' 0).toNat + (w' 3).toNat
      rw [hw 0 hta, hw 3 hba]
    · change (w 1).toNat = (w' 1).toNat
      rw [hw 1 hyb]

def test_ba_ta_ybx : Rule 1 := ![fun _ _ => 0, fun _ z => (z 0).toNat, fun w _ => (w 0).toNat + (w 3).toNat, fun _ z => (z 0).toNat]
theorem gap_ba_ta_ybx : calcF (small test_ba_ta_ybx false) ≠ calcD (small test_ba_ta_ybx true) := by decide +kernel
theorem ban_ba_ta_ybx (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : D G r 3 2) (hta : D G r 0 2) (hybx : B G r 1 3) : False := by
  obtain ⟨l0, k0, l0y, l0b⟩ := hybx
  refine exclude hG hr hv ![l0] ?_ test_ba_ta_ybx ?_ gap_ba_ta_ybx
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · rfl
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0y]
    · change (w 0).toNat + (w 3).toNat = (w' 0).toNat + (w' 3).toNat
      rw [hw 0 hta, hw 3 hba]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0b]

def test_ba_tax_yb : Rule 1 := ![fun _ z => (z 0).toNat, fun _ _ => 0, fun w z => (w 3).toNat + (z 0).toNat, fun w _ => (w 1).toNat]
theorem gap_ba_tax_yb : calcF (small test_ba_tax_yb false) ≠ calcD (small test_ba_tax_yb true) := by decide +kernel
theorem ban_ba_tax_yb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : D G r 3 2) (htax : B G r 0 2) (hyb : D G r 1 3) : False := by
  obtain ⟨l0, k0, l0t, l0a⟩ := htax
  refine exclude hG hr hv ![l0] ?_ test_ba_tax_yb ?_ gap_ba_tax_yb
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0t]
    · rfl
    · change (w 3).toNat + (z 0).toNat = (w' 3).toNat + (z' 0).toNat
      rw [hw 3 hba, hz 0 l0a]
    · change (w 1).toNat = (w' 1).toNat
      rw [hw 1 hyb]

def test_ba_tax_ybx : Rule 2 := ![fun _ z => (z 0).toNat, fun _ z => (z 1).toNat, fun w z => (w 3).toNat + (z 0).toNat, fun _ z => (z 1).toNat]
theorem gap_ba_tax_ybx : calcF (small test_ba_tax_ybx false) ≠ calcD (small test_ba_tax_ybx true) := by decide +kernel
theorem ban_ba_tax_ybx (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : D G r 3 2) (htax : B G r 0 2) (hybx : B G r 1 3) : False := by
  obtain ⟨l0, k0, l0t, l0a⟩ := htax
  obtain ⟨l1, k1, l1y, l1b⟩ := hybx
  refine exclude hG hr hv ![l0, l1] ?_ test_ba_tax_ybx ?_ gap_ba_tax_ybx
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨k0,k1⟩
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0t]
    · change (z 1).toNat = (z' 1).toNat
      rw [hz 1 l1y]
    · change (w 3).toNat + (z 0).toNat = (w' 3).toNat + (z' 0).toNat
      rw [hw 3 hba, hz 0 l0a]
    · change (z 1).toNat = (z' 1).toNat
      rw [hz 1 l1b]

def test_ba_tb_ya : Rule 0 := ![fun _ _ => 0, fun _ _ => 0, fun w _ => (w 1).toNat + (w 3).toNat, fun w _ => (w 0).toNat]
theorem gap_ba_tb_ya : calcF (small test_ba_tb_ya false) ≠ calcD (small test_ba_tb_ya true) := by decide +kernel
theorem ban_ba_tb_ya (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : D G r 3 2) (htb : D G r 0 3) (hya : D G r 1 2) : False := by
  refine exclude hG hr hv ![] ?_ test_ba_tb_ya ?_ gap_ba_tb_ya
  · exact fun i => Fin.elim0 i
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · change (w 1).toNat + (w 3).toNat = (w' 1).toNat + (w' 3).toNat
      rw [hw 1 hya, hw 3 hba]
    · change (w 0).toNat = (w' 0).toNat
      rw [hw 0 htb]

def test_ba_tb_yax : Rule 1 := ![fun _ _ => 0, fun _ z => (z 0).toNat, fun w z => (w 3).toNat + (z 0).toNat, fun w _ => (w 0).toNat]
theorem gap_ba_tb_yax : calcF (small test_ba_tb_yax false) ≠ calcD (small test_ba_tb_yax true) := by decide +kernel
theorem ban_ba_tb_yax (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : D G r 3 2) (htb : D G r 0 3) (hyax : B G r 1 2) : False := by
  obtain ⟨l0, k0, l0y, l0a⟩ := hyax
  refine exclude hG hr hv ![l0] ?_ test_ba_tb_yax ?_ gap_ba_tb_yax
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · rfl
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0y]
    · change (w 3).toNat + (z 0).toNat = (w' 3).toNat + (z' 0).toNat
      rw [hw 3 hba, hz 0 l0a]
    · change (w 0).toNat = (w' 0).toNat
      rw [hw 0 htb]

def test_ba_tb_yb : Rule 0 := ![fun _ _ => 0, fun _ _ => 0, fun w _ => (w 3).toNat, fun w _ => (w 0).toNat + (w 1).toNat]
theorem gap_ba_tb_yb : calcF (small test_ba_tb_yb false) ≠ calcD (small test_ba_tb_yb true) := by decide +kernel
theorem ban_ba_tb_yb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : D G r 3 2) (htb : D G r 0 3) (hyb : D G r 1 3) : False := by
  refine exclude hG hr hv ![] ?_ test_ba_tb_yb ?_ gap_ba_tb_yb
  · exact fun i => Fin.elim0 i
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hba]
    · change (w 0).toNat + (w 1).toNat = (w' 0).toNat + (w' 1).toNat
      rw [hw 0 htb, hw 1 hyb]

def test_ba_tb_ybx : Rule 1 := ![fun _ _ => 0, fun _ z => (z 0).toNat, fun w _ => (w 3).toNat, fun w z => (w 0).toNat + (z 0).toNat]
theorem gap_ba_tb_ybx : calcF (small test_ba_tb_ybx false) ≠ calcD (small test_ba_tb_ybx true) := by decide +kernel
theorem ban_ba_tb_ybx (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : D G r 3 2) (htb : D G r 0 3) (hybx : B G r 1 3) : False := by
  obtain ⟨l0, k0, l0y, l0b⟩ := hybx
  refine exclude hG hr hv ![l0] ?_ test_ba_tb_ybx ?_ gap_ba_tb_ybx
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · rfl
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0y]
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hba]
    · change (w 0).toNat + (z 0).toNat = (w' 0).toNat + (z' 0).toNat
      rw [hw 0 htb, hz 0 l0b]

def test_ba_tbx_tyx : Rule 2 := ![fun _ z => (z 0).toNat + (z 1).toNat, fun _ z => (z 1).toNat, fun w _ => (w 3).toNat, fun _ z => (z 0).toNat]
theorem gap_ba_tbx_tyx : calcF (small test_ba_tbx_tyx false) ≠ calcD (small test_ba_tbx_tyx true) := by decide +kernel
theorem ban_ba_tbx_tyx (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : D G r 3 2) (htbx : B G r 0 3) (htyx : B G r 0 1) : False := by
  obtain ⟨l0, k0, l0t, l0b⟩ := htbx
  obtain ⟨l1, k1, l1t, l1y⟩ := htyx
  refine exclude hG hr hv ![l0, l1] ?_ test_ba_tbx_tyx ?_ gap_ba_tbx_tyx
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨k0,k1⟩
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (z 0).toNat + (z 1).toNat = (z' 0).toNat + (z' 1).toNat
      rw [hz 0 l0t, hz 1 l1t]
    · change (z 1).toNat = (z' 1).toNat
      rw [hz 1 l1y]
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hba]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0b]

def test_ba_tbx_ya : Rule 1 := ![fun _ z => (z 0).toNat, fun _ _ => 0, fun w _ => (w 1).toNat + (w 3).toNat, fun _ z => (z 0).toNat]
theorem gap_ba_tbx_ya : calcF (small test_ba_tbx_ya false) ≠ calcD (small test_ba_tbx_ya true) := by decide +kernel
theorem ban_ba_tbx_ya (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : D G r 3 2) (htbx : B G r 0 3) (hya : D G r 1 2) : False := by
  obtain ⟨l0, k0, l0t, l0b⟩ := htbx
  refine exclude hG hr hv ![l0] ?_ test_ba_tbx_ya ?_ gap_ba_tbx_ya
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0t]
    · rfl
    · change (w 1).toNat + (w 3).toNat = (w' 1).toNat + (w' 3).toNat
      rw [hw 1 hya, hw 3 hba]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0b]

def test_ba_tbx_yax : Rule 2 := ![fun _ z => (z 0).toNat, fun _ z => (z 1).toNat, fun w z => (w 3).toNat + (z 1).toNat, fun _ z => (z 0).toNat]
theorem gap_ba_tbx_yax : calcF (small test_ba_tbx_yax false) ≠ calcD (small test_ba_tbx_yax true) := by decide +kernel
theorem ban_ba_tbx_yax (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : D G r 3 2) (htbx : B G r 0 3) (hyax : B G r 1 2) : False := by
  obtain ⟨l0, k0, l0t, l0b⟩ := htbx
  obtain ⟨l1, k1, l1y, l1a⟩ := hyax
  refine exclude hG hr hv ![l0, l1] ?_ test_ba_tbx_yax ?_ gap_ba_tbx_yax
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨k0,k1⟩
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0t]
    · change (z 1).toNat = (z' 1).toNat
      rw [hz 1 l1y]
    · change (w 3).toNat + (z 1).toNat = (w' 3).toNat + (z' 1).toNat
      rw [hw 3 hba, hz 1 l1a]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0b]

def test_ba_tbx_yb : Rule 1 := ![fun _ z => (z 0).toNat, fun _ _ => 0, fun w _ => (w 3).toNat, fun w z => (w 1).toNat + (z 0).toNat]
theorem gap_ba_tbx_yb : calcF (small test_ba_tbx_yb false) ≠ calcD (small test_ba_tbx_yb true) := by decide +kernel
theorem ban_ba_tbx_yb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : D G r 3 2) (htbx : B G r 0 3) (hyb : D G r 1 3) : False := by
  obtain ⟨l0, k0, l0t, l0b⟩ := htbx
  refine exclude hG hr hv ![l0] ?_ test_ba_tbx_yb ?_ gap_ba_tbx_yb
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0t]
    · rfl
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hba]
    · change (w 1).toNat + (z 0).toNat = (w' 1).toNat + (z' 0).toNat
      rw [hw 1 hyb, hz 0 l0b]

def test_ba_tbx_ybx : Rule 2 := ![fun _ z => (z 0).toNat, fun _ z => (z 1).toNat, fun w _ => (w 3).toNat, fun _ z => (z 0).toNat + (z 1).toNat]
theorem gap_ba_tbx_ybx : calcF (small test_ba_tbx_ybx false) ≠ calcD (small test_ba_tbx_ybx true) := by decide +kernel
theorem ban_ba_tbx_ybx (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : D G r 3 2) (htbx : B G r 0 3) (hybx : B G r 1 3) : False := by
  obtain ⟨l0, k0, l0t, l0b⟩ := htbx
  obtain ⟨l1, k1, l1y, l1b⟩ := hybx
  refine exclude hG hr hv ![l0, l1] ?_ test_ba_tbx_ybx ?_ gap_ba_tbx_ybx
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨k0,k1⟩
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0t]
    · change (z 1).toNat = (z' 1).toNat
      rw [hz 1 l1y]
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hba]
    · change (z 0).toNat + (z 1).toNat = (z' 0).toNat + (z' 1).toNat
      rw [hz 0 l0b, hz 1 l1b]

def test_ba_tbx_yt : Rule 1 := ![fun w z => (w 1).toNat + (z 0).toNat, fun _ _ => 0, fun w _ => (w 3).toNat, fun _ z => (z 0).toNat]
theorem gap_ba_tbx_yt : calcF (small test_ba_tbx_yt false) ≠ calcD (small test_ba_tbx_yt true) := by decide +kernel
theorem ban_ba_tbx_yt (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : D G r 3 2) (htbx : B G r 0 3) (hyt : D G r 1 0) : False := by
  obtain ⟨l0, k0, l0t, l0b⟩ := htbx
  refine exclude hG hr hv ![l0] ?_ test_ba_tbx_yt ?_ gap_ba_tbx_yt
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 1).toNat + (z 0).toNat = (w' 1).toNat + (z' 0).toNat
      rw [hw 1 hyt, hz 0 l0t]
    · rfl
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hba]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0b]

def test_ba_tyx_yb : Rule 1 := ![fun _ z => (z 0).toNat, fun _ z => (z 0).toNat, fun w _ => (w 3).toNat, fun w _ => (w 1).toNat]
theorem gap_ba_tyx_yb : calcF (small test_ba_tyx_yb false) ≠ calcD (small test_ba_tyx_yb true) := by decide +kernel
theorem ban_ba_tyx_yb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : D G r 3 2) (htyx : B G r 0 1) (hyb : D G r 1 3) : False := by
  obtain ⟨l0, k0, l0t, l0y⟩ := htyx
  refine exclude hG hr hv ![l0] ?_ test_ba_tyx_yb ?_ gap_ba_tyx_yb
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0t]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0y]
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hba]
    · change (w 1).toNat = (w' 1).toNat
      rw [hw 1 hyb]

def test_ba_yb_yt : Rule 0 := ![fun w _ => (w 1).toNat, fun _ _ => 0, fun w _ => (w 3).toNat, fun w _ => (w 1).toNat]
theorem gap_ba_yb_yt : calcF (small test_ba_yb_yt false) ≠ calcD (small test_ba_yb_yt true) := by decide +kernel
theorem ban_ba_yb_yt (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : D G r 3 2) (hyb : D G r 1 3) (hyt : D G r 1 0) : False := by
  refine exclude hG hr hv ![] ?_ test_ba_yb_yt ?_ gap_ba_yb_yt
  · exact fun i => Fin.elim0 i
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 1).toNat = (w' 1).toNat
      rw [hw 1 hyt]
    · rfl
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hba]
    · change (w 1).toNat = (w' 1).toNat
      rw [hw 1 hyb]

def test_ba_ybx_yt : Rule 1 := ![fun w _ => (w 1).toNat, fun _ z => (z 0).toNat, fun w _ => (w 3).toNat, fun _ z => (z 0).toNat]
theorem gap_ba_ybx_yt : calcF (small test_ba_ybx_yt false) ≠ calcD (small test_ba_ybx_yt true) := by decide +kernel
theorem ban_ba_ybx_yt (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : D G r 3 2) (hybx : B G r 1 3) (hyt : D G r 1 0) : False := by
  obtain ⟨l0, k0, l0y, l0b⟩ := hybx
  refine exclude hG hr hv ![l0] ?_ test_ba_ybx_yt ?_ gap_ba_ybx_yt
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 1).toNat = (w' 1).toNat
      rw [hw 1 hyt]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0y]
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hba]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0b]

def test_bt_by_tax : Rule 1 := ![fun w z => (w 3).toNat + (z 0).toNat, fun w _ => (w 3).toNat, fun _ z => (z 0).toNat, fun _ _ => 0]
theorem gap_bt_by_tax : calcF (small test_bt_by_tax false) ≠ calcD (small test_bt_by_tax true) := by decide +kernel
theorem ban_bt_by_tax (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hbt : D G r 3 0) (hby : D G r 3 1) (htax : B G r 0 2) : False := by
  obtain ⟨l0, k0, l0t, l0a⟩ := htax
  refine exclude hG hr hv ![l0] ?_ test_bt_by_tax ?_ gap_bt_by_tax
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 3).toNat + (z 0).toNat = (w' 3).toNat + (z' 0).toNat
      rw [hw 3 hbt, hz 0 l0t]
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hby]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0a]
    · rfl

def test_bt_by_ya : Rule 0 := ![fun w _ => (w 3).toNat, fun w _ => (w 3).toNat, fun w _ => (w 1).toNat, fun _ _ => 0]
theorem gap_bt_by_ya : calcF (small test_bt_by_ya false) ≠ calcD (small test_bt_by_ya true) := by decide +kernel
theorem ban_bt_by_ya (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hbt : D G r 3 0) (hby : D G r 3 1) (hya : D G r 1 2) : False := by
  refine exclude hG hr hv ![] ?_ test_bt_by_ya ?_ gap_bt_by_ya
  · exact fun i => Fin.elim0 i
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hbt]
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hby]
    · change (w 1).toNat = (w' 1).toNat
      rw [hw 1 hya]
    · rfl

def test_bt_tax_yb : Rule 1 := ![fun w z => (w 3).toNat + (z 0).toNat, fun _ _ => 0, fun _ z => (z 0).toNat, fun w _ => (w 1).toNat]
theorem gap_bt_tax_yb : calcF (small test_bt_tax_yb false) ≠ calcD (small test_bt_tax_yb true) := by decide +kernel
theorem ban_bt_tax_yb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hbt : D G r 3 0) (htax : B G r 0 2) (hyb : D G r 1 3) : False := by
  obtain ⟨l0, k0, l0t, l0a⟩ := htax
  refine exclude hG hr hv ![l0] ?_ test_bt_tax_yb ?_ gap_bt_tax_yb
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 3).toNat + (z 0).toNat = (w' 3).toNat + (z' 0).toNat
      rw [hw 3 hbt, hz 0 l0t]
    · rfl
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0a]
    · change (w 1).toNat = (w' 1).toNat
      rw [hw 1 hyb]

def test_bt_tax_ybx : Rule 2 := ![fun w z => (w 3).toNat + (z 0).toNat, fun _ z => (z 1).toNat, fun _ z => (z 0).toNat, fun _ z => (z 1).toNat]
theorem gap_bt_tax_ybx : calcF (small test_bt_tax_ybx false) ≠ calcD (small test_bt_tax_ybx true) := by decide +kernel
theorem ban_bt_tax_ybx (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hbt : D G r 3 0) (htax : B G r 0 2) (hybx : B G r 1 3) : False := by
  obtain ⟨l0, k0, l0t, l0a⟩ := htax
  obtain ⟨l1, k1, l1y, l1b⟩ := hybx
  refine exclude hG hr hv ![l0, l1] ?_ test_bt_tax_ybx ?_ gap_bt_tax_ybx
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨k0,k1⟩
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 3).toNat + (z 0).toNat = (w' 3).toNat + (z' 0).toNat
      rw [hw 3 hbt, hz 0 l0t]
    · change (z 1).toNat = (z' 1).toNat
      rw [hz 1 l1y]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0a]
    · change (z 1).toNat = (z' 1).toNat
      rw [hz 1 l1b]

def test_bt_ya_yb : Rule 0 := ![fun w _ => (w 3).toNat, fun _ _ => 0, fun w _ => (w 1).toNat, fun w _ => (w 1).toNat]
theorem gap_bt_ya_yb : calcF (small test_bt_ya_yb false) ≠ calcD (small test_bt_ya_yb true) := by decide +kernel
theorem ban_bt_ya_yb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hbt : D G r 3 0) (hya : D G r 1 2) (hyb : D G r 1 3) : False := by
  refine exclude hG hr hv ![] ?_ test_bt_ya_yb ?_ gap_bt_ya_yb
  · exact fun i => Fin.elim0 i
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hbt]
    · rfl
    · change (w 1).toNat = (w' 1).toNat
      rw [hw 1 hya]
    · change (w 1).toNat = (w' 1).toNat
      rw [hw 1 hyb]

def test_bt_ya_ybx : Rule 1 := ![fun w _ => (w 3).toNat, fun _ z => (z 0).toNat, fun w _ => (w 1).toNat, fun _ z => (z 0).toNat]
theorem gap_bt_ya_ybx : calcF (small test_bt_ya_ybx false) ≠ calcD (small test_bt_ya_ybx true) := by decide +kernel
theorem ban_bt_ya_ybx (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hbt : D G r 3 0) (hya : D G r 1 2) (hybx : B G r 1 3) : False := by
  obtain ⟨l0, k0, l0y, l0b⟩ := hybx
  refine exclude hG hr hv ![l0] ?_ test_bt_ya_ybx ?_ gap_bt_ya_ybx
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hbt]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0y]
    · change (w 1).toNat = (w' 1).toNat
      rw [hw 1 hya]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0b]

def test_bt_yax_yb : Rule 1 := ![fun w _ => (w 3).toNat, fun _ z => (z 0).toNat, fun _ z => (z 0).toNat, fun w _ => (w 1).toNat]
theorem gap_bt_yax_yb : calcF (small test_bt_yax_yb false) ≠ calcD (small test_bt_yax_yb true) := by decide +kernel
theorem ban_bt_yax_yb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hbt : D G r 3 0) (hyax : B G r 1 2) (hyb : D G r 1 3) : False := by
  obtain ⟨l0, k0, l0y, l0a⟩ := hyax
  refine exclude hG hr hv ![l0] ?_ test_bt_yax_yb ?_ gap_bt_yax_yb
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hbt]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0y]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0a]
    · change (w 1).toNat = (w' 1).toNat
      rw [hw 1 hyb]

def test_by_tax_tbx : Rule 2 := ![fun _ z => (z 0).toNat + (z 1).toNat, fun w _ => (w 3).toNat, fun _ z => (z 0).toNat, fun _ z => (z 1).toNat]
theorem gap_by_tax_tbx : calcF (small test_by_tax_tbx false) ≠ calcD (small test_by_tax_tbx true) := by decide +kernel
theorem ban_by_tax_tbx (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hby : D G r 3 1) (htax : B G r 0 2) (htbx : B G r 0 3) : False := by
  obtain ⟨l0, k0, l0t, l0a⟩ := htax
  obtain ⟨l1, k1, l1t, l1b⟩ := htbx
  refine exclude hG hr hv ![l0, l1] ?_ test_by_tax_tbx ?_ gap_by_tax_tbx
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨k0,k1⟩
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (z 0).toNat + (z 1).toNat = (z' 0).toNat + (z' 1).toNat
      rw [hz 0 l0t, hz 1 l1t]
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hby]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0a]
    · change (z 1).toNat = (z' 1).toNat
      rw [hz 1 l1b]

def test_by_tbx_ya : Rule 1 := ![fun _ z => (z 0).toNat, fun w _ => (w 3).toNat, fun w _ => (w 1).toNat, fun _ z => (z 0).toNat]
theorem gap_by_tbx_ya : calcF (small test_by_tbx_ya false) ≠ calcD (small test_by_tbx_ya true) := by decide +kernel
theorem ban_by_tbx_ya (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hby : D G r 3 1) (htbx : B G r 0 3) (hya : D G r 1 2) : False := by
  obtain ⟨l0, k0, l0t, l0b⟩ := htbx
  refine exclude hG hr hv ![l0] ?_ test_by_tbx_ya ?_ gap_by_tbx_ya
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0t]
    · change (w 3).toNat = (w' 3).toNat
      rw [hw 3 hby]
    · change (w 1).toNat = (w' 1).toNat
      rw [hw 1 hya]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0b]

def test_tb_ya_yb : Rule 0 := ![fun _ _ => 0, fun _ _ => 0, fun w _ => (w 1).toNat, fun w _ => (w 0).toNat + (w 1).toNat]
theorem gap_tb_ya_yb : calcF (small test_tb_ya_yb false) ≠ calcD (small test_tb_ya_yb true) := by decide +kernel
theorem ban_tb_ya_yb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (htb : D G r 0 3) (hya : D G r 1 2) (hyb : D G r 1 3) : False := by
  refine exclude hG hr hv ![] ?_ test_tb_ya_yb ?_ gap_tb_ya_yb
  · exact fun i => Fin.elim0 i
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · change (w 1).toNat = (w' 1).toNat
      rw [hw 1 hya]
    · change (w 0).toNat + (w 1).toNat = (w' 0).toNat + (w' 1).toNat
      rw [hw 0 htb, hw 1 hyb]

def test_tb_ya_ybx : Rule 1 := ![fun _ _ => 0, fun _ z => (z 0).toNat, fun w _ => (w 1).toNat, fun w z => (w 0).toNat + (z 0).toNat]
theorem gap_tb_ya_ybx : calcF (small test_tb_ya_ybx false) ≠ calcD (small test_tb_ya_ybx true) := by decide +kernel
theorem ban_tb_ya_ybx (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (htb : D G r 0 3) (hya : D G r 1 2) (hybx : B G r 1 3) : False := by
  obtain ⟨l0, k0, l0y, l0b⟩ := hybx
  refine exclude hG hr hv ![l0] ?_ test_tb_ya_ybx ?_ gap_tb_ya_ybx
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · rfl
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0y]
    · change (w 1).toNat = (w' 1).toNat
      rw [hw 1 hya]
    · change (w 0).toNat + (z 0).toNat = (w' 0).toNat + (z' 0).toNat
      rw [hw 0 htb, hz 0 l0b]

def test_tb_yax_yb : Rule 1 := ![fun _ _ => 0, fun _ z => (z 0).toNat, fun _ z => (z 0).toNat, fun w _ => (w 0).toNat + (w 1).toNat]
theorem gap_tb_yax_yb : calcF (small test_tb_yax_yb false) ≠ calcD (small test_tb_yax_yb true) := by decide +kernel
theorem ban_tb_yax_yb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (htb : D G r 0 3) (hyax : B G r 1 2) (hyb : D G r 1 3) : False := by
  obtain ⟨l0, k0, l0y, l0a⟩ := hyax
  refine exclude hG hr hv ![l0] ?_ test_tb_yax_yb ?_ gap_tb_yax_yb
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · rfl
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0y]
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0a]
    · change (w 0).toNat + (w 1).toNat = (w' 0).toNat + (w' 1).toNat
      rw [hw 0 htb, hw 1 hyb]

def test_tbx_ya_yb : Rule 1 := ![fun _ z => (z 0).toNat, fun _ _ => 0, fun w _ => (w 1).toNat, fun w z => (w 1).toNat + (z 0).toNat]
theorem gap_tbx_ya_yb : calcF (small test_tbx_ya_yb false) ≠ calcD (small test_tbx_ya_yb true) := by decide +kernel
theorem ban_tbx_ya_yb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (htbx : B G r 0 3) (hya : D G r 1 2) (hyb : D G r 1 3) : False := by
  obtain ⟨l0, k0, l0t, l0b⟩ := htbx
  refine exclude hG hr hv ![l0] ?_ test_tbx_ya_yb ?_ gap_tbx_ya_yb
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact k0
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0t]
    · rfl
    · change (w 1).toNat = (w' 1).toNat
      rw [hw 1 hya]
    · change (w 1).toNat + (z 0).toNat = (w' 1).toNat + (z' 0).toNat
      rw [hw 1 hyb, hz 0 l0b]

def test_tbx_ya_ybx : Rule 2 := ![fun _ z => (z 0).toNat, fun _ z => (z 1).toNat, fun w _ => (w 1).toNat, fun _ z => (z 0).toNat + (z 1).toNat]
theorem gap_tbx_ya_ybx : calcF (small test_tbx_ya_ybx false) ≠ calcD (small test_tbx_ya_ybx true) := by decide +kernel
theorem ban_tbx_ya_ybx (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (htbx : B G r 0 3) (hya : D G r 1 2) (hybx : B G r 1 3) : False := by
  obtain ⟨l0, k0, l0t, l0b⟩ := htbx
  obtain ⟨l1, k1, l1y, l1b⟩ := hybx
  refine exclude hG hr hv ![l0, l1] ?_ test_tbx_ya_ybx ?_ gap_tbx_ya_ybx
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨k0,k1⟩
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0t]
    · change (z 1).toNat = (z' 1).toNat
      rw [hz 1 l1y]
    · change (w 1).toNat = (w' 1).toNat
      rw [hw 1 hya]
    · change (z 0).toNat + (z 1).toNat = (z' 0).toNat + (z' 1).toNat
      rw [hz 0 l0b, hz 1 l1b]

def test_tbx_yax_yb : Rule 2 := ![fun _ z => (z 0).toNat, fun _ z => (z 1).toNat, fun _ z => (z 1).toNat, fun w z => (w 1).toNat + (z 0).toNat]
theorem gap_tbx_yax_yb : calcF (small test_tbx_yax_yb false) ≠ calcD (small test_tbx_yax_yb true) := by decide +kernel
theorem ban_tbx_yax_yb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (htbx : B G r 0 3) (hyax : B G r 1 2) (hyb : D G r 1 3) : False := by
  obtain ⟨l0, k0, l0t, l0b⟩ := htbx
  obtain ⟨l1, k1, l1y, l1a⟩ := hyax
  refine exclude hG hr hv ![l0, l1] ?_ test_tbx_yax_yb ?_ gap_tbx_yax_yb
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨k0,k1⟩
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0t]
    · change (z 1).toNat = (z' 1).toNat
      rw [hz 1 l1y]
    · change (z 1).toNat = (z' 1).toNat
      rw [hz 1 l1a]
    · change (w 1).toNat + (z 0).toNat = (w' 1).toNat + (z' 0).toNat
      rw [hw 1 hyb, hz 0 l0b]

def test_tyx_yax_yb : Rule 2 := ![fun _ z => (z 0).toNat, fun _ z => (z 0).toNat + (z 1).toNat, fun _ z => (z 1).toNat, fun w _ => (w 1).toNat]
theorem gap_tyx_yax_yb : calcF (small test_tyx_yax_yb false) ≠ calcD (small test_tyx_yax_yb true) := by decide +kernel
theorem ban_tyx_yax_yb (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (htyx : B G r 0 1) (hyax : B G r 1 2) (hyb : D G r 1 3) : False := by
  obtain ⟨l0, k0, l0t, l0y⟩ := htyx
  obtain ⟨l1, k1, l1y, l1a⟩ := hyax
  refine exclude hG hr hv ![l0, l1] ?_ test_tyx_yax_yb ?_ gap_tyx_yax_yb
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨k0,k1⟩
  · intro j w w' z z' hw hz
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl
    · change (z 0).toNat = (z' 0).toNat
      rw [hz 0 l0t]
    · change (z 0).toNat + (z 1).toNat = (z' 0).toNat + (z' 1).toNat
      rw [hz 0 l0y, hz 1 l1y]
    · change (z 1).toNat = (z' 1).toNat
      rw [hz 1 l1a]
    · change (w 1).toNat = (w' 1).toNat
      rw [hw 1 hyb]


-- A color is attached to each active role and to the hidden vertices
-- feeding it. A conditioned role only constrains the colors of its parents.
section Colors

def Feeds (G : Graph (Fin n)) (r : R → Fin n) (i : Fin n) (j : R) :=
  r j = i ∨ Hidden r i ∧ Link G r i (r j)

theorem Feeds.back {i k : Fin n} {j : R} (h : Feeds G r i j) (hk : k ∈ G i) :
    Link G r k (r j) := by
  rcases h with rfl | ⟨hi,h⟩
  · exact .edge hk
  · exact .step hk hi h

theorem Feeds.role (hr : Function.Injective r) {k j : R} (h : Feeds G r (r k) j) :
    j = k := hr (h.resolve_right (fun h' => h'.1 k rfl))

theorem ancestral {H : Graph (Fin n)} {S : Finset (Fin n)} (P : Fin n → Prop)
    (base : ∀ i ∈ S, P i) (step : ∀ i, P i → ∀ j ∈ H i, P j) :
    ∀ i ∈ ancestors H S, P i := by
  unfold ancestors
  generalize Fintype.card (Fin n) = k
  induction k with
  | zero => exact base
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro i hi
    rcases mem_union.mp hi with ha | ha
    · exact ih _ ha
    simp only [mem_filter] at ha
    obtain ⟨j,hj,hij⟩ := ha.2
    exact step j (ih _ hj) i hij

theorem noanc (hr : Function.Injective r) (c : R → ℕ) (x y : R) (cut : Finset R)
    (hx : c x = 0) (hy : c y ≠ 0)
    (hd : ∀ i j, c j ≠ 0 → j ∉ cut → D G r i j → c i ≠ 0) :
    r x ∉ ancestors (bar G (cut.image r)) {r y} := by
  intro h
  have hp := ancestral (H := bar G (cut.image r)) (S := {r y})
    (fun i => ∃ j, c j ≠ 0 ∧ Feeds G r i j ∧ (j ∈ cut → r j = i))
    (by intro i hi; obtain rfl := mem_singleton.mp hi; exact ⟨_,hy,Or.inl rfl,fun _ => rfl⟩)
  have ht : ∃ j, c j ≠ 0 ∧ Feeds G r (r x) j ∧ (j ∈ cut → r j = r x) := by
    refine hp ?_ _ h
    rintro i ⟨j,hj,hf,hc⟩ k hk
    have hn : i ∉ cut.image r := by
      intro hi
      simp [bar,hi] at hk
    rw [bar,ite_eq_right hn] at hk
    have hl := hf.back hk
    have hjc : j ∉ cut := fun e => hn (mem_image.mpr ⟨j,e,hc e⟩)
    by_cases hh : Hidden r k
    · exact ⟨j,hj,Or.inr ⟨hh,hl⟩,fun h' => (hjc h').elim⟩
    unfold Hidden at hh
    obtain ⟨l,rfl⟩ := (not_forall.mp hh).imp fun _ h => not_not.mp h
    exact ⟨l,hd l j hj hjc hl,Or.inl rfl,fun _ => rfl⟩
  obtain ⟨j,hj,hf,_⟩ := ht
  exact hj ((congrArg c (Feeds.role hr hf)).trans hx)

theorem mono_separate {H : Graph (Fin n)} {x y : Fin n} {S : Finset (Fin n)}
    (P : Fin n → ℕ → Prop) (a b : ℕ)
    (hx : P x a) (hy : P y b) (hab : a ≠ b)
    (uniq : ∀ i a b, P i a → P i b → a = b)
    (hz : ∀ i ∈ S, ∃ a, P i a)
    (back : ∀ i j a, j ∈ H i → j ∉ S → P i a → P j a) :
    DSepDir H {x} {y} S := by
  let A := ancestors H ({x} ∪ {y} ∪ S)
  have ha : ∀ i ∈ A, ∃ a, P i a := by
    apply ancestral
    · intro i hi
      simp only [mem_union,mem_singleton] at hi
      rcases hi with (rfl|rfl)|hi
      · exact ⟨_,hx⟩
      · exact ⟨_,hy⟩
      exact hz _ hi
    · rintro i ⟨c,hc⟩ j hj
      by_cases h : j ∈ S
      · exact hz _ h
      exact ⟨_,back i j c hj h hc⟩
  have step (i j : Fin n) (hi : i ∉ S) (hj : j ∉ S) (hij : moralAdj H A i j)
      (hp : P i a) : P j a := by
    rcases hij with ⟨_,hj',hp'|hp'|⟨k,hk,hi',hj''⟩⟩
    · exact back i j a hp' hj hp
    · obtain ⟨c,hc⟩ := ha _ hj'
      exact (uniq i c a (back j i c hp' hi hc) hp) ▸ hc
    · obtain ⟨c,hc⟩ := ha _ hk
      have he := uniq i c a (back k i c hi' hi hc) hp
      exact he ▸ back k j c hj'' hj hc
  have inv (k : ℕ) : ∀ i ∈ (addNeighbours H A S)^[k] ({x} \ S), i ∉ S ∧ P i a := by
    induction k with
    | zero =>
      intro i hi
      obtain ⟨h,h'⟩ := mem_sdiff.mp hi
      obtain rfl := mem_singleton.mp h
      exact ⟨h',hx⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with h|h
      · exact ih _ h
      simp only [mem_filter] at h
      obtain ⟨hj',i,hi,he⟩ := h.2
      exact ⟨hj',step i j (ih _ hi).1 hj' he (ih _ hi).2⟩
  apply disjoint_left.mpr
  intro j hj hj'
  obtain rfl := mem_singleton.mp (mem_sdiff.mp hj').1
  exact hab (uniq j a b (inv _ j hj).2 hy)

theorem separate (hr : Function.Injective r) (c : R → ℕ) (x y : R) (z cut : Finset R)
    (hx : c x = 1) (hy : c y = 2) (hz : ∀ k ∈ z, c k ≠ 0)
    (hd : ∀ i j, c j ≠ 0 → i ∉ cut → i ∉ z → D G r i j → c i = c j)
    (hb : ∀ i j, c i ≠ 0 → c j ≠ 0 → B G r i j → c i = c j) :
    DSep (under G (cut.image r)) {r x} {r y} (z.image r) := by
  let P := fun i a => ∃ j, c j ≠ 0 ∧ Feeds G r i j ∧ c j = a
  have px : P (r x) 1 := ⟨x,by omega,Or.inl rfl,hx⟩
  have py : P (r y) 2 := ⟨y,by omega,Or.inl rfl,hy⟩
  have uniq : ∀ i a b, P i a → P i b → a = b := by
    rintro i a b ⟨j,hj,hf,rfl⟩ ⟨k,hk,hg,rfl⟩
    rcases hf with rfl | ⟨hi,hl⟩
    · rw [Feeds.role hr hg]
    rcases hg with rfl | ⟨_,hm⟩
    · exact (hi _ rfl).elim
    exact hb j k hj hk ⟨i,hi,hl,hm⟩
  have pz : ∀ i ∈ z.image r, ∃ a, P i a := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact ⟨c j,j,hz j hj,Or.inl rfl,rfl⟩
  have back : ∀ i j a, j ∈ under G (cut.image r) i → j ∉ z.image r → P i a → P j a := by
    rintro i j a hj hz' ⟨k,hk,hf,rfl⟩
    obtain ⟨he,hn⟩ := mem_sdiff.mp hj
    have hl := hf.back he
    by_cases h : Hidden r j
    · exact ⟨k,hk,Or.inr ⟨h,hl⟩,rfl⟩
    unfold Hidden at h
    obtain ⟨l,rfl⟩ := (not_forall.mp h).imp fun _ h => not_not.mp h
    have eq := hd l k hk (fun e => hn (mem_image_of_mem _ e))
      (fun e => hz' (mem_image_of_mem _ e)) hl
    exact ⟨l,eq.symm ▸ hk,Or.inl rfl,eq⟩
  exact ⟨mono_separate P 1 2 px py (by decide) uniq pz back,
    mono_separate P 2 1 py px (by decide) uniq pz back⟩

end Colors

theorem all4 {P : R → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h => ⟨h 0,h 1,h 2,h 3⟩, by
    rintro ⟨a,b,c,d⟩ j
    have hj := cases4 j
    rcases hj with rfl | rfl | rfl | rfl <;> assumption⟩

theorem flip {i j} (h : ¬ B G r i j) : ¬ B G r j i :=
  fun ⟨l,x,y,z⟩ => h ⟨l,x,z,y⟩


theorem cert0_2 (hr : Function.Injective r)
    (hby : ¬ D G r 3 1) (hty : ¬ D G r 0 1) :
    r 0 ∉ ancestors (bar G {r 2}) {r 1} := by
  have h := noanc (G := G) hr ![0,1,1,0] 0 1 {2} (by decide) (by decide)
  simp [all4, hby, hty] at h
  exact h

theorem cert0_3 (hr : Function.Injective r)
    (htb : ¬ D G r 0 3) (hty : ¬ D G r 0 1) :
    r 0 ∉ ancestors (bar G {r 2}) {r 1} := by
  have h := noanc (G := G) hr ![0,1,1,1] 0 1 {2} (by decide) (by decide)
  simp [all4, htb, hty] at h
  exact h

theorem cert1_0 (hr : Function.Injective r)
    (hay : ¬ D G r 2 1) (hba : ¬ D G r 3 2) (hbt : ¬ D G r 3 0) (hby : ¬ D G r 3 1) (htyx : ¬ B G r 0 1) (hya : ¬ D G r 1 2) (hyax : ¬ B G r 1 2) (hyt : ¬ D G r 1 0) :
    DSep G {r 2} {r 1} {r 0} := by
  have h := separate (G := G) hr ![1,2,1,0] 2 1 {0} ∅ (by decide) (by decide) (by decide)
  simp [all4, hay, hba, hbt, hby, htyx, hya, hyax, hyt, flip htyx, flip hyax] at h
  exact h

theorem cert1_1 (hr : Function.Injective r)
    (hay : ¬ D G r 2 1) (hby : ¬ D G r 3 1) (htyx : ¬ B G r 0 1) (hya : ¬ D G r 1 2) (hyax : ¬ B G r 1 2) (hyb : ¬ D G r 1 3) (hybx : ¬ B G r 1 3) (hyt : ¬ D G r 1 0) :
    DSep G {r 2} {r 1} {r 0} := by
  have h := separate (G := G) hr ![1,2,1,1] 2 1 {0} ∅ (by decide) (by decide) (by decide)
  simp [all4, hay, hby, htyx, hya, hyax, hyb, hybx, hyt, flip htyx, flip hyax, flip hybx] at h
  exact h

theorem cert1_2 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (habx : ¬ B G r 2 3) (hay : ¬ D G r 2 1) (hba : ¬ D G r 3 2) (hbt : ¬ D G r 3 0) (htbx : ¬ B G r 0 3) (htyx : ¬ B G r 0 1) (hya : ¬ D G r 1 2) (hyax : ¬ B G r 1 2) (hyt : ¬ D G r 1 0) :
    DSep G {r 2} {r 1} {r 0} := by
  have h := separate (G := G) hr ![1,2,1,2] 2 1 {0} ∅ (by decide) (by decide) (by decide)
  simp [all4, hab, habx, hay, hba, hbt, htbx, htyx, hya, hyax, hyt, flip habx, flip htbx, flip htyx, flip hyax] at h
  exact h

theorem cert1_3 (hr : Function.Injective r)
    (hat : ¬ D G r 2 0) (hay : ¬ D G r 2 1) (hba : ¬ D G r 3 2) (hbt : ¬ D G r 3 0) (hby : ¬ D G r 3 1) (htax : ¬ B G r 0 2) (hya : ¬ D G r 1 2) (hyax : ¬ B G r 1 2) :
    DSep G {r 2} {r 1} {r 0} := by
  have h := separate (G := G) hr ![2,2,1,0] 2 1 {0} ∅ (by decide) (by decide) (by decide)
  simp [all4, hat, hay, hba, hbt, hby, htax, hya, hyax, flip htax, flip hyax] at h
  exact h

theorem cert1_4 (hr : Function.Injective r)
    (hat : ¬ D G r 2 0) (hay : ¬ D G r 2 1) (hbt : ¬ D G r 3 0) (hby : ¬ D G r 3 1) (htax : ¬ B G r 0 2) (htbx : ¬ B G r 0 3) (hya : ¬ D G r 1 2) (hyax : ¬ B G r 1 2) (hyb : ¬ D G r 1 3) (hybx : ¬ B G r 1 3) :
    DSep G {r 2} {r 1} {r 0} := by
  have h := separate (G := G) hr ![2,2,1,1] 2 1 {0} ∅ (by decide) (by decide) (by decide)
  simp [all4, hat, hay, hbt, hby, htax, htbx, hya, hyax, hyb, hybx, flip htax, flip htbx, flip hyax, flip hybx] at h
  exact h

theorem cert2_1 (hr : Function.Injective r)
    (hat : ¬ D G r 2 0) (htax : ¬ B G r 0 2) (htbx : ¬ B G r 0 3) (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0) :
    DSep (under G {r 0}) {r 0} {r 2} {r 3} := by
  have h := separate (G := G) hr ![1,0,2,2] 0 2 {3} {0} (by decide) (by decide) (by decide)
  simp [all4, hat, htax, htbx, hya, hyb, hyt, flip htax, flip htbx] at h
  exact h

theorem cert2_4 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (habx : ¬ B G r 2 3) (hat : ¬ D G r 2 0) (htax : ¬ B G r 0 2) (htyx : ¬ B G r 0 1) (hyb : ¬ D G r 1 3) (hybx : ¬ B G r 1 3) (hyt : ¬ D G r 1 0) :
    DSep (under G {r 0}) {r 0} {r 2} {r 3} := by
  have h := separate (G := G) hr ![1,2,2,1] 0 2 {3} {0} (by decide) (by decide) (by decide)
  simp [all4, hab, habx, hat, htax, htyx, hyb, hybx, hyt, flip habx, flip htax, flip htyx, flip hybx] at h
  exact h

theorem cert2_5 (hr : Function.Injective r)
    (hat : ¬ D G r 2 0) (htax : ¬ B G r 0 2) (htbx : ¬ B G r 0 3) (htyx : ¬ B G r 0 1) (hyt : ¬ D G r 1 0) :
    DSep (under G {r 0}) {r 0} {r 2} {r 3} := by
  have h := separate (G := G) hr ![1,2,2,2] 0 2 {3} {0} (by decide) (by decide) (by decide)
  simp [all4, hat, htax, htbx, htyx, hyt, flip htax, flip htbx, flip htyx] at h
  exact h

theorem cert3_0 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (htb : ¬ D G r 0 3) (hyb : ¬ D G r 1 3) :
    r 0 ∉ ancestors G {r 3} := by
  have h := noanc (G := G) hr ![0,0,0,1] 0 3 ∅ (by decide) (by decide)
  simp [all4, hab, htb, hyb] at h
  exact h

theorem cert3_3 (hr : Function.Injective r)
    (hta : ¬ D G r 0 2) (htb : ¬ D G r 0 3) (hty : ¬ D G r 0 1) :
    r 0 ∉ ancestors G {r 3} := by
  have h := noanc (G := G) hr ![0,1,1,1] 0 3 ∅ (by decide) (by decide)
  simp [all4, hta, htb, hty] at h
  exact h

theorem cert4_1 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (habx : ¬ B G r 2 3) (hat : ¬ D G r 2 0) (hba : ¬ D G r 3 2) (htax : ¬ B G r 0 2) (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0) :
    DSep (under G {r 0}) {r 0} {r 2} ∅ := by
  have h := separate (G := G) hr ![1,0,2,1] 0 2 ∅ {0} (by decide) (by decide) (by decide)
  simp [all4, hab, habx, hat, hba, htax, hya, hyb, hyt, flip habx, flip htax] at h
  exact h

theorem cert4_4 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (habx : ¬ B G r 2 3) (hat : ¬ D G r 2 0) (hay : ¬ D G r 2 1) (hba : ¬ D G r 3 2) (htax : ¬ B G r 0 2) (hya : ¬ D G r 1 2) (hyax : ¬ B G r 1 2) :
    DSep (under G {r 0}) {r 0} {r 2} ∅ := by
  have h := separate (G := G) hr ![1,1,2,1] 0 2 ∅ {0} (by decide) (by decide) (by decide)
  simp [all4, hab, habx, hat, hay, hba, htax, hya, hyax, flip habx, flip htax, flip hyax] at h
  exact h

theorem cert4_7 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (habx : ¬ B G r 2 3) (hat : ¬ D G r 2 0) (hba : ¬ D G r 3 2) (hby : ¬ D G r 3 1) (htax : ¬ B G r 0 2) (htyx : ¬ B G r 0 1) (hyb : ¬ D G r 1 3) (hybx : ¬ B G r 1 3) (hyt : ¬ D G r 1 0) :
    DSep (under G {r 0}) {r 0} {r 2} ∅ := by
  have h := separate (G := G) hr ![1,2,2,1] 0 2 ∅ {0} (by decide) (by decide) (by decide)
  simp [all4, hab, habx, hat, hba, hby, htax, htyx, hyb, hybx, hyt, flip habx, flip htax, flip htyx, flip hybx] at h
  exact h

theorem cert5_3 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (habx : ¬ B G r 2 3) (hat : ¬ D G r 2 0) (hba : ¬ D G r 3 2) (htax : ¬ B G r 0 2) (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0) :
    DSep G {r 2} {r 3} {r 0} := by
  have h := separate (G := G) hr ![2,0,1,2] 2 3 {0} ∅ (by decide) (by decide) (by decide)
  simp [all4, hab, habx, hat, hba, htax, hya, hyb, hyt, flip habx, flip htax] at h
  exact h

theorem cert5_4 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (habx : ¬ B G r 2 3) (hat : ¬ D G r 2 0) (hba : ¬ D G r 3 2) (hby : ¬ D G r 3 1) (htax : ¬ B G r 0 2) (htyx : ¬ B G r 0 1) (hyb : ¬ D G r 1 3) (hybx : ¬ B G r 1 3) (hyt : ¬ D G r 1 0) :
    DSep G {r 2} {r 3} {r 0} := by
  have h := separate (G := G) hr ![2,1,1,2] 2 3 {0} ∅ (by decide) (by decide) (by decide)
  simp [all4, hab, habx, hat, hba, hby, htax, htyx, hyb, hybx, hyt, flip habx, flip htax, flip htyx, flip hybx] at h
  exact h

theorem cert5_5 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (habx : ¬ B G r 2 3) (hat : ¬ D G r 2 0) (hay : ¬ D G r 2 1) (hba : ¬ D G r 3 2) (htax : ¬ B G r 0 2) (hya : ¬ D G r 1 2) (hyax : ¬ B G r 1 2) :
    DSep G {r 2} {r 3} {r 0} := by
  have h := separate (G := G) hr ![2,2,1,2] 2 3 {0} ∅ (by decide) (by decide) (by decide)
  simp [all4, hab, habx, hat, hay, hba, htax, hya, hyax, flip habx, flip htax, flip hyax] at h
  exact h

theorem cert6_1 (hr : Function.Injective r)
    (hby : ¬ D G r 3 1) (htyx : ¬ B G r 0 1) (hya : ¬ D G r 1 2) (hyax : ¬ B G r 1 2) (hyb : ¬ D G r 1 3) (hybx : ¬ B G r 1 3) (hyt : ¬ D G r 1 0) :
    DSep (under G {r 2}) {r 2} {r 1} {r 0} := by
  have h := separate (G := G) hr ![1,2,1,1] 2 1 {0} {2} (by decide) (by decide) (by decide)
  simp [all4, hby, htyx, hya, hyax, hyb, hybx, hyt, flip htyx, flip hyax, flip hybx] at h
  exact h

theorem cert6_3 (hr : Function.Injective r)
    (hba : ¬ D G r 3 2) (hbt : ¬ D G r 3 0) (hby : ¬ D G r 3 1) (htax : ¬ B G r 0 2) (hya : ¬ D G r 1 2) (hyax : ¬ B G r 1 2) :
    DSep (under G {r 2}) {r 2} {r 1} {r 0} := by
  have h := separate (G := G) hr ![2,2,1,0] 2 1 {0} {2} (by decide) (by decide) (by decide)
  simp [all4, hba, hbt, hby, htax, hya, hyax, flip htax, flip hyax] at h
  exact h

theorem cert6_4 (hr : Function.Injective r)
    (hbt : ¬ D G r 3 0) (hby : ¬ D G r 3 1) (htax : ¬ B G r 0 2) (htbx : ¬ B G r 0 3) (hya : ¬ D G r 1 2) (hyax : ¬ B G r 1 2) (hyb : ¬ D G r 1 3) (hybx : ¬ B G r 1 3) :
    DSep (under G {r 2}) {r 2} {r 1} {r 0} := by
  have h := separate (G := G) hr ![2,2,1,1] 2 1 {0} {2} (by decide) (by decide) (by decide)
  simp [all4, hbt, hby, htax, htbx, hya, hyax, hyb, hybx, flip htax, flip htbx, flip hyax, flip hybx] at h
  exact h

theorem cert6_5 (hr : Function.Injective r)
    (habx : ¬ B G r 2 3) (hba : ¬ D G r 3 2) (htax : ¬ B G r 0 2) (hya : ¬ D G r 1 2) (hyax : ¬ B G r 1 2) :
    DSep (under G {r 2}) {r 2} {r 1} {r 0} := by
  have h := separate (G := G) hr ![2,2,1,2] 2 1 {0} {2} (by decide) (by decide) (by decide)
  simp [all4, habx, hba, htax, hya, hyax, flip habx, flip htax, flip hyax] at h
  exact h

theorem cert7_1 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (hat : ¬ D G r 2 0) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0) :
    r 2 ∉ ancestors G {r 0} := by
  have h := noanc (G := G) hr ![1,0,0,1] 2 0 ∅ (by decide) (by decide)
  simp [all4, hab, hat, hyb, hyt] at h
  exact h

theorem cert7_3 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (hat : ¬ D G r 2 0) (hay : ¬ D G r 2 1) :
    r 2 ∉ ancestors G {r 0} := by
  have h := noanc (G := G) hr ![1,1,0,1] 2 0 ∅ (by decide) (by decide)
  simp [all4, hab, hat, hay] at h
  exact h

theorem cert8_1 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (habx : ¬ B G r 2 3) (hat : ¬ D G r 2 0) (hba : ¬ D G r 3 2) (hta : ¬ D G r 0 2) (htax : ¬ B G r 0 2) (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0) :
    DSep G {r 0} {r 2} ∅ := by
  have h := separate (G := G) hr ![1,0,2,1] 0 2 ∅ ∅ (by decide) (by decide) (by decide)
  simp [all4, hab, habx, hat, hba, hta, htax, hya, hyb, hyt, flip habx, flip htax] at h
  exact h

theorem cert8_2 (hr : Function.Injective r)
    (hat : ¬ D G r 2 0) (hbt : ¬ D G r 3 0) (hta : ¬ D G r 0 2) (htax : ¬ B G r 0 2) (htb : ¬ D G r 0 3) (htbx : ¬ B G r 0 3) (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0) :
    DSep G {r 0} {r 2} ∅ := by
  have h := separate (G := G) hr ![1,0,2,2] 0 2 ∅ ∅ (by decide) (by decide) (by decide)
  simp [all4, hat, hbt, hta, htax, htb, htbx, hya, hyb, hyt, flip htax, flip htbx] at h
  exact h

theorem cert9_2 (hr : Function.Injective r)
    (hba : ¬ D G r 3 2) (hby : ¬ D G r 3 1) (hta : ¬ D G r 0 2) (hty : ¬ D G r 0 1) :
    r 0 ∉ ancestors G {r 2} := by
  have h := noanc (G := G) hr ![0,1,1,0] 0 2 ∅ (by decide) (by decide)
  simp [all4, hba, hby, hta, hty] at h
  exact h

theorem cert9_3 (hr : Function.Injective r)
    (hta : ¬ D G r 0 2) (htb : ¬ D G r 0 3) (hty : ¬ D G r 0 1) :
    r 0 ∉ ancestors G {r 2} := by
  have h := noanc (G := G) hr ![0,1,1,1] 0 2 ∅ (by decide) (by decide)
  simp [all4, hta, htb, hty] at h
  exact h

theorem cert10_1 (hr : Function.Injective r)
    (hby : ¬ D G r 3 1) (hty : ¬ D G r 0 1) (htyx : ¬ B G r 0 1) (hya : ¬ D G r 1 2) (hyax : ¬ B G r 1 2) (hyb : ¬ D G r 1 3) (hybx : ¬ B G r 1 3) (hyt : ¬ D G r 1 0) :
    DSep G {r 0} {r 1} {r 2} := by
  have h := separate (G := G) hr ![1,2,1,1] 0 1 {2} ∅ (by decide) (by decide) (by decide)
  simp [all4, hby, hty, htyx, hya, hyax, hyb, hybx, hyt, flip htyx, flip hyax, flip hybx] at h
  exact h

theorem cert10_4 (hr : Function.Injective r)
    (habx : ¬ B G r 2 3) (hba : ¬ D G r 3 2) (hby : ¬ D G r 3 1) (hta : ¬ D G r 0 2) (htax : ¬ B G r 0 2) (hty : ¬ D G r 0 1) (htyx : ¬ B G r 0 1) (hyb : ¬ D G r 1 3) (hybx : ¬ B G r 1 3) (hyt : ¬ D G r 1 0) :
    DSep G {r 0} {r 1} {r 2} := by
  have h := separate (G := G) hr ![1,2,2,1] 0 1 {2} ∅ (by decide) (by decide) (by decide)
  simp [all4, habx, hba, hby, hta, htax, hty, htyx, hyb, hybx, hyt, flip habx, flip htax, flip htyx, flip hybx] at h
  exact h

theorem cert10_5 (hr : Function.Injective r)
    (hbt : ¬ D G r 3 0) (hta : ¬ D G r 0 2) (htax : ¬ B G r 0 2) (htb : ¬ D G r 0 3) (htbx : ¬ B G r 0 3) (hty : ¬ D G r 0 1) (htyx : ¬ B G r 0 1) (hyt : ¬ D G r 1 0) :
    DSep G {r 0} {r 1} {r 2} := by
  have h := separate (G := G) hr ![1,2,2,2] 0 1 {2} ∅ (by decide) (by decide) (by decide)
  simp [all4, hbt, hta, htax, htb, htbx, hty, htyx, hyt, flip htax, flip htbx, flip htyx] at h
  exact h


-- Combine separation and nonancestry certificates into branches of C.
theorem ok0 (hr : Function.Injective r)
    (hat : ¬ D G r 2 0) (hay : ¬ D G r 2 1) (hba : ¬ D G r 3 2) (hbt : ¬ D G r 3 0) (hby : ¬ D G r 3 1) (htax : ¬ B G r 0 2) (hty : ¬ D G r 0 1) (hya : ¬ D G r 1 2) (hyax : ¬ B G r 1 2) :
    C.Holds G r := by
  simp only [C, Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty, insert_empty_eq]
  have a0 := cert0_2 hr hby hty
  have a1 := cert1_3 hr hat hay hba hbt hby htax hya hyax
  exact ⟨a0, Or.inl a1⟩

theorem ok1 (hr : Function.Injective r)
    (hat : ¬ D G r 2 0) (hbt : ¬ D G r 3 0) (hta : ¬ D G r 0 2) (htax : ¬ B G r 0 2) (htb : ¬ D G r 0 3) (htbx : ¬ B G r 0 3) (hty : ¬ D G r 0 1) (htyx : ¬ B G r 0 1) (hyt : ¬ D G r 1 0) :
    C.Holds G r := by
  simp only [C, Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty, insert_empty_eq]
  have a0 := cert0_3 hr htb hty
  have a2 := cert2_5 hr hat htax htbx htyx hyt
  have a3 := cert3_3 hr hta htb hty
  have a9 := cert9_3 hr hta htb hty
  have a10 := cert10_5 hr hbt hta htax htb htbx hty htyx hyt
  exact ⟨a0, Or.inr ⟨(Or.inl ⟨a2,a3⟩), Or.inr (Or.inr ⟨a9,a10⟩)⟩⟩

theorem ok2 (hr : Function.Injective r)
    (hay : ¬ D G r 2 1) (hba : ¬ D G r 3 2) (hbt : ¬ D G r 3 0) (hby : ¬ D G r 3 1) (hty : ¬ D G r 0 1) (htyx : ¬ B G r 0 1) (hya : ¬ D G r 1 2) (hyax : ¬ B G r 1 2) (hyt : ¬ D G r 1 0) :
    C.Holds G r := by
  simp only [C, Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty, insert_empty_eq]
  have a0 := cert0_2 hr hby hty
  have a1 := cert1_0 hr hay hba hbt hby htyx hya hyax hyt
  exact ⟨a0, Or.inl a1⟩

theorem ok3 (hr : Function.Injective r)
    (hay : ¬ D G r 2 1) (hby : ¬ D G r 3 1) (hty : ¬ D G r 0 1) (htyx : ¬ B G r 0 1) (hya : ¬ D G r 1 2) (hyax : ¬ B G r 1 2) (hyb : ¬ D G r 1 3) (hybx : ¬ B G r 1 3) (hyt : ¬ D G r 1 0) :
    C.Holds G r := by
  simp only [C, Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty, insert_empty_eq]
  have a0 := cert0_2 hr hby hty
  have a1 := cert1_1 hr hay hby htyx hya hyax hyb hybx hyt
  exact ⟨a0, Or.inl a1⟩

theorem ok4 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (habx : ¬ B G r 2 3) (hat : ¬ D G r 2 0) (hay : ¬ D G r 2 1) (hba : ¬ D G r 3 2) (hby : ¬ D G r 3 1) (htax : ¬ B G r 0 2) (hty : ¬ D G r 0 1) (hya : ¬ D G r 1 2) (hyax : ¬ B G r 1 2) :
    C.Holds G r := by
  simp only [C, Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty, insert_empty_eq]
  have a0 := cert0_2 hr hby hty
  have a4 := cert4_4 hr hab habx hat hay hba htax hya hyax
  have a5 := cert5_5 hr hab habx hat hay hba htax hya hyax
  have a6 := cert6_5 hr habx hba htax hya hyax
  have a7 := cert7_3 hr hab hat hay
  exact ⟨a0, Or.inr ⟨(Or.inr ⟨a4,a5⟩), Or.inl ⟨a6,a7⟩⟩⟩

theorem ok5 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (habx : ¬ B G r 2 3) (hat : ¬ D G r 2 0) (hay : ¬ D G r 2 1) (hba : ¬ D G r 3 2) (htax : ¬ B G r 0 2) (htb : ¬ D G r 0 3) (hty : ¬ D G r 0 1) (hya : ¬ D G r 1 2) (hyax : ¬ B G r 1 2) :
    C.Holds G r := by
  simp only [C, Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty, insert_empty_eq]
  have a0 := cert0_3 hr htb hty
  have a4 := cert4_4 hr hab habx hat hay hba htax hya hyax
  have a5 := cert5_5 hr hab habx hat hay hba htax hya hyax
  have a6 := cert6_5 hr habx hba htax hya hyax
  have a7 := cert7_3 hr hab hat hay
  exact ⟨a0, Or.inr ⟨(Or.inr ⟨a4,a5⟩), Or.inl ⟨a6,a7⟩⟩⟩

theorem ok6 (hr : Function.Injective r)
    (hat : ¬ D G r 2 0) (hbt : ¬ D G r 3 0) (hta : ¬ D G r 0 2) (htax : ¬ B G r 0 2) (htb : ¬ D G r 0 3) (htbx : ¬ B G r 0 3) (hty : ¬ D G r 0 1) (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0) :
    C.Holds G r := by
  simp only [C, Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty, insert_empty_eq]
  have a0 := cert0_3 hr htb hty
  have a2 := cert2_1 hr hat htax htbx hya hyb hyt
  have a3 := cert3_3 hr hta htb hty
  have a8 := cert8_2 hr hat hbt hta htax htb htbx hya hyb hyt
  exact ⟨a0, Or.inr ⟨(Or.inl ⟨a2,a3⟩), Or.inr (Or.inl a8)⟩⟩

theorem ok7 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (habx : ¬ B G r 2 3) (hat : ¬ D G r 2 0) (hba : ¬ D G r 3 2) (hby : ¬ D G r 3 1) (hta : ¬ D G r 0 2) (htax : ¬ B G r 0 2) (hty : ¬ D G r 0 1) (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0) :
    C.Holds G r := by
  simp only [C, Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty, insert_empty_eq]
  have a0 := cert0_2 hr hby hty
  have a4 := cert4_1 hr hab habx hat hba htax hya hyb hyt
  have a5 := cert5_3 hr hab habx hat hba htax hya hyb hyt
  have a8 := cert8_1 hr hab habx hat hba hta htax hya hyb hyt
  exact ⟨a0, Or.inr ⟨(Or.inr ⟨a4,a5⟩), Or.inr (Or.inl a8)⟩⟩

theorem ok8 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (habx : ¬ B G r 2 3) (hat : ¬ D G r 2 0) (hba : ¬ D G r 3 2) (hby : ¬ D G r 3 1) (htax : ¬ B G r 0 2) (hty : ¬ D G r 0 1) (hya : ¬ D G r 1 2) (hyax : ¬ B G r 1 2) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0) :
    C.Holds G r := by
  simp only [C, Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty, insert_empty_eq]
  have a0 := cert0_2 hr hby hty
  have a4 := cert4_1 hr hab habx hat hba htax hya hyb hyt
  have a5 := cert5_3 hr hab habx hat hba htax hya hyb hyt
  have a6 := cert6_5 hr habx hba htax hya hyax
  have a7 := cert7_1 hr hab hat hyb hyt
  exact ⟨a0, Or.inr ⟨(Or.inr ⟨a4,a5⟩), Or.inl ⟨a6,a7⟩⟩⟩

theorem ok9 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (habx : ¬ B G r 2 3) (hat : ¬ D G r 2 0) (hba : ¬ D G r 3 2) (hta : ¬ D G r 0 2) (htax : ¬ B G r 0 2) (htb : ¬ D G r 0 3) (hty : ¬ D G r 0 1) (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0) :
    C.Holds G r := by
  simp only [C, Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty, insert_empty_eq]
  have a0 := cert0_3 hr htb hty
  have a4 := cert4_1 hr hab habx hat hba htax hya hyb hyt
  have a5 := cert5_3 hr hab habx hat hba htax hya hyb hyt
  have a8 := cert8_1 hr hab habx hat hba hta htax hya hyb hyt
  exact ⟨a0, Or.inr ⟨(Or.inr ⟨a4,a5⟩), Or.inr (Or.inl a8)⟩⟩

theorem ok10 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (habx : ¬ B G r 2 3) (hat : ¬ D G r 2 0) (hba : ¬ D G r 3 2) (htax : ¬ B G r 0 2) (htb : ¬ D G r 0 3) (hty : ¬ D G r 0 1) (hya : ¬ D G r 1 2) (hyax : ¬ B G r 1 2) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0) :
    C.Holds G r := by
  simp only [C, Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty, insert_empty_eq]
  have a0 := cert0_3 hr htb hty
  have a4 := cert4_1 hr hab habx hat hba htax hya hyb hyt
  have a5 := cert5_3 hr hab habx hat hba htax hya hyb hyt
  have a6 := cert6_5 hr habx hba htax hya hyax
  have a7 := cert7_1 hr hab hat hyb hyt
  exact ⟨a0, Or.inr ⟨(Or.inr ⟨a4,a5⟩), Or.inl ⟨a6,a7⟩⟩⟩

theorem ok11 (hr : Function.Injective r)
    (hat : ¬ D G r 2 0) (hay : ¬ D G r 2 1) (hbt : ¬ D G r 3 0) (hby : ¬ D G r 3 1) (htax : ¬ B G r 0 2) (htbx : ¬ B G r 0 3) (hty : ¬ D G r 0 1) (hya : ¬ D G r 1 2) (hyax : ¬ B G r 1 2) (hyb : ¬ D G r 1 3) (hybx : ¬ B G r 1 3) :
    C.Holds G r := by
  simp only [C, Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty, insert_empty_eq]
  have a0 := cert0_2 hr hby hty
  have a1 := cert1_4 hr hat hay hbt hby htax htbx hya hyax hyb hybx
  exact ⟨a0, Or.inl a1⟩

theorem ok12 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (habx : ¬ B G r 2 3) (hat : ¬ D G r 2 0) (hba : ¬ D G r 3 2) (hby : ¬ D G r 3 1) (hta : ¬ D G r 0 2) (htax : ¬ B G r 0 2) (hty : ¬ D G r 0 1) (htyx : ¬ B G r 0 1) (hyb : ¬ D G r 1 3) (hybx : ¬ B G r 1 3) (hyt : ¬ D G r 1 0) :
    C.Holds G r := by
  simp only [C, Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty, insert_empty_eq]
  have a0 := cert0_2 hr hby hty
  have a4 := cert4_7 hr hab habx hat hba hby htax htyx hyb hybx hyt
  have a5 := cert5_4 hr hab habx hat hba hby htax htyx hyb hybx hyt
  have a9 := cert9_2 hr hba hby hta hty
  have a10 := cert10_4 hr habx hba hby hta htax hty htyx hyb hybx hyt
  exact ⟨a0, Or.inr ⟨(Or.inr ⟨a4,a5⟩), Or.inr (Or.inr ⟨a9,a10⟩)⟩⟩

theorem ok13 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (habx : ¬ B G r 2 3) (hay : ¬ D G r 2 1) (hba : ¬ D G r 3 2) (hbt : ¬ D G r 3 0) (htb : ¬ D G r 0 3) (htbx : ¬ B G r 0 3) (hty : ¬ D G r 0 1) (htyx : ¬ B G r 0 1) (hya : ¬ D G r 1 2) (hyax : ¬ B G r 1 2) (hyt : ¬ D G r 1 0) :
    C.Holds G r := by
  simp only [C, Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty, insert_empty_eq]
  have a0 := cert0_3 hr htb hty
  have a1 := cert1_2 hr hab habx hay hba hbt htbx htyx hya hyax hyt
  exact ⟨a0, Or.inl a1⟩

theorem ok14 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (habx : ¬ B G r 2 3) (hat : ¬ D G r 2 0) (hby : ¬ D G r 3 1) (htax : ¬ B G r 0 2) (htb : ¬ D G r 0 3) (hty : ¬ D G r 0 1) (htyx : ¬ B G r 0 1) (hya : ¬ D G r 1 2) (hyax : ¬ B G r 1 2) (hyb : ¬ D G r 1 3) (hybx : ¬ B G r 1 3) (hyt : ¬ D G r 1 0) :
    C.Holds G r := by
  simp only [C, Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty, insert_empty_eq]
  have a0 := cert0_3 hr htb hty
  have a2 := cert2_4 hr hab habx hat htax htyx hyb hybx hyt
  have a3 := cert3_0 hr hab htb hyb
  have a6 := cert6_1 hr hby htyx hya hyax hyb hybx hyt
  have a7 := cert7_1 hr hab hat hyb hyt
  exact ⟨a0, Or.inr ⟨(Or.inl ⟨a2,a3⟩), Or.inl ⟨a6,a7⟩⟩⟩

theorem ok15 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (hat : ¬ D G r 2 0) (hba : ¬ D G r 3 2) (hbt : ¬ D G r 3 0) (hby : ¬ D G r 3 1) (htax : ¬ B G r 0 2) (htb : ¬ D G r 0 3) (htbx : ¬ B G r 0 3) (hty : ¬ D G r 0 1) (hya : ¬ D G r 1 2) (hyax : ¬ B G r 1 2) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0) :
    C.Holds G r := by
  simp only [C, Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty, insert_empty_eq]
  have a0 := cert0_3 hr htb hty
  have a2 := cert2_1 hr hat htax htbx hya hyb hyt
  have a3 := cert3_0 hr hab htb hyb
  have a6 := cert6_3 hr hba hbt hby htax hya hyax
  have a7 := cert7_1 hr hab hat hyb hyt
  exact ⟨a0, Or.inr ⟨(Or.inl ⟨a2,a3⟩), Or.inl ⟨a6,a7⟩⟩⟩

theorem ok16 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (hat : ¬ D G r 2 0) (hbt : ¬ D G r 3 0) (hby : ¬ D G r 3 1) (htax : ¬ B G r 0 2) (htb : ¬ D G r 0 3) (htbx : ¬ B G r 0 3) (hty : ¬ D G r 0 1) (hya : ¬ D G r 1 2) (hyax : ¬ B G r 1 2) (hyb : ¬ D G r 1 3) (hybx : ¬ B G r 1 3) (hyt : ¬ D G r 1 0) :
    C.Holds G r := by
  simp only [C, Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty, insert_empty_eq]
  have a0 := cert0_3 hr htb hty
  have a2 := cert2_1 hr hat htax htbx hya hyb hyt
  have a3 := cert3_0 hr hab htb hyb
  have a6 := cert6_4 hr hbt hby htax htbx hya hyax hyb hybx
  have a7 := cert7_1 hr hab hat hyb hyt
  exact ⟨a0, Or.inr ⟨(Or.inl ⟨a2,a3⟩), Or.inl ⟨a6,a7⟩⟩⟩

theorem ok17 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (hat : ¬ D G r 2 0) (hby : ¬ D G r 3 1) (htax : ¬ B G r 0 2) (htb : ¬ D G r 0 3) (htbx : ¬ B G r 0 3) (hty : ¬ D G r 0 1) (htyx : ¬ B G r 0 1) (hya : ¬ D G r 1 2) (hyax : ¬ B G r 1 2) (hyb : ¬ D G r 1 3) (hybx : ¬ B G r 1 3) (hyt : ¬ D G r 1 0) :
    C.Holds G r := by
  simp only [C, Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty, insert_empty_eq]
  have a0 := cert0_3 hr htb hty
  have a2 := cert2_1 hr hat htax htbx hya hyb hyt
  have a3 := cert3_0 hr hab htb hyb
  have a6 := cert6_1 hr hby htyx hya hyax hyb hybx hyt
  have a7 := cert7_1 hr hab hat hyb hyt
  exact ⟨a0, Or.inr ⟨(Or.inl ⟨a2,a3⟩), Or.inl ⟨a6,a7⟩⟩⟩

theorem ok18 (hr : Function.Injective r)
    (habx : ¬ B G r 2 3) (hat : ¬ D G r 2 0) (hba : ¬ D G r 3 2) (hby : ¬ D G r 3 1) (hta : ¬ D G r 0 2) (htax : ¬ B G r 0 2) (htb : ¬ D G r 0 3) (htbx : ¬ B G r 0 3) (hty : ¬ D G r 0 1) (htyx : ¬ B G r 0 1) (hyb : ¬ D G r 1 3) (hybx : ¬ B G r 1 3) (hyt : ¬ D G r 1 0) :
    C.Holds G r := by
  simp only [C, Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty, insert_empty_eq]
  have a0 := cert0_3 hr htb hty
  have a2 := cert2_5 hr hat htax htbx htyx hyt
  have a3 := cert3_3 hr hta htb hty
  have a9 := cert9_3 hr hta htb hty
  have a10 := cert10_4 hr habx hba hby hta htax hty htyx hyb hybx hyt
  exact ⟨a0, Or.inr ⟨(Or.inl ⟨a2,a3⟩), Or.inr (Or.inr ⟨a9,a10⟩)⟩⟩

theorem ok19 (hr : Function.Injective r)
    (hat : ¬ D G r 2 0) (hby : ¬ D G r 3 1) (hta : ¬ D G r 0 2) (htax : ¬ B G r 0 2) (htb : ¬ D G r 0 3) (htbx : ¬ B G r 0 3) (hty : ¬ D G r 0 1) (htyx : ¬ B G r 0 1) (hya : ¬ D G r 1 2) (hyax : ¬ B G r 1 2) (hyb : ¬ D G r 1 3) (hybx : ¬ B G r 1 3) (hyt : ¬ D G r 1 0) :
    C.Holds G r := by
  simp only [C, Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty, insert_empty_eq]
  have a0 := cert0_3 hr htb hty
  have a2 := cert2_1 hr hat htax htbx hya hyb hyt
  have a3 := cert3_3 hr hta htb hty
  have a9 := cert9_3 hr hta htb hty
  have a10 := cert10_1 hr hby hty htyx hya hyax hyb hybx hyt
  exact ⟨a0, Or.inr ⟨(Or.inl ⟨a2,a3⟩), Or.inr (Or.inr ⟨a9,a10⟩)⟩⟩

theorem ban_by_yb (hG : Acyclic G) (p : D G r 3 1) (q : D G r 1 3) : False := by
  obtain ⟨rank,h⟩ := hG
  exact lt_asymm (Link.lt p h) (Link.lt q h)

theorem necessary : Formula.Necessary F C := by
  intro n G hG r hr hv
  by_cases hya : D G r 1 2
  ·
    by_cases hbt : D G r 3 0
    ·
      by_cases hba : D G r 3 2
      ·
        exact (ban_ba_bt_ya hG hr hv hba hbt hya).elim
      by_cases hby : D G r 3 1
      ·
        exact (ban_bt_by_ya hG hr hv hbt hby hya).elim
      by_cases hyb : D G r 1 3
      ·
        exact (ban_bt_ya_yb hG hr hv hbt hya hyb).elim
      by_cases habx : B G r 2 3
      ·
        exact (ban_abx_bt_ya hG hr hv habx hbt hya).elim
      by_cases hyt : D G r 1 0
      ·
        exact (ban_ya_yt hG hr hv hya hyt).elim
      by_cases hybx : B G r 1 3
      ·
        exact (ban_bt_ya_ybx hG hr hv hbt hya hybx).elim
      by_cases hat : D G r 2 0
      ·
        exact (ban_at_ya hG hr hv hat hya).elim
      by_cases htax : B G r 0 2
      ·
        exact (ban_tax_ya hG hr hv htax hya).elim
      by_cases hab : D G r 2 3
      ·
        by_cases hta : D G r 0 2
        ·
          exact (ban_ta_ya hG hr hv hta hya).elim
        by_cases htb : D G r 0 3
        ·
          exact (ban_ab_tb_ya hG hr hv hab htb hya).elim
        by_cases htyx : B G r 0 1
        ·
          exact (ban_tyx_ya hG hr hv htyx hya).elim
        by_cases htbx : B G r 0 3
        ·
          exact (ban_ab_tbx_ya hG hr hv hab htbx hya).elim
        by_cases hty : D G r 0 1
        ·
          exact (ban_ty hG hr hv hty).elim
        exact ok18 hr habx hat hba hby hta htax htb htbx hty htyx hyb hybx hyt
      by_cases hta : D G r 0 2
      ·
        exact (ban_ta_ya hG hr hv hta hya).elim
      by_cases hty : D G r 0 1
      ·
        exact (ban_ty hG hr hv hty).elim
      by_cases htyx : B G r 0 1
      ·
        exact (ban_tyx_ya hG hr hv htyx hya).elim
      exact ok12 hr hab habx hat hba hby hta htax hty htyx hyb hybx hyt
    by_cases htbx : B G r 0 3
    ·
      by_cases hba : D G r 3 2
      ·
        exact (ban_ba_tbx_ya hG hr hv hba htbx hya).elim
      by_cases hby : D G r 3 1
      ·
        exact (ban_by_tbx_ya hG hr hv hby htbx hya).elim
      by_cases hyb : D G r 1 3
      ·
        exact (ban_tbx_ya_yb hG hr hv htbx hya hyb).elim
      by_cases hab : D G r 2 3
      ·
        exact (ban_ab_tbx_ya hG hr hv hab htbx hya).elim
      by_cases hyt : D G r 1 0
      ·
        exact (ban_ya_yt hG hr hv hya hyt).elim
      by_cases habx : B G r 2 3
      ·
        exact (ban_abx_tbx_ya hG hr hv habx htbx hya).elim
      by_cases hat : D G r 2 0
      ·
        exact (ban_at_ya hG hr hv hat hya).elim
      by_cases htax : B G r 0 2
      ·
        exact (ban_tax_ya hG hr hv htax hya).elim
      by_cases hta : D G r 0 2
      ·
        exact (ban_ta_ya hG hr hv hta hya).elim
      by_cases hybx : B G r 1 3
      ·
        exact (ban_tbx_ya_ybx hG hr hv htbx hya hybx).elim
      by_cases hty : D G r 0 1
      ·
        exact (ban_ty hG hr hv hty).elim
      by_cases htyx : B G r 0 1
      ·
        exact (ban_tyx_ya hG hr hv htyx hya).elim
      exact ok12 hr hab habx hat hba hby hta htax hty htyx hyb hybx hyt
    by_cases htb : D G r 0 3
    ·
      by_cases hba : D G r 3 2
      ·
        exact (ban_ba_tb_ya hG hr hv hba htb hya).elim
      by_cases hyt : D G r 1 0
      ·
        exact (ban_ya_yt hG hr hv hya hyt).elim
      by_cases hyb : D G r 1 3
      ·
        exact (ban_tb_ya_yb hG hr hv htb hya hyb).elim
      by_cases hat : D G r 2 0
      ·
        exact (ban_at_ya hG hr hv hat hya).elim
      by_cases htax : B G r 0 2
      ·
        exact (ban_tax_ya hG hr hv htax hya).elim
      by_cases hab : D G r 2 3
      ·
        exact (ban_ab_tb_ya hG hr hv hab htb hya).elim
      by_cases habx : B G r 2 3
      ·
        exact (ban_abx_tb_ya hG hr hv habx htb hya).elim
      by_cases hta : D G r 0 2
      ·
        exact (ban_ta_ya hG hr hv hta hya).elim
      by_cases hty : D G r 0 1
      ·
        exact (ban_ty hG hr hv hty).elim
      by_cases hby : D G r 3 1
      ·
        exact (ban_by_tb hG hr hv hby htb).elim
      by_cases htyx : B G r 0 1
      ·
        exact (ban_tyx_ya hG hr hv htyx hya).elim
      by_cases hybx : B G r 1 3
      ·
        exact (ban_tb_ya_ybx hG hr hv htb hya hybx).elim
      exact ok12 hr hab habx hat hba hby hta htax hty htyx hyb hybx hyt
    by_cases hyt : D G r 1 0
    ·
      exact (ban_ya_yt hG hr hv hya hyt).elim
    by_cases hat : D G r 2 0
    ·
      exact (ban_at_ya hG hr hv hat hya).elim
    by_cases htax : B G r 0 2
    ·
      exact (ban_tax_ya hG hr hv htax hya).elim
    by_cases hta : D G r 0 2
    ·
      exact (ban_ta_ya hG hr hv hta hya).elim
    by_cases htyx : B G r 0 1
    ·
      exact (ban_tyx_ya hG hr hv htyx hya).elim
    by_cases hty : D G r 0 1
    ·
      exact (ban_ty hG hr hv hty).elim
    exact ok1 hr hat hbt hta htax htb htbx hty htyx hyt
  by_cases hba : D G r 3 2
  ·
    by_cases hyb : D G r 1 3
    ·
      by_cases hbt : D G r 3 0
      ·
        exact (ban_ba_bt_yb hG hr hv hba hbt hyb).elim
      by_cases htbx : B G r 0 3
      ·
        exact (ban_ba_tbx_yb hG hr hv hba htbx hyb).elim
      by_cases htb : D G r 0 3
      ·
        exact (ban_ba_tb_yb hG hr hv hba htb hyb).elim
      by_cases hyt : D G r 1 0
      ·
        exact (ban_ba_yb_yt hG hr hv hba hyb hyt).elim
      by_cases hat : D G r 2 0
      ·
        exact (ban_at_ba_yb hG hr hv hat hba hyb).elim
      by_cases htax : B G r 0 2
      ·
        exact (ban_ba_tax_yb hG hr hv hba htax hyb).elim
      by_cases hta : D G r 0 2
      ·
        exact (ban_ba_ta_yb hG hr hv hba hta hyb).elim
      by_cases htyx : B G r 0 1
      ·
        exact (ban_ba_tyx_yb hG hr hv hba htyx hyb).elim
      by_cases hty : D G r 0 1
      ·
        exact (ban_ty hG hr hv hty).elim
      exact ok1 hr hat hbt hta htax htb htbx hty htyx hyt
    by_cases hby : D G r 3 1
    ·
      by_cases hbt : D G r 3 0
      ·
        exact (ban_ba_bt_by hG hr hv hba hbt hby).elim
      by_cases htbx : B G r 0 3
      ·
        exact (ban_ba_by_tbx hG hr hv hba hby htbx).elim
      by_cases hyt : D G r 1 0
      ·
        exact (ban_ba_by_yt hG hr hv hba hby hyt).elim
      by_cases hat : D G r 2 0
      ·
        exact (ban_at_ba_by hG hr hv hat hba hby).elim
      by_cases htax : B G r 0 2
      ·
        exact (ban_ba_by_tax hG hr hv hba hby htax).elim
      by_cases htb : D G r 0 3
      ·
        exact (ban_by_tb hG hr hv hby htb).elim
      by_cases hta : D G r 0 2
      ·
        exact (ban_ba_by_ta hG hr hv hba hby hta).elim
      by_cases hty : D G r 0 1
      ·
        exact (ban_ty hG hr hv hty).elim
      exact ok6 hr hat hbt hta htax htb htbx hty hya hyb hyt
    by_cases hyax : B G r 1 2
    ·
      by_cases hbt : D G r 3 0
      ·
        exact (ban_ba_bt_yax hG hr hv hba hbt hyax).elim
      by_cases htbx : B G r 0 3
      ·
        exact (ban_ba_tbx_yax hG hr hv hba htbx hyax).elim
      by_cases htb : D G r 0 3
      ·
        exact (ban_ba_tb_yax hG hr hv hba htb hyax).elim
      by_cases hyt : D G r 1 0
      ·
        exact (ban_yax_yt hG hr hv hyax hyt).elim
      by_cases hat : D G r 2 0
      ·
        exact (ban_at_yax hG hr hv hat hyax).elim
      by_cases htax : B G r 0 2
      ·
        exact (ban_tax_yax hG hr hv htax hyax).elim
      by_cases hta : D G r 0 2
      ·
        exact (ban_ta_yax hG hr hv hta hyax).elim
      by_cases hty : D G r 0 1
      ·
        exact (ban_ty hG hr hv hty).elim
      exact ok6 hr hat hbt hta htax htb htbx hty hya hyb hyt
    by_cases hybx : B G r 1 3
    ·
      by_cases hbt : D G r 3 0
      ·
        exact (ban_ba_bt_ybx hG hr hv hba hbt hybx).elim
      by_cases hyt : D G r 1 0
      ·
        exact (ban_ba_ybx_yt hG hr hv hba hybx hyt).elim
      by_cases htb : D G r 0 3
      ·
        exact (ban_ba_tb_ybx hG hr hv hba htb hybx).elim
      by_cases hat : D G r 2 0
      ·
        exact (ban_at_ba_ybx hG hr hv hat hba hybx).elim
      by_cases htax : B G r 0 2
      ·
        exact (ban_ba_tax_ybx hG hr hv hba htax hybx).elim
      by_cases htbx : B G r 0 3
      ·
        exact (ban_ba_tbx_ybx hG hr hv hba htbx hybx).elim
      by_cases hta : D G r 0 2
      ·
        exact (ban_ba_ta_ybx hG hr hv hba hta hybx).elim
      by_cases hty : D G r 0 1
      ·
        exact (ban_ty hG hr hv hty).elim
      exact ok6 hr hat hbt hta htax htb htbx hty hya hyb hyt
    by_cases hay : D G r 2 1
    ·
      by_cases hyt : D G r 1 0
      ·
        exact (ban_ay_yt hG hr hv hay hyt).elim
      by_cases htb : D G r 0 3
      ·
        exact (ban_ay_ba_tb hG hr hv hay hba htb).elim
      by_cases htyx : B G r 0 1
      ·
        by_cases hat : D G r 2 0
        ·
          exact (ban_at_ay hG hr hv hat hay).elim
        by_cases hbt : D G r 3 0
        ·
          exact (ban_ba_bt_tyx hG hr hv hba hbt htyx).elim
        by_cases htax : B G r 0 2
        ·
          exact (ban_ay_tax hG hr hv hay htax).elim
        by_cases htbx : B G r 0 3
        ·
          exact (ban_ba_tbx_tyx hG hr hv hba htbx htyx).elim
        by_cases hty : D G r 0 1
        ·
          exact (ban_ty hG hr hv hty).elim
        by_cases hta : D G r 0 2
        ·
          by_cases hab : D G r 2 3
          ·
            exact (ban_ab_ay_ta hG hr hv hab hay hta).elim
          exact ok16 hr hab hat hbt hby htax htb htbx hty hya hyax hyb hybx hyt
        exact ok6 hr hat hbt hta htax htb htbx hty hya hyb hyt
      by_cases hty : D G r 0 1
      ·
        exact (ban_ty hG hr hv hty).elim
      by_cases hat : D G r 2 0
      ·
        exact (ban_at_ay hG hr hv hat hay).elim
      by_cases htax : B G r 0 2
      ·
        exact (ban_ay_tax hG hr hv hay htax).elim
      by_cases htbx : B G r 0 3
      ·
        by_cases hab : D G r 2 3
        ·
          exact (ban_ab_ay_tbx hG hr hv hab hay htbx).elim
        by_cases habx : B G r 2 3
        ·
          exact (ban_abx_ay_tbx hG hr hv habx hay htbx).elim
        exact ok14 hr hab habx hat hby htax htb hty htyx hya hyax hyb hybx hyt
      by_cases hta : D G r 0 2
      ·
        by_cases hab : D G r 2 3
        ·
          exact (ban_ab_ay_ta hG hr hv hab hay hta).elim
        exact ok17 hr hab hat hby htax htb htbx hty htyx hya hyax hyb hybx hyt
      exact ok19 hr hat hby hta htax htb htbx hty htyx hya hyax hyb hybx hyt
    by_cases hyt : D G r 1 0
    ·
      by_cases hbt : D G r 3 0
      ·
        exact (ban_ba_bt_yt hG hr hv hba hbt hyt).elim
      by_cases hat : D G r 2 0
      ·
        exact (ban_at_yt hG hr hv hat hyt).elim
      by_cases htax : B G r 0 2
      ·
        exact (ban_tax_yt hG hr hv htax hyt).elim
      by_cases htbx : B G r 0 3
      ·
        exact (ban_ba_tbx_yt hG hr hv hba htbx hyt).elim
      by_cases hty : D G r 0 1
      ·
        exact (ban_ty hG hr hv hty).elim
      exact ok11 hr hat hay hbt hby htax htbx hty hya hyax hyb hybx
    by_cases htyx : B G r 0 1
    ·
      by_cases hbt : D G r 3 0
      ·
        exact (ban_ba_bt_tyx hG hr hv hba hbt htyx).elim
      by_cases hty : D G r 0 1
      ·
        exact (ban_ty hG hr hv hty).elim
      by_cases hat : D G r 2 0
      ·
        exact (ban_at_tyx hG hr hv hat htyx).elim
      by_cases htax : B G r 0 2
      ·
        exact (ban_tax_tyx hG hr hv htax htyx).elim
      by_cases htbx : B G r 0 3
      ·
        exact (ban_ba_tbx_tyx hG hr hv hba htbx htyx).elim
      exact ok11 hr hat hay hbt hby htax htbx hty hya hyax hyb hybx
    by_cases hty : D G r 0 1
    ·
      exact (ban_ty hG hr hv hty).elim
    exact ok3 hr hay hby hty htyx hya hyax hyb hybx hyt
  by_cases hby : D G r 3 1
  ·
    by_cases hat : D G r 2 0
    ·
      by_cases hbt : D G r 3 0
      ·
        exact (ban_at_bt_by hG hr hv hat hbt hby).elim
      by_cases hay : D G r 2 1
      ·
        exact (ban_at_ay hG hr hv hat hay).elim
      by_cases hyax : B G r 1 2
      ·
        exact (ban_at_yax hG hr hv hat hyax).elim
      by_cases hab : D G r 2 3
      ·
        exact (ban_ab_at_by hG hr hv hab hat hby).elim
      by_cases habx : B G r 2 3
      ·
        exact (ban_abx_at_by hG hr hv habx hat hby).elim
      by_cases hyt : D G r 1 0
      ·
        exact (ban_at_yt hG hr hv hat hyt).elim
      by_cases htyx : B G r 0 1
      ·
        exact (ban_at_tyx hG hr hv hat htyx).elim
      by_cases htbx : B G r 0 3
      ·
        exact (ban_at_by_tbx hG hr hv hat hby htbx).elim
      by_cases hty : D G r 0 1
      ·
        exact (ban_ty hG hr hv hty).elim
      by_cases htb : D G r 0 3
      ·
        exact (ban_by_tb hG hr hv hby htb).elim
      exact ok13 hr hab habx hay hba hbt htb htbx hty htyx hya hyax hyt
    by_cases htax : B G r 0 2
    ·
      by_cases hbt : D G r 3 0
      ·
        exact (ban_bt_by_tax hG hr hv hbt hby htax).elim
      by_cases hay : D G r 2 1
      ·
        exact (ban_ay_tax hG hr hv hay htax).elim
      by_cases hyax : B G r 1 2
      ·
        exact (ban_tax_yax hG hr hv htax hyax).elim
      by_cases hab : D G r 2 3
      ·
        exact (ban_ab_by_tax hG hr hv hab hby htax).elim
      by_cases habx : B G r 2 3
      ·
        exact (ban_abx_by_tax hG hr hv habx hby htax).elim
      by_cases hty : D G r 0 1
      ·
        exact (ban_ty hG hr hv hty).elim
      by_cases htb : D G r 0 3
      ·
        exact (ban_by_tb hG hr hv hby htb).elim
      by_cases hyt : D G r 1 0
      ·
        exact (ban_tax_yt hG hr hv htax hyt).elim
      by_cases htyx : B G r 0 1
      ·
        exact (ban_tax_tyx hG hr hv htax htyx).elim
      by_cases htbx : B G r 0 3
      ·
        exact (ban_by_tax_tbx hG hr hv hby htax htbx).elim
      exact ok13 hr hab habx hay hba hbt htb htbx hty htyx hya hyax hyt
    by_cases hab : D G r 2 3
    ·
      by_cases hbt : D G r 3 0
      ·
        exact (ban_ab_bt_by hG hr hv hab hbt hby).elim
      by_cases htbx : B G r 0 3
      ·
        exact (ban_ab_by_tbx hG hr hv hab hby htbx).elim
      by_cases htb : D G r 0 3
      ·
        exact (ban_by_tb hG hr hv hby htb).elim
      by_cases hta : D G r 0 2
      ·
        exact (ban_ab_by_ta hG hr hv hab hby hta).elim
      by_cases hyt : D G r 1 0
      ·
        exact (ban_ab_by_yt hG hr hv hab hby hyt).elim
      by_cases hty : D G r 0 1
      ·
        exact (ban_ty hG hr hv hty).elim
      by_cases hyb : D G r 1 3
      ·
        exact (ban_by_yb hG hby hyb).elim
      exact ok6 hr hat hbt hta htax htb htbx hty hya hyb hyt
    by_cases habx : B G r 2 3
    ·
      by_cases hbt : D G r 3 0
      ·
        exact (ban_abx_bt_by hG hr hv habx hbt hby).elim
      by_cases htb : D G r 0 3
      ·
        exact (ban_by_tb hG hr hv hby htb).elim
      by_cases htbx : B G r 0 3
      ·
        exact (ban_abx_by_tbx hG hr hv habx hby htbx).elim
      by_cases hyt : D G r 1 0
      ·
        exact (ban_abx_by_yt hG hr hv habx hby hyt).elim
      by_cases hta : D G r 0 2
      ·
        exact (ban_abx_by_ta hG hr hv habx hby hta).elim
      by_cases hty : D G r 0 1
      ·
        exact (ban_ty hG hr hv hty).elim
      by_cases hyb : D G r 1 3
      ·
        exact (ban_by_yb hG hby hyb).elim
      exact ok6 hr hat hbt hta htax htb htbx hty hya hyb hyt
    by_cases hyb : D G r 1 3
    ·
      exact (ban_by_yb hG hby hyb).elim
    by_cases hty : D G r 0 1
    ·
      exact (ban_ty hG hr hv hty).elim
    by_cases htb : D G r 0 3
    ·
      exact (ban_by_tb hG hr hv hby htb).elim
    by_cases hyt : D G r 1 0
    ·
      by_cases hyax : B G r 1 2
      ·
        exact (ban_yax_yt hG hr hv hyax hyt).elim
      by_cases hay : D G r 2 1
      ·
        exact (ban_ay_yt hG hr hv hay hyt).elim
      exact ok5 hr hab habx hat hay hba htax htb hty hya hyax
    by_cases hyax : B G r 1 2
    ·
      by_cases hta : D G r 0 2
      ·
        exact (ban_ta_yax hG hr hv hta hyax).elim
      exact ok9 hr hab habx hat hba hta htax htb hty hya hyb hyt
    exact ok10 hr hab habx hat hba htax htb hty hya hyax hyb hyt
  by_cases hyax : B G r 1 2
  ·
    by_cases hyb : D G r 1 3
    ·
      by_cases hbt : D G r 3 0
      ·
        exact (ban_bt_yax_yb hG hr hv hbt hyax hyb).elim
      by_cases htb : D G r 0 3
      ·
        exact (ban_tb_yax_yb hG hr hv htb hyax hyb).elim
      by_cases htbx : B G r 0 3
      ·
        exact (ban_tbx_yax_yb hG hr hv htbx hyax hyb).elim
      by_cases hyt : D G r 1 0
      ·
        exact (ban_yax_yt hG hr hv hyax hyt).elim
      by_cases htyx : B G r 0 1
      ·
        exact (ban_tyx_yax_yb hG hr hv htyx hyax hyb).elim
      by_cases hta : D G r 0 2
      ·
        exact (ban_ta_yax hG hr hv hta hyax).elim
      by_cases hat : D G r 2 0
      ·
        exact (ban_at_yax hG hr hv hat hyax).elim
      by_cases htax : B G r 0 2
      ·
        exact (ban_tax_yax hG hr hv htax hyax).elim
      by_cases hty : D G r 0 1
      ·
        exact (ban_ty hG hr hv hty).elim
      exact ok1 hr hat hbt hta htax htb htbx hty htyx hyt
    by_cases hyt : D G r 1 0
    ·
      exact (ban_yax_yt hG hr hv hyax hyt).elim
    by_cases hat : D G r 2 0
    ·
      exact (ban_at_yax hG hr hv hat hyax).elim
    by_cases htax : B G r 0 2
    ·
      exact (ban_tax_yax hG hr hv htax hyax).elim
    by_cases habx : B G r 2 3
    ·
      by_cases hbt : D G r 3 0
      ·
        exact (ban_abx_bt_yax hG hr hv habx hbt hyax).elim
      by_cases htb : D G r 0 3
      ·
        exact (ban_abx_tb_yax hG hr hv habx htb hyax).elim
      by_cases htbx : B G r 0 3
      ·
        exact (ban_abx_tbx_yax hG hr hv habx htbx hyax).elim
      by_cases hta : D G r 0 2
      ·
        exact (ban_ta_yax hG hr hv hta hyax).elim
      by_cases hty : D G r 0 1
      ·
        exact (ban_ty hG hr hv hty).elim
      exact ok6 hr hat hbt hta htax htb htbx hty hya hyb hyt
    by_cases hab : D G r 2 3
    ·
      by_cases hta : D G r 0 2
      ·
        exact (ban_ta_yax hG hr hv hta hyax).elim
      by_cases htb : D G r 0 3
      ·
        exact (ban_ab_tb_yax hG hr hv hab htb hyax).elim
      by_cases htbx : B G r 0 3
      ·
        exact (ban_ab_tbx_yax hG hr hv hab htbx hyax).elim
      by_cases hty : D G r 0 1
      ·
        exact (ban_ty hG hr hv hty).elim
      by_cases hbt : D G r 3 0
      ·
        by_cases htyx : B G r 0 1
        ·
          exact (ban_ab_bt_tyx hG hr hv hab hbt htyx).elim
        by_cases hybx : B G r 1 3
        ·
          exact (ban_ab_bt_ybx hG hr hv hab hbt hybx).elim
        exact ok18 hr habx hat hba hby hta htax htb htbx hty htyx hyb hybx hyt
      exact ok6 hr hat hbt hta htax htb htbx hty hya hyb hyt
    by_cases hty : D G r 0 1
    ·
      exact (ban_ty hG hr hv hty).elim
    by_cases hta : D G r 0 2
    ·
      exact (ban_ta_yax hG hr hv hta hyax).elim
    exact ok7 hr hab habx hat hba hby hta htax hty hya hyb hyt
  by_cases hay : D G r 2 1
  ·
    by_cases hyb : D G r 1 3
    ·
      by_cases hbt : D G r 3 0
      ·
        exact (ban_ay_bt_yb hG hr hv hay hbt hyb).elim
      by_cases htb : D G r 0 3
      ·
        exact (ban_ay_tb_yb hG hr hv hay htb hyb).elim
      by_cases hyt : D G r 1 0
      ·
        exact (ban_ay_yt hG hr hv hay hyt).elim
      by_cases htyx : B G r 0 1
      ·
        exact (ban_ay_tyx_yb hG hr hv hay htyx hyb).elim
      by_cases htbx : B G r 0 3
      ·
        exact (ban_ay_tbx_yb hG hr hv hay htbx hyb).elim
      by_cases hta : D G r 0 2
      ·
        exact (ban_ay_ta_yb hG hr hv hay hta hyb).elim
      by_cases hty : D G r 0 1
      ·
        exact (ban_ty hG hr hv hty).elim
      by_cases hat : D G r 2 0
      ·
        exact (ban_at_ay hG hr hv hat hay).elim
      by_cases htax : B G r 0 2
      ·
        exact (ban_ay_tax hG hr hv hay htax).elim
      exact ok1 hr hat hbt hta htax htb htbx hty htyx hyt
    by_cases hyt : D G r 1 0
    ·
      exact (ban_ay_yt hG hr hv hay hyt).elim
    by_cases hat : D G r 2 0
    ·
      exact (ban_at_ay hG hr hv hat hay).elim
    by_cases htax : B G r 0 2
    ·
      exact (ban_ay_tax hG hr hv hay htax).elim
    by_cases hab : D G r 2 3
    ·
      by_cases htb : D G r 0 3
      ·
        exact (ban_ab_ay_tb hG hr hv hab hay htb).elim
      by_cases htbx : B G r 0 3
      ·
        exact (ban_ab_ay_tbx hG hr hv hab hay htbx).elim
      by_cases hty : D G r 0 1
      ·
        exact (ban_ty hG hr hv hty).elim
      by_cases hta : D G r 0 2
      ·
        exact (ban_ab_ay_ta hG hr hv hab hay hta).elim
      by_cases hbt : D G r 3 0
      ·
        by_cases htyx : B G r 0 1
        ·
          exact (ban_ab_bt_tyx hG hr hv hab hbt htyx).elim
        by_cases hybx : B G r 1 3
        ·
          exact (ban_ab_bt_ybx hG hr hv hab hbt hybx).elim
        exact ok19 hr hat hby hta htax htb htbx hty htyx hya hyax hyb hybx hyt
      exact ok6 hr hat hbt hta htax htb htbx hty hya hyb hyt
    by_cases habx : B G r 2 3
    ·
      by_cases hty : D G r 0 1
      ·
        exact (ban_ty hG hr hv hty).elim
      by_cases htb : D G r 0 3
      ·
        exact (ban_abx_ay_tb hG hr hv habx hay htb).elim
      by_cases htbx : B G r 0 3
      ·
        exact (ban_abx_ay_tbx hG hr hv habx hay htbx).elim
      by_cases hbt : D G r 3 0
      ·
        by_cases htyx : B G r 0 1
        ·
          exact (ban_abx_bt_tyx hG hr hv habx hbt htyx).elim
        by_cases hybx : B G r 1 3
        ·
          exact (ban_abx_bt_ybx hG hr hv habx hbt hybx).elim
        exact ok17 hr hab hat hby htax htb htbx hty htyx hya hyax hyb hybx hyt
      exact ok15 hr hab hat hba hbt hby htax htb htbx hty hya hyax hyb hyt
    by_cases hty : D G r 0 1
    ·
      exact (ban_ty hG hr hv hty).elim
    exact ok8 hr hab habx hat hba hby htax hty hya hyax hyb hyt
  by_cases hbt : D G r 3 0
  ·
    by_cases hat : D G r 2 0
    ·
      by_cases hyt : D G r 1 0
      ·
        exact (ban_at_yt hG hr hv hat hyt).elim
      by_cases hyb : D G r 1 3
      ·
        exact (ban_at_bt_yb hG hr hv hat hbt hyb).elim
      by_cases htyx : B G r 0 1
      ·
        exact (ban_at_tyx hG hr hv hat htyx).elim
      by_cases hybx : B G r 1 3
      ·
        exact (ban_at_bt_ybx hG hr hv hat hbt hybx).elim
      by_cases hty : D G r 0 1
      ·
        exact (ban_ty hG hr hv hty).elim
      exact ok3 hr hay hby hty htyx hya hyax hyb hybx hyt
    by_cases htax : B G r 0 2
    ·
      by_cases hyt : D G r 1 0
      ·
        exact (ban_tax_yt hG hr hv htax hyt).elim
      by_cases hyb : D G r 1 3
      ·
        exact (ban_bt_tax_yb hG hr hv hbt htax hyb).elim
      by_cases htyx : B G r 0 1
      ·
        exact (ban_tax_tyx hG hr hv htax htyx).elim
      by_cases hybx : B G r 1 3
      ·
        exact (ban_bt_tax_ybx hG hr hv hbt htax hybx).elim
      by_cases hty : D G r 0 1
      ·
        exact (ban_ty hG hr hv hty).elim
      exact ok3 hr hay hby hty htyx hya hyax hyb hybx hyt
    by_cases hab : D G r 2 3
    ·
      by_cases hyt : D G r 1 0
      ·
        exact (ban_ab_bt_yt hG hr hv hab hbt hyt).elim
      by_cases hyb : D G r 1 3
      ·
        exact (ban_ab_bt_yb hG hr hv hab hbt hyb).elim
      by_cases htyx : B G r 0 1
      ·
        exact (ban_ab_bt_tyx hG hr hv hab hbt htyx).elim
      by_cases hybx : B G r 1 3
      ·
        exact (ban_ab_bt_ybx hG hr hv hab hbt hybx).elim
      by_cases hty : D G r 0 1
      ·
        exact (ban_ty hG hr hv hty).elim
      exact ok3 hr hay hby hty htyx hya hyax hyb hybx hyt
    by_cases habx : B G r 2 3
    ·
      by_cases hty : D G r 0 1
      ·
        exact (ban_ty hG hr hv hty).elim
      by_cases hyt : D G r 1 0
      ·
        exact (ban_abx_bt_yt hG hr hv habx hbt hyt).elim
      by_cases hyb : D G r 1 3
      ·
        exact (ban_abx_bt_yb hG hr hv habx hbt hyb).elim
      by_cases htyx : B G r 0 1
      ·
        exact (ban_abx_bt_tyx hG hr hv habx hbt htyx).elim
      by_cases hybx : B G r 1 3
      ·
        exact (ban_abx_bt_ybx hG hr hv habx hbt hybx).elim
      exact ok3 hr hay hby hty htyx hya hyax hyb hybx hyt
    by_cases hty : D G r 0 1
    ·
      exact (ban_ty hG hr hv hty).elim
    exact ok4 hr hab habx hat hay hba hby htax hty hya hyax
  by_cases hty : D G r 0 1
  ·
    exact (ban_ty hG hr hv hty).elim
  by_cases hat : D G r 2 0
  ·
    by_cases hyt : D G r 1 0
    ·
      exact (ban_at_yt hG hr hv hat hyt).elim
    by_cases htyx : B G r 0 1
    ·
      exact (ban_at_tyx hG hr hv hat htyx).elim
    exact ok2 hr hay hba hbt hby hty htyx hya hyax hyt
  by_cases htax : B G r 0 2
  ·
    by_cases hyt : D G r 1 0
    ·
      exact (ban_tax_yt hG hr hv htax hyt).elim
    by_cases htyx : B G r 0 1
    ·
      exact (ban_tax_tyx hG hr hv htax htyx).elim
    exact ok2 hr hay hba hbt hby hty htyx hya hyax hyt
  exact ok0 hr hat hay hba hbt hby htax hty hya hyax

end

end IdTheory.Discovered.Shape21

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape21.F IdTheory.Discovered.Shape21.C :=
  IdTheory.Discovered.Shape21.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape21.F IdTheory.Discovered.Shape21.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape21.necessary

#print axioms IdTheory.Discovered.Shape21.necessary
