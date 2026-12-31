import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape30

open IdTheory Finset

/-- The shape: (sum_{a} P(a) ((sum_{b} P(b | a) P(t | a, b, y) P(y | b))) / ((sum_{b, y} P(b | a) P(t | a, b, y) P(y | b)))). -/
def F : Formula (Fin 4) := (.sum {2} (.mul (.prob 2 ∅) (.div (.sum {3} (.mul (.prob 3 {2}) (.mul (.prob 0 {1, 2, 3}) (.prob 1 {3})))) (.sum {1, 3} (.mul (.prob 3 {2}) (.mul (.prob 0 {1, 2, 3}) (.prob 1 {3})))))))

/-- The criterion: ((({A} ⊥ {Y} | {B} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G[under T])) ∨ (({A} ⊥ {Y} | {B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G)) ∨ (({T} ⊥ {A} | {B, Y} in G) ∧ (({T} ⊥ {B} | {} in G) ∨ ({A} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {B} | {T} in G)) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({T} ⊥ {Y} | {A, B} in G) ∧ (({T} ⊥ {B} | {A} in G) ∨ ({Y} ⊥ {B} | {} in G)) ∧ ¬(T ∈ An(Y) in G))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [2] [1] [3]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [0] [1] [2]))) (.or (.and (.dsep ⟨[], []⟩ [2] [1] [3]) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [0]))) (.or (.and (.dsep ⟨[], []⟩ [0] [2] [3, 1]) (.and (.or (.dsep ⟨[], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [1] [3] [0]))) (.dsep ⟨[], [0]⟩ [0] [1] []))) (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.and (.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [3] [])) (.not (.anc ⟨[], []⟩ 0 1)))))))
/-
The proof uses two kinds of paths between roles. An Arrow carries a role
value to a second role through non-role vertices. A Fork carries a bit
from a common non-role source to both endpoints.

* The tables qt give exact binary witnesses. The role order is T,Y,A,B.
  Each parent is either a role (inl) or an independent fair bit (inr).
  The intervention column is evaluated only at T = true.
* Weak.extend permits deterministic copying whenever every role assignment
  has positive mass. The lemma compute evaluates the given formula from
  the four-role margin, with no restriction on the other value spaces.
* Wiring.exclude realizes a witness in any acyclic graph providing the
  required paths. Lemmas gap0 through gap98 check the rational inequalities.
  Lemmas no0 through no98 then rule out the corresponding path patterns.
* The color lemmas prove separation in the original graph. The final proof
  splits on path existence and uses the exclusions to derive enough absent
  paths for one of the 24 sets of color certificates.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

noncomputable section

abbrev R := Fin 4
abbrev Src (k : ℕ) := R ⊕ Fin k
abbrev Parents (k : ℕ) := R → List (Src k)
abbrev Table (α : Type) := Bool → Bool → Bool → Bool → α

def both {α : Type} [Add α] (f : Bool → α) := f true + f false

def total {α : Type} [Add α] : (k : ℕ) → ((Fin k → Bool) → α) → α
  | 0, f => f Fin.elim0
  | k+1, f => both fun b => total k fun x => f (Fin.cons b x)

variable {k : ℕ}

def w (p : List (Src k)) (x : Src k → Bool) (b : Bool) : ℕ :=
  let d := min 3 (p.filter x).length
  if b then 1 + d else 7 - d

-- The weight 8 replaces the treatment factor by 1 at the intervention.
-- Both tables therefore have the same denominator.
def counts (p : Parents k) (cut : Bool) : Table ℕ :=
  fun t y a b => total k fun h =>
    let x := Sum.elim (![t,y,a,b] : R → Bool) h
    (if cut then 8 else w (p 0) x t) * w (p 1) x y * w (p 2) x a * w (p 3) x b

def den (k : ℕ) := 8^4 * 2^k

section
variable {α : Type} [Add α] [Mul α] [Div α] (q : Table α)
def tab3 (y a b : Bool) := both fun t => q t y a b
def tabAB (a b : Bool) := both fun y => tab3 q y a b
def tabA (a : Bool) := both fun b => tabAB q a b
def tabYB (y b : Bool) := both fun a => tab3 q y a b
def tabB (b : Bool) := both fun y => tabYB q y b
def part (a y : Bool) := both fun b =>
  (tabAB q a b / tabA q a) *
    ((q true y a b / tab3 q y a b) * (tabYB q y b / tabB q b))
def ans := both fun a => (tabA q a / both (tabA q)) *
  (part q a true / both (part q a))
def eff := both fun a => both fun b => q true true a b
end

def qt (p : Parents k) (cut : Bool) : Table ℚ :=
  fun t y a b => (counts p cut t y a b : ℚ) / den k

-- Right continuity at zero. Only finite sums, products and quotients are needed.
def Near (f : ℝ → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ x : ℝ, 0 < x → x < d → |f x - f 0| < e

namespace Near
variable {f g : ℝ → ℝ}

theorem const (a : ℝ) : Near (fun _ => a) := fun _ he =>
  ⟨1, one_pos, fun _ _ _ => by simpa using he⟩

theorem self : Near (fun x => x) := fun e he =>
  ⟨e, he, fun _ hx h => by simpa [abs_of_pos hx] using h⟩

theorem add (hf : Near f) (hg : Near g) : Near (fun x => f x + g x) := by
  intro e he
  obtain ⟨a, ha, h⟩ := hf _ (half_pos he)
  obtain ⟨b, hb, k⟩ := hg _ (half_pos he)
  refine ⟨min a b, lt_min ha hb, fun x hx h' => ?_⟩
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans_lt ((add_lt_add (h x hx (lt_min_iff.mp h').1)
    (k x hx (lt_min_iff.mp h').2)).trans_eq (add_halves e))

theorem mul (hf : Near f) (hg : Near g) : Near (fun x => f x * g x) := by
  intro e he
  have p := abs_nonneg (f 0)
  have q := abs_nonneg (g 0)
  obtain ⟨a, ha, h⟩ := hf _ (div_pos (half_pos he) (show 0 < |g 0| + 1 by linarith))
  obtain ⟨b, hb, k⟩ := hg _ (lt_min one_pos (div_pos (half_pos he)
    (show 0 < |f 0| + 1 by linarith)))
  refine ⟨min a b, lt_min ha hb, fun x hx h' => ?_⟩
  have u := (lt_div_iff₀ (by linarith : 0 < |g 0| + 1)).mp (h x hx (lt_min_iff.mp h').1)
  obtain ⟨v, w'⟩ := lt_min_iff.mp (k x hx (lt_min_iff.mp h').2)
  have w'' := (lt_div_iff₀ (by linarith : 0 < |f 0| + 1)).mp w'
  have gx : |g x| ≤ |g 0| + 1 := by
    have := abs_add_le (g x - g 0) (g 0)
    rw [sub_add_cancel] at this
    linarith
  rw [show f x * g x - f 0 * g 0 =
    (f x - f 0) * g x + (g x - g 0) * f 0 by ring]
  apply (abs_add_le _ _).trans_lt
  rw [abs_mul, abs_mul]
  exact (add_lt_add ((mul_le_mul_of_nonneg_left gx (abs_nonneg _)).trans_lt u)
    ((mul_le_mul_of_nonneg_left (by linarith : |f 0| ≤ |f 0| + 1)
      (abs_nonneg _)).trans_lt w'')).trans_eq (add_halves e)

theorem inv (hf : Near f) (hp : 0 < f 0) : Near (fun x => (f x)⁻¹) := by
  intro e he
  obtain ⟨d, hd, h⟩ := hf _ (lt_min (half_pos hp) (mul_pos he (mul_pos (half_pos hp) hp)))
  refine ⟨d, hd, fun x hx h' => ?_⟩
  obtain ⟨u,v⟩ := lt_min_iff.mp (h x hx h')
  have hx' : f 0 / 2 < f x := by linarith [(abs_lt.mp u).1]
  have hp' := (half_pos hp).trans hx'
  simp only [inv_eq_one_div]
  rw [ div_sub_div _ _ hp'.ne' hp.ne',
    one_mul, mul_one, abs_div, abs_sub_comm, abs_of_pos (mul_pos hp' hp)]
  exact (div_lt_iff₀ (mul_pos hp' hp)).mpr
    (v.trans (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hx' hp) he))

theorem div (hf : Near f) (hg : Near g) (hp : 0 < g 0) : Near (fun x => f x / g x) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hp)

theorem sum {α : Type} (S : Finset α) {f : ℝ → α → ℝ}
    (h : ∀ i, Near (fun x => f x i)) : Near (fun x => ∑ i ∈ S, f x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

theorem prod {α : Type} (S : Finset α) {f : ℝ → α → ℝ}
    (h : ∀ i, Near (fun x => f x i)) : Near (fun x => ∏ i ∈ S, f x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using const 1
  | @insert i S hi ih =>
    simp only [prod_insert hi]
    exact (h i).mul ih

theorem eq (hf : Near f) (hg : Near g) (h : ∀ x : ℝ, 0 < x → x < 1 → f x = g x) :
    f 0 = g 0 := by
  by_contra ne
  have hh := hf.add (hg.mul (const (-1)))
  obtain ⟨d,hd,k⟩ := hh _ (abs_pos.mpr (sub_ne_zero.mpr ne))
  have hp := lt_min hd one_pos
  obtain ⟨u,v⟩ := lt_min_iff.mp (show min d 1 / 2 < min d 1 by linarith)
  have p := k _ (half_pos hp) u
  simp only [h _ (half_pos hp) v, mul_neg_one, ← sub_eq_add_neg, sub_self,
    zero_sub, abs_neg, lt_self_iff_false] at p
end Near

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
  {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

structure Weak (G : Graph ι) (V : ι → Type) [∀ i, Fintype (V i)] where
  c : ∀ i, (∀ j, V j) → V i → ℝ
  loc : ∀ i x y, (∀ j ∈ G i, x j = y j) → c i x = c i y
  nn : ∀ i x v, 0 ≤ c i x v
  norm : ∀ i x, ∑ v, c i x v = 1

def Safe (f : ℝ → ℝ) : Prop := Near f ∧ 0 < f 0

theorem Safe.div {f g : ℝ → ℝ} (hf : Safe f) (hg : Safe g) :
    Safe (fun t => f t / g t) := ⟨hf.1.div hg.1 hg.2, div_pos hf.2 hg.2⟩

theorem eval_safe (r : R → ι) (P : ℝ → (∀ j, V j) → ℝ)
    (hp : ∀ z, Near (fun t => P t z))
    (hm : ∀ (S : Finset R) z, 0 < marg (P 0) (S.image r) z)
    (f : Formula R) (x : ∀ j, V j) :
    Safe (fun t => (f.map r).eval (P t) x) := by
  induction f generalizing x with
  | prob v C =>
    have h : ∀ S : Finset R, Safe (fun t => marg (P t) (S.image r) x) :=
      fun S => ⟨Near.sum _ (f := P) hp, hm S x⟩
    have e := (h ({v} ∪ C)).div (h C)
    simp only [image_union, image_singleton] at e
    exact e
  | mul f g hf hg =>
    exact ⟨(hf x).1.mul (hg x).1, mul_pos (hf x).2 (hg x).2⟩
  | div f g hf hg => exact (hf x).div (hg x)
  | sum S f ih =>
    exact ⟨Near.sum (off (S.image r) x) (f := fun t => (f.map r).eval (P t))
      (fun z => (ih z).1), sum_pos (fun z _ => (ih z).2)
        (show (off (S.image r) x).Nonempty from ⟨x, by simp [off]⟩)⟩

namespace Weak
variable (M : Weak G V)

def mix (t : ℝ) (i : ι) (x : ∀ j, V j) (v : V i) :=
  (1 + t * (-1)) * M.c i x v + t * (Fintype.card (V i) : ℝ)⁻¹

def joint (t : ℝ) (z : ∀ j, V j) := ∏ i, M.mix t i z (z i)

def forced (T : ι) (x : ∀ j, V j) (t : ℝ) (z : ∀ j, V j) :=
  if ∀ i ∈ ({T} : Finset ι), z i = x i then
    ∏ i ∈ univ \ {T}, M.mix t i z (z i) else 0

omit [Fintype ι] [DecidableEq ι] [∀ i, DecidableEq (V i)] in
theorem regular (i : ι) (z : ∀ j, V j) : Near (fun t => M.mix t i z (z i)) :=
  ((Near.const 1 |>.add (Near.self.mul (Near.const (-1)))).mul (Near.const _)).add
    (Near.self.mul (Near.const _))

def perturb (t : ℝ) (ht : 0 < t) (ht' : t < 1) : Model G V where
  cpt := M.mix t
  local_ i x y h := by funext v; simp only [mix, M.loc i x y h]
  pos i x v := by
    have : Nonempty (V i) := ⟨v⟩
    have h : 0 < (Fintype.card (V i) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (M.nn i x v))
      (mul_pos ht (inv_pos.mpr h))
  norm i x := by
    have : Nonempty (V i) := ⟨x i⟩
    have h : 0 < (Fintype.card (V i) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    simp only [mix, sum_add_distrib, ← mul_sum, M.norm, sum_const, card_univ,
      nsmul_eq_mul, mul_inv_cancel₀ h.ne']
    ring

-- Mixing each table with the uniform law gives positive models for
-- 0 < t < 1. The two sides agree at t = 0 by right continuity.
theorem extend (r : R → ι)
    (hv : Formula.Valid G V (F.map r) (r 0) (r 1))
    (hm : ∀ (S : Finset R) z, 0 < marg (M.joint 0) (S.image r) z)
    (x : ∀ j, V j) :
    (F.map r).eval (M.joint 0) x = marg (M.forced (r 0) x 0) {r 1} x := by
  have h := eval_safe r M.joint (fun z =>
    Near.prod univ (f := fun t i => M.mix t i z (z i)) (fun i => M.regular i z)) hm F x
  have he : Near (fun t => marg (M.forced (r 0) x t) {r 1} x) := by
    apply Near.sum _ (f := M.forced (r 0) x)
    intro z
    unfold forced
    split
    · exact Near.prod _ (f := fun t i => M.mix t i z (z i)) (fun i => M.regular i z)
    · exact Near.const 0
  exact h.1.eq he fun t ht ht' => hv (M.perturb t ht ht') x

end Weak
end

-- Binary readings at the four roles.
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  {r : R → ι} (e : ∀ i, V (r i) ≃ Bool)

def readB (x : ∀ j, V j) (i : R) := e i (x (r i))

omit [Fintype ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem read_other (x : ∀ j, V j) {i j : R} (h : r i ≠ r j) (v : V (r j)) :
    readB e (Function.update x (r j) v) i = readB e x i := by
  simp [readB, Function.update_of_ne h]

omit [Fintype ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
@[simp] theorem read_here (x : ∀ j, V j) (i : R) (b : Bool) :
    readB e (Function.update x (r i) ((e i).symm b)) i = b := by simp [readB]

theorem dropBit (P : (∀ i, V i) → ℝ) (i : R) (S : Finset ι) (h : r i ∉ S)
    (x : ∀ i, V i) :
    marg P S x = both fun b => marg P (insert (r i) S)
      (Function.update x (r i) ((e i).symm b)) := by
  rw [← sum_marg_insert P h x, ← (e i).symm.sum_comp, Fintype.sum_bool]
  rfl

theorem sumBit (i : R) (x : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ z ∈ off {r i} x, f z = both fun b =>
      f (Function.update x (r i) ((e i).symm b)) := by
  rw [← insert_empty_eq, sum_off_insert (notMem_empty _) x, off_empty, sum_singleton,
    ← (e i).symm.sum_comp, Fintype.sum_bool]
  rfl

theorem sumTwo (i j : R) (h : r i ≠ r j) (x : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ z ∈ off {r i,r j} x, f z = both fun a => both fun b =>
      f (Function.update (Function.update x (r i) ((e i).symm a)) (r j) ((e j).symm b)) := by
  rw [Finset.pair_comm, sum_off_insert (by simpa using h.symm : r j ∉ ({r i} : Finset ι)),
    sumBit e i]
  apply congrArg both
  funext a
  rw [← (e j).symm.sum_comp, Fintype.sum_bool]
  rfl

theorem compute (hr : Function.Injective r)
    (P : (∀ i, V i) → ℝ) (q : Table ℝ)
    (hq : ∀ x, marg P {r 0, r 1, r 2, r 3} x =
      q (readB e x 0) (readB e x 1) (readB e x 2) (readB e x 3))
    (x : ∀ i, V i) (ht : readB e x 0 = true) (hy : readB e x 1 = true) :
    (F.map r).eval P x = ans q := by
  have h01 : r 0 ≠ r 1 := hr.ne (by decide)
  have h02 : r 0 ≠ r 2 := hr.ne (by decide)
  have h03 : r 0 ≠ r 3 := hr.ne (by decide)
  have h12 : r 1 ≠ r 2 := hr.ne (by decide)
  have h13 : r 1 ≠ r 3 := hr.ne (by decide)
  have h23 : r 2 ≠ r 3 := hr.ne (by decide)
  have m3 : ∀ z, marg P {r 1,r 2,r 3} z =
      tab3 q (readB e z 1) (readB e z 2) (readB e z 3) := by
    intro z
    rw [dropBit e P 0 _ (by simp [h01,h02,h03])]
    simp only [tab3, hq, read_other e _ h01.symm, read_other e _ h02.symm,
      read_other e _ h03.symm, read_here]
  have mab : ∀ z, marg P {r 2,r 3} z = tabAB q (readB e z 2) (readB e z 3) := by
    intro z
    rw [dropBit e P 1 _ (by simp [h12,h13])]
    simp only [tabAB, m3, read_other e _ h12.symm, read_other e _ h13.symm, read_here]
  have ma : ∀ z, marg P {r 2} z = tabA q (readB e z 2) := by
    intro z
    rw [dropBit e P 3 _ (by simp [h23.symm])]
    simp only [tabA, Finset.pair_comm (r 3) (r 2), read_other e _ h23,
      read_here, mab]
  have m0 : ∀ z, marg P ∅ z = both (tabA q) := by
    intro z
    rw [dropBit e P 2 _ (by simp)]
    simp only [insert_empty_eq, ma, read_here]
  have myb : ∀ z, marg P {r 1,r 3} z = tabYB q (readB e z 1) (readB e z 3) := by
    intro z
    rw [dropBit e P 2 _ (by simp [h12.symm,h23])]
    simp only [tabYB, insert_comm (r 2) (r 1), m3, read_other e _ h12,
      read_other e _ h23.symm, read_here]
  have mb : ∀ z, marg P {r 3} z = tabB q (readB e z 3) := by
    intro z
    rw [dropBit e P 1 _ (by simp [h13])]
    simp only [tabB, myb, read_other e _ h13.symm, read_here]
  simp only [F, Formula.map, Formula.eval_mul, Formula.eval_prob, Formula.eval_div,
    image_empty, image_singleton, image_insert, Formula.eval_sum, cond,
    singleton_union, union_empty,
    hq, ma, m0, mab, myb, m3, mb, show insert (r 3) {r 2} = ({r 2,r 3} : Finset ι)
      from Finset.pair_comm _ _]
  simp only [← off.eq_def, sumBit e 2, sumBit e 3, sumTwo e 1 3 h13, read_other e _ h01,
    read_other e _ h02, read_other e _ h03, read_other e _ h12, read_other e _ h13,
    read_other e _ h23, read_other e _ h12.symm, read_here, ht, hy]
  rfl
end

-- A signal may pass through any number of non-role vertices.
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

def Hidden (r : R → Fin n) (i : Fin n) : Prop := ∀ j, i ≠ r j

inductive Feed (G : Graph (Fin n)) (r : R → Fin n) (u : Fin n) : Fin n → Prop
  | edge {v} : u ∈ G v → Feed G r u v
  | step {i v} : Feed G r u i → Hidden r i → i ∈ G v → Feed G r u v

theorem Feed.prepend {i v u : Fin n} (h : Feed G r i v) (hi : Hidden r i)
    (hu : u ∈ G i) : Feed G r u v := by
  induction h with
  | edge e => exact .step (.edge hu) hi e
  | step _ hj e ih => exact .step ih hj e

def Arrow (G : Graph (Fin n)) (r : R → Fin n) (a b : R) := Feed G r (r a) (r b)

def Fork (G : Graph (Fin n)) (r : R → Fin n) (a b : R) :=
  ∃ u, Hidden r u ∧ Feed G r u (r a) ∧ Feed G r u (r b)

theorem Fork.symm {a b : R} : Fork G r a b → Fork G r b a := by
  rintro ⟨u, hu, h, h'⟩
  exact ⟨u, hu, h', h⟩

structure Wiring (G : Graph (Fin n)) (r : R → Fin n) (p : Parents k) where
  inj : Function.Injective r
  src : Fin k → Fin n
  hid : ∀ j, Hidden r (src j)
  path : ∀ i, ∀ s ∈ p i, Feed G r (Sum.elim r src s) (r i)

namespace Wiring
open Classical
variable {p : Parents k} (D : Wiring G r p)

def origin := Sum.elim r D.src

-- One slot per source suffices even if paths split or merge.
-- A role stores only its own bit.
def carr (i : Fin n) (s : Src k) :=
  i = D.origin s ∨ Hidden r i ∧ Feed G r (D.origin s) i

abbrev Slots (i : Fin n) := {s // D.carr i s}

def size (i : Fin n) := Fintype.card (D.Slots i → Bool)
abbrev V (i : Fin n) := Fin (D.size i)
abbrev World := ∀ i, D.V i

def enc (i : Fin n) : (D.Slots i → Bool) ≃ D.V i :=
  Fintype.equivFin _

def home (s : Src k) : D.Slots (D.origin s) := ⟨s, Or.inl rfl⟩

def decode (x : D.World) (s : Src k) :=
  (D.enc _).symm (x (D.origin s)) (D.home s)

def lift (u : Src k → Bool) : D.World :=
  fun i => D.enc i (fun s => u s.val)

@[simp] theorem decode_lift (u : Src k → Bool) : D.decode (D.lift u) = u := by
  funext s
  simp [decode, lift, home]

theorem sole (a : R) (s : D.Slots (r a)) : s.val = .inl a := by
  rcases s with ⟨s,h⟩
  change s = _
  rcases h with h|h
  · cases s with
    | inl b => exact congrArg Sum.inl (D.inj h.symm)
    | inr b => exact (D.hid b a h.symm).elim
  · exact (h.1 a rfl).elim

def bit (a : R) : D.V (r a) ≃ Bool where
  toFun v := (D.enc _).symm v (D.home (.inl a))
  invFun b := D.enc _ (fun _ => b)
  left_inv v := by
    apply (D.enc _).symm.injective
    rw [Equiv.symm_apply_apply]
    funext s
    exact congrArg ((D.enc _).symm v) (Subtype.ext (D.sole a s).symm)
  right_inv b := by simp

@[simp] theorem read_lift (u : Src k → Bool) (a : R) :
    readB D.bit (D.lift u) a = u (.inl a) := by
  exact congrFun (D.decode_lift u) (.inl a)

theorem send {s : Src k} {i : Fin n} (h : Feed G r (D.origin s) i) :
    ∃ j ∈ G i, D.carr j s := by
  cases h with
  | edge e => exact ⟨_, e, Or.inl rfl⟩
  | step h' hj e => exact ⟨_, e, Or.inr ⟨hj,h'⟩⟩

def recv (i : Fin n) (x : D.World) (s : Src k) : Bool :=
  if h : ∃ j ∈ G i, D.carr j s then
    (D.enc _).symm (x h.choose) ⟨s, h.choose_spec.2⟩
  else false

theorem recv_loc (i : Fin n) (x y : D.World) (h : ∀ j ∈ G i, x j = y j) :
    D.recv i x = D.recv i y := by
  funext s
  unfold recv
  split
  · next h' => rw [h _ h'.choose_spec.1]
  · rfl

theorem recv_lift {i : Fin n} {s : Src k} (u : Src k → Bool)
    (h : Feed G r (D.origin s) i) : D.recv i (D.lift u) s = u s := by
  simp [recv, D.send h, lift]

end Wiring

def base (p : Parents k) (u : Src k → Bool) (s : Src k) (b : Bool) : ℝ :=
  match s with
  | .inl i => (w (p i) u b : ℝ) / 8
  | .inr _ => 1 / 2

theorem base_pos (p : Parents k) (u : Src k → Bool) (s : Src k) (b : Bool) :
    0 < base p u s b := by
  cases s with
  | inr => norm_num [base]
  | inl i =>
    exact div_pos (Nat.cast_pos.mpr (by unfold w; cases b <;> simp)) (by norm_num)

theorem base_norm (p : Parents k) (u : Src k → Bool) (s : Src k) :
    ∑ b, base p u s b = 1 := by
  rw [Fintype.sum_bool]
  cases s with
  | inr => norm_num [base]
  | inl i =>
    simp only [base, ← add_div, ← Nat.cast_add]
    rw [show w (p i) u true + w (p i) u false = 8 by unfold w; simp]
    norm_num

namespace Wiring
open Classical
variable {p : Parents k} (D : Wiring G r p)

def kernel (i : Fin n) (x : D.World) (s : D.Slots i) (b : Bool) :=
  if i = D.origin s.val then base p (D.recv i x) s.val b
  else if b = D.recv i x s.val then (1 : ℝ) else 0

def net : Weak G D.V where
  c i x v := ∏ s : D.Slots i, D.kernel i x s ((D.enc i).symm v s)
  loc i x y h := by simp only [kernel, D.recv_loc i x y h]
  nn i x v := by
    apply prod_nonneg
    intro s _
    unfold kernel
    split
    · exact (base_pos ..).le
    · split <;> norm_num
  norm i x := by
    rw [← (D.enc i).sum_comp]
    simp only [Equiv.symm_apply_apply]
    rw [← Fintype.prod_sum (κ := fun _ => Bool) (D.kernel i x)]
    apply prod_eq_one
    intro s _
    unfold kernel
    by_cases h : i = D.origin s.val
    · simp only [ite_eq_left h, base_norm]
    · simp [h]

def mass (cut : Bool) (x : D.World) (i : Fin n) :=
  if cut = true ∧ i = r 0 then (if readB D.bit x 0 then (1:ℝ) else 0)
  else D.net.c i x (x i)

def joint (cut : Bool) (x : D.World) := ∏ i, D.mass cut x i

theorem obs : D.net.joint 0 = D.joint false := by
  funext x
  simp [Weak.joint, Weak.mix, joint, mass]

theorem action (x : D.World) (hx : readB D.bit x 0 = true) :
    D.net.forced (r 0) x 0 = D.joint true := by
  funext z
  unfold joint
  rw [← mul_prod_erase _ _ (mem_univ (r 0))]
  have h : (∏ i ∈ univ.erase (r 0), D.mass true z i) =
      ∏ i ∈ univ.erase (r 0), D.net.c i z (z i) := by
    apply prod_congr rfl
    intro i hi
    simp [mass, (mem_erase.mp hi).1]
  have he : readB D.bit z 0 = true ↔ z (r 0) = x (r 0) := by
    rw [← hx]
    exact (D.bit 0).injective.eq_iff
  rw [h]
  simp [Weak.forced, Weak.mix, mass, sdiff_singleton_eq_erase, he, ite_mul]

-- Induction on a topological rank shows that each copy agrees with
-- the value at its origin, also when the treatment is forced.
theorem support (hG : Acyclic G) (cut : Bool) (x : D.World) (hx : D.joint cut x ≠ 0) :
    x ∈ Set.range D.lift := by
  obtain ⟨rank, hr⟩ := hG
  have ok : ∀ i (s : D.Slots i),
      (D.enc i).symm (x i) s = D.decode x s.val := by
    intro i
    induction i using (measure rank).wf.induction with
    | h i ih =>
      rintro ⟨s,hs⟩
      by_cases e : i = D.origin s
      · subst i
        rfl
      obtain ⟨hi,path⟩ := hs.resolve_left e
      have nz := prod_ne_zero_iff.mp hx i (mem_univ i)
      simp only [mass, hi 0, and_false, ite_false, net] at nz
      have nz' := prod_ne_zero_iff.mp nz ⟨s,hs⟩ (mem_univ _)
      simp only [kernel, e, ite_false, ite_eq_right_iff, ne_eq, one_ne_zero, imp_false,
        not_not] at nz'
      rw [nz']
      unfold recv
      rw [dite_eq_left (D.send path)]
      exact ih _ (hr _ _ (D.send path).choose_spec.1) _
  refine ⟨D.decode x, ?_⟩
  funext i
  exact (D.enc i).eq_symm_apply.mp (funext fun s => (ok i s).symm)

theorem at_origin (u : Src k → Bool) (s : Src k) :
    base p (D.recv (D.origin s) (D.lift u)) s (u s) = base p u s (u s) := by
  cases s with
  | inr => rfl
  | inl a =>
    have h : (p a).filter (D.recv (r a) (D.lift u)) = (p a).filter u :=
      List.filter_congr fun j hj => D.recv_lift u (D.path a j hj)
    simp only [origin, Sum.elim_inl, base, w, h]

def wt (p : Parents k) (cut : Bool) (u : Src k → Bool) (s : Src k) :=
  if cut = true ∧ s = .inl 0 then (if u (.inl 0) then (1 : ℝ) else 0)
  else base p u s (u s)

theorem mass_lift (cut : Bool) (u : Src k → Bool) (i : Fin n) :
    D.mass cut (D.lift u) i =
      ∏ s : Src k, if i = D.origin s then wt p cut u s else 1 := by
  let f := fun s : Src k => if i = D.origin s then wt p cut u s else 1
  have hn : (∏ s : {s // ¬ D.carr i s}, f s.val) = 1 := by
    apply prod_eq_one
    intro s _
    exact ite_eq_right (fun h => s.property (Or.inl h))
  change _ = ∏ s, f s
  rw [← Fintype.prod_subtype_mul_prod_subtype (D.carr i) f, hn, mul_one]
  unfold mass
  split
  · next h =>
    obtain ⟨hc,hi⟩ := h
    subst i
    rw [Fintype.prod_eq_single (f := fun s : D.Slots (r 0) => f s.val) (show D.Slots (r 0) from D.home (.inl 0)) (by
      intro s hs; exact (hs (Subtype.ext (D.sole 0 s))).elim)]
    simp [f, home, origin, wt, hc]
  · next h =>
    simp only [net, lift, Equiv.symm_apply_apply]
    apply prod_congr rfl
    rintro ⟨s,hs⟩ _
    change (if i = D.origin s then base p (D.recv i (D.lift u)) s (u s)
      else if u s = D.recv i (D.lift u) s then 1 else 0) = f s
    by_cases he : i = D.origin s
    · have hu : ¬ (cut = true ∧ s = Sum.inl 0) := by
        rintro ⟨c,rfl⟩
        exact h ⟨c, he⟩
      simp only [f, he, ite_true, D.at_origin, wt, ite_eq_right hu]
    · simp only [f, ite_eq_right he, D.recv_lift u (hs.resolve_left he).2, ite_true]

theorem joint_lift (cut : Bool) (u : Src k → Bool) :
    D.joint cut (D.lift u) = ∏ s, wt p cut u s := by
  simp only [joint, D.mass_lift]
  rw [prod_comm]
  simp

end Wiring
theorem four : ∀ a : R, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide

theorem total_sum (k : ℕ) (f : (Fin k → Bool) → ℕ) :
    total k f = ∑ x, f x := by
  induction k with
  | zero =>
    rw [total, Fintype.sum_unique]
    exact congrArg f (Subsingleton.elim ..)
  | succ k ih =>
    rw [total, ← (Fin.consEquiv (fun _ : Fin (k+1) => Bool)).sum_comp,
        Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [both, ih]
    rfl

def rt (p : Parents k) (cut : Bool) : Table ℝ :=
  fun t y a b => (qt p cut t y a b : ℝ)

theorem rat_answer (p : Parents k) :
    ans (rt p false) = ((ans (qt p false) : ℚ) : ℝ) ∧
    eff (rt p true) = ((eff (qt p true) : ℚ) : ℝ) := by
  simp only [ans, eff, part, tabB, tabYB, tabA, tabAB, tab3, both, rt,
    Rat.cast_add, Rat.cast_mul, Rat.cast_div, and_self]

namespace Wiring
open Classical
variable {p : Parents k} (D : Wiring G r p)

theorem inject : Function.Injective D.lift :=
  Function.LeftInverse.injective D.decode_lift

def fiber (x : D.World) (h : Fin k → Bool) :=
  D.lift (Sum.elim (readB D.bit x) h)

theorem same (x : D.World) (h : Fin k → Bool) (a : R) :
    D.fiber x h (r a) = x (r a) := by
  apply (D.bit a).injective
  exact D.read_lift (Sum.elim (readB D.bit x) h) a

theorem rows_pos (S : Finset R) (x : D.World) :
    0 < marg (D.net.joint 0) (S.image r) x := by
  rw [D.obs]
  apply sum_pos'
  · intro z _
    apply prod_nonneg
    intro i _
    exact D.net.nn i z _
  · let h : Fin k → Bool := fun _ => true
    refine ⟨D.fiber x h, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      intro i hi
      obtain ⟨a, _, rfl⟩ := mem_image.mp hi
      exact D.same x h a
    · unfold fiber
      rw [D.joint_lift]
      exact prod_pos fun _ _ => base_pos ..

-- With the roles fixed, only the independent source bits remain to
-- be summed. The lift is injective even for coincident source vertices.
theorem full (hg : Acyclic G) (cut : Bool) (x : D.World) :
    marg (D.joint cut) {r 0,r 1,r 2,r 3} x = ∑ h, D.joint cut (D.fiber x h) := by
  have hi : Function.Injective (D.fiber x) := by
    intro h h' he
    funext j
    exact congrFun (D.inject he) (.inr j)
  symm
  rw [← sum_image hi.injOn]
  apply sum_subset
  · intro z hz
    obtain ⟨h, _, rfl⟩ := mem_image.mp hz
    simp [D.same]
  · intro z hz h
    by_contra hn
    obtain ⟨u, rfl⟩ := D.support hg cut z hn
    have agree : ∀ a : R, D.lift u (r a) = x (r a) := by
      simp only [mem_filter, mem_univ, true_and] at hz
      intro a
      apply hz
      have h4 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := four _
      rcases h4 with e|e|e|e <;> simp [e]
    apply h
    refine mem_image.mpr ⟨fun j => u (.inr j), mem_univ _, ?_⟩
    apply congrArg D.lift
    funext s
    cases s with
    | inr => rfl
    | inl a =>
      change readB D.bit x a = _
      rw [← D.read_lift u a]
      exact congrArg (D.bit a) (agree a).symm

theorem row (hg : Acyclic G) (cut : Bool) (x : D.World) :
    marg (D.joint cut) {r 0,r 1,r 2,r 3} x =
      if cut = true ∧ readB D.bit x 0 = false then 0
      else rt p cut (readB D.bit x 0) (readB D.bit x 1)
        (readB D.bit x 2) (readB D.bit x 3) := by
  rw [D.full hg]
  let v := readB D.bit x
  have hv : (![v 0,v 1,v 2,v 3] : R → Bool) = v := by
    funext i
    have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := four _
    rcases h4 with e|e|e|e <;> subst i <;> rfl
  change (∑ h : Fin k → Bool, D.joint cut (D.lift (Sum.elim v h))) =
    if cut = true ∧ v 0 = false then 0 else rt p cut (v 0) (v 1) (v 2) (v 3)
  simp only [rt, qt, counts, hv, total_sum, Rat.cast_sum, Rat.cast_div, Rat.cast_natCast,
    Nat.cast_sum, sum_div]
  split
  · next h =>
    obtain ⟨hc, ht⟩ := h
    apply sum_eq_zero
    intro a _
    rw [D.joint_lift]
    apply prod_eq_zero (mem_univ (.inl 0))
    simp [wt, hc, ht]
  · next h =>
    apply sum_congr rfl
    intro a _
    rw [D.joint_lift, Fintype.prod_sum_type, Fin.prod_univ_four]
    have aux : (∏ j : Fin k, wt p cut (Sum.elim v a) (.inr j)) = (1/2:ℝ)^k := by
      simp [wt, base]
    rw [aux]
    have ht : cut = true → v 0 = true := by
      intro hc
      cases he : v 0
      · exact (h ⟨hc, he⟩).elim
      · rfl
    cases cut
    · simp [wt, base, den, div_eq_mul_inv]; ring
    · have e := ht rfl
      simp [wt, base, den, e, div_eq_mul_inv]; ring


theorem effect (hg : Acyclic G) (x : D.World) (hy : readB D.bit x 1 = true) :
    marg (D.joint true) {r 1} x = eff (rt p true) := by
  have h01 : r 0 ≠ r 1 := D.inj.ne (by decide)
  have h02 : r 0 ≠ r 2 := D.inj.ne (by decide)
  have h03 : r 0 ≠ r 3 := D.inj.ne (by decide)
  have h12 : r 1 ≠ r 2 := D.inj.ne (by decide)
  have h13 : r 1 ≠ r 3 := D.inj.ne (by decide)
  have h23 : r 2 ≠ r 3 := D.inj.ne (by decide)
  have jm : ∀ z, marg (D.joint true) {r 1,r 2,r 3} z =
      rt p true true (readB D.bit z 1) (readB D.bit z 2) (readB D.bit z 3) := by
    intro z
    rw [dropBit D.bit _ 0 _ (by simp [h01,h02,h03])]
    simp [both, D.row hg, read_other D.bit _ h01.symm, read_other D.bit _ h02.symm,
      read_other D.bit _ h03.symm]
  have ja : ∀ z, marg (D.joint true) {r 1,r 2} z = both fun b =>
      rt p true true (readB D.bit z 1) (readB D.bit z 2) b := by
    intro z
    rw [dropBit D.bit _ 3 _ (by simp [h13.symm,h23.symm])]
    simp only [insert_comm (r 3) (r 1), Finset.pair_comm (r 3) (r 2), jm,
      read_other D.bit _ h13, read_other D.bit _ h23, read_here]
  rw [dropBit D.bit _ 2 _ (by simp [h12.symm])]
  simp only [Finset.pair_comm (r 2) (r 1), ja, read_other D.bit _ h12, hy, read_here, eff]

theorem exclude (hg : Acyclic G)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (gap : ans (qt p false) ≠ eff (qt p true)) (D : Wiring G r p) : False := by
  let x := D.lift (fun _ => true)
  have hx (i : R) : readB D.bit x i = true := D.read_lift _ i
  have h := D.net.extend r (hv D.size) D.rows_pos x
  rw [D.obs, D.action x (hx 0), D.effect hg x (hx 1),
    compute D.bit D.inj _ (rt p false) (fun z => D.row hg false z) x (hx 0) (hx 1),
    (rat_answer p).1, (rat_answer p).2] at h
  exact gap (Rat.cast_injective h)

end Wiring

-- Witness key. X-Y denotes Arrow X Y and X~Y denotes Fork X Y.
-- Y-T
def p0 : Parents 0 := ![[.inl 1],[],[],[]]
theorem gap0 : ans (qt p0 false) ≠ eff (qt p0 true) := by decide +kernel
-- T~Y
def p1 : Parents 1 := ![[.inr 0],[.inr 0],[],[]]
theorem gap1 : ans (qt p1 false) ≠ eff (qt p1 true) := by decide +kernel
-- T-Y T-A
def p2 : Parents 0 := ![[],[.inl 0],[.inl 0],[]]
theorem gap2 : ans (qt p2 false) ≠ eff (qt p2 true) := by decide +kernel
-- T-Y A-T
def p3 : Parents 0 := ![[.inl 2],[.inl 0],[],[]]
theorem gap3 : ans (qt p3 false) ≠ eff (qt p3 true) := by decide +kernel
-- T-Y A-Y
def p4 : Parents 0 := ![[],[.inl 0,.inl 2],[],[]]
theorem gap4 : ans (qt p4 false) ≠ eff (qt p4 true) := by decide +kernel
-- T-Y T~A
def p5 : Parents 1 := ![[.inr 0],[.inl 0],[.inr 0],[]]
theorem gap5 : ans (qt p5 false) ≠ eff (qt p5 true) := by decide +kernel
-- T-Y Y~A
def p6 : Parents 1 := ![[],[.inl 0,.inr 0],[.inr 0],[]]
theorem gap6 : ans (qt p6 false) ≠ eff (qt p6 true) := by decide +kernel
-- T-A Y-A
def p7 : Parents 0 := ![[],[],[.inl 0,.inl 1],[]]
theorem gap7 : ans (qt p7 false) ≠ eff (qt p7 true) := by decide +kernel
-- T-A A-Y
def p8 : Parents 0 := ![[],[.inl 2],[.inl 0],[]]
theorem gap8 : ans (qt p8 false) ≠ eff (qt p8 true) := by decide +kernel
-- T-A Y~A
def p9 : Parents 1 := ![[],[.inr 0],[.inl 0,.inr 0],[]]
theorem gap9 : ans (qt p9 false) ≠ eff (qt p9 true) := by decide +kernel
-- Y-A T~A
def p10 : Parents 1 := ![[.inr 0],[],[.inl 1,.inr 0],[]]
theorem gap10 : ans (qt p10 false) ≠ eff (qt p10 true) := by decide +kernel
-- Y-B B-T
def p11 : Parents 0 := ![[.inl 3],[],[],[.inl 1]]
theorem gap11 : ans (qt p11 false) ≠ eff (qt p11 true) := by decide +kernel
-- B-T B-Y
def p12 : Parents 0 := ![[.inl 3],[.inl 3],[],[]]
theorem gap12 : ans (qt p12 false) ≠ eff (qt p12 true) := by decide +kernel
-- B-T Y~B
def p13 : Parents 1 := ![[.inl 3],[.inr 0],[],[.inr 0]]
theorem gap13 : ans (qt p13 false) ≠ eff (qt p13 true) := by decide +kernel
-- B-Y T~B
def p14 : Parents 1 := ![[.inr 0],[.inl 3],[],[.inr 0]]
theorem gap14 : ans (qt p14 false) ≠ eff (qt p14 true) := by decide +kernel
-- T~A Y~A
def p15 : Parents 2 := ![[.inr 0],[.inr 1],[.inr 0,.inr 1],[]]
theorem gap15 : ans (qt p15 false) ≠ eff (qt p15 true) := by decide +kernel
-- T-Y T-B A-B
def p16 : Parents 0 := ![[],[.inl 0],[],[.inl 0,.inl 2]]
theorem gap16 : ans (qt p16 false) ≠ eff (qt p16 true) := by decide +kernel
-- T-Y T-B A~B
def p17 : Parents 1 := ![[],[.inl 0],[.inr 0],[.inl 0,.inr 0]]
theorem gap17 : ans (qt p17 false) ≠ eff (qt p17 true) := by decide +kernel
-- T-Y Y-A Y-B
def p18 : Parents 0 := ![[],[.inl 0],[.inl 1],[.inl 1]]
theorem gap18 : ans (qt p18 false) ≠ eff (qt p18 true) := by decide +kernel
-- T-Y Y-A A-B
def p19 : Parents 0 := ![[],[.inl 0],[.inl 1],[.inl 2]]
theorem gap19 : ans (qt p19 false) ≠ eff (qt p19 true) := by decide +kernel
-- T-Y Y-B A-B
def p20 : Parents 0 := ![[],[.inl 0],[],[.inl 1,.inl 2]]
theorem gap20 : ans (qt p20 false) ≠ eff (qt p20 true) := by decide +kernel
-- T-Y Y-B B-A
def p21 : Parents 0 := ![[],[.inl 0],[.inl 3],[.inl 1]]
theorem gap21 : ans (qt p21 false) ≠ eff (qt p21 true) := by decide +kernel
-- T-Y Y-B A~B
def p22 : Parents 1 := ![[],[.inl 0],[.inr 0],[.inl 1,.inr 0]]
theorem gap22 : ans (qt p22 false) ≠ eff (qt p22 true) := by decide +kernel
-- T-Y A-B T~B
def p23 : Parents 1 := ![[.inr 0],[.inl 0],[],[.inl 2,.inr 0]]
theorem gap23 : ans (qt p23 false) ≠ eff (qt p23 true) := by decide +kernel
-- T-Y A-B Y~B
def p24 : Parents 1 := ![[],[.inl 0,.inr 0],[],[.inl 2,.inr 0]]
theorem gap24 : ans (qt p24 false) ≠ eff (qt p24 true) := by decide +kernel
-- T-Y T~B A~B
def p25 : Parents 2 := ![[.inr 0],[.inl 0],[.inr 1],[.inr 0,.inr 1]]
theorem gap25 : ans (qt p25 false) ≠ eff (qt p25 true) := by decide +kernel
-- T-Y Y~B A~B
def p26 : Parents 2 := ![[],[.inl 0,.inr 0],[.inr 1],[.inr 0,.inr 1]]
theorem gap26 : ans (qt p26 false) ≠ eff (qt p26 true) := by decide +kernel
-- T-A T-B Y-B
def p27 : Parents 0 := ![[],[],[.inl 0],[.inl 0,.inl 1]]
theorem gap27 : ans (qt p27 false) ≠ eff (qt p27 true) := by decide +kernel
-- T-A T-B Y~B
def p28 : Parents 1 := ![[],[.inr 0],[.inl 0],[.inl 0,.inr 0]]
theorem gap28 : ans (qt p28 false) ≠ eff (qt p28 true) := by decide +kernel
-- T-A Y-B B-A
def p29 : Parents 0 := ![[],[],[.inl 0,.inl 3],[.inl 1]]
theorem gap29 : ans (qt p29 false) ≠ eff (qt p29 true) := by decide +kernel
-- T-A Y-B T~B
def p30 : Parents 1 := ![[.inr 0],[],[.inl 0],[.inl 1,.inr 0]]
theorem gap30 : ans (qt p30 false) ≠ eff (qt p30 true) := by decide +kernel
-- T-A Y-B A~B
def p31 : Parents 1 := ![[],[],[.inl 0,.inr 0],[.inl 1,.inr 0]]
theorem gap31 : ans (qt p31 false) ≠ eff (qt p31 true) := by decide +kernel
-- T-A A-B B-Y
def p32 : Parents 0 := ![[],[.inl 3],[.inl 0],[.inl 2]]
theorem gap32 : ans (qt p32 false) ≠ eff (qt p32 true) := by decide +kernel
-- T-A B-Y B-A
def p33 : Parents 0 := ![[],[.inl 3],[.inl 0,.inl 3],[]]
theorem gap33 : ans (qt p33 false) ≠ eff (qt p33 true) := by decide +kernel
-- T-A B-Y A~B
def p34 : Parents 1 := ![[],[.inl 3],[.inl 0,.inr 0],[.inr 0]]
theorem gap34 : ans (qt p34 false) ≠ eff (qt p34 true) := by decide +kernel
-- T-A B-A Y~B
def p35 : Parents 1 := ![[],[.inr 0],[.inl 0,.inl 3],[.inr 0]]
theorem gap35 : ans (qt p35 false) ≠ eff (qt p35 true) := by decide +kernel
-- T-A T~B Y~B
def p36 : Parents 2 := ![[.inr 0],[.inr 1],[.inl 0],[.inr 0,.inr 1]]
theorem gap36 : ans (qt p36 false) ≠ eff (qt p36 true) := by decide +kernel
-- T-A Y~B A~B
def p37 : Parents 2 := ![[],[.inr 0],[.inl 0,.inr 1],[.inr 0,.inr 1]]
theorem gap37 : ans (qt p37 false) ≠ eff (qt p37 true) := by decide +kernel
-- T-B Y-A Y-B
def p38 : Parents 0 := ![[],[],[.inl 1],[.inl 0,.inl 1]]
theorem gap38 : ans (qt p38 false) ≠ eff (qt p38 true) := by decide +kernel
-- T-B Y-A A-T
def p39 : Parents 0 := ![[.inl 2],[],[.inl 1],[.inl 0]]
theorem gap39 : ans (qt p39 false) ≠ eff (qt p39 true) := by decide +kernel
-- T-B Y-A A-B
def p40 : Parents 0 := ![[],[],[.inl 1],[.inl 0,.inl 2]]
theorem gap40 : ans (qt p40 false) ≠ eff (qt p40 true) := by decide +kernel
-- T-B Y-A B-Y
def p41 : Parents 0 := ![[],[.inl 3],[.inl 1],[.inl 0]]
theorem gap41 : ans (qt p41 false) ≠ eff (qt p41 true) := by decide +kernel
-- T-B Y-A Y~B
def p42 : Parents 1 := ![[],[.inr 0],[.inl 1],[.inl 0,.inr 0]]
theorem gap42 : ans (qt p42 false) ≠ eff (qt p42 true) := by decide +kernel
-- T-B Y-A A~B
def p43 : Parents 1 := ![[],[],[.inl 1,.inr 0],[.inl 0,.inr 0]]
theorem gap43 : ans (qt p43 false) ≠ eff (qt p43 true) := by decide +kernel
-- T-B Y-B A-T
def p44 : Parents 0 := ![[.inl 2],[],[],[.inl 0,.inl 1]]
theorem gap44 : ans (qt p44 false) ≠ eff (qt p44 true) := by decide +kernel
-- T-B Y-B A-Y
def p45 : Parents 0 := ![[],[.inl 2],[],[.inl 0,.inl 1]]
theorem gap45 : ans (qt p45 false) ≠ eff (qt p45 true) := by decide +kernel
-- T-B Y-B A-B
def p46 : Parents 0 := ![[],[],[],[.inl 0,.inl 1,.inl 2]]
theorem gap46 : ans (qt p46 false) ≠ eff (qt p46 true) := by decide +kernel
-- T-B Y-B B-A
def p47 : Parents 0 := ![[],[],[.inl 3],[.inl 0,.inl 1]]
theorem gap47 : ans (qt p47 false) ≠ eff (qt p47 true) := by decide +kernel
-- T-B Y-B T~A
def p48 : Parents 1 := ![[.inr 0],[],[.inr 0],[.inl 0,.inl 1]]
theorem gap48 : ans (qt p48 false) ≠ eff (qt p48 true) := by decide +kernel
-- T-B Y-B Y~A
def p49 : Parents 1 := ![[],[.inr 0],[.inr 0],[.inl 0,.inl 1]]
theorem gap49 : ans (qt p49 false) ≠ eff (qt p49 true) := by decide +kernel
-- T-B Y-B A~B
def p50 : Parents 1 := ![[],[],[.inr 0],[.inl 0,.inl 1,.inr 0]]
theorem gap50 : ans (qt p50 false) ≠ eff (qt p50 true) := by decide +kernel
-- T-B A-T A-Y
def p51 : Parents 0 := ![[.inl 2],[.inl 2],[],[.inl 0]]
theorem gap51 : ans (qt p51 false) ≠ eff (qt p51 true) := by decide +kernel
-- T-B A-T Y~A
def p52 : Parents 1 := ![[.inl 2],[.inr 0],[.inr 0],[.inl 0]]
theorem gap52 : ans (qt p52 false) ≠ eff (qt p52 true) := by decide +kernel
-- T-B A-T Y~B
def p53 : Parents 1 := ![[.inl 2],[.inr 0],[],[.inl 0,.inr 0]]
theorem gap53 : ans (qt p53 false) ≠ eff (qt p53 true) := by decide +kernel
-- T-B A-Y A-B
def p54 : Parents 0 := ![[],[.inl 2],[],[.inl 0,.inl 2]]
theorem gap54 : ans (qt p54 false) ≠ eff (qt p54 true) := by decide +kernel
-- T-B A-Y B-A
def p55 : Parents 0 := ![[],[.inl 2],[.inl 3],[.inl 0]]
theorem gap55 : ans (qt p55 false) ≠ eff (qt p55 true) := by decide +kernel
-- T-B A-Y T~A
def p56 : Parents 1 := ![[.inr 0],[.inl 2],[.inr 0],[.inl 0]]
theorem gap56 : ans (qt p56 false) ≠ eff (qt p56 true) := by decide +kernel
-- T-B A-Y Y~B
def p57 : Parents 1 := ![[],[.inl 2,.inr 0],[],[.inl 0,.inr 0]]
theorem gap57 : ans (qt p57 false) ≠ eff (qt p57 true) := by decide +kernel
-- T-B A-Y A~B
def p58 : Parents 1 := ![[],[.inl 2],[.inr 0],[.inl 0,.inr 0]]
theorem gap58 : ans (qt p58 false) ≠ eff (qt p58 true) := by decide +kernel
-- T-B A-B Y~A
def p59 : Parents 1 := ![[],[.inr 0],[.inr 0],[.inl 0,.inl 2]]
theorem gap59 : ans (qt p59 false) ≠ eff (qt p59 true) := by decide +kernel
-- T-B A-B Y~B
def p60 : Parents 1 := ![[],[.inr 0],[],[.inl 0,.inl 2,.inr 0]]
theorem gap60 : ans (qt p60 false) ≠ eff (qt p60 true) := by decide +kernel
-- T-B B-Y B-A
def p61 : Parents 0 := ![[],[.inl 3],[.inl 3],[.inl 0]]
theorem gap61 : ans (qt p61 false) ≠ eff (qt p61 true) := by decide +kernel
-- T-B B-A Y~B
def p62 : Parents 1 := ![[],[.inr 0],[.inl 3],[.inl 0,.inr 0]]
theorem gap62 : ans (qt p62 false) ≠ eff (qt p62 true) := by decide +kernel
-- T-B T~A Y~B
def p63 : Parents 2 := ![[.inr 0],[.inr 1],[.inr 0],[.inl 0,.inr 1]]
theorem gap63 : ans (qt p63 false) ≠ eff (qt p63 true) := by decide +kernel
-- T-B Y~A Y~B
def p64 : Parents 2 := ![[],[.inr 0,.inr 1],[.inr 0],[.inl 0,.inr 1]]
theorem gap64 : ans (qt p64 false) ≠ eff (qt p64 true) := by decide +kernel
-- T-B Y~A A~B
def p65 : Parents 2 := ![[],[.inr 0],[.inr 0,.inr 1],[.inl 0,.inr 1]]
theorem gap65 : ans (qt p65 false) ≠ eff (qt p65 true) := by decide +kernel
-- T-B Y~B A~B
def p66 : Parents 2 := ![[],[.inr 0],[.inr 1],[.inl 0,.inr 0,.inr 1]]
theorem gap66 : ans (qt p66 false) ≠ eff (qt p66 true) := by decide +kernel
-- Y-A Y-B T~B
def p67 : Parents 1 := ![[.inr 0],[],[.inl 1],[.inl 1,.inr 0]]
theorem gap67 : ans (qt p67 false) ≠ eff (qt p67 true) := by decide +kernel
-- Y-A A-B B-T
def p68 : Parents 0 := ![[.inl 3],[],[.inl 1],[.inl 2]]
theorem gap68 : ans (qt p68 false) ≠ eff (qt p68 true) := by decide +kernel
-- Y-A A-B T~B
def p69 : Parents 1 := ![[.inr 0],[],[.inl 1],[.inl 2,.inr 0]]
theorem gap69 : ans (qt p69 false) ≠ eff (qt p69 true) := by decide +kernel
-- Y-A T~B Y~B
def p70 : Parents 2 := ![[.inr 0],[.inr 1],[.inl 1],[.inr 0,.inr 1]]
theorem gap70 : ans (qt p70 false) ≠ eff (qt p70 true) := by decide +kernel
-- Y-A T~B A~B
def p71 : Parents 2 := ![[.inr 0],[],[.inl 1,.inr 1],[.inr 0,.inr 1]]
theorem gap71 : ans (qt p71 false) ≠ eff (qt p71 true) := by decide +kernel
-- Y-B A-Y T~B
def p72 : Parents 1 := ![[.inr 0],[.inl 2],[],[.inl 1,.inr 0]]
theorem gap72 : ans (qt p72 false) ≠ eff (qt p72 true) := by decide +kernel
-- Y-B A-B T~B
def p73 : Parents 1 := ![[.inr 0],[],[],[.inl 1,.inl 2,.inr 0]]
theorem gap73 : ans (qt p73 false) ≠ eff (qt p73 true) := by decide +kernel
-- Y-B B-A T~A
def p74 : Parents 1 := ![[.inr 0],[],[.inl 3,.inr 0],[.inl 1]]
theorem gap74 : ans (qt p74 false) ≠ eff (qt p74 true) := by decide +kernel
-- Y-B B-A T~B
def p75 : Parents 1 := ![[.inr 0],[],[.inl 3],[.inl 1,.inr 0]]
theorem gap75 : ans (qt p75 false) ≠ eff (qt p75 true) := by decide +kernel
-- Y-B T~A A~B
def p76 : Parents 2 := ![[.inr 0],[],[.inr 0,.inr 1],[.inl 1,.inr 1]]
theorem gap76 : ans (qt p76 false) ≠ eff (qt p76 true) := by decide +kernel
-- Y-B T~B Y~A
def p77 : Parents 2 := ![[.inr 0],[.inr 1],[.inr 1],[.inl 1,.inr 0]]
theorem gap77 : ans (qt p77 false) ≠ eff (qt p77 true) := by decide +kernel
-- Y-B T~B A~B
def p78 : Parents 2 := ![[.inr 0],[],[.inr 1],[.inl 1,.inr 0,.inr 1]]
theorem gap78 : ans (qt p78 false) ≠ eff (qt p78 true) := by decide +kernel
-- A-Y A-B B-T
def p79 : Parents 0 := ![[.inl 3],[.inl 2],[],[.inl 2]]
theorem gap79 : ans (qt p79 false) ≠ eff (qt p79 true) := by decide +kernel
-- A-Y A-B T~B
def p80 : Parents 1 := ![[.inr 0],[.inl 2],[],[.inl 2,.inr 0]]
theorem gap80 : ans (qt p80 false) ≠ eff (qt p80 true) := by decide +kernel
-- A-Y B-T B-A
def p81 : Parents 0 := ![[.inl 3],[.inl 2],[.inl 3],[]]
theorem gap81 : ans (qt p81 false) ≠ eff (qt p81 true) := by decide +kernel
-- A-Y B-T A~B
def p82 : Parents 1 := ![[.inl 3],[.inl 2],[.inr 0],[.inr 0]]
theorem gap82 : ans (qt p82 false) ≠ eff (qt p82 true) := by decide +kernel
-- A-Y B-A T~A
def p83 : Parents 1 := ![[.inr 0],[.inl 2],[.inl 3,.inr 0],[]]
theorem gap83 : ans (qt p83 false) ≠ eff (qt p83 true) := by decide +kernel
-- A-Y B-A T~B
def p84 : Parents 1 := ![[.inr 0],[.inl 2],[.inl 3],[.inr 0]]
theorem gap84 : ans (qt p84 false) ≠ eff (qt p84 true) := by decide +kernel
-- A-Y T~A A~B
def p85 : Parents 2 := ![[.inr 0],[.inl 2],[.inr 0,.inr 1],[.inr 1]]
theorem gap85 : ans (qt p85 false) ≠ eff (qt p85 true) := by decide +kernel
-- A-Y T~B Y~B
def p86 : Parents 2 := ![[.inr 0],[.inl 2,.inr 1],[],[.inr 0,.inr 1]]
theorem gap86 : ans (qt p86 false) ≠ eff (qt p86 true) := by decide +kernel
-- A-Y T~B A~B
def p87 : Parents 2 := ![[.inr 0],[.inl 2],[.inr 1],[.inr 0,.inr 1]]
theorem gap87 : ans (qt p87 false) ≠ eff (qt p87 true) := by decide +kernel
-- A-B B-T Y~A
def p88 : Parents 1 := ![[.inl 3],[.inr 0],[.inr 0],[.inl 2]]
theorem gap88 : ans (qt p88 false) ≠ eff (qt p88 true) := by decide +kernel
-- A-B T~B Y~A
def p89 : Parents 2 := ![[.inr 0],[.inr 1],[.inr 1],[.inl 2,.inr 0]]
theorem gap89 : ans (qt p89 false) ≠ eff (qt p89 true) := by decide +kernel
-- A-B T~B Y~B
def p90 : Parents 2 := ![[.inr 0],[.inr 1],[],[.inl 2,.inr 0,.inr 1]]
theorem gap90 : ans (qt p90 false) ≠ eff (qt p90 true) := by decide +kernel
-- B-Y B-A T~A
def p91 : Parents 1 := ![[.inr 0],[.inl 3],[.inl 3,.inr 0],[]]
theorem gap91 : ans (qt p91 false) ≠ eff (qt p91 true) := by decide +kernel
-- B-Y T~A A~B
def p92 : Parents 2 := ![[.inr 0],[.inl 3],[.inr 0,.inr 1],[.inr 1]]
theorem gap92 : ans (qt p92 false) ≠ eff (qt p92 true) := by decide +kernel
-- B-A T~A Y~B
def p93 : Parents 2 := ![[.inr 0],[.inr 1],[.inl 3,.inr 0],[.inr 1]]
theorem gap93 : ans (qt p93 false) ≠ eff (qt p93 true) := by decide +kernel
-- B-A T~B Y~B
def p94 : Parents 2 := ![[.inr 0],[.inr 1],[.inl 3],[.inr 0,.inr 1]]
theorem gap94 : ans (qt p94 false) ≠ eff (qt p94 true) := by decide +kernel
-- T~A Y~B A~B
def p95 : Parents 3 := ![[.inr 0],[.inr 1],[.inr 0,.inr 2],[.inr 1,.inr 2]]
theorem gap95 : ans (qt p95 false) ≠ eff (qt p95 true) := by decide +kernel
-- T~B Y~A Y~B
def p96 : Parents 3 := ![[.inr 0],[.inr 1,.inr 2],[.inr 1],[.inr 0,.inr 2]]
theorem gap96 : ans (qt p96 false) ≠ eff (qt p96 true) := by decide +kernel
-- T~B Y~A A~B
def p97 : Parents 3 := ![[.inr 0],[.inr 1],[.inr 1,.inr 2],[.inr 0,.inr 2]]
theorem gap97 : ans (qt p97 false) ≠ eff (qt p97 true) := by decide +kernel
-- T~B Y~B A~B
def p98 : Parents 3 := ![[.inr 0],[.inr 1],[.inr 2],[.inr 0,.inr 1,.inr 2]]
theorem gap98 : ans (qt p98 false) ≠ eff (qt p98 true) := by decide +kernel

theorem nil_all {α : Type} (P : α → Prop) :
    (∀ a ∈ ([] : List α), P a) ↔ True := by simp

theorem no0 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e3 : Arrow G r 1 0) : False := by
  refine Wiring.exclude hg hv gap0 ⟨hr, ![], ?_, ?_⟩
  · exact fun j => Fin.elim0 j
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p0, List.forall_mem_cons, nil_all, and_true]
    exact e3

theorem no1 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e12 : Fork G r 0 1) : False := by
  obtain ⟨u12, hu12, l12, r12⟩ := e12
  refine Wiring.exclude hg hv gap1 ⟨hr, ![u12], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu12
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p1, List.forall_mem_cons, nil_all, and_true]
    exact ⟨l12, r12⟩

theorem no2 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e0 : Arrow G r 0 1) (e1 : Arrow G r 0 2) : False := by
  refine Wiring.exclude hg hv gap2 ⟨hr, ![], ?_, ?_⟩
  · exact fun j => Fin.elim0 j
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p2, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨e0, e1⟩

theorem no3 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e0 : Arrow G r 0 1) (e6 : Arrow G r 2 0) : False := by
  refine Wiring.exclude hg hv gap3 ⟨hr, ![], ?_, ?_⟩
  · exact fun j => Fin.elim0 j
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p3, List.forall_mem_cons, nil_all, and_true]
    exact ⟨e6, e0⟩

theorem no4 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e0 : Arrow G r 0 1) (e7 : Arrow G r 2 1) : False := by
  refine Wiring.exclude hg hv gap4 ⟨hr, ![], ?_, ?_⟩
  · exact fun j => Fin.elim0 j
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p4, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨e0, e7⟩

theorem no5 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e0 : Arrow G r 0 1) (e13 : Fork G r 0 2) : False := by
  obtain ⟨u13, hu13, l13, r13⟩ := e13
  refine Wiring.exclude hg hv gap5 ⟨hr, ![u13], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu13
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p5, List.forall_mem_cons, nil_all, and_true]
    exact ⟨l13, e0, r13⟩

theorem no6 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e0 : Arrow G r 0 1) (e15 : Fork G r 1 2) : False := by
  obtain ⟨u15, hu15, l15, r15⟩ := e15
  refine Wiring.exclude hg hv gap6 ⟨hr, ![u15], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu15
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p6, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨⟨e0, l15⟩, r15⟩

theorem no7 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e1 : Arrow G r 0 2) (e4 : Arrow G r 1 2) : False := by
  refine Wiring.exclude hg hv gap7 ⟨hr, ![], ?_, ?_⟩
  · exact fun j => Fin.elim0 j
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p7, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨e1, e4⟩

theorem no8 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e1 : Arrow G r 0 2) (e7 : Arrow G r 2 1) : False := by
  refine Wiring.exclude hg hv gap8 ⟨hr, ![], ?_, ?_⟩
  · exact fun j => Fin.elim0 j
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p8, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨e7, e1⟩

theorem no9 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e1 : Arrow G r 0 2) (e15 : Fork G r 1 2) : False := by
  obtain ⟨u15, hu15, l15, r15⟩ := e15
  refine Wiring.exclude hg hv gap9 ⟨hr, ![u15], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu15
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p9, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨l15, ⟨e1, r15⟩⟩

theorem no10 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e4 : Arrow G r 1 2) (e13 : Fork G r 0 2) : False := by
  obtain ⟨u13, hu13, l13, r13⟩ := e13
  refine Wiring.exclude hg hv gap10 ⟨hr, ![u13], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu13
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p10, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨l13, ⟨e4, r13⟩⟩

theorem no11 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e5 : Arrow G r 1 3) (e9 : Arrow G r 3 0) : False := by
  refine Wiring.exclude hg hv gap11 ⟨hr, ![], ?_, ?_⟩
  · exact fun j => Fin.elim0 j
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p11, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨e9, e5⟩

theorem no12 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e9 : Arrow G r 3 0) (e10 : Arrow G r 3 1) : False := by
  refine Wiring.exclude hg hv gap12 ⟨hr, ![], ?_, ?_⟩
  · exact fun j => Fin.elim0 j
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p12, List.forall_mem_cons, nil_all, and_true]
    exact ⟨e9, e10⟩

theorem no13 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e9 : Arrow G r 3 0) (e16 : Fork G r 1 3) : False := by
  obtain ⟨u16, hu16, l16, r16⟩ := e16
  refine Wiring.exclude hg hv gap13 ⟨hr, ![u16], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu16
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p13, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨e9, l16, r16⟩

theorem no14 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e10 : Arrow G r 3 1) (e14 : Fork G r 0 3) : False := by
  obtain ⟨u14, hu14, l14, r14⟩ := e14
  refine Wiring.exclude hg hv gap14 ⟨hr, ![u14], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu14
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p14, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨l14, e10, r14⟩

theorem no15 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e13 : Fork G r 0 2) (e15 : Fork G r 1 2) : False := by
  obtain ⟨u13, hu13, l13, r13⟩ := e13
  obtain ⟨u15, hu15, l15, r15⟩ := e15
  refine Wiring.exclude hg hv gap15 ⟨hr, ![u13,u15], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact ⟨hu13, hu15⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p15, List.forall_mem_cons, nil_all, and_true]
    exact ⟨l13, l15, ⟨r13, r15⟩⟩

theorem no16 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e0 : Arrow G r 0 1) (e2 : Arrow G r 0 3) (e8 : Arrow G r 2 3) : False := by
  refine Wiring.exclude hg hv gap16 ⟨hr, ![], ?_, ?_⟩
  · exact fun j => Fin.elim0 j
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p16, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨e0, ⟨e2, e8⟩⟩

theorem no17 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e0 : Arrow G r 0 1) (e2 : Arrow G r 0 3) (e17 : Fork G r 2 3) : False := by
  obtain ⟨u17, hu17, l17, r17⟩ := e17
  refine Wiring.exclude hg hv gap17 ⟨hr, ![u17], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu17
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p17, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨e0, l17, ⟨e2, r17⟩⟩

theorem no18 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e0 : Arrow G r 0 1) (e4 : Arrow G r 1 2) (e5 : Arrow G r 1 3) : False := by
  refine Wiring.exclude hg hv gap18 ⟨hr, ![], ?_, ?_⟩
  · exact fun j => Fin.elim0 j
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p18, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨e0, e4, e5⟩

theorem no19 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e0 : Arrow G r 0 1) (e4 : Arrow G r 1 2) (e8 : Arrow G r 2 3) : False := by
  refine Wiring.exclude hg hv gap19 ⟨hr, ![], ?_, ?_⟩
  · exact fun j => Fin.elim0 j
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p19, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨e0, e4, e8⟩

theorem no20 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e0 : Arrow G r 0 1) (e5 : Arrow G r 1 3) (e8 : Arrow G r 2 3) : False := by
  refine Wiring.exclude hg hv gap20 ⟨hr, ![], ?_, ?_⟩
  · exact fun j => Fin.elim0 j
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p20, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨e0, ⟨e5, e8⟩⟩

theorem no21 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e0 : Arrow G r 0 1) (e5 : Arrow G r 1 3) (e11 : Arrow G r 3 2) : False := by
  refine Wiring.exclude hg hv gap21 ⟨hr, ![], ?_, ?_⟩
  · exact fun j => Fin.elim0 j
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p21, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨e0, e11, e5⟩

theorem no22 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e0 : Arrow G r 0 1) (e5 : Arrow G r 1 3) (e17 : Fork G r 2 3) : False := by
  obtain ⟨u17, hu17, l17, r17⟩ := e17
  refine Wiring.exclude hg hv gap22 ⟨hr, ![u17], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu17
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p22, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨e0, l17, ⟨e5, r17⟩⟩

theorem no23 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e0 : Arrow G r 0 1) (e8 : Arrow G r 2 3) (e14 : Fork G r 0 3) : False := by
  obtain ⟨u14, hu14, l14, r14⟩ := e14
  refine Wiring.exclude hg hv gap23 ⟨hr, ![u14], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu14
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p23, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨l14, e0, ⟨e8, r14⟩⟩

theorem no24 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e0 : Arrow G r 0 1) (e8 : Arrow G r 2 3) (e16 : Fork G r 1 3) : False := by
  obtain ⟨u16, hu16, l16, r16⟩ := e16
  refine Wiring.exclude hg hv gap24 ⟨hr, ![u16], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu16
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p24, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨⟨e0, l16⟩, ⟨e8, r16⟩⟩

theorem no25 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e0 : Arrow G r 0 1) (e14 : Fork G r 0 3) (e17 : Fork G r 2 3) : False := by
  obtain ⟨u14, hu14, l14, r14⟩ := e14
  obtain ⟨u17, hu17, l17, r17⟩ := e17
  refine Wiring.exclude hg hv gap25 ⟨hr, ![u14,u17], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact ⟨hu14, hu17⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p25, List.forall_mem_cons, nil_all, and_true]
    exact ⟨l14, e0, l17, ⟨r14, r17⟩⟩

theorem no26 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e0 : Arrow G r 0 1) (e16 : Fork G r 1 3) (e17 : Fork G r 2 3) : False := by
  obtain ⟨u16, hu16, l16, r16⟩ := e16
  obtain ⟨u17, hu17, l17, r17⟩ := e17
  refine Wiring.exclude hg hv gap26 ⟨hr, ![u16,u17], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact ⟨hu16, hu17⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p26, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨⟨e0, l16⟩, l17, ⟨r16, r17⟩⟩

theorem no27 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e1 : Arrow G r 0 2) (e2 : Arrow G r 0 3) (e5 : Arrow G r 1 3) : False := by
  refine Wiring.exclude hg hv gap27 ⟨hr, ![], ?_, ?_⟩
  · exact fun j => Fin.elim0 j
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p27, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨e1, ⟨e2, e5⟩⟩

theorem no28 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e1 : Arrow G r 0 2) (e2 : Arrow G r 0 3) (e16 : Fork G r 1 3) : False := by
  obtain ⟨u16, hu16, l16, r16⟩ := e16
  refine Wiring.exclude hg hv gap28 ⟨hr, ![u16], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu16
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p28, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨l16, e1, ⟨e2, r16⟩⟩

theorem no29 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e1 : Arrow G r 0 2) (e5 : Arrow G r 1 3) (e11 : Arrow G r 3 2) : False := by
  refine Wiring.exclude hg hv gap29 ⟨hr, ![], ?_, ?_⟩
  · exact fun j => Fin.elim0 j
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p29, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨⟨e1, e11⟩, e5⟩

theorem no30 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e1 : Arrow G r 0 2) (e5 : Arrow G r 1 3) (e14 : Fork G r 0 3) : False := by
  obtain ⟨u14, hu14, l14, r14⟩ := e14
  refine Wiring.exclude hg hv gap30 ⟨hr, ![u14], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu14
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p30, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨l14, e1, ⟨e5, r14⟩⟩

theorem no31 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e1 : Arrow G r 0 2) (e5 : Arrow G r 1 3) (e17 : Fork G r 2 3) : False := by
  obtain ⟨u17, hu17, l17, r17⟩ := e17
  refine Wiring.exclude hg hv gap31 ⟨hr, ![u17], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu17
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p31, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨⟨e1, l17⟩, ⟨e5, r17⟩⟩

theorem no32 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e1 : Arrow G r 0 2) (e8 : Arrow G r 2 3) (e10 : Arrow G r 3 1) : False := by
  refine Wiring.exclude hg hv gap32 ⟨hr, ![], ?_, ?_⟩
  · exact fun j => Fin.elim0 j
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p32, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨e10, e1, e8⟩

theorem no33 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e1 : Arrow G r 0 2) (e10 : Arrow G r 3 1) (e11 : Arrow G r 3 2) : False := by
  refine Wiring.exclude hg hv gap33 ⟨hr, ![], ?_, ?_⟩
  · exact fun j => Fin.elim0 j
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p33, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨e10, ⟨e1, e11⟩⟩

theorem no34 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e1 : Arrow G r 0 2) (e10 : Arrow G r 3 1) (e17 : Fork G r 2 3) : False := by
  obtain ⟨u17, hu17, l17, r17⟩ := e17
  refine Wiring.exclude hg hv gap34 ⟨hr, ![u17], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu17
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p34, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨e10, ⟨e1, l17⟩, r17⟩

theorem no35 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e1 : Arrow G r 0 2) (e11 : Arrow G r 3 2) (e16 : Fork G r 1 3) : False := by
  obtain ⟨u16, hu16, l16, r16⟩ := e16
  refine Wiring.exclude hg hv gap35 ⟨hr, ![u16], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu16
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p35, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨l16, ⟨e1, e11⟩, r16⟩

theorem no36 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e1 : Arrow G r 0 2) (e14 : Fork G r 0 3) (e16 : Fork G r 1 3) : False := by
  obtain ⟨u14, hu14, l14, r14⟩ := e14
  obtain ⟨u16, hu16, l16, r16⟩ := e16
  refine Wiring.exclude hg hv gap36 ⟨hr, ![u14,u16], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact ⟨hu14, hu16⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p36, List.forall_mem_cons, nil_all, and_true]
    exact ⟨l14, l16, e1, ⟨r14, r16⟩⟩

theorem no37 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e1 : Arrow G r 0 2) (e16 : Fork G r 1 3) (e17 : Fork G r 2 3) : False := by
  obtain ⟨u16, hu16, l16, r16⟩ := e16
  obtain ⟨u17, hu17, l17, r17⟩ := e17
  refine Wiring.exclude hg hv gap37 ⟨hr, ![u16,u17], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact ⟨hu16, hu17⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p37, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨l16, ⟨e1, l17⟩, ⟨r16, r17⟩⟩

theorem no38 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : Arrow G r 0 3) (e4 : Arrow G r 1 2) (e5 : Arrow G r 1 3) : False := by
  refine Wiring.exclude hg hv gap38 ⟨hr, ![], ?_, ?_⟩
  · exact fun j => Fin.elim0 j
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p38, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨e4, ⟨e2, e5⟩⟩

theorem no39 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : Arrow G r 0 3) (e4 : Arrow G r 1 2) (e6 : Arrow G r 2 0) : False := by
  refine Wiring.exclude hg hv gap39 ⟨hr, ![], ?_, ?_⟩
  · exact fun j => Fin.elim0 j
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p39, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨e6, e4, e2⟩

theorem no40 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : Arrow G r 0 3) (e4 : Arrow G r 1 2) (e8 : Arrow G r 2 3) : False := by
  refine Wiring.exclude hg hv gap40 ⟨hr, ![], ?_, ?_⟩
  · exact fun j => Fin.elim0 j
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p40, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨e4, ⟨e2, e8⟩⟩

theorem no41 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : Arrow G r 0 3) (e4 : Arrow G r 1 2) (e10 : Arrow G r 3 1) : False := by
  refine Wiring.exclude hg hv gap41 ⟨hr, ![], ?_, ?_⟩
  · exact fun j => Fin.elim0 j
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p41, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨e10, e4, e2⟩

theorem no42 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : Arrow G r 0 3) (e4 : Arrow G r 1 2) (e16 : Fork G r 1 3) : False := by
  obtain ⟨u16, hu16, l16, r16⟩ := e16
  refine Wiring.exclude hg hv gap42 ⟨hr, ![u16], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu16
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p42, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨l16, e4, ⟨e2, r16⟩⟩

theorem no43 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : Arrow G r 0 3) (e4 : Arrow G r 1 2) (e17 : Fork G r 2 3) : False := by
  obtain ⟨u17, hu17, l17, r17⟩ := e17
  refine Wiring.exclude hg hv gap43 ⟨hr, ![u17], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu17
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p43, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨⟨e4, l17⟩, ⟨e2, r17⟩⟩

theorem no44 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : Arrow G r 0 3) (e5 : Arrow G r 1 3) (e6 : Arrow G r 2 0) : False := by
  refine Wiring.exclude hg hv gap44 ⟨hr, ![], ?_, ?_⟩
  · exact fun j => Fin.elim0 j
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p44, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨e6, ⟨e2, e5⟩⟩

theorem no45 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : Arrow G r 0 3) (e5 : Arrow G r 1 3) (e7 : Arrow G r 2 1) : False := by
  refine Wiring.exclude hg hv gap45 ⟨hr, ![], ?_, ?_⟩
  · exact fun j => Fin.elim0 j
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p45, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨e7, ⟨e2, e5⟩⟩

theorem no46 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : Arrow G r 0 3) (e5 : Arrow G r 1 3) (e8 : Arrow G r 2 3) : False := by
  refine Wiring.exclude hg hv gap46 ⟨hr, ![], ?_, ?_⟩
  · exact fun j => Fin.elim0 j
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p46, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨e2, e5, e8⟩

theorem no47 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : Arrow G r 0 3) (e5 : Arrow G r 1 3) (e11 : Arrow G r 3 2) : False := by
  refine Wiring.exclude hg hv gap47 ⟨hr, ![], ?_, ?_⟩
  · exact fun j => Fin.elim0 j
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p47, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨e11, ⟨e2, e5⟩⟩

theorem no48 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : Arrow G r 0 3) (e5 : Arrow G r 1 3) (e13 : Fork G r 0 2) : False := by
  obtain ⟨u13, hu13, l13, r13⟩ := e13
  refine Wiring.exclude hg hv gap48 ⟨hr, ![u13], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu13
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p48, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨l13, r13, ⟨e2, e5⟩⟩

theorem no49 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : Arrow G r 0 3) (e5 : Arrow G r 1 3) (e15 : Fork G r 1 2) : False := by
  obtain ⟨u15, hu15, l15, r15⟩ := e15
  refine Wiring.exclude hg hv gap49 ⟨hr, ![u15], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu15
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p49, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨l15, r15, ⟨e2, e5⟩⟩

theorem no50 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : Arrow G r 0 3) (e5 : Arrow G r 1 3) (e17 : Fork G r 2 3) : False := by
  obtain ⟨u17, hu17, l17, r17⟩ := e17
  refine Wiring.exclude hg hv gap50 ⟨hr, ![u17], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu17
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p50, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨l17, ⟨e2, e5, r17⟩⟩

theorem no51 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : Arrow G r 0 3) (e6 : Arrow G r 2 0) (e7 : Arrow G r 2 1) : False := by
  refine Wiring.exclude hg hv gap51 ⟨hr, ![], ?_, ?_⟩
  · exact fun j => Fin.elim0 j
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p51, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨e6, e7, e2⟩

theorem no52 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : Arrow G r 0 3) (e6 : Arrow G r 2 0) (e15 : Fork G r 1 2) : False := by
  obtain ⟨u15, hu15, l15, r15⟩ := e15
  refine Wiring.exclude hg hv gap52 ⟨hr, ![u15], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu15
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p52, List.forall_mem_cons, nil_all, and_true]
    exact ⟨e6, l15, r15, e2⟩

theorem no53 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : Arrow G r 0 3) (e6 : Arrow G r 2 0) (e16 : Fork G r 1 3) : False := by
  obtain ⟨u16, hu16, l16, r16⟩ := e16
  refine Wiring.exclude hg hv gap53 ⟨hr, ![u16], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu16
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p53, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨e6, l16, ⟨e2, r16⟩⟩

theorem no54 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : Arrow G r 0 3) (e7 : Arrow G r 2 1) (e8 : Arrow G r 2 3) : False := by
  refine Wiring.exclude hg hv gap54 ⟨hr, ![], ?_, ?_⟩
  · exact fun j => Fin.elim0 j
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p54, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨e7, ⟨e2, e8⟩⟩

theorem no55 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : Arrow G r 0 3) (e7 : Arrow G r 2 1) (e11 : Arrow G r 3 2) : False := by
  refine Wiring.exclude hg hv gap55 ⟨hr, ![], ?_, ?_⟩
  · exact fun j => Fin.elim0 j
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p55, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨e7, e11, e2⟩

theorem no56 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : Arrow G r 0 3) (e7 : Arrow G r 2 1) (e13 : Fork G r 0 2) : False := by
  obtain ⟨u13, hu13, l13, r13⟩ := e13
  refine Wiring.exclude hg hv gap56 ⟨hr, ![u13], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu13
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p56, List.forall_mem_cons, nil_all, and_true]
    exact ⟨l13, e7, r13, e2⟩

theorem no57 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : Arrow G r 0 3) (e7 : Arrow G r 2 1) (e16 : Fork G r 1 3) : False := by
  obtain ⟨u16, hu16, l16, r16⟩ := e16
  refine Wiring.exclude hg hv gap57 ⟨hr, ![u16], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu16
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p57, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨⟨e7, l16⟩, ⟨e2, r16⟩⟩

theorem no58 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : Arrow G r 0 3) (e7 : Arrow G r 2 1) (e17 : Fork G r 2 3) : False := by
  obtain ⟨u17, hu17, l17, r17⟩ := e17
  refine Wiring.exclude hg hv gap58 ⟨hr, ![u17], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu17
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p58, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨e7, l17, ⟨e2, r17⟩⟩

theorem no59 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : Arrow G r 0 3) (e8 : Arrow G r 2 3) (e15 : Fork G r 1 2) : False := by
  obtain ⟨u15, hu15, l15, r15⟩ := e15
  refine Wiring.exclude hg hv gap59 ⟨hr, ![u15], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu15
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p59, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨l15, r15, ⟨e2, e8⟩⟩

theorem no60 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : Arrow G r 0 3) (e8 : Arrow G r 2 3) (e16 : Fork G r 1 3) : False := by
  obtain ⟨u16, hu16, l16, r16⟩ := e16
  refine Wiring.exclude hg hv gap60 ⟨hr, ![u16], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu16
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p60, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨l16, ⟨e2, e8, r16⟩⟩

theorem no61 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : Arrow G r 0 3) (e10 : Arrow G r 3 1) (e11 : Arrow G r 3 2) : False := by
  refine Wiring.exclude hg hv gap61 ⟨hr, ![], ?_, ?_⟩
  · exact fun j => Fin.elim0 j
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p61, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨e10, e11, e2⟩

theorem no62 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : Arrow G r 0 3) (e11 : Arrow G r 3 2) (e16 : Fork G r 1 3) : False := by
  obtain ⟨u16, hu16, l16, r16⟩ := e16
  refine Wiring.exclude hg hv gap62 ⟨hr, ![u16], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu16
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p62, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨l16, e11, ⟨e2, r16⟩⟩

theorem no63 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : Arrow G r 0 3) (e13 : Fork G r 0 2) (e16 : Fork G r 1 3) : False := by
  obtain ⟨u13, hu13, l13, r13⟩ := e13
  obtain ⟨u16, hu16, l16, r16⟩ := e16
  refine Wiring.exclude hg hv gap63 ⟨hr, ![u13,u16], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact ⟨hu13, hu16⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p63, List.forall_mem_cons, nil_all, and_true]
    exact ⟨l13, l16, r13, ⟨e2, r16⟩⟩

theorem no64 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : Arrow G r 0 3) (e15 : Fork G r 1 2) (e16 : Fork G r 1 3) : False := by
  obtain ⟨u15, hu15, l15, r15⟩ := e15
  obtain ⟨u16, hu16, l16, r16⟩ := e16
  refine Wiring.exclude hg hv gap64 ⟨hr, ![u15,u16], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact ⟨hu15, hu16⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p64, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨⟨l15, l16⟩, r15, ⟨e2, r16⟩⟩

theorem no65 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : Arrow G r 0 3) (e15 : Fork G r 1 2) (e17 : Fork G r 2 3) : False := by
  obtain ⟨u15, hu15, l15, r15⟩ := e15
  obtain ⟨u17, hu17, l17, r17⟩ := e17
  refine Wiring.exclude hg hv gap65 ⟨hr, ![u15,u17], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact ⟨hu15, hu17⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p65, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨l15, ⟨r15, l17⟩, ⟨e2, r17⟩⟩

theorem no66 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : Arrow G r 0 3) (e16 : Fork G r 1 3) (e17 : Fork G r 2 3) : False := by
  obtain ⟨u16, hu16, l16, r16⟩ := e16
  obtain ⟨u17, hu17, l17, r17⟩ := e17
  refine Wiring.exclude hg hv gap66 ⟨hr, ![u16,u17], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact ⟨hu16, hu17⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p66, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨l16, l17, ⟨e2, r16, r17⟩⟩

theorem no67 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e4 : Arrow G r 1 2) (e5 : Arrow G r 1 3) (e14 : Fork G r 0 3) : False := by
  obtain ⟨u14, hu14, l14, r14⟩ := e14
  refine Wiring.exclude hg hv gap67 ⟨hr, ![u14], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu14
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p67, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨l14, e4, ⟨e5, r14⟩⟩

theorem no68 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e4 : Arrow G r 1 2) (e8 : Arrow G r 2 3) (e9 : Arrow G r 3 0) : False := by
  refine Wiring.exclude hg hv gap68 ⟨hr, ![], ?_, ?_⟩
  · exact fun j => Fin.elim0 j
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p68, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨e9, e4, e8⟩

theorem no69 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e4 : Arrow G r 1 2) (e8 : Arrow G r 2 3) (e14 : Fork G r 0 3) : False := by
  obtain ⟨u14, hu14, l14, r14⟩ := e14
  refine Wiring.exclude hg hv gap69 ⟨hr, ![u14], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu14
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p69, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨l14, e4, ⟨e8, r14⟩⟩

theorem no70 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e4 : Arrow G r 1 2) (e14 : Fork G r 0 3) (e16 : Fork G r 1 3) : False := by
  obtain ⟨u14, hu14, l14, r14⟩ := e14
  obtain ⟨u16, hu16, l16, r16⟩ := e16
  refine Wiring.exclude hg hv gap70 ⟨hr, ![u14,u16], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact ⟨hu14, hu16⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p70, List.forall_mem_cons, nil_all, and_true]
    exact ⟨l14, l16, e4, ⟨r14, r16⟩⟩

theorem no71 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e4 : Arrow G r 1 2) (e14 : Fork G r 0 3) (e17 : Fork G r 2 3) : False := by
  obtain ⟨u14, hu14, l14, r14⟩ := e14
  obtain ⟨u17, hu17, l17, r17⟩ := e17
  refine Wiring.exclude hg hv gap71 ⟨hr, ![u14,u17], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact ⟨hu14, hu17⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p71, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨l14, ⟨e4, l17⟩, ⟨r14, r17⟩⟩

theorem no72 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e5 : Arrow G r 1 3) (e7 : Arrow G r 2 1) (e14 : Fork G r 0 3) : False := by
  obtain ⟨u14, hu14, l14, r14⟩ := e14
  refine Wiring.exclude hg hv gap72 ⟨hr, ![u14], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu14
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p72, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨l14, e7, ⟨e5, r14⟩⟩

theorem no73 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e5 : Arrow G r 1 3) (e8 : Arrow G r 2 3) (e14 : Fork G r 0 3) : False := by
  obtain ⟨u14, hu14, l14, r14⟩ := e14
  refine Wiring.exclude hg hv gap73 ⟨hr, ![u14], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu14
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p73, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨l14, ⟨e5, e8, r14⟩⟩

theorem no74 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e5 : Arrow G r 1 3) (e11 : Arrow G r 3 2) (e13 : Fork G r 0 2) : False := by
  obtain ⟨u13, hu13, l13, r13⟩ := e13
  refine Wiring.exclude hg hv gap74 ⟨hr, ![u13], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu13
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p74, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨l13, ⟨e11, r13⟩, e5⟩

theorem no75 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e5 : Arrow G r 1 3) (e11 : Arrow G r 3 2) (e14 : Fork G r 0 3) : False := by
  obtain ⟨u14, hu14, l14, r14⟩ := e14
  refine Wiring.exclude hg hv gap75 ⟨hr, ![u14], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu14
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p75, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨l14, e11, ⟨e5, r14⟩⟩

theorem no76 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e5 : Arrow G r 1 3) (e13 : Fork G r 0 2) (e17 : Fork G r 2 3) : False := by
  obtain ⟨u13, hu13, l13, r13⟩ := e13
  obtain ⟨u17, hu17, l17, r17⟩ := e17
  refine Wiring.exclude hg hv gap76 ⟨hr, ![u13,u17], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact ⟨hu13, hu17⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p76, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨l13, ⟨r13, l17⟩, ⟨e5, r17⟩⟩

theorem no77 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e5 : Arrow G r 1 3) (e14 : Fork G r 0 3) (e15 : Fork G r 1 2) : False := by
  obtain ⟨u14, hu14, l14, r14⟩ := e14
  obtain ⟨u15, hu15, l15, r15⟩ := e15
  refine Wiring.exclude hg hv gap77 ⟨hr, ![u14,u15], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact ⟨hu14, hu15⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p77, List.forall_mem_cons, nil_all, and_true]
    exact ⟨l14, l15, r15, ⟨e5, r14⟩⟩

theorem no78 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e5 : Arrow G r 1 3) (e14 : Fork G r 0 3) (e17 : Fork G r 2 3) : False := by
  obtain ⟨u14, hu14, l14, r14⟩ := e14
  obtain ⟨u17, hu17, l17, r17⟩ := e17
  refine Wiring.exclude hg hv gap78 ⟨hr, ![u14,u17], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact ⟨hu14, hu17⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p78, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨l14, l17, ⟨e5, r14, r17⟩⟩

theorem no79 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e7 : Arrow G r 2 1) (e8 : Arrow G r 2 3) (e9 : Arrow G r 3 0) : False := by
  refine Wiring.exclude hg hv gap79 ⟨hr, ![], ?_, ?_⟩
  · exact fun j => Fin.elim0 j
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p79, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨e9, e7, e8⟩

theorem no80 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e7 : Arrow G r 2 1) (e8 : Arrow G r 2 3) (e14 : Fork G r 0 3) : False := by
  obtain ⟨u14, hu14, l14, r14⟩ := e14
  refine Wiring.exclude hg hv gap80 ⟨hr, ![u14], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu14
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p80, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨l14, e7, ⟨e8, r14⟩⟩

theorem no81 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e7 : Arrow G r 2 1) (e9 : Arrow G r 3 0) (e11 : Arrow G r 3 2) : False := by
  refine Wiring.exclude hg hv gap81 ⟨hr, ![], ?_, ?_⟩
  · exact fun j => Fin.elim0 j
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p81, List.forall_mem_cons, nil_all, and_true]
    exact ⟨e9, e7, e11⟩

theorem no82 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e7 : Arrow G r 2 1) (e9 : Arrow G r 3 0) (e17 : Fork G r 2 3) : False := by
  obtain ⟨u17, hu17, l17, r17⟩ := e17
  refine Wiring.exclude hg hv gap82 ⟨hr, ![u17], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu17
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p82, List.forall_mem_cons, nil_all, and_true]
    exact ⟨e9, e7, l17, r17⟩

theorem no83 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e7 : Arrow G r 2 1) (e11 : Arrow G r 3 2) (e13 : Fork G r 0 2) : False := by
  obtain ⟨u13, hu13, l13, r13⟩ := e13
  refine Wiring.exclude hg hv gap83 ⟨hr, ![u13], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu13
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p83, List.forall_mem_cons, nil_all, and_true]
    exact ⟨l13, e7, ⟨e11, r13⟩⟩

theorem no84 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e7 : Arrow G r 2 1) (e11 : Arrow G r 3 2) (e14 : Fork G r 0 3) : False := by
  obtain ⟨u14, hu14, l14, r14⟩ := e14
  refine Wiring.exclude hg hv gap84 ⟨hr, ![u14], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu14
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p84, List.forall_mem_cons, nil_all, and_true]
    exact ⟨l14, e7, e11, r14⟩

theorem no85 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e7 : Arrow G r 2 1) (e13 : Fork G r 0 2) (e17 : Fork G r 2 3) : False := by
  obtain ⟨u13, hu13, l13, r13⟩ := e13
  obtain ⟨u17, hu17, l17, r17⟩ := e17
  refine Wiring.exclude hg hv gap85 ⟨hr, ![u13,u17], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact ⟨hu13, hu17⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p85, List.forall_mem_cons, nil_all, and_true]
    exact ⟨l13, e7, ⟨r13, l17⟩, r17⟩

theorem no86 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e7 : Arrow G r 2 1) (e14 : Fork G r 0 3) (e16 : Fork G r 1 3) : False := by
  obtain ⟨u14, hu14, l14, r14⟩ := e14
  obtain ⟨u16, hu16, l16, r16⟩ := e16
  refine Wiring.exclude hg hv gap86 ⟨hr, ![u14,u16], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact ⟨hu14, hu16⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p86, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨l14, ⟨e7, l16⟩, ⟨r14, r16⟩⟩

theorem no87 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e7 : Arrow G r 2 1) (e14 : Fork G r 0 3) (e17 : Fork G r 2 3) : False := by
  obtain ⟨u14, hu14, l14, r14⟩ := e14
  obtain ⟨u17, hu17, l17, r17⟩ := e17
  refine Wiring.exclude hg hv gap87 ⟨hr, ![u14,u17], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact ⟨hu14, hu17⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p87, List.forall_mem_cons, nil_all, and_true]
    exact ⟨l14, e7, l17, ⟨r14, r17⟩⟩

theorem no88 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e8 : Arrow G r 2 3) (e9 : Arrow G r 3 0) (e15 : Fork G r 1 2) : False := by
  obtain ⟨u15, hu15, l15, r15⟩ := e15
  refine Wiring.exclude hg hv gap88 ⟨hr, ![u15], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu15
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p88, List.forall_mem_cons, nil_all, and_true]
    exact ⟨e9, l15, r15, e8⟩

theorem no89 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e8 : Arrow G r 2 3) (e14 : Fork G r 0 3) (e15 : Fork G r 1 2) : False := by
  obtain ⟨u14, hu14, l14, r14⟩ := e14
  obtain ⟨u15, hu15, l15, r15⟩ := e15
  refine Wiring.exclude hg hv gap89 ⟨hr, ![u14,u15], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact ⟨hu14, hu15⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p89, List.forall_mem_cons, nil_all, and_true]
    exact ⟨l14, l15, r15, ⟨e8, r14⟩⟩

theorem no90 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e8 : Arrow G r 2 3) (e14 : Fork G r 0 3) (e16 : Fork G r 1 3) : False := by
  obtain ⟨u14, hu14, l14, r14⟩ := e14
  obtain ⟨u16, hu16, l16, r16⟩ := e16
  refine Wiring.exclude hg hv gap90 ⟨hr, ![u14,u16], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact ⟨hu14, hu16⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p90, List.forall_mem_cons, nil_all, and_true, true_and]
    exact ⟨l14, l16, ⟨e8, r14, r16⟩⟩

theorem no91 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e10 : Arrow G r 3 1) (e11 : Arrow G r 3 2) (e13 : Fork G r 0 2) : False := by
  obtain ⟨u13, hu13, l13, r13⟩ := e13
  refine Wiring.exclude hg hv gap91 ⟨hr, ![u13], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact hu13
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p91, List.forall_mem_cons, nil_all, and_true]
    exact ⟨l13, e10, ⟨e11, r13⟩⟩

theorem no92 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e10 : Arrow G r 3 1) (e13 : Fork G r 0 2) (e17 : Fork G r 2 3) : False := by
  obtain ⟨u13, hu13, l13, r13⟩ := e13
  obtain ⟨u17, hu17, l17, r17⟩ := e17
  refine Wiring.exclude hg hv gap92 ⟨hr, ![u13,u17], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact ⟨hu13, hu17⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p92, List.forall_mem_cons, nil_all, and_true]
    exact ⟨l13, e10, ⟨r13, l17⟩, r17⟩

theorem no93 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e11 : Arrow G r 3 2) (e13 : Fork G r 0 2) (e16 : Fork G r 1 3) : False := by
  obtain ⟨u13, hu13, l13, r13⟩ := e13
  obtain ⟨u16, hu16, l16, r16⟩ := e16
  refine Wiring.exclude hg hv gap93 ⟨hr, ![u13,u16], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact ⟨hu13, hu16⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p93, List.forall_mem_cons, nil_all, and_true]
    exact ⟨l13, l16, ⟨e11, r13⟩, r16⟩

theorem no94 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e11 : Arrow G r 3 2) (e14 : Fork G r 0 3) (e16 : Fork G r 1 3) : False := by
  obtain ⟨u14, hu14, l14, r14⟩ := e14
  obtain ⟨u16, hu16, l16, r16⟩ := e16
  refine Wiring.exclude hg hv gap94 ⟨hr, ![u14,u16], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact ⟨hu14, hu16⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p94, List.forall_mem_cons, nil_all, and_true]
    exact ⟨l14, l16, e11, ⟨r14, r16⟩⟩

theorem no95 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e13 : Fork G r 0 2) (e16 : Fork G r 1 3) (e17 : Fork G r 2 3) : False := by
  obtain ⟨u13, hu13, l13, r13⟩ := e13
  obtain ⟨u16, hu16, l16, r16⟩ := e16
  obtain ⟨u17, hu17, l17, r17⟩ := e17
  refine Wiring.exclude hg hv gap95 ⟨hr, ![u13,u16,u17], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact ⟨hu13, hu16, hu17⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p95, List.forall_mem_cons, nil_all, and_true]
    exact ⟨l13, l16, ⟨r13, l17⟩, ⟨r16, r17⟩⟩

theorem no96 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e14 : Fork G r 0 3) (e15 : Fork G r 1 2) (e16 : Fork G r 1 3) : False := by
  obtain ⟨u14, hu14, l14, r14⟩ := e14
  obtain ⟨u15, hu15, l15, r15⟩ := e15
  obtain ⟨u16, hu16, l16, r16⟩ := e16
  refine Wiring.exclude hg hv gap96 ⟨hr, ![u14,u15,u16], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact ⟨hu14, hu15, hu16⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p96, List.forall_mem_cons, nil_all, and_true]
    exact ⟨l14, ⟨l15, l16⟩, r15, ⟨r14, r16⟩⟩

theorem no97 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e14 : Fork G r 0 3) (e15 : Fork G r 1 2) (e17 : Fork G r 2 3) : False := by
  obtain ⟨u14, hu14, l14, r14⟩ := e14
  obtain ⟨u15, hu15, l15, r15⟩ := e15
  obtain ⟨u17, hu17, l17, r17⟩ := e17
  refine Wiring.exclude hg hv gap97 ⟨hr, ![u14,u15,u17], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact ⟨hu14, hu15, hu17⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p97, List.forall_mem_cons, nil_all, and_true]
    exact ⟨l14, l15, ⟨r15, l17⟩, ⟨r14, r17⟩⟩

theorem no98 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e14 : Fork G r 0 3) (e16 : Fork G r 1 3) (e17 : Fork G r 2 3) : False := by
  obtain ⟨u14, hu14, l14, r14⟩ := e14
  obtain ⟨u16, hu16, l16, r16⟩ := e16
  obtain ⟨u17, hu17, l17, r17⟩ := e17
  refine Wiring.exclude hg hv gap98 ⟨hr, ![u14,u16,u17], ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero, and_true]
    exact ⟨hu14, hu16, hu17⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.forall_fin_zero,
      p98, List.forall_mem_cons, nil_all, and_true]
    exact ⟨l14, l16, l17, ⟨r14, r16, r17⟩⟩


-- Coloring certificates for moral separation. The colors only need to
-- propagate backwards along edges whose parent is outside the separator.
section
variable {H : Graph (Fin n)} {Z : Finset (Fin n)} {L : Fin n → ℕ → Prop}

def Closed (H : Graph (Fin n)) (Z : Finset (Fin n)) (L : Fin n → ℕ → Prop) :=
  ∀ i j, i ∈ H j → i ∉ Z → ∀ d, L j d → L i d

theorem anc_ind {P : Fin n → Prop} {S : Finset (Fin n)}
    (start : ∀ i ∈ S, P i) (step : ∀ i j, i ∈ H j → P j → P i) :
    ∀ i ∈ ancestors H S, P i := by
  unfold ancestors
  generalize Fintype.card (Fin n) = m
  induction m with
  | zero => exact start
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact ih _ h
    simp only [mem_filter, mem_univ, true_and] at h
    obtain ⟨j,hj,e⟩ := h
    exact step i j e (ih _ hj)

theorem dir_color {x y : Fin n} {a b : ℕ}
    (closed : Closed H Z L) (unique : ∀ i c d, L i c → L i d → c = d)
    (covered : ∀ i ∈ Z, ∃ d, L i d)
    (hx : L x a) (hy : L y b) (hne : a ≠ b) :
    DSepDir H {x} {y} Z := by
  let S := ({x} ∪ {y} ∪ Z : Finset (Fin n))
  let A := ancestors H S
  have allA : ∀ i ∈ A, ∃ d, L i d := by
    apply anc_ind
    · intro i hi
      rcases mem_union.mp hi with h|h
      · rcases mem_union.mp h with h|h
        · rw [mem_singleton.mp h]; exact ⟨_,hx⟩
        · rw [mem_singleton.mp h]; exact ⟨_,hy⟩
      · exact covered _ h
    · rintro i j e ⟨d,hd⟩
      by_cases hi : i ∈ Z
      · exact covered _ hi
      · exact ⟨d, closed _ _ e hi _ hd⟩
  have nextL : ∀ i j, i ∉ Z → j ∉ Z → moralAdj H A i j → L i a → L j a := by
    rintro i j hi hj ⟨_,hjA,h|h|⟨k,hk,ik,jk⟩⟩ li
    · exact closed _ _ h hj _ li
    · obtain ⟨d,hd⟩ := allA _ hjA
      rw [unique i a d li (closed _ _ h hi _ hd)]
      exact hd
    · obtain ⟨d,hd⟩ := allA _ hk
      rw [unique i a d li (closed _ _ ik hi _ hd)]
      exact closed _ _ jk hj _ hd
  have inv (m : ℕ) : ∀ j ∈ (addNeighbours H A Z)^[m] ({x} \ Z), j ∉ Z ∧ L j a := by
    induction m with
    | zero =>
      intro j hj
      obtain ⟨e,h⟩ := mem_sdiff.mp hj
      exact ⟨h, (mem_singleton.mp e).symm ▸ hx⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with h|h
      · exact ih _ h
      simp only [mem_filter, mem_univ, true_and] at h
      obtain ⟨hjz,i,hi,ha⟩ := h
      exact ⟨hjz,nextL i j (ih i hi).1 hjz ha (ih i hi).2⟩
  apply disjoint_left.mpr
  intro i hi hi'
  have h := (inv (Fintype.card (Fin n)) _ hi).2
  rw [mem_singleton.mp (mem_sdiff.mp hi').1] at h
  exact hne (unique _ _ _ h hy)

end

-- Zero leaves a role uncolored. A non-role vertex inherits every
-- nonzero color it feeds. CommonCut prevents two distinct colors
-- at a single vertex, and DirectedCut gives closure under parents.
def Tag (G : Graph (Fin n)) (r : R → Fin n) (c : R → ℕ) (i : Fin n) (d : ℕ) :=
  ∃ a, c a = d ∧ d ≠ 0 ∧ (i = r a ∨ Hidden r i ∧ Feed G r i (r a))

def DirectedCut (G : Graph (Fin n)) (r : R → Fin n) (c : R → ℕ) (U Z : Finset R) :=
  ∀ i j, i ∉ U → i ∉ Z → c j ≠ 0 → c i ≠ c j → ¬ Arrow G r i j

def CommonCut (G : Graph (Fin n)) (r : R → Fin n) (c : R → ℕ) :=
  ∀ i j, c i ≠ 0 → c j ≠ 0 → c i ≠ c j → ¬ Fork G r i j

variable {c : R → ℕ} {U Z : Finset R}

theorem tag_role (hr : Function.Injective r) {a : R} {d : ℕ}
    (h : Tag G r c (r a) d) : c a = d := by
  obtain ⟨b,e,_,hb|hb⟩ := h
  · rw [hr hb, e]
  · exact (hb.1 a rfl).elim

theorem role_tag {a : R} (ha : c a ≠ 0) : Tag G r c (r a) (c a) :=
  ⟨a,rfl,ha,.inl rfl⟩

theorem tag_closed (hd : DirectedCut G r c U Z) :
    Closed (under G (U.image r)) (Z.image r) (Tag G r c) := by
  rintro i j e hi d ⟨b,hb,hne,e'⟩
  obtain ⟨e,hu⟩ := mem_sdiff.mp e
  have path : Feed G r i (r b) := by
    rcases e' with rfl|⟨hj,h⟩
    · exact .edge e
    · exact h.prepend hj e
  by_cases hh : Hidden r i
  · exact ⟨b, hb, hne, .inr ⟨hh,path⟩⟩
  unfold Hidden at hh
  push Not at hh
  obtain ⟨a,rfl⟩ := hh
  subst d
  have h : c a = c b := by
    by_contra ne
    exact hd a b (fun h => hu (mem_image_of_mem r h))
      (fun h => hi (mem_image_of_mem r h)) hne ne path
  exact ⟨a,h,hne,.inl rfl⟩

theorem cut_anc (hr : Function.Injective r) (c : R → ℕ) (y : R)
    (ht : c 0 = 0) (hy : c y ≠ 0) (hd : DirectedCut G r c ∅ ∅) :
    r 0 ∉ ancestors G {r y} := by
  have h := tag_closed hd
  rw [image_empty, under_empty] at h
  intro ha
  have h' : Tag G r c (r 0) (c y) :=
    anc_ind (P := fun i => Tag G r c i (c y))
      (fun i hi => by rw [mem_singleton.mp hi]; exact role_tag hy)
      (fun i j e => h i j e (notMem_empty i) _) _ ha
  exact hy ((tag_role hr h').symm.trans ht)

theorem cut_sep (hr : Function.Injective r) (c : R → ℕ) (U Z : Finset R) (x y : R)
    (hx : c x ≠ 0) (hy : c y ≠ 0) (hne : c x ≠ c y)
    (hz : ∀ i ∈ Z, c i ≠ 0)
    (hd : DirectedCut G r c U Z) (hf : CommonCut G r c) :
    DSep (under G (U.image r)) {r x} {r y} (Z.image r) := by
  have uniq : ∀ i d e, Tag G r c i d → Tag G r c i e → d = e := by
    intro i d e a b
    by_cases hh : Hidden r i
    · obtain ⟨j,rfl,ne,hj⟩ := a
      obtain ⟨k,rfl,ne',hk⟩ := b
      by_contra h
      exact hf j k ne ne' h ⟨i,hh,(hj.resolve_left (hh j)).2,(hk.resolve_left (hh k)).2⟩
    unfold Hidden at hh
    push Not at hh
    obtain ⟨j,rfl⟩ := hh
    exact (tag_role hr a).symm.trans (tag_role hr b)
  have cover : ∀ i ∈ Z.image r, ∃ d, Tag G r c i d := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact ⟨_,role_tag (hz j hj)⟩
  exact ⟨dir_color (tag_closed hd) uniq cover (role_tag hx) (role_tag hy) hne,
    dir_color (tag_closed hd) uniq cover (role_tag hy) (role_tag hx) hne.symm⟩

theorem no_rev {a b : R} (h : ¬Fork G r a b) : ¬Fork G r b a := fun e => h e.symm

-- Individual color certificates for the separation and ancestry atoms.
theorem cut0 (hr : Function.Injective r)
    (n0 : ¬ Arrow G r 0 1) (n1 : ¬ Arrow G r 0 2) (n2 : ¬ Arrow G r 0 3)
    (n4 : ¬ Arrow G r 1 2) (n7 : ¬ Arrow G r 2 1) (n8 : ¬ Arrow G r 2 3)
    (n15 : ¬ Fork G r 1 2) (n17 : ¬ Fork G r 2 3) :
    DSep G {r 2} {r 1} {r 3} := by
  have h := cut_sep (G := G) hr ![0,2,1,2] ∅ {3} 2 1
    (by decide) (by decide) (by decide) (by decide)
  simp only [image_empty, under_empty, image_singleton] at h
  apply h
  · simp [DirectedCut, Fin.forall_fin_succ, n0, n1, n2, n4, n7, n8]
  · simp [CommonCut, Fin.forall_fin_succ, n15, no_rev n15, n17, no_rev n17]

theorem cut1 (hr : Function.Injective r)
    (n0 : ¬ Arrow G r 0 1) (n3 : ¬ Arrow G r 1 0) (n4 : ¬ Arrow G r 1 2)
    (n5 : ¬ Arrow G r 1 3) (n7 : ¬ Arrow G r 2 1) (n12 : ¬ Fork G r 0 1)
    (n15 : ¬ Fork G r 1 2) (n16 : ¬ Fork G r 1 3) :
    DSep G {r 2} {r 1} {r 3} := by
  have h := cut_sep (G := G) hr ![1,2,1,1] ∅ {3} 2 1
    (by decide) (by decide) (by decide) (by decide)
  simp only [image_empty, under_empty, image_singleton] at h
  apply h
  · simp [DirectedCut, Fin.forall_fin_succ, n0, n3, n4, n5, n7]
  · simp [CommonCut, Fin.forall_fin_succ, n12, no_rev n12, n15, no_rev n15, n16, no_rev n16]

theorem cut2 (hr : Function.Injective r)
    (n0 : ¬ Arrow G r 0 1) (n2 : ¬ Arrow G r 0 3) (n3 : ¬ Arrow G r 1 0)
    (n4 : ¬ Arrow G r 1 2) (n7 : ¬ Arrow G r 2 1) (n8 : ¬ Arrow G r 2 3)
    (n12 : ¬ Fork G r 0 1) (n14 : ¬ Fork G r 0 3) (n15 : ¬ Fork G r 1 2)
    (n17 : ¬ Fork G r 2 3) :
    DSep G {r 2} {r 1} {r 3} := by
  have h := cut_sep (G := G) hr ![1,2,1,2] ∅ {3} 2 1
    (by decide) (by decide) (by decide) (by decide)
  simp only [image_empty, under_empty, image_singleton] at h
  apply h
  · simp [DirectedCut, Fin.forall_fin_succ, n0, n2, n3, n4, n7, n8]
  · simp [CommonCut, Fin.forall_fin_succ, n12, no_rev n12, n14, no_rev n14, n15, no_rev n15, n17, no_rev n17]

theorem cut3 (hr : Function.Injective r)
    (n1 : ¬ Arrow G r 0 2) (n2 : ¬ Arrow G r 0 3) (n4 : ¬ Arrow G r 1 2)
    (n5 : ¬ Arrow G r 1 3) (n6 : ¬ Arrow G r 2 0) (n7 : ¬ Arrow G r 2 1)
    (n13 : ¬ Fork G r 0 2) (n14 : ¬ Fork G r 0 3) (n15 : ¬ Fork G r 1 2)
    (n16 : ¬ Fork G r 1 3) :
    DSep G {r 2} {r 1} {r 3} := by
  have h := cut_sep (G := G) hr ![2,2,1,1] ∅ {3} 2 1
    (by decide) (by decide) (by decide) (by decide)
  simp only [image_empty, under_empty, image_singleton] at h
  apply h
  · simp [DirectedCut, Fin.forall_fin_succ, n1, n2, n4, n5, n6, n7]
  · simp [CommonCut, Fin.forall_fin_succ, n13, no_rev n13, n14, no_rev n14, n15, no_rev n15, n16, no_rev n16]

theorem cut4 (hr : Function.Injective r)
    (n1 : ¬ Arrow G r 0 2) (n4 : ¬ Arrow G r 1 2) (n6 : ¬ Arrow G r 2 0)
    (n7 : ¬ Arrow G r 2 1) (n8 : ¬ Arrow G r 2 3) (n13 : ¬ Fork G r 0 2)
    (n15 : ¬ Fork G r 1 2) (n17 : ¬ Fork G r 2 3) :
    DSep G {r 2} {r 1} {r 3} := by
  have h := cut_sep (G := G) hr ![2,2,1,2] ∅ {3} 2 1
    (by decide) (by decide) (by decide) (by decide)
  simp only [image_empty, under_empty, image_singleton] at h
  apply h
  · simp [DirectedCut, Fin.forall_fin_succ, n1, n4, n6, n7, n8]
  · simp [CommonCut, Fin.forall_fin_succ, n13, no_rev n13, n15, no_rev n15, n17, no_rev n17]

theorem cut5 (hr : Function.Injective r)
    (n1 : ¬ Arrow G r 0 2) (n4 : ¬ Arrow G r 1 2) (n11 : ¬ Arrow G r 3 2) :
    r 0 ∉ ancestors G {r 2} := by
  apply cut_anc hr ![0,0,1,0] 2 (by decide) (by decide)
  · simp [DirectedCut, Fin.forall_fin_succ, n1, n4, n11]

theorem cut6 (hr : Function.Injective r)
    (n1 : ¬ Arrow G r 0 2) (n2 : ¬ Arrow G r 0 3) (n4 : ¬ Arrow G r 1 2)
    (n5 : ¬ Arrow G r 1 3) :
    r 0 ∉ ancestors G {r 2} := by
  apply cut_anc hr ![0,0,1,1] 2 (by decide) (by decide)
  · simp [DirectedCut, Fin.forall_fin_succ, n1, n2, n4, n5]

theorem cut7 (hr : Function.Injective r)
    (n3 : ¬ Arrow G r 1 0) (n4 : ¬ Arrow G r 1 2) (n9 : ¬ Arrow G r 3 0)
    (n10 : ¬ Arrow G r 3 1) (n11 : ¬ Arrow G r 3 2) (n12 : ¬ Fork G r 0 1)
    (n15 : ¬ Fork G r 1 2) :
    DSep (under G {r 0}) {r 0} {r 1} {r 2} := by
  have h := cut_sep (G := G) hr ![1,2,1,0] {0} {2} 0 1
    (by decide) (by decide) (by decide) (by decide)
  simp only [image_singleton] at h
  apply h
  · simp [DirectedCut, Fin.forall_fin_succ, n3, n4, n9, n10, n11]
  · simp [CommonCut, Fin.forall_fin_succ, n12, no_rev n12, n15, no_rev n15]

theorem cut8 (hr : Function.Injective r)
    (n3 : ¬ Arrow G r 1 0) (n4 : ¬ Arrow G r 1 2) (n5 : ¬ Arrow G r 1 3)
    (n10 : ¬ Arrow G r 3 1) (n12 : ¬ Fork G r 0 1) (n15 : ¬ Fork G r 1 2)
    (n16 : ¬ Fork G r 1 3) :
    DSep (under G {r 0}) {r 0} {r 1} {r 2} := by
  have h := cut_sep (G := G) hr ![1,2,1,1] {0} {2} 0 1
    (by decide) (by decide) (by decide) (by decide)
  simp only [image_singleton] at h
  apply h
  · simp [DirectedCut, Fin.forall_fin_succ, n3, n4, n5, n10]
  · simp [CommonCut, Fin.forall_fin_succ, n12, no_rev n12, n15, no_rev n15, n16, no_rev n16]

theorem cut9 (hr : Function.Injective r)
    (n3 : ¬ Arrow G r 1 0) (n4 : ¬ Arrow G r 1 2) (n9 : ¬ Arrow G r 3 0)
    (n11 : ¬ Arrow G r 3 2) (n12 : ¬ Fork G r 0 1) (n14 : ¬ Fork G r 0 3)
    (n15 : ¬ Fork G r 1 2) (n17 : ¬ Fork G r 2 3) :
    DSep (under G {r 0}) {r 0} {r 1} {r 2} := by
  have h := cut_sep (G := G) hr ![1,2,1,2] {0} {2} 0 1
    (by decide) (by decide) (by decide) (by decide)
  simp only [image_singleton] at h
  apply h
  · simp [DirectedCut, Fin.forall_fin_succ, n3, n4, n9, n11]
  · simp [CommonCut, Fin.forall_fin_succ, n12, no_rev n12, n14, no_rev n14, n15, no_rev n15, n17, no_rev n17]

theorem cut10 (hr : Function.Injective r)
    (n3 : ¬ Arrow G r 1 0) (n9 : ¬ Arrow G r 3 0) (n12 : ¬ Fork G r 0 1)
    (n13 : ¬ Fork G r 0 2) (n14 : ¬ Fork G r 0 3) :
    DSep (under G {r 0}) {r 0} {r 1} {r 2} := by
  have h := cut_sep (G := G) hr ![1,2,2,2] {0} {2} 0 1
    (by decide) (by decide) (by decide) (by decide)
  simp only [image_singleton] at h
  apply h
  · simp [DirectedCut, Fin.forall_fin_succ, n3, n9]
  · simp [CommonCut, Fin.forall_fin_succ, n12, no_rev n12, n13, no_rev n13, n14, no_rev n14]

theorem cut11 (hr : Function.Injective r)
    (n3 : ¬ Arrow G r 1 0) (n5 : ¬ Arrow G r 1 3) (n6 : ¬ Arrow G r 2 0)
    (n7 : ¬ Arrow G r 2 1) (n8 : ¬ Arrow G r 2 3) (n10 : ¬ Arrow G r 3 1)
    (n12 : ¬ Fork G r 0 1) (n16 : ¬ Fork G r 1 3) :
    DSep (under G {r 0}) {r 0} {r 1} ∅ := by
  have h := cut_sep (G := G) hr ![1,2,0,1] {0} ∅ 0 1
    (by decide) (by decide) (by decide) (by decide)
  simp only [image_singleton] at h
  apply h
  · simp [DirectedCut, Fin.forall_fin_succ, n3, n5, n6, n7, n8, n10]
  · simp [CommonCut, Fin.forall_fin_succ, n12, no_rev n12, n16, no_rev n16]

theorem cut12 (hr : Function.Injective r)
    (n3 : ¬ Arrow G r 1 0) (n6 : ¬ Arrow G r 2 0) (n7 : ¬ Arrow G r 2 1)
    (n8 : ¬ Arrow G r 2 3) (n9 : ¬ Arrow G r 3 0) (n12 : ¬ Fork G r 0 1)
    (n14 : ¬ Fork G r 0 3) :
    DSep (under G {r 0}) {r 0} {r 1} ∅ := by
  have h := cut_sep (G := G) hr ![1,2,0,2] {0} ∅ 0 1
    (by decide) (by decide) (by decide) (by decide)
  simp only [image_singleton] at h
  apply h
  · simp [DirectedCut, Fin.forall_fin_succ, n3, n6, n7, n8, n9]
  · simp [CommonCut, Fin.forall_fin_succ, n12, no_rev n12, n14, no_rev n14]

theorem cut13 (hr : Function.Injective r)
    (n3 : ¬ Arrow G r 1 0) (n4 : ¬ Arrow G r 1 2) (n5 : ¬ Arrow G r 1 3)
    (n7 : ¬ Arrow G r 2 1) (n10 : ¬ Arrow G r 3 1) (n12 : ¬ Fork G r 0 1)
    (n15 : ¬ Fork G r 1 2) (n16 : ¬ Fork G r 1 3) :
    DSep (under G {r 0}) {r 0} {r 1} ∅ := by
  have h := cut_sep (G := G) hr ![1,2,1,1] {0} ∅ 0 1
    (by decide) (by decide) (by decide) (by decide)
  simp only [image_singleton] at h
  apply h
  · simp [DirectedCut, Fin.forall_fin_succ, n3, n4, n5, n7, n10]
  · simp [CommonCut, Fin.forall_fin_succ, n12, no_rev n12, n15, no_rev n15, n16, no_rev n16]

theorem cut14 (hr : Function.Injective r)
    (n3 : ¬ Arrow G r 1 0) (n4 : ¬ Arrow G r 1 2) (n7 : ¬ Arrow G r 2 1)
    (n8 : ¬ Arrow G r 2 3) (n9 : ¬ Arrow G r 3 0) (n11 : ¬ Arrow G r 3 2)
    (n12 : ¬ Fork G r 0 1) (n14 : ¬ Fork G r 0 3) (n15 : ¬ Fork G r 1 2)
    (n17 : ¬ Fork G r 2 3) :
    DSep (under G {r 0}) {r 0} {r 1} ∅ := by
  have h := cut_sep (G := G) hr ![1,2,1,2] {0} ∅ 0 1
    (by decide) (by decide) (by decide) (by decide)
  simp only [image_singleton] at h
  apply h
  · simp [DirectedCut, Fin.forall_fin_succ, n3, n4, n7, n8, n9, n11]
  · simp [CommonCut, Fin.forall_fin_succ, n12, no_rev n12, n14, no_rev n14, n15, no_rev n15, n17, no_rev n17]

theorem cut15 (hr : Function.Injective r)
    (n3 : ¬ Arrow G r 1 0) (n5 : ¬ Arrow G r 1 3) (n6 : ¬ Arrow G r 2 0)
    (n8 : ¬ Arrow G r 2 3) (n10 : ¬ Arrow G r 3 1) (n11 : ¬ Arrow G r 3 2)
    (n12 : ¬ Fork G r 0 1) (n13 : ¬ Fork G r 0 2) (n16 : ¬ Fork G r 1 3)
    (n17 : ¬ Fork G r 2 3) :
    DSep (under G {r 0}) {r 0} {r 1} ∅ := by
  have h := cut_sep (G := G) hr ![1,2,2,1] {0} ∅ 0 1
    (by decide) (by decide) (by decide) (by decide)
  simp only [image_singleton] at h
  apply h
  · simp [DirectedCut, Fin.forall_fin_succ, n3, n5, n6, n8, n10, n11]
  · simp [CommonCut, Fin.forall_fin_succ, n12, no_rev n12, n13, no_rev n13, n16, no_rev n16, n17, no_rev n17]

theorem cut16 (hr : Function.Injective r)
    (n3 : ¬ Arrow G r 1 0) (n6 : ¬ Arrow G r 2 0) (n9 : ¬ Arrow G r 3 0)
    (n12 : ¬ Fork G r 0 1) (n13 : ¬ Fork G r 0 2) (n14 : ¬ Fork G r 0 3) :
    DSep (under G {r 0}) {r 0} {r 1} ∅ := by
  have h := cut_sep (G := G) hr ![1,2,2,2] {0} ∅ 0 1
    (by decide) (by decide) (by decide) (by decide)
  simp only [image_singleton] at h
  apply h
  · simp [DirectedCut, Fin.forall_fin_succ, n3, n6, n9]
  · simp [CommonCut, Fin.forall_fin_succ, n12, no_rev n12, n13, no_rev n13, n14, no_rev n14]

theorem cut17 (hr : Function.Injective r)
    (n3 : ¬ Arrow G r 1 0) (n4 : ¬ Arrow G r 1 2) (n5 : ¬ Arrow G r 1 3)
    (n7 : ¬ Arrow G r 2 1) (n10 : ¬ Arrow G r 3 1) (n12 : ¬ Fork G r 0 1)
    (n15 : ¬ Fork G r 1 2) (n16 : ¬ Fork G r 1 3) :
    DSep G {r 2} {r 1} {r 0} := by
  have h := cut_sep (G := G) hr ![1,2,1,1] ∅ {0} 2 1
    (by decide) (by decide) (by decide) (by decide)
  simp only [image_empty, under_empty, image_singleton] at h
  apply h
  · simp [DirectedCut, Fin.forall_fin_succ, n3, n4, n5, n7, n10]
  · simp [CommonCut, Fin.forall_fin_succ, n12, no_rev n12, n15, no_rev n15, n16, no_rev n16]

theorem cut18 (hr : Function.Injective r)
    (n3 : ¬ Arrow G r 1 0) (n4 : ¬ Arrow G r 1 2) (n7 : ¬ Arrow G r 2 1)
    (n8 : ¬ Arrow G r 2 3) (n9 : ¬ Arrow G r 3 0) (n11 : ¬ Arrow G r 3 2)
    (n12 : ¬ Fork G r 0 1) (n14 : ¬ Fork G r 0 3) (n15 : ¬ Fork G r 1 2)
    (n17 : ¬ Fork G r 2 3) :
    DSep G {r 2} {r 1} {r 0} := by
  have h := cut_sep (G := G) hr ![1,2,1,2] ∅ {0} 2 1
    (by decide) (by decide) (by decide) (by decide)
  simp only [image_empty, under_empty, image_singleton] at h
  apply h
  · simp [DirectedCut, Fin.forall_fin_succ, n3, n4, n7, n8, n9, n11]
  · simp [CommonCut, Fin.forall_fin_succ, n12, no_rev n12, n14, no_rev n14, n15, no_rev n15, n17, no_rev n17]

theorem cut19 (hr : Function.Injective r)
    (n1 : ¬ Arrow G r 0 2) (n6 : ¬ Arrow G r 2 0) (n7 : ¬ Arrow G r 2 1)
    (n8 : ¬ Arrow G r 2 3) (n13 : ¬ Fork G r 0 2) (n15 : ¬ Fork G r 1 2)
    (n17 : ¬ Fork G r 2 3) :
    DSep G {r 0} {r 2} {r 3,r 1} := by
  have h := cut_sep (G := G) hr ![1,1,2,1] ∅ {3,1} 0 2
    (by decide) (by decide) (by decide) (by decide)
  simp only [image_empty, under_empty, image_insert, image_singleton] at h
  apply h
  · simp [DirectedCut, Fin.forall_fin_succ, n1, n6, n7, n8]
  · simp [CommonCut, Fin.forall_fin_succ, n13, no_rev n13, n15, no_rev n15, n17, no_rev n17]

theorem cut20 (hr : Function.Injective r)
    (n1 : ¬ Arrow G r 0 2) (n2 : ¬ Arrow G r 0 3) (n6 : ¬ Arrow G r 2 0)
    (n7 : ¬ Arrow G r 2 1) (n13 : ¬ Fork G r 0 2) (n14 : ¬ Fork G r 0 3)
    (n15 : ¬ Fork G r 1 2) (n16 : ¬ Fork G r 1 3) :
    DSep G {r 0} {r 2} {r 3,r 1} := by
  have h := cut_sep (G := G) hr ![1,1,2,2] ∅ {3,1} 0 2
    (by decide) (by decide) (by decide) (by decide)
  simp only [image_empty, under_empty, image_insert, image_singleton] at h
  apply h
  · simp [DirectedCut, Fin.forall_fin_succ, n1, n2, n6, n7]
  · simp [CommonCut, Fin.forall_fin_succ, n13, no_rev n13, n14, no_rev n14, n15, no_rev n15, n16, no_rev n16]

theorem cut21 (hr : Function.Injective r)
    (n0 : ¬ Arrow G r 0 1) (n1 : ¬ Arrow G r 0 2) (n6 : ¬ Arrow G r 2 0)
    (n8 : ¬ Arrow G r 2 3) (n12 : ¬ Fork G r 0 1) (n13 : ¬ Fork G r 0 2)
    (n16 : ¬ Fork G r 1 3) (n17 : ¬ Fork G r 2 3) :
    DSep G {r 0} {r 2} {r 3,r 1} := by
  have h := cut_sep (G := G) hr ![1,2,2,1] ∅ {3,1} 0 2
    (by decide) (by decide) (by decide) (by decide)
  simp only [image_empty, under_empty, image_insert, image_singleton] at h
  apply h
  · simp [DirectedCut, Fin.forall_fin_succ, n0, n1, n6, n8]
  · simp [CommonCut, Fin.forall_fin_succ, n12, no_rev n12, n13, no_rev n13, n16, no_rev n16, n17, no_rev n17]

theorem cut22 (hr : Function.Injective r)
    (n2 : ¬ Arrow G r 0 3) (n3 : ¬ Arrow G r 1 0) (n5 : ¬ Arrow G r 1 3)
    (n6 : ¬ Arrow G r 2 0) (n8 : ¬ Arrow G r 2 3) (n9 : ¬ Arrow G r 3 0)
    (n14 : ¬ Fork G r 0 3) :
    DSep G {r 0} {r 3} ∅ := by
  have h := cut_sep (G := G) hr ![1,0,0,2] ∅ ∅ 0 3
    (by decide) (by decide) (by decide) (by decide)
  simp only [image_empty, under_empty] at h
  apply h
  · simp [DirectedCut, Fin.forall_fin_succ, n2, n3, n5, n6, n8, n9]
  · simp [CommonCut, Fin.forall_fin_succ, n14, no_rev n14]

theorem cut23 (hr : Function.Injective r)
    (n1 : ¬ Arrow G r 0 2) (n3 : ¬ Arrow G r 1 0) (n4 : ¬ Arrow G r 1 2)
    (n5 : ¬ Arrow G r 1 3) (n6 : ¬ Arrow G r 2 0) (n8 : ¬ Arrow G r 2 3)
    (n11 : ¬ Arrow G r 3 2) (n13 : ¬ Fork G r 0 2) (n17 : ¬ Fork G r 2 3) :
    DSep G {r 2} {r 3} ∅ := by
  have h := cut_sep (G := G) hr ![2,0,1,2] ∅ ∅ 2 3
    (by decide) (by decide) (by decide) (by decide)
  simp only [image_empty, under_empty] at h
  apply h
  · simp [DirectedCut, Fin.forall_fin_succ, n1, n3, n4, n5, n6, n8, n11]
  · simp [CommonCut, Fin.forall_fin_succ, n13, no_rev n13, n17, no_rev n17]

theorem cut24 (hr : Function.Injective r)
    (n0 : ¬ Arrow G r 0 1) (n1 : ¬ Arrow G r 0 2) (n3 : ¬ Arrow G r 1 0)
    (n5 : ¬ Arrow G r 1 3) (n6 : ¬ Arrow G r 2 0) (n8 : ¬ Arrow G r 2 3)
    (n10 : ¬ Arrow G r 3 1) (n11 : ¬ Arrow G r 3 2) (n12 : ¬ Fork G r 0 1)
    (n13 : ¬ Fork G r 0 2) (n16 : ¬ Fork G r 1 3) (n17 : ¬ Fork G r 2 3) :
    DSep G {r 2} {r 3} ∅ := by
  have h := cut_sep (G := G) hr ![2,1,1,2] ∅ ∅ 2 3
    (by decide) (by decide) (by decide) (by decide)
  simp only [image_empty, under_empty] at h
  apply h
  · simp [DirectedCut, Fin.forall_fin_succ, n0, n1, n3, n5, n6, n8, n10, n11]
  · simp [CommonCut, Fin.forall_fin_succ, n12, no_rev n12, n13, no_rev n13, n16, no_rev n16, n17, no_rev n17]

theorem cut25 (hr : Function.Injective r)
    (n3 : ¬ Arrow G r 1 0) (n5 : ¬ Arrow G r 1 3) (n6 : ¬ Arrow G r 2 0)
    (n7 : ¬ Arrow G r 2 1) (n8 : ¬ Arrow G r 2 3) (n10 : ¬ Arrow G r 3 1)
    (n12 : ¬ Fork G r 0 1) (n16 : ¬ Fork G r 1 3) :
    DSep G {r 1} {r 3} {r 0} := by
  have h := cut_sep (G := G) hr ![2,1,0,2] ∅ {0} 1 3
    (by decide) (by decide) (by decide) (by decide)
  simp only [image_empty, under_empty, image_singleton] at h
  apply h
  · simp [DirectedCut, Fin.forall_fin_succ, n3, n5, n6, n7, n8, n10]
  · simp [CommonCut, Fin.forall_fin_succ, n12, no_rev n12, n16, no_rev n16]

theorem cut26 (hr : Function.Injective r)
    (n0 : ¬ Arrow G r 0 1) (n3 : ¬ Arrow G r 1 0) (n4 : ¬ Arrow G r 1 2)
    (n5 : ¬ Arrow G r 1 3) (n12 : ¬ Fork G r 0 1) (n15 : ¬ Fork G r 1 2)
    (n16 : ¬ Fork G r 1 3) :
    DSep G {r 0} {r 1} {r 2,r 3} := by
  have h := cut_sep (G := G) hr ![1,2,1,1] ∅ {2,3} 0 1
    (by decide) (by decide) (by decide) (by decide)
  simp only [image_empty, under_empty, image_insert, image_singleton] at h
  apply h
  · simp [DirectedCut, Fin.forall_fin_succ, n0, n3, n4, n5]
  · simp [CommonCut, Fin.forall_fin_succ, n12, no_rev n12, n15, no_rev n15, n16, no_rev n16]

theorem cut27 (hr : Function.Injective r)
    (n0 : ¬ Arrow G r 0 1) (n2 : ¬ Arrow G r 0 3) (n3 : ¬ Arrow G r 1 0)
    (n4 : ¬ Arrow G r 1 2) (n12 : ¬ Fork G r 0 1) (n14 : ¬ Fork G r 0 3)
    (n15 : ¬ Fork G r 1 2) (n17 : ¬ Fork G r 2 3) :
    DSep G {r 0} {r 1} {r 2,r 3} := by
  have h := cut_sep (G := G) hr ![1,2,1,2] ∅ {2,3} 0 1
    (by decide) (by decide) (by decide) (by decide)
  simp only [image_empty, under_empty, image_insert, image_singleton] at h
  apply h
  · simp [DirectedCut, Fin.forall_fin_succ, n0, n2, n3, n4]
  · simp [CommonCut, Fin.forall_fin_succ, n12, no_rev n12, n14, no_rev n14, n15, no_rev n15, n17, no_rev n17]

theorem cut28 (hr : Function.Injective r)
    (n0 : ¬ Arrow G r 0 1) (n1 : ¬ Arrow G r 0 2) (n3 : ¬ Arrow G r 1 0)
    (n5 : ¬ Arrow G r 1 3) (n12 : ¬ Fork G r 0 1) (n13 : ¬ Fork G r 0 2)
    (n16 : ¬ Fork G r 1 3) (n17 : ¬ Fork G r 2 3) :
    DSep G {r 0} {r 1} {r 2,r 3} := by
  have h := cut_sep (G := G) hr ![1,2,2,1] ∅ {2,3} 0 1
    (by decide) (by decide) (by decide) (by decide)
  simp only [image_empty, under_empty, image_insert, image_singleton] at h
  apply h
  · simp [DirectedCut, Fin.forall_fin_succ, n0, n1, n3, n5]
  · simp [CommonCut, Fin.forall_fin_succ, n12, no_rev n12, n13, no_rev n13, n16, no_rev n16, n17, no_rev n17]

theorem cut29 (hr : Function.Injective r)
    (n0 : ¬ Arrow G r 0 1) (n1 : ¬ Arrow G r 0 2) (n2 : ¬ Arrow G r 0 3)
    (n3 : ¬ Arrow G r 1 0) (n12 : ¬ Fork G r 0 1) (n13 : ¬ Fork G r 0 2)
    (n14 : ¬ Fork G r 0 3) :
    DSep G {r 0} {r 1} {r 2,r 3} := by
  have h := cut_sep (G := G) hr ![1,2,2,2] ∅ {2,3} 0 1
    (by decide) (by decide) (by decide) (by decide)
  simp only [image_empty, under_empty, image_insert, image_singleton] at h
  apply h
  · simp [DirectedCut, Fin.forall_fin_succ, n0, n1, n2, n3]
  · simp [CommonCut, Fin.forall_fin_succ, n12, no_rev n12, n13, no_rev n13, n14, no_rev n14]

theorem cut30 (hr : Function.Injective r)
    (n0 : ¬ Arrow G r 0 1) (n2 : ¬ Arrow G r 0 3) (n3 : ¬ Arrow G r 1 0)
    (n4 : ¬ Arrow G r 1 2) (n9 : ¬ Arrow G r 3 0) (n11 : ¬ Arrow G r 3 2)
    (n12 : ¬ Fork G r 0 1) (n14 : ¬ Fork G r 0 3) (n15 : ¬ Fork G r 1 2)
    (n17 : ¬ Fork G r 2 3) :
    DSep G {r 0} {r 3} {r 2} := by
  have h := cut_sep (G := G) hr ![1,2,1,2] ∅ {2} 0 3
    (by decide) (by decide) (by decide) (by decide)
  simp only [image_empty, under_empty, image_singleton] at h
  apply h
  · simp [DirectedCut, Fin.forall_fin_succ, n0, n2, n3, n4, n9, n11]
  · simp [CommonCut, Fin.forall_fin_succ, n12, no_rev n12, n14, no_rev n14, n15, no_rev n15, n17, no_rev n17]

theorem cut31 (hr : Function.Injective r)
    (n0 : ¬ Arrow G r 0 1) (n1 : ¬ Arrow G r 0 2) (n2 : ¬ Arrow G r 0 3)
    (n3 : ¬ Arrow G r 1 0) (n9 : ¬ Arrow G r 3 0) (n12 : ¬ Fork G r 0 1)
    (n13 : ¬ Fork G r 0 2) (n14 : ¬ Fork G r 0 3) :
    DSep G {r 0} {r 3} {r 2} := by
  have h := cut_sep (G := G) hr ![1,2,2,2] ∅ {2} 0 3
    (by decide) (by decide) (by decide) (by decide)
  simp only [image_empty, under_empty, image_singleton] at h
  apply h
  · simp [DirectedCut, Fin.forall_fin_succ, n0, n1, n2, n3, n9]
  · simp [CommonCut, Fin.forall_fin_succ, n12, no_rev n12, n13, no_rev n13, n14, no_rev n14]

theorem cut32 (hr : Function.Injective r)
    (n0 : ¬ Arrow G r 0 1) (n2 : ¬ Arrow G r 0 3) (n5 : ¬ Arrow G r 1 3)
    (n7 : ¬ Arrow G r 2 1) (n8 : ¬ Arrow G r 2 3) (n10 : ¬ Arrow G r 3 1)
    (n16 : ¬ Fork G r 1 3) :
    DSep G {r 1} {r 3} ∅ := by
  have h := cut_sep (G := G) hr ![0,1,0,2] ∅ ∅ 1 3
    (by decide) (by decide) (by decide) (by decide)
  simp only [image_empty, under_empty] at h
  apply h
  · simp [DirectedCut, Fin.forall_fin_succ, n0, n2, n5, n7, n8, n10]
  · simp [CommonCut, Fin.forall_fin_succ, n16, no_rev n16]

theorem cut33 (hr : Function.Injective r)
    (n0 : ¬ Arrow G r 0 1) (n1 : ¬ Arrow G r 0 2) (n2 : ¬ Arrow G r 0 3)
    (n5 : ¬ Arrow G r 1 3) (n8 : ¬ Arrow G r 2 3) (n10 : ¬ Arrow G r 3 1)
    (n11 : ¬ Arrow G r 3 2) (n16 : ¬ Fork G r 1 3) (n17 : ¬ Fork G r 2 3) :
    DSep G {r 1} {r 3} ∅ := by
  have h := cut_sep (G := G) hr ![0,1,1,2] ∅ ∅ 1 3
    (by decide) (by decide) (by decide) (by decide)
  simp only [image_empty, under_empty] at h
  apply h
  · simp [DirectedCut, Fin.forall_fin_succ, n0, n1, n2, n5, n8, n10, n11]
  · simp [CommonCut, Fin.forall_fin_succ, n16, no_rev n16, n17, no_rev n17]

theorem cut34 (hr : Function.Injective r)
    (n0 : ¬ Arrow G r 0 1) (n7 : ¬ Arrow G r 2 1) (n10 : ¬ Arrow G r 3 1) :
    r 0 ∉ ancestors G {r 1} := by
  apply cut_anc hr ![0,1,0,0] 1 (by decide) (by decide)
  · simp [DirectedCut, Fin.forall_fin_succ, n0, n7, n10]

theorem cut35 (hr : Function.Injective r)
    (n0 : ¬ Arrow G r 0 1) (n1 : ¬ Arrow G r 0 2) (n10 : ¬ Arrow G r 3 1)
    (n11 : ¬ Arrow G r 3 2) :
    r 0 ∉ ancestors G {r 1} := by
  apply cut_anc hr ![0,1,1,0] 1 (by decide) (by decide)
  · simp [DirectedCut, Fin.forall_fin_succ, n0, n1, n10, n11]

theorem cut36 (hr : Function.Injective r)
    (n0 : ¬ Arrow G r 0 1) (n1 : ¬ Arrow G r 0 2) (n2 : ¬ Arrow G r 0 3) :
    r 0 ∉ ancestors G {r 1} := by
  apply cut_anc hr ![0,1,1,1] 1 (by decide) (by decide)
  · simp [DirectedCut, Fin.forall_fin_succ, n0, n1, n2]

-- Each group of three certificates proves a disjunct of C.
theorem good0 (hr : Function.Injective r)
    (n0 : ¬ Arrow G r 0 1) (n1 : ¬ Arrow G r 0 2) (n2 : ¬ Arrow G r 0 3)
    (n3 : ¬ Arrow G r 1 0) (n4 : ¬ Arrow G r 1 2) (n7 : ¬ Arrow G r 2 1)
    (n8 : ¬ Arrow G r 2 3) (n9 : ¬ Arrow G r 3 0) (n10 : ¬ Arrow G r 3 1)
    (n11 : ¬ Arrow G r 3 2) (n12 : ¬ Fork G r 0 1) (n15 : ¬ Fork G r 1 2)
    (n17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty, under_empty, insert_empty_eq]
  exact Or.inl ⟨cut0 hr n0 n1 n2 n4 n7 n8 n15 n17,
    cut5 hr n1 n4 n11,
    cut7 hr n3 n4 n9 n10 n11 n12 n15⟩

theorem good1 (hr : Function.Injective r)
    (n0 : ¬ Arrow G r 0 1) (n1 : ¬ Arrow G r 0 2) (n3 : ¬ Arrow G r 1 0)
    (n4 : ¬ Arrow G r 1 2) (n5 : ¬ Arrow G r 1 3) (n7 : ¬ Arrow G r 2 1)
    (n9 : ¬ Arrow G r 3 0) (n11 : ¬ Arrow G r 3 2) (n12 : ¬ Fork G r 0 1)
    (n14 : ¬ Fork G r 0 3) (n15 : ¬ Fork G r 1 2) (n16 : ¬ Fork G r 1 3)
    (n17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty, under_empty, insert_empty_eq]
  exact Or.inl ⟨cut1 hr n0 n3 n4 n5 n7 n12 n15 n16,
    cut5 hr n1 n4 n11,
    cut9 hr n3 n4 n9 n11 n12 n14 n15 n17⟩

theorem good2 (hr : Function.Injective r)
    (n0 : ¬ Arrow G r 0 1) (n1 : ¬ Arrow G r 0 2) (n3 : ¬ Arrow G r 1 0)
    (n4 : ¬ Arrow G r 1 2) (n5 : ¬ Arrow G r 1 3) (n7 : ¬ Arrow G r 2 1)
    (n9 : ¬ Arrow G r 3 0) (n11 : ¬ Arrow G r 3 2) (n12 : ¬ Fork G r 0 1)
    (n13 : ¬ Fork G r 0 2) (n14 : ¬ Fork G r 0 3) (n15 : ¬ Fork G r 1 2)
    (n16 : ¬ Fork G r 1 3) :
    C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty, under_empty, insert_empty_eq]
  exact Or.inl ⟨cut1 hr n0 n3 n4 n5 n7 n12 n15 n16,
    cut5 hr n1 n4 n11,
    cut10 hr n3 n9 n12 n13 n14⟩

theorem good3 (hr : Function.Injective r)
    (n1 : ¬ Arrow G r 0 2) (n2 : ¬ Arrow G r 0 3) (n3 : ¬ Arrow G r 1 0)
    (n4 : ¬ Arrow G r 1 2) (n5 : ¬ Arrow G r 1 3) (n6 : ¬ Arrow G r 2 0)
    (n7 : ¬ Arrow G r 2 1) (n10 : ¬ Arrow G r 3 1) (n12 : ¬ Fork G r 0 1)
    (n13 : ¬ Fork G r 0 2) (n14 : ¬ Fork G r 0 3) (n15 : ¬ Fork G r 1 2)
    (n16 : ¬ Fork G r 1 3) :
    C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty, under_empty, insert_empty_eq]
  exact Or.inl ⟨cut3 hr n1 n2 n4 n5 n6 n7 n13 n14 n15 n16,
    cut6 hr n1 n2 n4 n5,
    cut8 hr n3 n4 n5 n10 n12 n15 n16⟩

theorem good4 (hr : Function.Injective r)
    (n1 : ¬ Arrow G r 0 2) (n2 : ¬ Arrow G r 0 3) (n3 : ¬ Arrow G r 1 0)
    (n4 : ¬ Arrow G r 1 2) (n5 : ¬ Arrow G r 1 3) (n6 : ¬ Arrow G r 2 0)
    (n7 : ¬ Arrow G r 2 1) (n9 : ¬ Arrow G r 3 0) (n12 : ¬ Fork G r 0 1)
    (n13 : ¬ Fork G r 0 2) (n14 : ¬ Fork G r 0 3) (n15 : ¬ Fork G r 1 2)
    (n16 : ¬ Fork G r 1 3) :
    C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty, under_empty, insert_empty_eq]
  exact Or.inl ⟨cut3 hr n1 n2 n4 n5 n6 n7 n13 n14 n15 n16,
    cut6 hr n1 n2 n4 n5,
    cut10 hr n3 n9 n12 n13 n14⟩

theorem good5 (hr : Function.Injective r)
    (n1 : ¬ Arrow G r 0 2) (n3 : ¬ Arrow G r 1 0) (n4 : ¬ Arrow G r 1 2)
    (n6 : ¬ Arrow G r 2 0) (n7 : ¬ Arrow G r 2 1) (n8 : ¬ Arrow G r 2 3)
    (n9 : ¬ Arrow G r 3 0) (n10 : ¬ Arrow G r 3 1) (n11 : ¬ Arrow G r 3 2)
    (n12 : ¬ Fork G r 0 1) (n13 : ¬ Fork G r 0 2) (n15 : ¬ Fork G r 1 2)
    (n17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty, under_empty, insert_empty_eq]
  exact Or.inl ⟨cut4 hr n1 n4 n6 n7 n8 n13 n15 n17,
    cut5 hr n1 n4 n11,
    cut7 hr n3 n4 n9 n10 n11 n12 n15⟩

theorem good6 (hr : Function.Injective r)
    (n1 : ¬ Arrow G r 0 2) (n3 : ¬ Arrow G r 1 0) (n4 : ¬ Arrow G r 1 2)
    (n6 : ¬ Arrow G r 2 0) (n7 : ¬ Arrow G r 2 1) (n8 : ¬ Arrow G r 2 3)
    (n9 : ¬ Arrow G r 3 0) (n11 : ¬ Arrow G r 3 2) (n12 : ¬ Fork G r 0 1)
    (n13 : ¬ Fork G r 0 2) (n14 : ¬ Fork G r 0 3) (n15 : ¬ Fork G r 1 2)
    (n17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty, under_empty, insert_empty_eq]
  exact Or.inl ⟨cut4 hr n1 n4 n6 n7 n8 n13 n15 n17,
    cut5 hr n1 n4 n11,
    cut9 hr n3 n4 n9 n11 n12 n14 n15 n17⟩

theorem good7 (hr : Function.Injective r)
    (n0 : ¬ Arrow G r 0 1) (n3 : ¬ Arrow G r 1 0) (n4 : ¬ Arrow G r 1 2)
    (n5 : ¬ Arrow G r 1 3) (n7 : ¬ Arrow G r 2 1) (n10 : ¬ Arrow G r 3 1)
    (n12 : ¬ Fork G r 0 1) (n15 : ¬ Fork G r 1 2) (n16 : ¬ Fork G r 1 3) :
    C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty, under_empty, insert_empty_eq]
  exact Or.inr (Or.inl ⟨cut1 hr n0 n3 n4 n5 n7 n12 n15 n16,
    cut13 hr n3 n4 n5 n7 n10 n12 n15 n16,
    cut17 hr n3 n4 n5 n7 n10 n12 n15 n16⟩)

theorem good8 (hr : Function.Injective r)
    (n0 : ¬ Arrow G r 0 1) (n3 : ¬ Arrow G r 1 0) (n4 : ¬ Arrow G r 1 2)
    (n5 : ¬ Arrow G r 1 3) (n7 : ¬ Arrow G r 2 1) (n8 : ¬ Arrow G r 2 3)
    (n9 : ¬ Arrow G r 3 0) (n11 : ¬ Arrow G r 3 2) (n12 : ¬ Fork G r 0 1)
    (n14 : ¬ Fork G r 0 3) (n15 : ¬ Fork G r 1 2) (n16 : ¬ Fork G r 1 3)
    (n17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty, under_empty, insert_empty_eq]
  exact Or.inr (Or.inl ⟨cut1 hr n0 n3 n4 n5 n7 n12 n15 n16,
    cut14 hr n3 n4 n7 n8 n9 n11 n12 n14 n15 n17,
    cut18 hr n3 n4 n7 n8 n9 n11 n12 n14 n15 n17⟩)

theorem good9 (hr : Function.Injective r)
    (n0 : ¬ Arrow G r 0 1) (n2 : ¬ Arrow G r 0 3) (n3 : ¬ Arrow G r 1 0)
    (n4 : ¬ Arrow G r 1 2) (n7 : ¬ Arrow G r 2 1) (n8 : ¬ Arrow G r 2 3)
    (n9 : ¬ Arrow G r 3 0) (n11 : ¬ Arrow G r 3 2) (n12 : ¬ Fork G r 0 1)
    (n14 : ¬ Fork G r 0 3) (n15 : ¬ Fork G r 1 2) (n17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty, under_empty, insert_empty_eq]
  exact Or.inr (Or.inl ⟨cut2 hr n0 n2 n3 n4 n7 n8 n12 n14 n15 n17,
    cut14 hr n3 n4 n7 n8 n9 n11 n12 n14 n15 n17,
    cut18 hr n3 n4 n7 n8 n9 n11 n12 n14 n15 n17⟩)

theorem good10 (hr : Function.Injective r)
    (n1 : ¬ Arrow G r 0 2) (n2 : ¬ Arrow G r 0 3) (n3 : ¬ Arrow G r 1 0)
    (n5 : ¬ Arrow G r 1 3) (n6 : ¬ Arrow G r 2 0) (n7 : ¬ Arrow G r 2 1)
    (n8 : ¬ Arrow G r 2 3) (n9 : ¬ Arrow G r 3 0) (n12 : ¬ Fork G r 0 1)
    (n13 : ¬ Fork G r 0 2) (n14 : ¬ Fork G r 0 3) (n15 : ¬ Fork G r 1 2)
    (n17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty, under_empty, insert_empty_eq]
  exact Or.inr (Or.inr (Or.inl ⟨cut19 hr n1 n6 n7 n8 n13 n15 n17,
    Or.inl (cut22 hr n2 n3 n5 n6 n8 n9 n14),
    cut12 hr n3 n6 n7 n8 n9 n12 n14⟩))

theorem good11 (hr : Function.Injective r)
    (n1 : ¬ Arrow G r 0 2) (n2 : ¬ Arrow G r 0 3) (n3 : ¬ Arrow G r 1 0)
    (n5 : ¬ Arrow G r 1 3) (n6 : ¬ Arrow G r 2 0) (n7 : ¬ Arrow G r 2 1)
    (n8 : ¬ Arrow G r 2 3) (n9 : ¬ Arrow G r 3 0) (n12 : ¬ Fork G r 0 1)
    (n13 : ¬ Fork G r 0 2) (n14 : ¬ Fork G r 0 3) (n15 : ¬ Fork G r 1 2)
    (n16 : ¬ Fork G r 1 3) :
    C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty, under_empty, insert_empty_eq]
  exact Or.inr (Or.inr (Or.inl ⟨cut20 hr n1 n2 n6 n7 n13 n14 n15 n16,
    Or.inl (cut22 hr n2 n3 n5 n6 n8 n9 n14),
    cut12 hr n3 n6 n7 n8 n9 n12 n14⟩))

theorem good12 (hr : Function.Injective r)
    (n0 : ¬ Arrow G r 0 1) (n1 : ¬ Arrow G r 0 2) (n3 : ¬ Arrow G r 1 0)
    (n4 : ¬ Arrow G r 1 2) (n5 : ¬ Arrow G r 1 3) (n6 : ¬ Arrow G r 2 0)
    (n8 : ¬ Arrow G r 2 3) (n9 : ¬ Arrow G r 3 0) (n11 : ¬ Arrow G r 3 2)
    (n12 : ¬ Fork G r 0 1) (n13 : ¬ Fork G r 0 2) (n14 : ¬ Fork G r 0 3)
    (n16 : ¬ Fork G r 1 3) (n17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty, under_empty, insert_empty_eq]
  exact Or.inr (Or.inr (Or.inl ⟨cut21 hr n0 n1 n6 n8 n12 n13 n16 n17,
    Or.inr (Or.inl (cut23 hr n1 n3 n4 n5 n6 n8 n11 n13 n17)),
    cut16 hr n3 n6 n9 n12 n13 n14⟩))

theorem good13 (hr : Function.Injective r)
    (n0 : ¬ Arrow G r 0 1) (n1 : ¬ Arrow G r 0 2) (n3 : ¬ Arrow G r 1 0)
    (n5 : ¬ Arrow G r 1 3) (n6 : ¬ Arrow G r 2 0) (n8 : ¬ Arrow G r 2 3)
    (n10 : ¬ Arrow G r 3 1) (n11 : ¬ Arrow G r 3 2) (n12 : ¬ Fork G r 0 1)
    (n13 : ¬ Fork G r 0 2) (n16 : ¬ Fork G r 1 3) (n17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty, under_empty, insert_empty_eq]
  exact Or.inr (Or.inr (Or.inl ⟨cut21 hr n0 n1 n6 n8 n12 n13 n16 n17,
    Or.inr (Or.inl (cut24 hr n0 n1 n3 n5 n6 n8 n10 n11 n12 n13 n16 n17)),
    cut15 hr n3 n5 n6 n8 n10 n11 n12 n13 n16 n17⟩))

theorem good14 (hr : Function.Injective r)
    (n1 : ¬ Arrow G r 0 2) (n3 : ¬ Arrow G r 1 0) (n5 : ¬ Arrow G r 1 3)
    (n6 : ¬ Arrow G r 2 0) (n7 : ¬ Arrow G r 2 1) (n8 : ¬ Arrow G r 2 3)
    (n10 : ¬ Arrow G r 3 1) (n12 : ¬ Fork G r 0 1) (n13 : ¬ Fork G r 0 2)
    (n15 : ¬ Fork G r 1 2) (n16 : ¬ Fork G r 1 3) (n17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty, under_empty, insert_empty_eq]
  exact Or.inr (Or.inr (Or.inl ⟨cut19 hr n1 n6 n7 n8 n13 n15 n17,
    Or.inr (Or.inr (cut25 hr n3 n5 n6 n7 n8 n10 n12 n16)),
    cut11 hr n3 n5 n6 n7 n8 n10 n12 n16⟩))

theorem good15 (hr : Function.Injective r)
    (n1 : ¬ Arrow G r 0 2) (n2 : ¬ Arrow G r 0 3) (n3 : ¬ Arrow G r 1 0)
    (n5 : ¬ Arrow G r 1 3) (n6 : ¬ Arrow G r 2 0) (n7 : ¬ Arrow G r 2 1)
    (n8 : ¬ Arrow G r 2 3) (n10 : ¬ Arrow G r 3 1) (n12 : ¬ Fork G r 0 1)
    (n13 : ¬ Fork G r 0 2) (n14 : ¬ Fork G r 0 3) (n15 : ¬ Fork G r 1 2)
    (n16 : ¬ Fork G r 1 3) :
    C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty, under_empty, insert_empty_eq]
  exact Or.inr (Or.inr (Or.inl ⟨cut20 hr n1 n2 n6 n7 n13 n14 n15 n16,
    Or.inr (Or.inr (cut25 hr n3 n5 n6 n7 n8 n10 n12 n16)),
    cut11 hr n3 n5 n6 n7 n8 n10 n12 n16⟩))

theorem good16 (hr : Function.Injective r)
    (n0 : ¬ Arrow G r 0 1) (n1 : ¬ Arrow G r 0 2) (n3 : ¬ Arrow G r 1 0)
    (n5 : ¬ Arrow G r 1 3) (n6 : ¬ Arrow G r 2 0) (n7 : ¬ Arrow G r 2 1)
    (n8 : ¬ Arrow G r 2 3) (n10 : ¬ Arrow G r 3 1) (n12 : ¬ Fork G r 0 1)
    (n13 : ¬ Fork G r 0 2) (n16 : ¬ Fork G r 1 3) (n17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty, under_empty, insert_empty_eq]
  exact Or.inr (Or.inr (Or.inl ⟨cut21 hr n0 n1 n6 n8 n12 n13 n16 n17,
    Or.inr (Or.inr (cut25 hr n3 n5 n6 n7 n8 n10 n12 n16)),
    cut11 hr n3 n5 n6 n7 n8 n10 n12 n16⟩))

theorem good17 (hr : Function.Injective r)
    (n0 : ¬ Arrow G r 0 1) (n2 : ¬ Arrow G r 0 3) (n3 : ¬ Arrow G r 1 0)
    (n4 : ¬ Arrow G r 1 2) (n7 : ¬ Arrow G r 2 1) (n9 : ¬ Arrow G r 3 0)
    (n10 : ¬ Arrow G r 3 1) (n11 : ¬ Arrow G r 3 2) (n12 : ¬ Fork G r 0 1)
    (n14 : ¬ Fork G r 0 3) (n15 : ¬ Fork G r 1 2) (n17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty, under_empty, insert_empty_eq]
  exact Or.inr (Or.inr (Or.inr ⟨cut27 hr n0 n2 n3 n4 n12 n14 n15 n17,
    Or.inl (cut30 hr n0 n2 n3 n4 n9 n11 n12 n14 n15 n17),
    cut34 hr n0 n7 n10⟩))

theorem good18 (hr : Function.Injective r)
    (n0 : ¬ Arrow G r 0 1) (n1 : ¬ Arrow G r 0 2) (n2 : ¬ Arrow G r 0 3)
    (n3 : ¬ Arrow G r 1 0) (n4 : ¬ Arrow G r 1 2) (n9 : ¬ Arrow G r 3 0)
    (n11 : ¬ Arrow G r 3 2) (n12 : ¬ Fork G r 0 1) (n14 : ¬ Fork G r 0 3)
    (n15 : ¬ Fork G r 1 2) (n17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty, under_empty, insert_empty_eq]
  exact Or.inr (Or.inr (Or.inr ⟨cut27 hr n0 n2 n3 n4 n12 n14 n15 n17,
    Or.inl (cut30 hr n0 n2 n3 n4 n9 n11 n12 n14 n15 n17),
    cut36 hr n0 n1 n2⟩))

theorem good19 (hr : Function.Injective r)
    (n0 : ¬ Arrow G r 0 1) (n1 : ¬ Arrow G r 0 2) (n2 : ¬ Arrow G r 0 3)
    (n3 : ¬ Arrow G r 1 0) (n9 : ¬ Arrow G r 3 0) (n12 : ¬ Fork G r 0 1)
    (n13 : ¬ Fork G r 0 2) (n14 : ¬ Fork G r 0 3) :
    C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty, under_empty, insert_empty_eq]
  exact Or.inr (Or.inr (Or.inr ⟨cut29 hr n0 n1 n2 n3 n12 n13 n14,
    Or.inl (cut31 hr n0 n1 n2 n3 n9 n12 n13 n14),
    cut36 hr n0 n1 n2⟩))

theorem good20 (hr : Function.Injective r)
    (n0 : ¬ Arrow G r 0 1) (n1 : ¬ Arrow G r 0 2) (n2 : ¬ Arrow G r 0 3)
    (n3 : ¬ Arrow G r 1 0) (n4 : ¬ Arrow G r 1 2) (n5 : ¬ Arrow G r 1 3)
    (n8 : ¬ Arrow G r 2 3) (n10 : ¬ Arrow G r 3 1) (n11 : ¬ Arrow G r 3 2)
    (n12 : ¬ Fork G r 0 1) (n15 : ¬ Fork G r 1 2) (n16 : ¬ Fork G r 1 3)
    (n17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty, under_empty, insert_empty_eq]
  exact Or.inr (Or.inr (Or.inr ⟨cut26 hr n0 n3 n4 n5 n12 n15 n16,
    Or.inr (cut33 hr n0 n1 n2 n5 n8 n10 n11 n16 n17),
    cut35 hr n0 n1 n10 n11⟩))

theorem good21 (hr : Function.Injective r)
    (n0 : ¬ Arrow G r 0 1) (n1 : ¬ Arrow G r 0 2) (n2 : ¬ Arrow G r 0 3)
    (n3 : ¬ Arrow G r 1 0) (n5 : ¬ Arrow G r 1 3) (n7 : ¬ Arrow G r 2 1)
    (n8 : ¬ Arrow G r 2 3) (n10 : ¬ Arrow G r 3 1) (n12 : ¬ Fork G r 0 1)
    (n13 : ¬ Fork G r 0 2) (n16 : ¬ Fork G r 1 3) (n17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty, under_empty, insert_empty_eq]
  exact Or.inr (Or.inr (Or.inr ⟨cut28 hr n0 n1 n3 n5 n12 n13 n16 n17,
    Or.inr (cut32 hr n0 n2 n5 n7 n8 n10 n16),
    cut34 hr n0 n7 n10⟩))

theorem good22 (hr : Function.Injective r)
    (n0 : ¬ Arrow G r 0 1) (n1 : ¬ Arrow G r 0 2) (n2 : ¬ Arrow G r 0 3)
    (n3 : ¬ Arrow G r 1 0) (n5 : ¬ Arrow G r 1 3) (n8 : ¬ Arrow G r 2 3)
    (n10 : ¬ Arrow G r 3 1) (n11 : ¬ Arrow G r 3 2) (n12 : ¬ Fork G r 0 1)
    (n13 : ¬ Fork G r 0 2) (n16 : ¬ Fork G r 1 3) (n17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty, under_empty, insert_empty_eq]
  exact Or.inr (Or.inr (Or.inr ⟨cut28 hr n0 n1 n3 n5 n12 n13 n16 n17,
    Or.inr (cut33 hr n0 n1 n2 n5 n8 n10 n11 n16 n17),
    cut35 hr n0 n1 n10 n11⟩))

theorem good23 (hr : Function.Injective r)
    (n0 : ¬ Arrow G r 0 1) (n1 : ¬ Arrow G r 0 2) (n2 : ¬ Arrow G r 0 3)
    (n3 : ¬ Arrow G r 1 0) (n5 : ¬ Arrow G r 1 3) (n7 : ¬ Arrow G r 2 1)
    (n8 : ¬ Arrow G r 2 3) (n10 : ¬ Arrow G r 3 1) (n12 : ¬ Fork G r 0 1)
    (n13 : ¬ Fork G r 0 2) (n14 : ¬ Fork G r 0 3) (n16 : ¬ Fork G r 1 3) :
    C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty, under_empty, insert_empty_eq]
  exact Or.inr (Or.inr (Or.inr ⟨cut29 hr n0 n1 n2 n3 n12 n13 n14,
    Or.inr (cut32 hr n0 n2 n5 n7 n8 n10 n16),
    cut34 hr n0 n7 n10⟩))

-- Split on projected paths only as needed. Positive premises exclude
-- additional paths by the countermodels above. Negative premises give cuts.
theorem necessary : Formula.Necessary F C := by
  intro n G hg r hr hv
  have n3 : ¬ Arrow G r 1 0 := (fun e3 => no0 hg hr hv e3)
  have n12 : ¬ Fork G r 0 1 := (fun e12 => no1 hg hr hv e12)
  rcases Classical.em (Arrow G r 0 3) with e2|n2
  · rcases Classical.em (Arrow G r 1 3) with e5|n5
    · have n1 : ¬ Arrow G r 0 2 := (fun e1 => no27 hg hr hv e1 e2 e5)
      have n4 : ¬ Arrow G r 1 2 := (fun e4 => no38 hg hr hv e2 e4 e5)
      have n6 : ¬ Arrow G r 2 0 := (fun e6 => no44 hg hr hv e2 e5 e6)
      have n7 : ¬ Arrow G r 2 1 := (fun e7 => no45 hg hr hv e2 e5 e7)
      have n8 : ¬ Arrow G r 2 3 := (fun e8 => no46 hg hr hv e2 e5 e8)
      have n9 : ¬ Arrow G r 3 0 := (fun e9 => no11 hg hr hv e5 e9)
      have n11 : ¬ Arrow G r 3 2 := (fun e11 => no47 hg hr hv e2 e5 e11)
      have n13 : ¬ Fork G r 0 2 := (fun e13 => no48 hg hr hv e2 e5 e13)
      have n15 : ¬ Fork G r 1 2 := (fun e15 => no49 hg hr hv e2 e5 e15)
      have n17 : ¬ Fork G r 2 3 := (fun e17 => no50 hg hr hv e2 e5 e17)
      rcases Classical.em (Arrow G r 3 1) with e10|n10
      · exact good6 hr n1 n3 n4 n6 n7 n8 n9 n11 n12 n13 (fun e14 => no14 hg hr hv e10 e14) n15 n17
      · exact good5 hr n1 n3 n4 n6 n7 n8 n9 n10 n11 n12 n13 n15 n17
    · rcases Classical.em (Fork G r 1 3) with e16|n16
      · have n1 : ¬ Arrow G r 0 2 := (fun e1 => no28 hg hr hv e1 e2 e16)
        have n4 : ¬ Arrow G r 1 2 := (fun e4 => no42 hg hr hv e2 e4 e16)
        have n6 : ¬ Arrow G r 2 0 := (fun e6 => no53 hg hr hv e2 e6 e16)
        have n7 : ¬ Arrow G r 2 1 := (fun e7 => no57 hg hr hv e2 e7 e16)
        have n8 : ¬ Arrow G r 2 3 := (fun e8 => no60 hg hr hv e2 e8 e16)
        have n9 : ¬ Arrow G r 3 0 := (fun e9 => no13 hg hr hv e9 e16)
        have n11 : ¬ Arrow G r 3 2 := (fun e11 => no62 hg hr hv e2 e11 e16)
        have n13 : ¬ Fork G r 0 2 := (fun e13 => no63 hg hr hv e2 e13 e16)
        have n15 : ¬ Fork G r 1 2 := (fun e15 => no64 hg hr hv e2 e15 e16)
        have n17 : ¬ Fork G r 2 3 := (fun e17 => no66 hg hr hv e2 e16 e17)
        rcases Classical.em (Arrow G r 3 1) with e10|n10
        · exact good6 hr n1 n3 n4 n6 n7 n8 n9 n11 n12 n13 (fun e14 => no14 hg hr hv e10 e14) n15 n17
        · exact good5 hr n1 n3 n4 n6 n7 n8 n9 n10 n11 n12 n13 n15 n17
      · rcases Classical.em (Arrow G r 2 1) with e7|n7
        · have n0 : ¬ Arrow G r 0 1 := (fun e0 => no4 hg hr hv e0 e7)
          have n1 : ¬ Arrow G r 0 2 := (fun e1 => no8 hg hr hv e1 e7)
          have n6 : ¬ Arrow G r 2 0 := (fun e6 => no51 hg hr hv e2 e6 e7)
          have n8 : ¬ Arrow G r 2 3 := (fun e8 => no54 hg hr hv e2 e7 e8)
          have n11 : ¬ Arrow G r 3 2 := (fun e11 => no55 hg hr hv e2 e7 e11)
          have n13 : ¬ Fork G r 0 2 := (fun e13 => no56 hg hr hv e2 e7 e13)
          have n17 : ¬ Fork G r 2 3 := (fun e17 => no58 hg hr hv e2 e7 e17)
          rcases Classical.em (Arrow G r 3 1) with e10|n10
          · exact good12 hr n0 n1 n3 (fun e4 => no41 hg hr hv e2 e4 e10) n5 n6 n8 (fun e9 => no12 hg hr hv e9 e10) n11 n12 n13 (fun e14 => no14 hg hr hv e10 e14) n16 n17
          · exact good13 hr n0 n1 n3 n5 n6 n8 n10 n11 n12 n13 n16 n17
        · rcases Classical.em (Arrow G r 0 1) with e0|n0
          · have n1 : ¬ Arrow G r 0 2 := (fun e1 => no2 hg hr hv e0 e1)
            have n6 : ¬ Arrow G r 2 0 := (fun e6 => no3 hg hr hv e0 e6)
            have n8 : ¬ Arrow G r 2 3 := (fun e8 => no16 hg hr hv e0 e2 e8)
            have n13 : ¬ Fork G r 0 2 := (fun e13 => no5 hg hr hv e0 e13)
            have n15 : ¬ Fork G r 1 2 := (fun e15 => no6 hg hr hv e0 e15)
            have n17 : ¬ Fork G r 2 3 := (fun e17 => no17 hg hr hv e0 e2 e17)
            rcases Classical.em (Arrow G r 3 1) with e10|n10
            · exact good6 hr n1 n3 (fun e4 => no41 hg hr hv e2 e4 e10) n6 n7 n8 (fun e9 => no12 hg hr hv e9 e10) (fun e11 => no61 hg hr hv e2 e10 e11) n12 n13 (fun e14 => no14 hg hr hv e10 e14) n15 n17
            · exact good14 hr n1 n3 n5 n6 n7 n8 n10 n12 n13 n15 n16 n17
          · rcases Classical.em (Arrow G r 1 2) with e4|n4
            · exact good16 hr n0 (fun e1 => no7 hg hr hv e1 e4) n3 n5 (fun e6 => no39 hg hr hv e2 e4 e6) n7 (fun e8 => no40 hg hr hv e2 e4 e8) (fun e10 => no41 hg hr hv e2 e4 e10) n12 (fun e13 => no10 hg hr hv e4 e13) n16 (fun e17 => no43 hg hr hv e2 e4 e17)
            · rcases Classical.em (Fork G r 1 2) with e15|n15
              · have n1 : ¬ Arrow G r 0 2 := (fun e1 => no9 hg hr hv e1 e15)
                have n6 : ¬ Arrow G r 2 0 := (fun e6 => no52 hg hr hv e2 e6 e15)
                have n8 : ¬ Arrow G r 2 3 := (fun e8 => no59 hg hr hv e2 e8 e15)
                have n13 : ¬ Fork G r 0 2 := (fun e13 => no15 hg hr hv e13 e15)
                have n17 : ¬ Fork G r 2 3 := (fun e17 => no65 hg hr hv e2 e15 e17)
                rcases Classical.em (Arrow G r 3 1) with e10|n10
                · exact good12 hr n0 n1 n3 n4 n5 n6 n8 (fun e9 => no12 hg hr hv e9 e10) (fun e11 => no61 hg hr hv e2 e10 e11) n12 n13 (fun e14 => no14 hg hr hv e10 e14) n16 n17
                · exact good16 hr n0 n1 n3 n5 n6 n7 n8 n10 n12 n13 n16 n17
              · rcases Classical.em (Arrow G r 3 1) with e10|n10
                · have n9 : ¬ Arrow G r 3 0 := (fun e9 => no12 hg hr hv e9 e10)
                  have n11 : ¬ Arrow G r 3 2 := (fun e11 => no61 hg hr hv e2 e10 e11)
                  have n14 : ¬ Fork G r 0 3 := (fun e14 => no14 hg hr hv e10 e14)
                  rcases Classical.em (Arrow G r 0 2) with e1|n1
                  · exact good8 hr n0 n3 n4 n5 n7 (fun e8 => no32 hg hr hv e1 e8 e10) n9 n11 n12 n14 n15 n16 (fun e17 => no34 hg hr hv e1 e10 e17)
                  · rcases Classical.em (Fork G r 2 3) with e17|n17
                    · exact good2 hr n0 n1 n3 n4 n5 n7 n9 n11 n12 (fun e13 => no92 hg hr hv e10 e13 e17) n14 n15 n16
                    · exact good1 hr n0 n1 n3 n4 n5 n7 n9 n11 n12 n14 n15 n16 n17
                · exact good7 hr n0 n3 n4 n5 n7 n10 n12 n15 n16
  · rcases Classical.em (Arrow G r 0 1) with e0|n0
    · have n1 : ¬ Arrow G r 0 2 := (fun e1 => no2 hg hr hv e0 e1)
      have n6 : ¬ Arrow G r 2 0 := (fun e6 => no3 hg hr hv e0 e6)
      have n7 : ¬ Arrow G r 2 1 := (fun e7 => no4 hg hr hv e0 e7)
      have n13 : ¬ Fork G r 0 2 := (fun e13 => no5 hg hr hv e0 e13)
      have n15 : ¬ Fork G r 1 2 := (fun e15 => no6 hg hr hv e0 e15)
      rcases Classical.em (Arrow G r 1 3) with e5|n5
      · have n4 : ¬ Arrow G r 1 2 := (fun e4 => no18 hg hr hv e0 e4 e5)
        have n8 : ¬ Arrow G r 2 3 := (fun e8 => no20 hg hr hv e0 e5 e8)
        have n9 : ¬ Arrow G r 3 0 := (fun e9 => no11 hg hr hv e5 e9)
        have n11 : ¬ Arrow G r 3 2 := (fun e11 => no21 hg hr hv e0 e5 e11)
        have n17 : ¬ Fork G r 2 3 := (fun e17 => no22 hg hr hv e0 e5 e17)
        rcases Classical.em (Arrow G r 3 1) with e10|n10
        · exact good6 hr n1 n3 n4 n6 n7 n8 n9 n11 n12 n13 (fun e14 => no14 hg hr hv e10 e14) n15 n17
        · exact good5 hr n1 n3 n4 n6 n7 n8 n9 n10 n11 n12 n13 n15 n17
      · rcases Classical.em (Fork G r 0 3) with e14|n14
        · have n8 : ¬ Arrow G r 2 3 := (fun e8 => no23 hg hr hv e0 e8 e14)
          have n10 : ¬ Arrow G r 3 1 := (fun e10 => no14 hg hr hv e10 e14)
          have n17 : ¬ Fork G r 2 3 := (fun e17 => no25 hg hr hv e0 e14 e17)
          rcases Classical.em (Fork G r 1 3) with e16|n16
          · exact good5 hr n1 n3 (fun e4 => no70 hg hr hv e4 e14 e16) n6 n7 n8 (fun e9 => no13 hg hr hv e9 e16) n10 (fun e11 => no94 hg hr hv e11 e14 e16) n12 n13 n15 n17
          · exact good14 hr n1 n3 n5 n6 n7 n8 n10 n12 n13 n15 n16 n17
        · rcases Classical.em (Fork G r 1 3) with e16|n16
          · exact good10 hr n1 n2 n3 n5 n6 n7 (fun e8 => no24 hg hr hv e0 e8 e16) (fun e9 => no13 hg hr hv e9 e16) n12 n13 n14 n15 (fun e17 => no26 hg hr hv e0 e16 e17)
          · rcases Classical.em (Arrow G r 2 3) with e8|n8
            · have n4 : ¬ Arrow G r 1 2 := (fun e4 => no19 hg hr hv e0 e4 e8)
              rcases Classical.em (Arrow G r 3 0) with e9|n9
              · exact good3 hr n1 n2 n3 n4 n5 n6 n7 (fun e10 => no12 hg hr hv e9 e10) n12 n13 n14 n15 n16
              · exact good4 hr n1 n2 n3 n4 n5 n6 n7 n9 n12 n13 n14 n15 n16
            · rcases Classical.em (Arrow G r 3 0) with e9|n9
              · exact good15 hr n1 n2 n3 n5 n6 n7 n8 (fun e10 => no12 hg hr hv e9 e10) n12 n13 n14 n15 n16
              · exact good11 hr n1 n2 n3 n5 n6 n7 n8 n9 n12 n13 n14 n15 n16
    · rcases Classical.em (Fork G r 0 3) with e14|n14
      · have n10 : ¬ Arrow G r 3 1 := (fun e10 => no14 hg hr hv e10 e14)
        rcases Classical.em (Arrow G r 1 3) with e5|n5
        · exact good0 hr n0 (fun e1 => no30 hg hr hv e1 e5 e14) n2 n3 (fun e4 => no67 hg hr hv e4 e5 e14) (fun e7 => no72 hg hr hv e5 e7 e14) (fun e8 => no73 hg hr hv e5 e8 e14) (fun e9 => no11 hg hr hv e5 e9) n10 (fun e11 => no75 hg hr hv e5 e11 e14) n12 (fun e15 => no77 hg hr hv e5 e14 e15) (fun e17 => no78 hg hr hv e5 e14 e17)
        · rcases Classical.em (Fork G r 1 3) with e16|n16
          · exact good0 hr n0 (fun e1 => no36 hg hr hv e1 e14 e16) n2 n3 (fun e4 => no70 hg hr hv e4 e14 e16) (fun e7 => no86 hg hr hv e7 e14 e16) (fun e8 => no90 hg hr hv e8 e14 e16) (fun e9 => no13 hg hr hv e9 e16) n10 (fun e11 => no94 hg hr hv e11 e14 e16) n12 (fun e15 => no96 hg hr hv e14 e15 e16) (fun e17 => no98 hg hr hv e14 e16 e17)
          · rcases Classical.em (Arrow G r 2 1) with e7|n7
            · have n1 : ¬ Arrow G r 0 2 := (fun e1 => no8 hg hr hv e1 e7)
              have n8 : ¬ Arrow G r 2 3 := (fun e8 => no80 hg hr hv e7 e8 e14)
              have n11 : ¬ Arrow G r 3 2 := (fun e11 => no84 hg hr hv e7 e11 e14)
              have n17 : ¬ Fork G r 2 3 := (fun e17 => no87 hg hr hv e7 e14 e17)
              rcases Classical.em (Fork G r 0 2) with e13|n13
              · exact good20 hr n0 n1 n2 n3 (fun e4 => no10 hg hr hv e4 e13) n5 n8 n10 n11 n12 (fun e15 => no15 hg hr hv e13 e15) n16 n17
              · exact good22 hr n0 n1 n2 n3 n5 n8 n10 n11 n12 n13 n16 n17
            · rcases Classical.em (Fork G r 1 2) with e15|n15
              · exact good21 hr n0 (fun e1 => no9 hg hr hv e1 e15) n2 n3 n5 n7 (fun e8 => no89 hg hr hv e8 e14 e15) n10 n12 (fun e13 => no15 hg hr hv e13 e15) n16 (fun e17 => no97 hg hr hv e14 e15 e17)
              · rcases Classical.em (Arrow G r 1 2) with e4|n4
                · exact good21 hr n0 (fun e1 => no7 hg hr hv e1 e4) n2 n3 n5 n7 (fun e8 => no69 hg hr hv e4 e8 e14) n10 n12 (fun e13 => no10 hg hr hv e4 e13) n16 (fun e17 => no71 hg hr hv e4 e14 e17)
                · exact good7 hr n0 n3 n4 n5 n7 n10 n12 n15 n16
      · rcases Classical.em (Arrow G r 0 2) with e1|n1
        · have n4 : ¬ Arrow G r 1 2 := (fun e4 => no7 hg hr hv e1 e4)
          have n7 : ¬ Arrow G r 2 1 := (fun e7 => no8 hg hr hv e1 e7)
          have n15 : ¬ Fork G r 1 2 := (fun e15 => no9 hg hr hv e1 e15)
          rcases Classical.em (Arrow G r 3 1) with e10|n10
          · exact good9 hr n0 n2 n3 n4 n7 (fun e8 => no32 hg hr hv e1 e8 e10) (fun e9 => no12 hg hr hv e9 e10) (fun e11 => no33 hg hr hv e1 e10 e11) n12 n14 n15 (fun e17 => no34 hg hr hv e1 e10 e17)
          · rcases Classical.em (Arrow G r 1 3) with e5|n5
            · exact good17 hr n0 n2 n3 n4 n7 (fun e9 => no11 hg hr hv e5 e9) n10 (fun e11 => no29 hg hr hv e1 e5 e11) n12 n14 n15 (fun e17 => no31 hg hr hv e1 e5 e17)
            · rcases Classical.em (Fork G r 1 3) with e16|n16
              · exact good17 hr n0 n2 n3 n4 n7 (fun e9 => no13 hg hr hv e9 e16) n10 (fun e11 => no35 hg hr hv e1 e11 e16) n12 n14 n15 (fun e17 => no37 hg hr hv e1 e16 e17)
              · exact good7 hr n0 n3 n4 n5 n7 n10 n12 n15 n16
        · rcases Classical.em (Fork G r 0 2) with e13|n13
          · have n4 : ¬ Arrow G r 1 2 := (fun e4 => no10 hg hr hv e4 e13)
            have n15 : ¬ Fork G r 1 2 := (fun e15 => no15 hg hr hv e13 e15)
            rcases Classical.em (Arrow G r 3 2) with e11|n11
            · exact good7 hr n0 n3 n4 (fun e5 => no74 hg hr hv e5 e11 e13) (fun e7 => no83 hg hr hv e7 e11 e13) (fun e10 => no91 hg hr hv e10 e11 e13) n12 n15 (fun e16 => no93 hg hr hv e11 e13 e16)
            · rcases Classical.em (Fork G r 2 3) with e17|n17
              · exact good7 hr n0 n3 n4 (fun e5 => no76 hg hr hv e5 e13 e17) (fun e7 => no85 hg hr hv e7 e13 e17) (fun e10 => no92 hg hr hv e10 e13 e17) n12 n15 (fun e16 => no95 hg hr hv e13 e16 e17)
              · rcases Classical.em (Arrow G r 3 0) with e9|n9
                · have n5 : ¬ Arrow G r 1 3 := (fun e5 => no11 hg hr hv e5 e9)
                  have n10 : ¬ Arrow G r 3 1 := (fun e10 => no12 hg hr hv e9 e10)
                  have n16 : ¬ Fork G r 1 3 := (fun e16 => no13 hg hr hv e9 e16)
                  rcases Classical.em (Arrow G r 2 3) with e8|n8
                  · exact good7 hr n0 n3 n4 n5 (fun e7 => no79 hg hr hv e7 e8 e9) n10 n12 n15 n16
                  · exact good20 hr n0 n1 n2 n3 n4 n5 n8 n10 n11 n12 n15 n16 n17
                · exact good18 hr n0 n1 n2 n3 n4 n9 n11 n12 n14 n15 n17
          · rcases Classical.em (Arrow G r 3 0) with e9|n9
            · have n5 : ¬ Arrow G r 1 3 := (fun e5 => no11 hg hr hv e5 e9)
              have n10 : ¬ Arrow G r 3 1 := (fun e10 => no12 hg hr hv e9 e10)
              have n16 : ¬ Fork G r 1 3 := (fun e16 => no13 hg hr hv e9 e16)
              rcases Classical.em (Arrow G r 2 3) with e8|n8
              · exact good7 hr n0 n3 (fun e4 => no68 hg hr hv e4 e8 e9) n5 (fun e7 => no79 hg hr hv e7 e8 e9) n10 n12 (fun e15 => no88 hg hr hv e8 e9 e15) n16
              · rcases Classical.em (Arrow G r 2 1) with e7|n7
                · exact good22 hr n0 n1 n2 n3 n5 n8 n10 (fun e11 => no81 hg hr hv e7 e9 e11) n12 n13 n16 (fun e17 => no82 hg hr hv e7 e9 e17)
                · exact good23 hr n0 n1 n2 n3 n5 n7 n8 n10 n12 n13 n14 n16
            · exact good19 hr n0 n1 n2 n3 n9 n12 n13 n14

end

end IdTheory.Discovered.Shape30

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape30.F IdTheory.Discovered.Shape30.C :=
  IdTheory.Discovered.Shape30.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape30.F IdTheory.Discovered.Shape30.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape30.necessary

#print axioms IdTheory.Discovered.Shape30.necessary
