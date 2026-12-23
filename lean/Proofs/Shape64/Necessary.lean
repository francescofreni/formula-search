import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape64

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b) P(b | t) (P(t | a, b, y) P(y | a)) / ((sum_{y} P(t | a, b, y) P(y | a)))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {3}) (.mul (.prob 3 {0}) (.div (.mul (.prob 0 {1, 2, 3}) (.prob 1 {2})) (.sum {1} (.mul (.prob 0 {1, 2, 3}) (.prob 1 {2})))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {A, B} in G) ∧ (({T} ⊥ {B} | {} in G) ∨ ({A} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {A} | {} in G))) ∨ (({T} ⊥ {B} | {A, Y} in G) ∧ ({A} ⊥ {Y} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({T} ⊥ {B} | {A, Y} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G[under T]) ∧ (({T} ⊥ {B} | {} in G) ∨ ({A} ⊥ {B} | {} in G))) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {T} | {B} in G) ∧ (({T} ⊥ {B} | {A, Y} in G) ∨ ({B} ⊥ {Y} | {A} in G)))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [1] [2] []))))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] [2, 1]) (.and (.dsep ⟨[], []⟩ [2] [1] [0]) (.dsep ⟨[], [0]⟩ [0] [1] []))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] [2, 1]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.and (.dsep ⟨[], [0]⟩ [0] [1] [2]) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [2] [3] []))))) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.and (.dsep ⟨[], []⟩ [2] [0] [3]) (.or (.dsep ⟨[], []⟩ [0] [3] [2, 1]) (.dsep ⟨[], []⟩ [3] [1] [2])))))))
/-!
The proof works directly with paths in the bound DAG. D i j stands for a
directed path with only hidden internal nodes. B i j stands for a hidden
source with such paths to both roles. Here "hidden" means outside the four
roles, even for vertices that may be observed in the larger model.

We first show that certain conjunctions of path facts contradict validity.
A plan gives each binary role at most two inputs. Each input is either a
role value, a shared fair bit, or blank. The chance of each output starts at
one half and changes by one tenth for each matching or mismatching input.
A plan can be implemented in the limit on any DAG supplying its paths.

For the converse part of the argument we use missing paths to separate
the moral graph by colouring its vertices. The final proof combines the
path exclusions and the separation certificates by propositional reasoning.
-/

/-! ### Binary role tables and exact evaluation at t = y = true -/

set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

noncomputable section
abbrev R := Fin 4
abbrev K := Fin 3
abbrev X := R → Bool
abbrev H := K → Bool

inductive Port
| blank
| obs (i : R)
| hid (k : K)

abbrev Plan := R → Port × Port

def Port.w (x : X) (h : H) (b : Bool) : Port → ℕ
| .blank => 1
| .obs i => if x i == b then 2 else 0
| .hid k => if h k == b then 2 else 0

def wt (p : Plan) (i : R) (x : X) (h : H) (b : Bool) : ℕ :=
  3 + (p i).1.w x h b + (p i).2.w x h b

def atom (p : Plan) (i : R) (x : X) (h : H) (b : Bool) : ℝ :=
  wt p i x h b / (10 : ℝ)

theorem w_sum (q : Port) (x : X) (h : H) : q.w x h true + q.w x h false = 2 := by
  cases q with
  | blank => rfl
  | obs i => cases e : x i <;> simp [Port.w, e]
  | hid i => cases e : h i <;> simp [Port.w, e]

theorem atom_norm (p : Plan) (i : R) (x : X) (h : H) : ∑ b, atom p i x h b = 1 := by
  have e : wt p i x h true + wt p i x h false = 10 := by
    unfold wt
    have := w_sum (p i).1 x h
    have := w_sum (p i).2 x h
    omega
  rw [Fintype.sum_bool, atom, atom, ← add_div, ← Nat.cast_add, e]
  norm_num

theorem wt_pos (p : Plan) (i : R) (x : X) (h : H) (b : Bool) : 0 < wt p i x h b := by
  unfold wt
  omega

-- Positive fractions allow all the comparisons below to reduce to natural arithmetic.
structure Fr where
  n : ℕ
  d : ℕ
  hn : 0 < n
  hd : 0 < d

namespace Fr
def val (a : Fr) : ℝ := a.n / (a.d : ℝ)
theorem npos (a : Fr) : (0:ℝ) < a.n := Nat.cast_pos.mpr a.hn
theorem dpos (a : Fr) : (0:ℝ) < a.d := Nat.cast_pos.mpr a.hd
theorem pos (a : Fr) : 0 < a.val := div_pos a.npos a.dpos

def mul (a b : Fr) : Fr :=
  ⟨a.n*b.n,a.d*b.d,Nat.mul_pos a.hn b.hn,Nat.mul_pos a.hd b.hd⟩
def div (a b : Fr) : Fr :=
  ⟨a.n*b.d,a.d*b.n,Nat.mul_pos a.hn b.hd,Nat.mul_pos a.hd b.hn⟩
def add (a b : Fr) : Fr :=
  ⟨a.n*b.d+a.d*b.n,a.d*b.d,Nat.add_pos_left (Nat.mul_pos a.hn b.hd) _,Nat.mul_pos a.hd b.hd⟩
def both (f : Bool → Fr) : Fr := add (f true) (f false)

theorem vmul (a b : Fr) : (mul a b).val = a.val * b.val := by
  simp only [val, mul, Nat.cast_mul, div_mul_div_comm]
theorem vdiv (a b : Fr) : (div a b).val = a.val / b.val := by
  simp only [val, div, Nat.cast_mul, div_div_eq_mul_div, div_mul_eq_mul_div, div_div]
theorem vboth (f : Bool → Fr) : (both f).val = ∑ b, (f b).val := by
  simp only [Fintype.sum_bool, both, add, val, Nat.cast_add, Nat.cast_mul,
    div_add_div _ _ (f true).dpos.ne' (f false).dpos.ne']

theorem cross {a b : Fr} (h : a.val = b.val) : a.n*b.d = b.n*a.d := by
  have e := (div_eq_div_iff a.dpos.ne' b.dpos.ne').mp h
  exact_mod_cast e
end Fr

def two (f : Bool → ℕ) := f true + f false
def cnt (p : Plan) (iv : Bool) (x : X) (h : H) : ℕ :=
  (if iv then 1 else wt p 0 x h (x 0)) * wt p 1 x h (x 1) *
    wt p 2 x h (x 2) * wt p 3 x h (x 3)

def cell (p : Plan) (iv : Bool) (x : X) : Fr :=
  ⟨two fun u => two fun v => two fun w => cnt p iv x ![u,v,w],
    if iv then 8000 else 80000, by
      have hp : ∀ h, 0 < cnt p iv x h := fun h => by
        unfold cnt
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by split <;> first | decide | apply wt_pos)
          (wt_pos ..)) (wt_pos ..)) (wt_pos ..)
      unfold two
      exact Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left (hp _) _) _) _
    , by split <;> decide⟩

open Fr (both)
def row (p : Plan) (t y a b : Bool) := cell p false ![t,y,a,b]
def ab (p : Plan) (a b : Bool) := both fun y => both fun t => row p t y a b
def ya (p : Plan) (y a : Bool) := both fun b => both fun t => row p t y a b
def tb (p : Plan) (t b : Bool) := both fun a => both fun y => row p t y a b
def raw (p : Plan) (y a b : Bool) :=
  ((row p true y a b).div (both fun t => row p t y a b)).mul
    ((ya p y a).div (both fun u => ya p u a))
def lhs (p : Plan) := both fun b => both fun a =>
  ((ab p a b).div (both fun c => ab p c b)).mul
    (((tb p true b).div (both (tb p true))).mul
      ((raw p true a b).div (both fun u => raw p u a b)))
def rhs (p : Plan) := both fun b => both fun a => cell p true ![true,true,a,b]
def checkPlan (p : Plan) : Bool := (lhs p).n * (rhs p).d != (rhs p).n * (lhs p).d

/-! ### Finite arithmetic of limits -/

-- Right limits at zero. Only the elementary finite arithmetic rules are needed.
def Small (P : ℝ → Prop) := ∃ d : ℝ, 0 < d ∧ ∀ e, 0 < e → e < d → P e

theorem Small.mono {P Q : ℝ → Prop} (h : Small P) (f : ∀ e, P e → Q e) : Small Q := by
  obtain ⟨d,hd,hp⟩ := h
  exact ⟨d,hd,fun e he h' => f e (hp e he h')⟩

theorem Small.and {P Q : ℝ → Prop} (h : Small P) (g : Small Q) :
    Small (fun e => P e ∧ Q e) := by
  obtain ⟨d,hd,hp⟩ := h
  obtain ⟨c,hc,hq⟩ := g
  exact ⟨min d c,lt_min hd hc,fun e he h' =>
    ⟨hp e he (lt_min_iff.mp h').1,hq e he (lt_min_iff.mp h').2⟩⟩

def Lim (f : ℝ → ℝ) (x : ℝ) : Prop := ∀ a : ℝ, 0 < a → Small fun e => |f e - x| < a

namespace Lim
variable {f g : ℝ → ℝ} {x y : ℝ}
theorem const (z : ℝ) : Lim (fun _ => z) z :=
  fun a ha => ⟨1,one_pos, fun _ _ _ => by simpa using ha⟩
theorem self : Lim (fun e => e) 0 :=
  fun a ha => ⟨a,ha,fun e he h => by simpa [abs_of_pos he]⟩

theorem add (hf : Lim f x) (hg : Lim g y) : Lim (fun e => f e + g e) (x+y) := by
  intro a ha
  apply ((hf _ (half_pos ha)).and (hg _ (half_pos ha))).mono
  intro e h
  rw [show f e + g e - (x+y) = (f e - x) + (g e - y) by ring]
  exact lt_of_le_of_lt (abs_add_le ..) (by linarith [h.1,h.2])

theorem mul (hf : Lim f x) (hg : Lim g y) : Lim (fun e => f e * g e) (x*y) := by
  intro a ha
  have hx := add_pos_of_nonneg_of_pos (abs_nonneg x) one_pos
  have hy := add_pos_of_nonneg_of_pos (abs_nonneg y) one_pos
  apply (((hf 1 one_pos).and (hf _ (div_pos (half_pos ha) hy))).and
    (hg _ (div_pos (half_pos ha) hx))).mono
  rintro e ⟨⟨h,hf'⟩,hg'⟩
  have hb : |f e| ≤ |x| + 1 := by
    have t := abs_add_le x (f e - x)
    rw [add_sub_cancel] at t
    linarith
  have h1 := (lt_div_iff₀ hy).mp hf'
  have h2 := (lt_div_iff₀ hx).mp hg'
  rw [show f e * g e - x*y = (f e - x)*y + (g e - y)*f e by ring]
  apply lt_of_le_of_lt (abs_add_le ..)
  rw [abs_mul, abs_mul]
  linarith [mul_le_mul_of_nonneg_left hb (abs_nonneg (g e - y)), abs_nonneg (f e - x)]

theorem inv (hg : Lim g y) (hy : 0 < y) : Lim (fun e => (g e)⁻¹) y⁻¹ := by
  intro a ha
  apply ((hg _ (half_pos hy)).and (hg _ (mul_pos ha (mul_pos (half_pos hy) hy)))).mono
  rintro e ⟨h,h'⟩
  have he : y/2 < g e := by linarith [(abs_lt.mp h).1]
  have hp := lt_trans (half_pos hy) he
  change |(g e)⁻¹ - y⁻¹| < a
  rw [← one_div, ← one_div, div_sub_div _ _ hp.ne' hy.ne', one_mul, mul_one, abs_div,
    abs_of_pos (mul_pos hp hy), abs_sub_comm]
  exact (div_lt_iff₀ (mul_pos hp hy)).mpr
    (lt_trans h' (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right he hy) ha))

theorem div (hf : Lim f x) (hg : Lim g y) (hy : 0 < y) :
    Lim (fun e => f e / g e) (x/y) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hy)

theorem sum {α : Type} (s : Finset α) {u : ℝ → α → ℝ} {v : α → ℝ}
    (h : ∀ i, Lim (fun e => u e i) (v i)) : Lim (fun e => ∑ i ∈ s, u e i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const 0
  | @insert i s hi ih => simp only [sum_insert hi]; exact (h i).add ih

theorem prod {α : Type} (s : Finset α) {u : ℝ → α → ℝ} {v : α → ℝ}
    (h : ∀ i, Lim (fun e => u e i) (v i)) : Lim (fun e => ∏ i ∈ s, u e i) (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact const 1
  | @insert i s hi ih => simp only [prod_insert hi]; exact (h i).mul ih

theorem eq (hf : Lim f x) (hg : Lim g y) (heq : ∀ e, 0 < e → e < 1 → f e = g e) :
    x = y := by
  by_contra h
  have hp := half_pos (abs_pos.mpr (sub_ne_zero.mpr h))
  obtain ⟨d,hd,hh⟩ := (hf _ hp).and (hg _ hp)
  let e := min d 1 / 2
  have he : 0 < e := half_pos (lt_min hd one_pos)
  obtain ⟨hed,he1⟩ : e < d ∧ e < 1 := lt_min_iff.mp (half_lt_self (lt_min hd one_pos))
  obtain ⟨h1,h2⟩ := hh e he hed
  rw [heq e he he1, abs_sub_comm] at h1
  linarith [abs_sub_le x (g e) y]
end Lim

/-! ### Passing a validity equality to the limit of the four role margins -/

def Fits (f : ℝ → ℝ) (q : Fr) := Lim f q.val
theorem Fits.mul {f g : ℝ → ℝ} {a b : Fr} (h : Fits f a) (k : Fits g b) :
    Fits (fun e => f e * g e) (a.mul b) := by
  rw [Fits, Fr.vmul]
  exact Lim.mul h k
theorem Fits.div {f g : ℝ → ℝ} {a b : Fr} (h : Fits f a) (k : Fits g b) :
    Fits (fun e => f e / g e) (a.div b) := by
  rw [Fits, Fr.vdiv]
  exact Lim.div h k b.pos

section
variable {n : ℕ} {r : R → Fin n} {V : Fin n → Type}
abbrev Asn {n : ℕ} (V : Fin n → Type) := ∀ i, V i
variable (s : ∀ i, V (r i) ≃ Bool)
def readAt (z : Asn V) : X := fun i => s i (z (r i))
def putAt (z : Asn V) (i : R) (b : Bool) : Asn V :=
  Function.update z (r i) ((s i).symm b)

@[simp] theorem read_put (z : Asn V) (i : R) (b : Bool) : readAt s (putAt s z i b) i = b := by
  simp [readAt, putAt]
theorem read_other (hr : Function.Injective r) {j i : R} (hne : j ≠ i)
    (z : Asn V) (b : Bool) : readAt s (putAt s z i b) j = readAt s z j := by
  simp [readAt, putAt, hr.ne hne]
theorem read_all (hr : Function.Injective r) (z : Asn V) (i j : R) (b : Bool) :
    readAt s (putAt s z i b) j = if j = i then b else readAt s z j := by
  split
  · subst j; simp
  · exact read_other s hr ‹_› z b

variable [∀ i, Fintype (V i)]
theorem fits_sum (i : R) (z : Asn V) (f : ℝ → Asn V → ℝ) (q : Bool → Fr)
    (h : ∀ b, Fits (fun e => f e (putAt s z i b)) (q b)) :
    Fits (fun e => ∑ a : V (r i), f e (Function.update z (r i) a)) (both q) := by
  rw [Fits, Fr.vboth]
  have he (e : ℝ) : (∑ a : V (r i), f e (Function.update z (r i) a)) =
      ∑ b, f e (putAt s z i b) := (Fintype.sum_equiv (s i).symm _ _ (fun _ => rfl)).symm
  simp only [he]
  exact Lim.sum univ (u := fun e b => f e (putAt s z i b)) h

variable [∀ i, DecidableEq (V i)]
theorem less (i : R) (z : Asn V) {S : Finset (Fin n)} (hi : r i ∉ S)
    {P : ℝ → Asn V → ℝ} {q : Bool → Fr}
    (h : ∀ b, Fits (fun e => marg (P e) (insert (r i) S) (putAt s z i b)) (q b)) :
    Fits (fun e => marg (P e) S z) (both q) := by
  have hh := fits_sum s i z (fun e z' => marg (P e) (insert (r i) S) z') q h
  simp only [sum_marg_insert _ hi] at hh
  exact hh

theorem all4 (x : X) : ![x 0, x 1, x 2, x 3] = x := by
  funext i
  revert i
  rw [Fin.forall_fin_succ,Fin.forall_fin_succ,Fin.forall_fin_succ,Fin.forall_fin_succ]
  exact ⟨rfl,rfl,rfl,rfl,fun i => i.elim0⟩

def four (r : R → Fin n) := ({r 0, r 1, r 2, r 3} : Finset (Fin n))

theorem off_single (i : Fin n) (z : Asn V) (f : Asn V → ℝ) :
    ∑ w ∈ off {i} z, f w = ∑ b, f (Function.update z i b) := by
  change ∑ w ∈ off (insert i ∅) z, f w = _
  rw [sum_off_insert (notMem_empty i), off_empty, sum_singleton]

theorem eval_limit (hr : Function.Injective r) (p : Plan) (P : Bool → ℝ → Asn V → ℝ)
    (full : ∀ iv z, Fits (fun e => marg (P iv e) (four r) z) (cell p iv (readAt s z)))
    (z : Asn V) (ht : readAt s z 0 = true) (hy : readAt s z 1 = true)
    (valid : ∀ e, 0 < e → e < 1 →
      (F.map r).eval (P false e) z = marg (P true e) {r 0,r 1} z) :
    checkPlan p = false := by
  have obs (w : Asn V) : Fits (fun e => marg (P false e) (four r) w)
      (row p (readAt s w 0) (readAt s w 1) (readAt s w 2) (readAt s w 3)) := by
    rw [row, all4]; exact full _ _
  have hyab (w : Asn V) : Fits (fun e => marg (P false e) {r 1,r 2,r 3} w)
      (both fun t => row p t (readAt s w 1) (readAt s w 2) (readAt s w 3)) := by
    apply less s 0 w (by simp [hr.eq_iff])
    intro b
    simpa [four, read_all s hr] using obs (putAt s w 0 b)
  have hab (w : Asn V) : Fits (fun e => marg (P false e) {r 2,r 3} w)
      (ab p (readAt s w 2) (readAt s w 3)) := by
    apply less s 1 w (by simp [hr.eq_iff])
    intro b
    simpa [read_all s hr] using hyab (putAt s w 1 b)
  have hb (w : Asn V) : Fits (fun e => marg (P false e) {r 3} w)
      (both fun a => ab p a (readAt s w 3)) := by
    apply less s 2 w (by simp [hr.eq_iff])
    intro b
    simpa [read_all s hr] using hab (putAt s w 2 b)
  have hya (w : Asn V) : Fits (fun e => marg (P false e) {r 1,r 2} w)
      (ya p (readAt s w 1) (readAt s w 2)) := by
    apply less s 3 w (by simp [hr.eq_iff])
    intro b
    rw [show ({r 3,r 1,r 2} : Finset (Fin n)) = {r 1,r 2,r 3} by ext; simp only [mem_insert,mem_singleton]; tauto]
    simpa [read_all s hr] using hyab (putAt s w 3 b)
  have ha (w : Asn V) : Fits (fun e => marg (P false e) {r 2} w)
      (both fun y => ya p y (readAt s w 2)) := by
    apply less s 1 w (by simp [hr.eq_iff])
    intro b
    simpa [read_all s hr] using hya (putAt s w 1 b)
  have htab (w : Asn V) : Fits (fun e => marg (P false e) {r 0,r 2,r 3} w)
      (both fun y => row p (readAt s w 0) y (readAt s w 2) (readAt s w 3)) := by
    apply less s 1 w (by simp [hr.eq_iff])
    intro b
    simpa [read_all s hr, four, insert_comm] using obs (putAt s w 1 b)
  have htb (w : Asn V) : Fits (fun e => marg (P false e) {r 0,r 3} w)
      (tb p (readAt s w 0) (readAt s w 3)) := by
    apply less s 2 w (by simp [hr.eq_iff])
    intro b
    simpa [read_all s hr, insert_comm] using htab (putAt s w 2 b)
  have ht' (w : Asn V) : Fits (fun e => marg (P false e) {r 0} w)
      (both (tb p (readAt s w 0))) := by
    apply less s 3 w (by simp [hr.eq_iff])
    intro b
    simpa [read_all s hr, pair_comm] using htb (putAt s w 3 b)
  let f := fun e (w : Asn V) => cond (P false e) {r 0} {r 1,r 2,r 3} w *
    cond (P false e) {r 1} {r 2} w
  have hu (w : Asn V) (h : readAt s w 0 = true) :
      Fits (fun e => f e w) (raw p (readAt s w 1) (readAt s w 2) (readAt s w 3)) := by
    simpa only [f, cond, singleton_union, four, h, raw] using
      ((obs w).div (hyab w)).mul ((hya w).div (ha w))
  have hd (w : Asn V) (h : readAt s w 0 = true) :
      Fits (fun e => ∑ u ∈ off {r 1} w, f e u)
        (both fun y => raw p y (readAt s w 2) (readAt s w 3)) := by
    simp only [off_single]
    apply fits_sum s 1 w f
    intro b
    simpa [read_all s hr] using hu (putAt s w 1 b) (by simp [read_all s hr, h])
  have left : Fits (fun e => (F.map r).eval (P false e) z) (lhs p) := by
    simp only [F, Formula.map, image_insert, image_singleton, Formula.eval_sum, Formula.eval_mul,
      Formula.eval_div, Formula.eval_prob]
    change Fits (fun e => ∑ w ∈ off {r 2,r 3} z, cond (P false e) {r 2} {r 3} w *
      (cond (P false e) {r 3} {r 0} w * (f e w / ∑ u ∈ off {r 1} w, f e u))) (lhs p)
    simp only [sum_off_insert (show r 2 ∉ ({r 3} : Finset (Fin n)) by simp [hr.eq_iff]),
      off_single (r 3), lhs]
    refine fits_sum s 3 z (fun e w => ∑ a, cond (P false e) {r 2} {r 3} (Function.update w (r 2) a) *
      (cond (P false e) {r 3} {r 0} (Function.update w (r 2) a) *
      (f e (Function.update w (r 2) a) / ∑ u ∈ off {r 1} (Function.update w (r 2) a), f e u))) _ ?_
    intro b
    refine fits_sum s 2 _ (fun e w => cond (P false e) {r 2} {r 3} w *
      (cond (P false e) {r 3} {r 0} w * (f e w / ∑ u ∈ off {r 1} w, f e u))) _ ?_
    intro a
    let w := putAt s (putAt s z 3 b) 2 a
    have h : readAt s w 0 = true := by simp [w, read_all s hr,ht]
    simpa [cond, pair_comm, w, read_all s hr, ht, hy] using
      ((hab w).div (hb w)).mul (((htb w).div (ht' w)).mul ((hu w h).div (hd w h)))
  have right : Fits (fun e => marg (P true e) {r 0,r 1} z) (rhs p) := by
    apply less s 3 z (by simp [hr.eq_iff])
    intro b
    apply less s 2 _ (by simp [hr.eq_iff])
    intro a
    have hx : readAt s (putAt s (putAt s z 3 b) 2 a) = ![true,true,a,b] := by
      rw [← all4 (readAt s _)]
      simp [read_all s hr, ht, hy]
    have he : four r = {r 2, r 3, r 0, r 1} := by ext; simp only [four,mem_insert,mem_singleton]; tauto
    simpa only [hx, he] using full true (putAt s (putAt s z 3 b) 2 a)
  simp [checkPlan, Fr.cross (a := lhs p) (b := rhs p) (Lim.eq left right valid)]
end

/-! ### Encoding role values and shared bits along paths -/

section
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

def Hidden (r : R → Fin n) (u : Fin n) : Prop := ∀ i, u ≠ r i

-- A path with no internal role.
inductive Link (G : Graph (Fin n)) (r : R → Fin n) (u : Fin n) : Fin n → Prop
| edge {v} : u ∈ G v → Link G r u v
| step {w v} : Link G r u w → Hidden r w → w ∈ G v → Link G r u v

def D (G : Graph (Fin n)) (r : R → Fin n) (i j : R) := Link G r (r i) (r j)
def B (G : Graph (Fin n)) (r : R → Fin n) (i j : R) :=
  ∃ u, Hidden r u ∧ Link G r u (r i) ∧ Link G r u (r j)

theorem Link.lt {u v : Fin n} (h : Link G r u v) {rank : Fin n → ℕ}
    (hG : ∀ i, ∀ j ∈ G i, rank j < rank i) : rank u < rank v := by
  induction h with
  | edge he => exact hG _ _ he
  | step _ _ he ih => exact lt_trans ih (hG _ _ he)

def Ready (G : Graph (Fin n)) (r : R → Fin n) (src : K → Fin n) (i : R) : Port → Prop
| .blank => True
| .obs j => D G r j i
| .hid k => Hidden r (src k) ∧ Link G r (src k) (r i)

def Wired (G : Graph (Fin n)) (r : R → Fin n) (src : K → Fin n) (p : Plan) :=
  ∀ i, Ready G r src i (p i).1 ∧ Ready G r src i (p i).2

open Classical in
def width (r : R → Fin n) (u : Fin n) : ℕ :=
  if Hidden r u then Fintype.card (X × H) else Fintype.card Bool

abbrev Space (r : R → Fin n) (u : Fin n) := Fin (width r u)

theorem width_pos (r : R → Fin n) (u : Fin n) : 0 < width r u := by
  unfold width
  split <;> exact Fintype.card_pos

def see (r : R → Fin n) (u : Fin n) (h : ¬ Hidden r u) : Space r u ≃ Bool :=
  (finCongr (show width r u = Fintype.card Bool by simp [width,h])).trans (Fintype.equivFin Bool).symm

def storeBits (r : R → Fin n) (u : Fin n) (h : Hidden r u) : Space r u ≃ X × H :=
  (finCongr (show width r u = Fintype.card (X × H) by simp [width,h])).trans (Fintype.equivFin _).symm

theorem vis (r : R → Fin n) (i : R) : ¬ Hidden r (r i) := fun h => h i rfl
def seeR (r : R → Fin n) (i : R) := see r (r i) (vis r i)
def indexR (r : R → Fin n) (u : Fin n) := Function.invFun r u

variable (G r) (src : K → Fin n)
open Classical in
def packet (x : X) (h : H) (u : Fin n) : X × H :=
  (fun i => if Link G r (r i) u then x i else false,
   fun k => if src k = u ∨ Hidden r (src k) ∧ Link G r (src k) u then h k else false)

open Classical in
def enc (x : X) (h : H) : Asn (Space r) := fun u =>
  if hu : Hidden r u then (storeBits r u hu).symm (packet G r src x h u)
  else (see r u hu).symm (x (indexR r u))

variable {G r src} {x y : X} {h g : H}
theorem read_enc (hr : Function.Injective r) (G : Graph (Fin n)) (src : K → Fin n)
    (x : X) (h : H) : readAt (seeR r) (enc G r src x h) = x := by
  funext i
  simp [enc, readAt, vis, seeR, indexR, Function.leftInverse_invFun hr i]

theorem packet_eq {u : Fin n} (hu : Hidden r u)
    (he : enc G r src x h u = enc G r src y g u) :
    packet G r src x h u = packet G r src y g u := by
  simpa [enc,hu] using he

def Agrees (G : Graph (Fin n)) (u : Fin n) (z w : Asn (Space r)) :=
  ∀ v ∈ G u, z v = w v

theorem obs_link (hr : Function.Injective r) {u : Fin n}
    (he : Agrees G u (enc G r src x h) (enc G r src y g)) {i : R}
    (hl : Link G r (r i) u) : x i = y i := by
  cases hl with
  | edge hd =>
    have a := congrArg (seeR r i) (he _ hd)
    change readAt (seeR r) (enc G r src x h) i = readAt (seeR r) (enc G r src y g) i at a
    rwa [read_enc hr,read_enc hr] at a
  | step ha hw hd =>
    have a := congrFun (congrArg Prod.fst (packet_eq hw (he _ hd))) i
    simpa [packet,ha] using a

theorem hid_link {u : Fin n}
    (he : Agrees G u (enc G r src x h) (enc G r src y g)) {k : K}
    (hk : Hidden r (src k)) (hl : Link G r (src k) u) : h k = g k := by
  cases hl with
  | edge hd =>
    have a := congrFun (congrArg Prod.snd (packet_eq hk (he _ hd))) k
    simpa [packet] using a
  | step ha hw hd =>
    have a := congrFun (congrArg Prod.snd (packet_eq hw (he _ hd))) k
    simpa [packet,ha,hk] using a

-- Unused random bits can be based at a visible node. Only bits based at
-- hidden nodes need to be copied into packets.
theorem port_eq (hr : Function.Injective r) {i : R}
    (he : Agrees G (r i) (enc G r src x h) (enc G r src y g))
    (b : Bool) (q : Port) (hq : Ready G r src i q) : q.w x h b = q.w y g b := by
  cases q with
  | blank => rfl
  | obs j => simp [Port.w, obs_link hr he (i := j) hq]
  | hid k => simp [Port.w, hid_link he (k := k) hq.1 hq.2]

variable (G r src) (p : Plan)
open Classical in
def ideal (u : Fin n) (x : X) (h : H) (v : Space r u) : ℝ :=
  if hu : Hidden r u then (if v = enc G r src x h u then 1 else 0)
  else atom p (indexR r u) x h (see r u hu v)

variable {G r src p}
theorem ideal_role (hr : Function.Injective r) (G : Graph (Fin n)) (src : K → Fin n)
    (p : Plan) (i : R) (x : X) (h : H) (v : Space r (r i)) :
    ideal G r src p (r i) x h v = atom p i x h (seeR r i v) := by
  simp [ideal,vis,indexR,Function.leftInverse_invFun hr i,seeR]

theorem ideal_eq (hr : Function.Injective r) (hp : Wired G r src p)
    {u : Fin n} (he : Agrees G u (enc G r src x h) (enc G r src y g))
    (hu : ∀ k, src k = u → h k = g k) :
    ideal G r src p u x h = ideal G r src p u y g := by
  funext v
  by_cases hh : Hidden r u
  · have hpack : packet G r src x h u = packet G r src y g u := by
      apply Prod.ext
      · funext i
        simp only [packet]
        split
        · exact obs_link hr he ‹_›
        · rfl
      · funext k
        simp only [packet]
        split
        · rename_i hpath
          rcases hpath with hu'|hl
          · exact hu _ hu'
          · exact hid_link he hl.1 hl.2
        · rfl
    simp [ideal,hh,enc,hpack]
  · unfold Hidden at hh
    obtain ⟨i,rfl⟩ := not_forall.mp hh |>.imp (fun _ e => not_not.mp e)
    rw [ideal_role hr,ideal_role hr]
    unfold atom wt
    rw [port_eq hr he _ _ (hp i).1, port_eq hr he _ _ (hp i).2]
end


/-! ### Local conditional tables and strictly positive perturbations -/

section
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n} {src : K → Fin n} {p : Plan}

def avg {α : Type} [Fintype α] (f : α → ℝ) := (∑ a, f a) / Fintype.card α
theorem avg_const {α : Type} [Fintype α] [Nonempty α] (a : ℝ) : avg (fun _ : α => a) = a := by
  have h : (0:ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  simp [avg, nsmul_eq_mul, mul_comm _ a, h.ne']

theorem avg_sum {α β : Type} [Fintype α] (s : Finset β) (f : α → β → ℝ) :
    ∑ b ∈ s, avg (fun a => f a b) = avg (fun a => ∑ b ∈ s, f a b) := by
  unfold avg
  rw [← sum_div, sum_comm]

theorem prod_avg {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (f : β → α → ℝ) :
    ∏ b, avg (f b) = avg (fun a : β → α => ∏ b, f b (a b)) := by
  simp only [avg, prod_div_distrib, Fintype.prod_sum f, prod_const, card_univ,
    Fintype.card_fun, Nat.cast_pow]

def pick (src : K → Fin n) (w : Fin n → H) : H := fun k => w (src k) k

def flipH (a : H) : Equiv.Perm H where
  toFun b i := b i ^^ a i
  invFun b i := b i ^^ a i
  left_inv b := by funext i; simp
  right_inv b := by funext i; simp

theorem pick_uniform (src : K → Fin n) (f : H → ℝ) :
    avg (fun w => f (pick src w)) = avg f := by
  have h1 (a : H) : avg (fun w => f (flipH a (pick src w))) = avg (fun w => f (pick src w)) := by
    unfold avg
    exact congrArg (· / (Fintype.card (Fin n → H) : ℝ))
      ((Equiv.piCongrRight fun _ : Fin n => flipH a).sum_comp (fun w => f (pick src w)))
  have h2 (w : Fin n → H) : avg (fun a => f (flipH a (pick src w))) = avg f := by
    unfold avg
    congr 1
    apply Fintype.sum_equiv (flipH (pick src w))
    intro a
    congr 1
    funext k
    exact Bool.xor_comm _ _
  calc
    _ = avg (fun a => avg (fun w => f (flipH a (pick src w)))) := by simp only [h1, avg_const]
    _ = avg (fun w => avg (fun a => f (flipH a (pick src w)))) := by
      unfold avg
      rw [← sum_div, ← sum_div, sum_comm, div_div, div_div, mul_comm]
    _ = _ := by simp only [h2,avg_const]

variable (G r src p)
def matchPar (u : Fin n) (z : Asn (Space r)) (b : H) (q : X × H) :=
  Agrees G u z (enc G r src q.1 q.2) ∧ ∀ k, src k = u → q.2 k = b k

def table (u : Fin n) (z : Asn (Space r)) (b : H) :=
  let q := Classical.epsilon (matchPar G r src u z b)
  ideal G r src p u q.1 q.2

def cpt0 (u : Fin n) (z : Asn (Space r)) (v : Space r u) :=
  avg fun b => table G r src p u z b v

variable {G r src p}
theorem table_eq (hr : Function.Injective r) (hp : Wired G r src p)
    {u : Fin n} {z : Asn (Space r)} {x : X} {w : Fin n → H}
    (he : Agrees G u z (enc G r src x (pick src w))) :
    table G r src p u z (w u) = ideal G r src p u x (pick src w) := by
  have ex : ∃ q, matchPar G r src u z (w u) q :=
    ⟨(x,pick src w),he,fun k hk => by simp [pick,hk]⟩
  obtain ⟨h1,h2⟩ := Classical.epsilon_spec ex
  exact ideal_eq hr hp (fun i hi => (h1 i hi).symm.trans (he i hi))
    (fun k hk => by rw [h2 k hk]; simp [pick,hk])

theorem cpt0_local (src : K → Fin n) (p : Plan) {u : Fin n} {z z' : Asn (Space r)}
    (he : Agrees G u z z') : cpt0 G r src p u z = cpt0 G r src p u z' := by
  have eq (b : H) : matchPar G r src u z b = matchPar G r src u z' b := by
    funext q
    unfold matchPar Agrees
    congr 1
    apply propext
    exact forall₂_congr fun i hi => by rw [he i hi]
  funext v
  unfold cpt0
  apply congrArg avg
  funext b
  simp only [table,eq]

theorem ideal_norm (G : Graph (Fin n)) (r : R → Fin n) (src : K → Fin n) (p : Plan)
    (u : Fin n) (x : X) (h : H) : ∑ v, ideal G r src p u x h v = 1 := by
  by_cases hu : Hidden r u
  · simp [ideal,hu]
  · simp only [ideal,dite_eq_right hu]
    exact ((see r u hu).sum_comp (atom p (indexR r u) x h)).trans (atom_norm ..)

theorem cpt0_norm (G : Graph (Fin n)) (r : R → Fin n) (src : K → Fin n) (p : Plan)
    (u : Fin n) (z : Asn (Space r)) : ∑ v, cpt0 G r src p u z v = 1 := by
  unfold cpt0
  rw [avg_sum univ (table G r src p u z)]
  simp only [table,ideal_norm,avg_const]

theorem cpt0_nn (G : Graph (Fin n)) (r : R → Fin n) (src : K → Fin n) (p : Plan)
    (u : Fin n) (z : Asn (Space r)) (v : Space r u) : 0 ≤ cpt0 G r src p u z v := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg
  intro b _
  simp only [table,ideal]
  split
  · split <;> norm_num
  · exact div_nonneg (Nat.cast_nonneg _) (by norm_num)

variable (G r src p)
def smooth (e : ℝ) (u : Fin n) (z : Asn (Space r)) (v : Space r u) :=
  (1-e) * cpt0 G r src p u z v + e / (width r u : ℝ)

def positiveModel (e : ℝ) (he : 0 < e) (he1 : e < 1) : Model G (Space r) where
  cpt := smooth G r src p e
  local_ u z z' h := by funext v; unfold smooth; rw [cpt0_local src p (G := G) (u := u) h]
  pos u z v := add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr he1.le) (cpt0_nn ..)) (div_pos he (Nat.cast_pos.mpr (width_pos r u)))
  norm u z := by
    have hw : (0:ℝ) < width r u := Nat.cast_pos.mpr (width_pos r u)
    simp only [smooth, sum_add_distrib, ← mul_sum, cpt0_norm, mul_one, sum_const, nsmul_eq_mul,
      card_univ, Space, Fintype.card_fin]
    rw [mul_div_cancel₀ _ hw.ne']
    ring

def factor (r : R → Fin n) (iv : Bool) (u : Fin n) (v : ℝ) :=
  if iv = true ∧ u = r 0 then 1 else v

def law (iv : Bool) (e : ℝ) (z : Asn (Space r)) :=
  ∏ u, factor r iv u (smooth G r src p e u z (z u))

def law0 (iv : Bool) (z : Asn (Space r)) :=
  ∏ u, factor r iv u (cpt0 G r src p u z (z u))

theorem law_limit (iv : Bool) (z : Asn (Space r)) :
    Lim (fun e => marg (law G r src p iv e) (four r) z) (marg (law0 G r src p iv) (four r) z) := by
  unfold marg
  apply Lim.sum
  intro w
  unfold law law0
  apply Lim.prod
  intro u
  unfold factor
  by_cases h : iv = true ∧ u = r 0
  · simp only [ite_eq_left h]; exact Lim.const _
  simp only [ite_eq_right h]
  have h1 : Lim (fun e => 1-e) 1 := by
    simpa [sub_eq_add_neg] using (Lim.const 1).add ((Lim.const (-1)).mul Lim.self)
  have hw : (0:ℝ) < width r u := Nat.cast_pos.mpr (width_pos r u)
  simpa [smooth] using (h1.mul (Lim.const (cpt0 G r src p u w (w u)))).add
    (Lim.self.div (Lim.const _) hw)

theorem effect_law (e : ℝ) (he : 0 < e) (he1 : e < 1) (z : Asn (Space r)) :
    (positiveModel G r src p e he he1).effect (r 0) (r 1) z =
      marg (law G r src p true e) {r 0,r 1} z := by
  have hprod (w : Asn (Space r)) : law G r src p true e w =
      ∏ u ∈ univ \ {r 0}, smooth G r src p e u w (w u) := by
    unfold law
    rw [show univ \ {r 0} = univ.filter (fun i => ¬ i = r 0) by ext; simp, prod_filter]
    simp [factor]
  unfold Model.effect marg
  rw [sum_filter, sum_filter]
  apply sum_congr rfl
  intro w _
  simp [Model.doJoint,positiveModel,hprod]
  split_ifs <;> simp_all
end


/-! ### Evaluation of the limiting margins by averaging over independent bits -/

section
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n} {src : K → Fin n} {p : Plan}

def compact (p : Plan) (iv : Bool) (x : X) (h : H) :=
  ∏ i, if iv = true ∧ i = 0 then 1 else atom p i x h (x i)

theorem sum_cons {m : ℕ} (f : (Fin (m+1) → Bool) → ℝ) :
    ∑ v, f v = ∑ b : Bool, ∑ w : Fin m → Bool, f (Matrix.vecCons b w) := by
  rw [← (Fin.consEquiv (n := m) (fun _ => Bool)).sum_comp f, Fintype.sum_prod_type]
  rfl

theorem compact_avg (p : Plan) (iv : Bool) (x : X) :
    avg (compact p iv x) = (cell p iv x).val := by
  have eq (h : H) : compact p iv x h = (cnt p iv x h : ℝ) / (if iv then 1000 else 10000) := by
    cases iv <;> norm_num [compact,Fin.prod_univ_four,atom,cnt]
    ring
  have hs (f : H → ℝ) : ∑ h, f h =
      ∑ a, ∑ b, ∑ c, f ![a,b,c] := by
    simp only [H,K,sum_cons,Fintype.sum_unique]
    congr! 8
  have hc : Fintype.card H = 8 := by norm_num [H,K,Fintype.card_pi_const]
  rw [avg,hs,hc]
  simp only [eq, Fintype.sum_bool, Fr.val,cell,two,Nat.cast_add, ← add_div, div_div]
  cases iv <;> norm_num

def sample (G : Graph (Fin n)) (r : R → Fin n) (src : K → Fin n) (p : Plan)
    (iv : Bool) (w : Fin n → H) (z : Asn (Space r)) :=
  ∏ u, factor r iv u (table G r src p u z (w u) (z u))

theorem sample_avg (G : Graph (Fin n)) (r : R → Fin n) (src : K → Fin n) (p : Plan)
    (iv : Bool) (z : Asn (Space r)) :
    law0 G r src p iv z = avg (fun w => sample G r src p iv w z) := by
  unfold sample
  rw [← prod_avg (fun u b => factor r iv u (table G r src p u z b (z u)))]
  apply prod_congr rfl
  intro u _
  by_cases hu : iv = true ∧ u = r 0
  · simp [factor,hu,avg_const]
  · simp only [factor,ite_eq_right hu,cpt0]

theorem sample_enc (hr : Function.Injective r) (hp : Wired G r src p)
    (iv : Bool) (w : Fin n → H) (x : X) :
    sample G r src p iv w (enc G r src x (pick src w)) = compact p iv x (pick src w) := by
  let z := enc G r src x (pick src w)
  let f := fun u => factor r iv u (table G r src p u z (w u) (z u))
  have ht (u : Fin n) : table G r src p u z (w u) = ideal G r src p u x (pick src w) :=
    table_eq hr hp (fun _ _ => rfl)
  have hh : ∏ u ∈ univ.image r, f u = ∏ u, f u := by
    apply prod_subset (subset_univ _)
    intro u _ hu
    have hhid : Hidden r u := fun i hi => hu (mem_image.mpr ⟨i,mem_univ _,hi.symm⟩)
    simp [f,ht,ideal,hhid,factor,z]
  change ∏ u, f u = _
  rw [← hh,prod_image hr.injOn]
  apply prod_congr rfl
  intro i _
  have h : seeR r i (z (r i)) = x i := congrFun (read_enc hr G src x (pick src w)) i
  simp only [f,ht,ideal_role hr,h,factor,hr.eq_iff]

theorem four_mem (r : R → Fin n) (i : R) : r i ∈ four r := by
  revert i
  simp [four,Fin.forall_fin_succ]

theorem sample_unique (hG : Acyclic G) (hr : Function.Injective r) (hp : Wired G r src p)
    (iv : Bool) (w : Fin n → H) (z v : Asn (Space r))
    (hv : ∀ u ∈ four r, v u = z u) (hn : sample G r src p iv w v ≠ 0) :
    v = enc G r src (readAt (seeR r) z) (pick src w) := by
  obtain ⟨rank,hh⟩ := hG
  let x := readAt (seeR r) z
  let y := enc G r src x (pick src w)
  have hvy (i : R) : v (r i) = y (r i) := by
    rw [hv _ (four_mem r i)]
    exact (seeR r i).injective (congrFun (read_enc hr G src x (pick src w)).symm i)
  have h : ∀ m u, rank u = m → v u = y u := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro u hu
      by_cases hhid : Hidden r u
      · have he : Agrees G u v y := fun a ha => ih (rank a) (hu ▸ hh _ _ ha) a rfl
        by_contra hne
        apply hn
        apply prod_eq_zero (mem_univ u)
        rw [table_eq hr hp he]
        simp [factor,hhid 0,ideal,hhid,show v u ≠ enc G r src x (pick src w) u from hne]
      · unfold Hidden at hhid
        obtain ⟨i,hi⟩ := not_forall.mp hhid
        rw [not_not.mp hi]
        exact hvy i
  exact funext fun u => h _ u rfl

theorem sample_marg (hG : Acyclic G) (hr : Function.Injective r) (hp : Wired G r src p)
    (iv : Bool) (w : Fin n → H) (z : Asn (Space r)) :
    marg (sample G r src p iv w) (four r) z =
      compact p iv (readAt (seeR r) z) (pick src w) := by
  let x := readAt (seeR r) z
  let y := enc G r src x (pick src w)
  have hy (i : R) : y (r i) = z (r i) :=
    (seeR r i).injective (congrFun (read_enc hr G src x (pick src w)) i)
  unfold marg
  rw [sum_eq_single_of_mem y]
  · exact sample_enc hr hp iv w x
  · simp only [mem_filter,mem_univ,true_and,four,mem_insert,mem_singleton,forall_eq_or_imp]
    exact ⟨hy 0,hy 1,hy 2,by rintro _ rfl; exact hy 3⟩
  · intro v hv hne
    by_contra hn
    simp only [mem_filter,mem_univ,true_and] at hv
    exact hne (sample_unique hG hr hp iv w z v hv hn)

theorem law_full (hG : Acyclic G) (hr : Function.Injective r) (hp : Wired G r src p)
    (iv : Bool) (z : Asn (Space r)) :
    Fits (fun e => marg (law G r src p iv e) (four r) z) (cell p iv (readAt (seeR r) z)) := by
  have eq : marg (law0 G r src p iv) (four r) z =
      avg (fun w => marg (sample G r src p iv w) (four r) z) := by
    unfold marg
    simp only [sample_avg]
    exact avg_sum _ (sample G r src p iv)
  rw [Fits, ← compact_avg, ← pick_uniform src, ← funext (fun w => sample_marg hG hr hp iv w z), ← eq]
  exact law_limit G r src p iv z

theorem obstruction (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (p : Plan) (bad : checkPlan p = true) (src : K → Fin n) (hp : Wired G r src p) : False := by
  let z := enc G r src (fun _ => true) (fun _ => false)
  have ht : readAt (seeR r) z = fun _ => true := read_enc hr G src _ _
  have he := eval_limit (seeR r) hr p (law G r src p) (law_full hG hr hp) z
      (congrFun ht 0) (congrFun ht 1) (by
        intro e he he1
        rw [← effect_law G r src p e he he1 z]
        have hj : law G r src p false e = (positiveModel G r src p e he he1).joint := by
          funext w; simp [law,factor,positiveModel,Model.joint]
        rw [hj]
        exact hv (width r) (positiveModel G r src p e he he1) z)
  simp [bad] at he
end


/-! ### Separation certificates for the ancestral moral graph -/

section
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

-- A nonzero colour marks an active role. A parent on a path to a marked
-- role inherits its colour unless it is in the conditioning set.
abbrev Colour := R → ℕ

def Paint (G : Graph (Fin n)) (r : R → Fin n) (c : Colour) (u : Fin n) (k : ℕ) :=
  ∃ j, c j = k ∧ c j ≠ 0 ∧ (u = r j ∨ Hidden r u ∧ Link G r u (r j))

def Active (G : Graph (Fin n)) (r : R → Fin n) (c : Colour) (u : Fin n) :=
  ∃ k, Paint G r c u k

def DirOK (G : Graph (Fin n)) (r : R → Fin n) (c : Colour) (Z U : Finset R) :=
  ∀ i j, D G r i j → c j ≠ 0 → i ∉ Z → i ∉ U → c i = c j

def ForkOK (G : Graph (Fin n)) (r : R → Fin n) (c : Colour) :=
  ∀ i j, i < j → B G r i j → c i ≠ 0 → c j ≠ 0 → c i = c j

variable {c : Colour} {Z U : Finset R} {u v : Fin n} {k l : ℕ}

theorem Paint.role (G : Graph (Fin n)) (r : R → Fin n) {i : R} (h : c i ≠ 0) :
    Paint G r c (r i) (c i) := ⟨i,rfl,h,Or.inl rfl⟩

theorem Paint.col (hr : Function.Injective r) {i : R} (hp : Paint G r c (r i) k) : c i = k := by
  obtain ⟨j,hj,_,h|⟨hu,_⟩⟩ := hp
  · rw [hr h,hj]
  · exact (hu i rfl).elim

theorem Paint.unique (hr : Function.Injective r) (hb : ForkOK G r c)
    (h : Paint G r c u k) (g : Paint G r c u l) : k = l := by
  by_cases hu : Hidden r u
  · obtain ⟨i,rfl,hi,h1⟩ := h
    obtain ⟨j,rfl,hj,h2⟩ := g
    have p := (h1.resolve_left (hu i)).2
    have q := (h2.resolve_left (hu j)).2
    rcases lt_trichotomy i j with hlt|he|hgt
    · exact hb i j hlt ⟨u,hu,p,q⟩ hi hj
    · rw [he]
    · exact (hb j i hgt ⟨u,hu,q,p⟩ hj hi).symm
  · unfold Hidden at hu
    obtain ⟨i,hi⟩ := not_forall.mp hu
    obtain rfl := not_not.mp hi
    exact (h.col hr).symm.trans (g.col hr)

theorem Link.pre {w : Fin n} (hl : Link G r v w) (hh : Hidden r v) (he : u ∈ G v) :
    Link G r u w := by
  induction hl with
  | edge h => exact .step (.edge he) hh h
  | step _ h1 h2 ih => exact .step ih h1 h2

theorem Paint.parent (hd : DirOK G r c Z U) (hv : Paint G r c v k)
    (he : u ∈ under G (U.image r) v) (hu : u ∉ Z.image r) : Paint G r c u k := by
  obtain ⟨j,rfl,hj,hv⟩ := hv
  obtain ⟨he,hn⟩ := mem_sdiff.mp he
  have path : Link G r u (r j) := by
    rcases hv with rfl|⟨hw,hp⟩
    · exact .edge he
    · exact hp.pre hw he
  by_cases hh : Hidden r u
  · exact ⟨j,rfl,hj,Or.inr ⟨hh,path⟩⟩
  · unfold Hidden at hh
    obtain ⟨i,hi⟩ := not_forall.mp hh
    obtain rfl := not_not.mp hi
    have hc := hd i j path hj (fun h => hu (mem_image_of_mem _ h))
      (fun h => hn (mem_image_of_mem _ h))
    exact ⟨i,hc,by rwa [hc],Or.inl rfl⟩

theorem active_anc (hd : DirOK G r c Z U) (hz : ∀ i ∈ Z, c i ≠ 0)
    {S : Finset (Fin n)} (hs : ∀ u ∈ S, Active G r c u)
    (h : u ∈ ancestors (under G (U.image r)) S) : Active G r c u := by
  unfold ancestors at h
  generalize Fintype.card (Fin n) = m at h
  induction m generalizing u with
  | zero => exact hs _ h
  | succ m ih =>
    rw [Function.iterate_succ_apply'] at h
    rcases mem_union.mp h with ha|ha
    · exact ih ha
    simp only [mem_filter,mem_univ,true_and] at ha
    obtain ⟨v,hv,he⟩ := ha
    by_cases hu : u ∈ Z.image r
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      exact ⟨_,Paint.role _ _ (hz i hi)⟩
    obtain ⟨k,hk⟩ := ih hv
    exact ⟨k,hk.parent hd he hu⟩

theorem noAnc (hr : Function.Injective r) {x y : R} (c : Colour)
    (hx : c x = 0) (hy : c y ≠ 0) (hd : DirOK G r c ∅ ∅) :
    r x ∉ ancestors G {r y} := by
  intro h
  obtain ⟨k,hk⟩ := active_anc (u := r x) (S := {r y}) hd (by simp)
    (by intro u hu; rw [mem_singleton.mp hu]; exact ⟨_,Paint.role _ _ hy⟩) (by simpa using h)
  have he := hk.col hr
  obtain ⟨j,e,hj,_⟩ := hk
  exact hj (e.trans (he.symm.trans hx))

theorem paint_step (hr : Function.Injective r) (hd : DirOK G r c Z U)
    (hb : ForkOK G r c) {A : Finset (Fin n)} (ha : ∀ v ∈ A, Active G r c v)
    (hu : u ∉ Z.image r) (hv : v ∉ Z.image r) (hp : Paint G r c u k)
    (he : moralAdj (under G (U.image r)) A u v) : Paint G r c v k := by
  obtain ⟨_,hva,h|h|⟨w,hw,h1,h2⟩⟩ := he
  · exact hp.parent hd h hv
  · obtain ⟨l,hl⟩ := ha _ hva
    rw [hp.unique hr hb (hl.parent hd h hu)]
    exact hl
  · obtain ⟨l,hl⟩ := ha _ hw
    rw [hp.unique hr hb (hl.parent hd h1 hu)]
    exact hl.parent hd h2 hv

theorem colourDir (hr : Function.Injective r) (hd : DirOK G r c Z U)
    (hb : ForkOK G r c) (hz : ∀ i ∈ Z, c i ≠ 0)
    (x y : R) (hx : c x ≠ 0) (hy : c y ≠ 0) (hne : c x ≠ c y) :
    DSepDir (under G (U.image r)) {r x} {r y} (Z.image r) := by
  let A := ancestors (under G (U.image r)) ({r x} ∪ {r y} ∪ Z.image r)
  have ha : ∀ u ∈ A, Active G r c u := by
    intro u hu
    refine active_anc hd hz ?_ hu
    intro v hv
    rcases mem_union.mp hv with hv|hv
    · rcases mem_union.mp hv with h|h
      · rw [mem_singleton.mp h]; exact ⟨_,Paint.role _ _ hx⟩
      · rw [mem_singleton.mp h]; exact ⟨_,Paint.role _ _ hy⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      exact ⟨_,Paint.role _ _ (hz i hi)⟩
  have hreach : ∀ m : ℕ, ∀ u ∈ (addNeighbours (under G (U.image r)) A (Z.image r))^[m]
      ({r x} \ Z.image r), u ∉ Z.image r ∧ Paint G r c u (c x) := by
    intro m
    induction m with
    | zero =>
      intro u hu
      obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
      rw [mem_singleton.mp hu] at *
      exact ⟨hn,Paint.role G r hx⟩
    | succ m ih =>
      intro v hv
      rw [Function.iterate_succ_apply'] at hv
      rcases mem_union.mp hv with h|h
      · exact ih v h
      simp only [mem_filter,mem_univ,true_and] at h
      obtain ⟨hn,u,hu,he⟩ := h
      obtain ⟨hu',hp⟩ := ih _ hu
      exact ⟨hn,paint_step hr hd hb ha hu' hn hp he⟩
  apply disjoint_left.mpr
  intro v hv hv'
  have hp := (hreach (Fintype.card (Fin n)) v hv).2
  rw [mem_singleton.mp (mem_sdiff.mp hv').1] at hp
  exact hne (hp.col hr).symm

theorem colourSep (hr : Function.Injective r) {x y : R} (c : Colour)
    (hx : c x = 1) (hy : c y = 2) (hz : ∀ i ∈ Z, c i ≠ 0)
    (hd : DirOK G r c Z U) (hb : ForkOK G r c) :
    DSep (under G (U.image r)) {r x} {r y} (Z.image r) :=
  ⟨colourDir hr hd hb hz x y (by simp [hx]) (by simp [hy]) (by simp [hx,hy]),
   colourDir hr hd hb hz y x (by simp [hy]) (by simp [hx]) (by simp [hx,hy])⟩
end


/-! ### Countermodels for positive path conditions -/

section
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

theorem onFour {P : R → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i, P i := by
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
  exact ⟨h0,h1,h2,h3,fun i => i.elim0⟩


-- Each exclusion uses only the listed paths. The same arguments therefore
-- work with any additional paths or common ancestors present.

-- Y>T
theorem forbid0 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e3 : D G r 1 0) : False := by
  refine obstruction hG hr hv
    ![(.obs 1, .blank), (.blank, .blank), (.blank, .blank), (.blank, .blank)]
    (by decide +kernel) ![r 0, r 0, r 0] ?_
  exact onFour ⟨e3, trivial⟩ ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ ⟨trivial, trivial⟩

-- T*Y
theorem forbid1 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e12 : B G r 0 1) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e12
  refine obstruction hG hr hv
    ![(.hid 0, .blank), (.hid 0, .blank), (.blank, .blank), (.blank, .blank)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨⟨hu0, h0a⟩, trivial⟩ ⟨⟨hu0, h0b⟩, trivial⟩ ⟨trivial, trivial⟩ ⟨trivial, trivial⟩

-- T>Y T>B
theorem forbid2 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e0 : D G r 0 1) (e2 : D G r 0 3) : False := by
  refine obstruction hG hr hv
    ![(.blank, .blank), (.obs 0, .blank), (.blank, .blank), (.obs 0, .blank)]
    (by decide +kernel) ![r 0, r 0, r 0] ?_
  exact onFour ⟨trivial, trivial⟩ ⟨e0, trivial⟩ ⟨trivial, trivial⟩ ⟨e2, trivial⟩

-- T>Y Y>A
theorem forbid3 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e0 : D G r 0 1) (e4 : D G r 1 2) : False := by
  refine obstruction hG hr hv
    ![(.blank, .blank), (.obs 0, .blank), (.obs 1, .blank), (.blank, .blank)]
    (by decide +kernel) ![r 0, r 0, r 0] ?_
  exact onFour ⟨trivial, trivial⟩ ⟨e0, trivial⟩ ⟨e4, trivial⟩ ⟨trivial, trivial⟩

-- T>Y B>T
theorem forbid4 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e0 : D G r 0 1) (e9 : D G r 3 0) : False := by
  refine obstruction hG hr hv
    ![(.obs 3, .blank), (.obs 0, .blank), (.blank, .blank), (.blank, .blank)]
    (by decide +kernel) ![r 0, r 0, r 0] ?_
  exact onFour ⟨e9, trivial⟩ ⟨e0, trivial⟩ ⟨trivial, trivial⟩ ⟨trivial, trivial⟩

-- T>Y B>Y
theorem forbid5 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e0 : D G r 0 1) (e10 : D G r 3 1) : False := by
  refine obstruction hG hr hv
    ![(.blank, .blank), (.obs 0, .obs 3), (.blank, .blank), (.blank, .blank)]
    (by decide +kernel) ![r 0, r 0, r 0] ?_
  exact onFour ⟨trivial, trivial⟩ ⟨e0, e10⟩ ⟨trivial, trivial⟩ ⟨trivial, trivial⟩

-- T>Y T*B
theorem forbid6 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e0 : D G r 0 1) (e14 : B G r 0 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e14
  refine obstruction hG hr hv
    ![(.hid 0, .blank), (.obs 0, .blank), (.blank, .blank), (.hid 0, .blank)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨⟨hu0, h0a⟩, trivial⟩ ⟨e0, trivial⟩ ⟨trivial, trivial⟩ ⟨⟨hu0, h0b⟩, trivial⟩

-- T>Y Y*B
theorem forbid7 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e0 : D G r 0 1) (e16 : B G r 1 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e16
  refine obstruction hG hr hv
    ![(.blank, .blank), (.obs 0, .hid 0), (.blank, .blank), (.hid 0, .blank)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨trivial, trivial⟩ ⟨e0, ⟨hu0, h0a⟩⟩ ⟨trivial, trivial⟩ ⟨⟨hu0, h0b⟩, trivial⟩

-- T>A Y>A
theorem forbid8 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e1 : D G r 0 2) (e4 : D G r 1 2) : False := by
  refine obstruction hG hr hv
    ![(.blank, .blank), (.blank, .blank), (.obs 0, .obs 1), (.blank, .blank)]
    (by decide +kernel) ![r 0, r 0, r 0] ?_
  exact onFour ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ ⟨e1, e4⟩ ⟨trivial, trivial⟩

-- T>A A>Y
theorem forbid9 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e1 : D G r 0 2) (e7 : D G r 2 1) : False := by
  refine obstruction hG hr hv
    ![(.blank, .blank), (.obs 2, .blank), (.obs 0, .blank), (.blank, .blank)]
    (by decide +kernel) ![r 0, r 0, r 0] ?_
  exact onFour ⟨trivial, trivial⟩ ⟨e7, trivial⟩ ⟨e1, trivial⟩ ⟨trivial, trivial⟩

-- T>A Y*A
theorem forbid10 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e1 : D G r 0 2) (e15 : B G r 1 2) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e15
  refine obstruction hG hr hv
    ![(.blank, .blank), (.hid 0, .blank), (.obs 0, .hid 0), (.blank, .blank)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨trivial, trivial⟩ ⟨⟨hu0, h0a⟩, trivial⟩ ⟨e1, ⟨hu0, h0b⟩⟩ ⟨trivial, trivial⟩

-- T>B Y>B
theorem forbid11 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : D G r 0 3) (e5 : D G r 1 3) : False := by
  refine obstruction hG hr hv
    ![(.blank, .blank), (.blank, .blank), (.blank, .blank), (.obs 0, .obs 1)]
    (by decide +kernel) ![r 0, r 0, r 0] ?_
  exact onFour ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ ⟨e2, e5⟩

-- T>B B>Y
theorem forbid12 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : D G r 0 3) (e10 : D G r 3 1) : False := by
  refine obstruction hG hr hv
    ![(.blank, .blank), (.obs 3, .blank), (.blank, .blank), (.obs 0, .blank)]
    (by decide +kernel) ![r 0, r 0, r 0] ?_
  exact onFour ⟨trivial, trivial⟩ ⟨e10, trivial⟩ ⟨trivial, trivial⟩ ⟨e2, trivial⟩

-- T>B Y*B
theorem forbid13 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : D G r 0 3) (e16 : B G r 1 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e16
  refine obstruction hG hr hv
    ![(.blank, .blank), (.hid 0, .blank), (.blank, .blank), (.obs 0, .hid 0)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨trivial, trivial⟩ ⟨⟨hu0, h0a⟩, trivial⟩ ⟨trivial, trivial⟩ ⟨e2, ⟨hu0, h0b⟩⟩

-- Y>A T*A
theorem forbid14 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e4 : D G r 1 2) (e13 : B G r 0 2) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e13
  refine obstruction hG hr hv
    ![(.hid 0, .blank), (.blank, .blank), (.obs 1, .hid 0), (.blank, .blank)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨⟨hu0, h0a⟩, trivial⟩ ⟨trivial, trivial⟩ ⟨e4, ⟨hu0, h0b⟩⟩ ⟨trivial, trivial⟩

-- Y>B T*B
theorem forbid15 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e5 : D G r 1 3) (e14 : B G r 0 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e14
  refine obstruction hG hr hv
    ![(.hid 0, .blank), (.blank, .blank), (.blank, .blank), (.obs 1, .hid 0)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨⟨hu0, h0a⟩, trivial⟩ ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ ⟨e5, ⟨hu0, h0b⟩⟩

-- T*A Y*A
theorem forbid16 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e13 : B G r 0 2) (e15 : B G r 1 2) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e13
  obtain ⟨u1,hu1,h1a,h1b⟩ := e15
  refine obstruction hG hr hv
    ![(.hid 0, .blank), (.hid 1, .blank), (.hid 0, .hid 1), (.blank, .blank)]
    (by decide +kernel) ![u0, u1, r 0] ?_
  exact onFour ⟨⟨hu0, h0a⟩, trivial⟩ ⟨⟨hu1, h1a⟩, trivial⟩ ⟨⟨hu0, h0b⟩, ⟨hu1, h1b⟩⟩ ⟨trivial, trivial⟩

-- T*B Y*B
theorem forbid17 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e14 : B G r 0 3) (e16 : B G r 1 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e14
  obtain ⟨u1,hu1,h1a,h1b⟩ := e16
  refine obstruction hG hr hv
    ![(.hid 0, .blank), (.hid 1, .blank), (.blank, .blank), (.hid 0, .hid 1)]
    (by decide +kernel) ![u0, u1, r 0] ?_
  exact onFour ⟨⟨hu0, h0a⟩, trivial⟩ ⟨⟨hu1, h1a⟩, trivial⟩ ⟨trivial, trivial⟩ ⟨⟨hu0, h0b⟩, ⟨hu1, h1b⟩⟩

-- T>Y T>A B>A
theorem forbid18 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e0 : D G r 0 1) (e1 : D G r 0 2) (e11 : D G r 3 2) : False := by
  refine obstruction hG hr hv
    ![(.blank, .blank), (.obs 0, .blank), (.obs 0, .obs 3), (.blank, .blank)]
    (by decide +kernel) ![r 0, r 0, r 0] ?_
  exact onFour ⟨trivial, trivial⟩ ⟨e0, trivial⟩ ⟨e1, e11⟩ ⟨trivial, trivial⟩

-- T>Y T>A A*B
theorem forbid19 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e0 : D G r 0 1) (e1 : D G r 0 2) (e17 : B G r 2 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e17
  refine obstruction hG hr hv
    ![(.blank, .blank), (.obs 0, .blank), (.obs 0, .hid 0), (.hid 0, .blank)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨trivial, trivial⟩ ⟨e0, trivial⟩ ⟨e1, ⟨hu0, h0a⟩⟩ ⟨⟨hu0, h0b⟩, trivial⟩

-- T>Y Y>B A>Y
theorem forbid20 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e0 : D G r 0 1) (e5 : D G r 1 3) (e7 : D G r 2 1) : False := by
  refine obstruction hG hr hv
    ![(.blank, .blank), (.obs 0, .obs 2), (.blank, .blank), (.obs 1, .blank)]
    (by decide +kernel) ![r 0, r 0, r 0] ?_
  exact onFour ⟨trivial, trivial⟩ ⟨e0, e7⟩ ⟨trivial, trivial⟩ ⟨e5, trivial⟩

-- T>Y Y>B Y*A
theorem forbid21 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e0 : D G r 0 1) (e5 : D G r 1 3) (e15 : B G r 1 2) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e15
  refine obstruction hG hr hv
    ![(.blank, .blank), (.obs 0, .hid 0), (.hid 0, .blank), (.obs 1, .blank)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨trivial, trivial⟩ ⟨e0, ⟨hu0, h0a⟩⟩ ⟨⟨hu0, h0b⟩, trivial⟩ ⟨e5, trivial⟩

-- T>Y B>A T*A
theorem forbid22 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e0 : D G r 0 1) (e11 : D G r 3 2) (e13 : B G r 0 2) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e13
  refine obstruction hG hr hv
    ![(.hid 0, .blank), (.obs 0, .blank), (.obs 3, .hid 0), (.blank, .blank)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨⟨hu0, h0a⟩, trivial⟩ ⟨e0, trivial⟩ ⟨e11, ⟨hu0, h0b⟩⟩ ⟨trivial, trivial⟩

-- T>Y B>A Y*A
theorem forbid23 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e0 : D G r 0 1) (e11 : D G r 3 2) (e15 : B G r 1 2) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e15
  refine obstruction hG hr hv
    ![(.blank, .blank), (.obs 0, .hid 0), (.obs 3, .hid 0), (.blank, .blank)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨trivial, trivial⟩ ⟨e0, ⟨hu0, h0a⟩⟩ ⟨e11, ⟨hu0, h0b⟩⟩ ⟨trivial, trivial⟩

-- T>Y T*A A*B
theorem forbid24 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e0 : D G r 0 1) (e13 : B G r 0 2) (e17 : B G r 2 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e13
  obtain ⟨u1,hu1,h1a,h1b⟩ := e17
  refine obstruction hG hr hv
    ![(.hid 0, .blank), (.obs 0, .blank), (.hid 0, .hid 1), (.hid 1, .blank)]
    (by decide +kernel) ![u0, u1, r 0] ?_
  exact onFour ⟨⟨hu0, h0a⟩, trivial⟩ ⟨e0, trivial⟩ ⟨⟨hu0, h0b⟩, ⟨hu1, h1a⟩⟩ ⟨⟨hu1, h1b⟩, trivial⟩

-- T>Y Y*A A*B
theorem forbid25 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e0 : D G r 0 1) (e15 : B G r 1 2) (e17 : B G r 2 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e15
  obtain ⟨u1,hu1,h1a,h1b⟩ := e17
  refine obstruction hG hr hv
    ![(.blank, .blank), (.obs 0, .hid 0), (.hid 0, .hid 1), (.hid 1, .blank)]
    (by decide +kernel) ![u0, u1, r 0] ?_
  exact onFour ⟨trivial, trivial⟩ ⟨e0, ⟨hu0, h0a⟩⟩ ⟨⟨hu0, h0b⟩, ⟨hu1, h1a⟩⟩ ⟨⟨hu1, h1b⟩, trivial⟩

-- T>A Y>B B>T
theorem forbid26 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e1 : D G r 0 2) (e5 : D G r 1 3) (e9 : D G r 3 0) : False := by
  refine obstruction hG hr hv
    ![(.obs 3, .blank), (.blank, .blank), (.obs 0, .blank), (.obs 1, .blank)]
    (by decide +kernel) ![r 0, r 0, r 0] ?_
  exact onFour ⟨e9, trivial⟩ ⟨trivial, trivial⟩ ⟨e1, trivial⟩ ⟨e5, trivial⟩

-- T>A Y>B A*B
theorem forbid27 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e1 : D G r 0 2) (e5 : D G r 1 3) (e17 : B G r 2 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e17
  refine obstruction hG hr hv
    ![(.blank, .blank), (.blank, .blank), (.obs 0, .hid 0), (.obs 1, .hid 0)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ ⟨e1, ⟨hu0, h0a⟩⟩ ⟨e5, ⟨hu0, h0b⟩⟩

-- T>A A>B B>Y
theorem forbid28 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e1 : D G r 0 2) (e8 : D G r 2 3) (e10 : D G r 3 1) : False := by
  refine obstruction hG hr hv
    ![(.blank, .blank), (.obs 3, .blank), (.obs 0, .blank), (.obs 2, .blank)]
    (by decide +kernel) ![r 0, r 0, r 0] ?_
  exact onFour ⟨trivial, trivial⟩ ⟨e10, trivial⟩ ⟨e1, trivial⟩ ⟨e8, trivial⟩

-- T>A B>T B>Y
theorem forbid29 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e1 : D G r 0 2) (e9 : D G r 3 0) (e10 : D G r 3 1) : False := by
  refine obstruction hG hr hv
    ![(.obs 3, .blank), (.obs 3, .blank), (.obs 0, .blank), (.blank, .blank)]
    (by decide +kernel) ![r 0, r 0, r 0] ?_
  exact onFour ⟨e9, trivial⟩ ⟨e10, trivial⟩ ⟨e1, trivial⟩ ⟨trivial, trivial⟩

-- T>A B>T Y*B
theorem forbid30 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e1 : D G r 0 2) (e9 : D G r 3 0) (e16 : B G r 1 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e16
  refine obstruction hG hr hv
    ![(.obs 3, .blank), (.hid 0, .blank), (.obs 0, .blank), (.hid 0, .blank)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨e9, trivial⟩ ⟨⟨hu0, h0a⟩, trivial⟩ ⟨e1, trivial⟩ ⟨⟨hu0, h0b⟩, trivial⟩

-- T>A B>Y T*B
theorem forbid31 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e1 : D G r 0 2) (e10 : D G r 3 1) (e14 : B G r 0 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e14
  refine obstruction hG hr hv
    ![(.hid 0, .blank), (.obs 3, .blank), (.obs 0, .blank), (.hid 0, .blank)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨⟨hu0, h0a⟩, trivial⟩ ⟨e10, trivial⟩ ⟨e1, trivial⟩ ⟨⟨hu0, h0b⟩, trivial⟩

-- T>A Y*B A*B
theorem forbid32 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e1 : D G r 0 2) (e16 : B G r 1 3) (e17 : B G r 2 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e16
  obtain ⟨u1,hu1,h1a,h1b⟩ := e17
  refine obstruction hG hr hv
    ![(.blank, .blank), (.hid 0, .blank), (.obs 0, .hid 1), (.hid 0, .hid 1)]
    (by decide +kernel) ![u0, u1, r 0] ?_
  exact onFour ⟨trivial, trivial⟩ ⟨⟨hu0, h0a⟩, trivial⟩ ⟨e1, ⟨hu1, h1a⟩⟩ ⟨⟨hu0, h0b⟩, ⟨hu1, h1b⟩⟩

-- T>B Y>A A>T
theorem forbid33 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : D G r 0 3) (e4 : D G r 1 2) (e6 : D G r 2 0) : False := by
  refine obstruction hG hr hv
    ![(.obs 2, .blank), (.blank, .blank), (.obs 1, .blank), (.obs 0, .blank)]
    (by decide +kernel) ![r 0, r 0, r 0] ?_
  exact onFour ⟨e6, trivial⟩ ⟨trivial, trivial⟩ ⟨e4, trivial⟩ ⟨e2, trivial⟩

-- T>B Y>A A>B
theorem forbid34 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : D G r 0 3) (e4 : D G r 1 2) (e8 : D G r 2 3) : False := by
  refine obstruction hG hr hv
    ![(.blank, .blank), (.blank, .blank), (.obs 1, .blank), (.obs 0, .obs 2)]
    (by decide +kernel) ![r 0, r 0, r 0] ?_
  exact onFour ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ ⟨e4, trivial⟩ ⟨e2, e8⟩

-- T>B Y>A B>A
theorem forbid35 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : D G r 0 3) (e4 : D G r 1 2) (e11 : D G r 3 2) : False := by
  refine obstruction hG hr hv
    ![(.blank, .blank), (.blank, .blank), (.obs 1, .obs 3), (.obs 0, .blank)]
    (by decide +kernel) ![r 0, r 0, r 0] ?_
  exact onFour ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ ⟨e4, e11⟩ ⟨e2, trivial⟩

-- T>B Y>A A*B
theorem forbid36 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : D G r 0 3) (e4 : D G r 1 2) (e17 : B G r 2 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e17
  refine obstruction hG hr hv
    ![(.blank, .blank), (.blank, .blank), (.obs 1, .hid 0), (.obs 0, .hid 0)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ ⟨e4, ⟨hu0, h0a⟩⟩ ⟨e2, ⟨hu0, h0b⟩⟩

-- T>B A>T A>Y
theorem forbid37 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : D G r 0 3) (e6 : D G r 2 0) (e7 : D G r 2 1) : False := by
  refine obstruction hG hr hv
    ![(.obs 2, .blank), (.obs 2, .blank), (.blank, .blank), (.obs 0, .blank)]
    (by decide +kernel) ![r 0, r 0, r 0] ?_
  exact onFour ⟨e6, trivial⟩ ⟨e7, trivial⟩ ⟨trivial, trivial⟩ ⟨e2, trivial⟩

-- T>B A>T Y*A
theorem forbid38 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : D G r 0 3) (e6 : D G r 2 0) (e15 : B G r 1 2) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e15
  refine obstruction hG hr hv
    ![(.obs 2, .blank), (.hid 0, .blank), (.hid 0, .blank), (.obs 0, .blank)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨e6, trivial⟩ ⟨⟨hu0, h0a⟩, trivial⟩ ⟨⟨hu0, h0b⟩, trivial⟩ ⟨e2, trivial⟩

-- T>B A>Y A>B
theorem forbid39 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : D G r 0 3) (e7 : D G r 2 1) (e8 : D G r 2 3) : False := by
  refine obstruction hG hr hv
    ![(.blank, .blank), (.obs 2, .blank), (.blank, .blank), (.obs 0, .obs 2)]
    (by decide +kernel) ![r 0, r 0, r 0] ?_
  exact onFour ⟨trivial, trivial⟩ ⟨e7, trivial⟩ ⟨trivial, trivial⟩ ⟨e2, e8⟩

-- T>B A>Y T*A
theorem forbid40 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : D G r 0 3) (e7 : D G r 2 1) (e13 : B G r 0 2) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e13
  refine obstruction hG hr hv
    ![(.hid 0, .blank), (.obs 2, .blank), (.hid 0, .blank), (.obs 0, .blank)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨⟨hu0, h0a⟩, trivial⟩ ⟨e7, trivial⟩ ⟨⟨hu0, h0b⟩, trivial⟩ ⟨e2, trivial⟩

-- T>B A>Y A*B
theorem forbid41 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : D G r 0 3) (e7 : D G r 2 1) (e17 : B G r 2 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e17
  refine obstruction hG hr hv
    ![(.blank, .blank), (.obs 2, .blank), (.hid 0, .blank), (.obs 0, .hid 0)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨trivial, trivial⟩ ⟨e7, trivial⟩ ⟨⟨hu0, h0a⟩, trivial⟩ ⟨e2, ⟨hu0, h0b⟩⟩

-- T>B A>B Y*A
theorem forbid42 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : D G r 0 3) (e8 : D G r 2 3) (e15 : B G r 1 2) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e15
  refine obstruction hG hr hv
    ![(.blank, .blank), (.hid 0, .blank), (.hid 0, .blank), (.obs 0, .obs 2)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨trivial, trivial⟩ ⟨⟨hu0, h0a⟩, trivial⟩ ⟨⟨hu0, h0b⟩, trivial⟩ ⟨e2, e8⟩

-- T>B B>A Y*A
theorem forbid43 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : D G r 0 3) (e11 : D G r 3 2) (e15 : B G r 1 2) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e15
  refine obstruction hG hr hv
    ![(.blank, .blank), (.hid 0, .blank), (.obs 3, .hid 0), (.obs 0, .blank)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨trivial, trivial⟩ ⟨⟨hu0, h0a⟩, trivial⟩ ⟨e11, ⟨hu0, h0b⟩⟩ ⟨e2, trivial⟩

-- T>B Y*A A*B
theorem forbid44 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e2 : D G r 0 3) (e15 : B G r 1 2) (e17 : B G r 2 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e15
  obtain ⟨u1,hu1,h1a,h1b⟩ := e17
  refine obstruction hG hr hv
    ![(.blank, .blank), (.hid 0, .blank), (.hid 0, .hid 1), (.obs 0, .hid 1)]
    (by decide +kernel) ![u0, u1, r 0] ?_
  exact onFour ⟨trivial, trivial⟩ ⟨⟨hu0, h0a⟩, trivial⟩ ⟨⟨hu0, h0b⟩, ⟨hu1, h1a⟩⟩ ⟨e2, ⟨hu1, h1b⟩⟩

-- Y>A Y>B A>T
theorem forbid45 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e4 : D G r 1 2) (e5 : D G r 1 3) (e6 : D G r 2 0) : False := by
  refine obstruction hG hr hv
    ![(.obs 2, .blank), (.blank, .blank), (.obs 1, .blank), (.obs 1, .blank)]
    (by decide +kernel) ![r 0, r 0, r 0] ?_
  exact onFour ⟨e6, trivial⟩ ⟨trivial, trivial⟩ ⟨e4, trivial⟩ ⟨e5, trivial⟩

-- Y>A Y>B B>T
theorem forbid46 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e4 : D G r 1 2) (e5 : D G r 1 3) (e9 : D G r 3 0) : False := by
  refine obstruction hG hr hv
    ![(.obs 3, .blank), (.blank, .blank), (.obs 1, .blank), (.obs 1, .blank)]
    (by decide +kernel) ![r 0, r 0, r 0] ?_
  exact onFour ⟨e9, trivial⟩ ⟨trivial, trivial⟩ ⟨e4, trivial⟩ ⟨e5, trivial⟩

-- Y>A A>T A>B
theorem forbid47 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e4 : D G r 1 2) (e6 : D G r 2 0) (e8 : D G r 2 3) : False := by
  refine obstruction hG hr hv
    ![(.obs 2, .blank), (.blank, .blank), (.obs 1, .blank), (.obs 2, .blank)]
    (by decide +kernel) ![r 0, r 0, r 0] ?_
  exact onFour ⟨e6, trivial⟩ ⟨trivial, trivial⟩ ⟨e4, trivial⟩ ⟨e8, trivial⟩

-- Y>A A>T B>Y
theorem forbid48 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e4 : D G r 1 2) (e6 : D G r 2 0) (e10 : D G r 3 1) : False := by
  refine obstruction hG hr hv
    ![(.obs 2, .blank), (.obs 3, .blank), (.obs 1, .blank), (.blank, .blank)]
    (by decide +kernel) ![r 0, r 0, r 0] ?_
  exact onFour ⟨e6, trivial⟩ ⟨e10, trivial⟩ ⟨e4, trivial⟩ ⟨trivial, trivial⟩

-- Y>A A>T B>A
theorem forbid49 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e4 : D G r 1 2) (e6 : D G r 2 0) (e11 : D G r 3 2) : False := by
  refine obstruction hG hr hv
    ![(.obs 2, .blank), (.blank, .blank), (.obs 1, .obs 3), (.blank, .blank)]
    (by decide +kernel) ![r 0, r 0, r 0] ?_
  exact onFour ⟨e6, trivial⟩ ⟨trivial, trivial⟩ ⟨e4, e11⟩ ⟨trivial, trivial⟩

-- Y>A A>T Y*B
theorem forbid50 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e4 : D G r 1 2) (e6 : D G r 2 0) (e16 : B G r 1 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e16
  refine obstruction hG hr hv
    ![(.obs 2, .blank), (.hid 0, .blank), (.obs 1, .blank), (.hid 0, .blank)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨e6, trivial⟩ ⟨⟨hu0, h0a⟩, trivial⟩ ⟨e4, trivial⟩ ⟨⟨hu0, h0b⟩, trivial⟩

-- Y>A A>T A*B
theorem forbid51 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e4 : D G r 1 2) (e6 : D G r 2 0) (e17 : B G r 2 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e17
  refine obstruction hG hr hv
    ![(.obs 2, .blank), (.blank, .blank), (.obs 1, .hid 0), (.hid 0, .blank)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨e6, trivial⟩ ⟨trivial, trivial⟩ ⟨e4, ⟨hu0, h0a⟩⟩ ⟨⟨hu0, h0b⟩, trivial⟩

-- Y>A A>B B>T
theorem forbid52 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e4 : D G r 1 2) (e8 : D G r 2 3) (e9 : D G r 3 0) : False := by
  refine obstruction hG hr hv
    ![(.obs 3, .blank), (.blank, .blank), (.obs 1, .blank), (.obs 2, .blank)]
    (by decide +kernel) ![r 0, r 0, r 0] ?_
  exact onFour ⟨e9, trivial⟩ ⟨trivial, trivial⟩ ⟨e4, trivial⟩ ⟨e8, trivial⟩

-- Y>A A>B T*B
theorem forbid53 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e4 : D G r 1 2) (e8 : D G r 2 3) (e14 : B G r 0 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e14
  refine obstruction hG hr hv
    ![(.hid 0, .blank), (.blank, .blank), (.obs 1, .blank), (.obs 2, .hid 0)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨⟨hu0, h0a⟩, trivial⟩ ⟨trivial, trivial⟩ ⟨e4, trivial⟩ ⟨e8, ⟨hu0, h0b⟩⟩

-- Y>A B>T B>Y
theorem forbid54 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e4 : D G r 1 2) (e9 : D G r 3 0) (e10 : D G r 3 1) : False := by
  refine obstruction hG hr hv
    ![(.obs 3, .blank), (.obs 3, .blank), (.obs 1, .blank), (.blank, .blank)]
    (by decide +kernel) ![r 0, r 0, r 0] ?_
  exact onFour ⟨e9, trivial⟩ ⟨e10, trivial⟩ ⟨e4, trivial⟩ ⟨trivial, trivial⟩

-- Y>A B>T B>A
theorem forbid55 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e4 : D G r 1 2) (e9 : D G r 3 0) (e11 : D G r 3 2) : False := by
  refine obstruction hG hr hv
    ![(.obs 3, .blank), (.blank, .blank), (.obs 1, .obs 3), (.blank, .blank)]
    (by decide +kernel) ![r 0, r 0, r 0] ?_
  exact onFour ⟨e9, trivial⟩ ⟨trivial, trivial⟩ ⟨e4, e11⟩ ⟨trivial, trivial⟩

-- Y>A B>T Y*B
theorem forbid56 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e4 : D G r 1 2) (e9 : D G r 3 0) (e16 : B G r 1 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e16
  refine obstruction hG hr hv
    ![(.obs 3, .blank), (.hid 0, .blank), (.obs 1, .blank), (.hid 0, .blank)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨e9, trivial⟩ ⟨⟨hu0, h0a⟩, trivial⟩ ⟨e4, trivial⟩ ⟨⟨hu0, h0b⟩, trivial⟩

-- Y>A B>T A*B
theorem forbid57 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e4 : D G r 1 2) (e9 : D G r 3 0) (e17 : B G r 2 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e17
  refine obstruction hG hr hv
    ![(.obs 3, .blank), (.blank, .blank), (.obs 1, .hid 0), (.hid 0, .blank)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨e9, trivial⟩ ⟨trivial, trivial⟩ ⟨e4, ⟨hu0, h0a⟩⟩ ⟨⟨hu0, h0b⟩, trivial⟩

-- Y>A B>Y T*B
theorem forbid58 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e4 : D G r 1 2) (e10 : D G r 3 1) (e14 : B G r 0 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e14
  refine obstruction hG hr hv
    ![(.hid 0, .blank), (.obs 3, .blank), (.obs 1, .blank), (.hid 0, .blank)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨⟨hu0, h0a⟩, trivial⟩ ⟨e10, trivial⟩ ⟨e4, trivial⟩ ⟨⟨hu0, h0b⟩, trivial⟩

-- Y>A B>A T*B
theorem forbid59 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e4 : D G r 1 2) (e11 : D G r 3 2) (e14 : B G r 0 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e14
  refine obstruction hG hr hv
    ![(.hid 0, .blank), (.blank, .blank), (.obs 1, .obs 3), (.hid 0, .blank)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨⟨hu0, h0a⟩, trivial⟩ ⟨trivial, trivial⟩ ⟨e4, e11⟩ ⟨⟨hu0, h0b⟩, trivial⟩

-- Y>A T*B A*B
theorem forbid60 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e4 : D G r 1 2) (e14 : B G r 0 3) (e17 : B G r 2 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e14
  obtain ⟨u1,hu1,h1a,h1b⟩ := e17
  refine obstruction hG hr hv
    ![(.hid 0, .blank), (.blank, .blank), (.obs 1, .hid 1), (.hid 0, .hid 1)]
    (by decide +kernel) ![u0, u1, r 0] ?_
  exact onFour ⟨⟨hu0, h0a⟩, trivial⟩ ⟨trivial, trivial⟩ ⟨e4, ⟨hu1, h1a⟩⟩ ⟨⟨hu0, h0b⟩, ⟨hu1, h1b⟩⟩

-- Y>B A>T A>Y
theorem forbid61 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e5 : D G r 1 3) (e6 : D G r 2 0) (e7 : D G r 2 1) : False := by
  refine obstruction hG hr hv
    ![(.obs 2, .blank), (.obs 2, .blank), (.blank, .blank), (.obs 1, .blank)]
    (by decide +kernel) ![r 0, r 0, r 0] ?_
  exact onFour ⟨e6, trivial⟩ ⟨e7, trivial⟩ ⟨trivial, trivial⟩ ⟨e5, trivial⟩

-- Y>B A>T B>A
theorem forbid62 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e5 : D G r 1 3) (e6 : D G r 2 0) (e11 : D G r 3 2) : False := by
  refine obstruction hG hr hv
    ![(.obs 2, .blank), (.blank, .blank), (.obs 3, .blank), (.obs 1, .blank)]
    (by decide +kernel) ![r 0, r 0, r 0] ?_
  exact onFour ⟨e6, trivial⟩ ⟨trivial, trivial⟩ ⟨e11, trivial⟩ ⟨e5, trivial⟩

-- Y>B A>T Y*A
theorem forbid63 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e5 : D G r 1 3) (e6 : D G r 2 0) (e15 : B G r 1 2) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e15
  refine obstruction hG hr hv
    ![(.obs 2, .blank), (.hid 0, .blank), (.hid 0, .blank), (.obs 1, .blank)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨e6, trivial⟩ ⟨⟨hu0, h0a⟩, trivial⟩ ⟨⟨hu0, h0b⟩, trivial⟩ ⟨e5, trivial⟩

-- Y>B A>Y B>T
theorem forbid64 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e5 : D G r 1 3) (e7 : D G r 2 1) (e9 : D G r 3 0) : False := by
  refine obstruction hG hr hv
    ![(.obs 3, .blank), (.obs 2, .blank), (.blank, .blank), (.obs 1, .blank)]
    (by decide +kernel) ![r 0, r 0, r 0] ?_
  exact onFour ⟨e9, trivial⟩ ⟨e7, trivial⟩ ⟨trivial, trivial⟩ ⟨e5, trivial⟩

-- Y>B A>Y T*A
theorem forbid65 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e5 : D G r 1 3) (e7 : D G r 2 1) (e13 : B G r 0 2) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e13
  refine obstruction hG hr hv
    ![(.hid 0, .blank), (.obs 2, .blank), (.hid 0, .blank), (.obs 1, .blank)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨⟨hu0, h0a⟩, trivial⟩ ⟨e7, trivial⟩ ⟨⟨hu0, h0b⟩, trivial⟩ ⟨e5, trivial⟩

-- Y>B B>T B>A
theorem forbid66 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e5 : D G r 1 3) (e9 : D G r 3 0) (e11 : D G r 3 2) : False := by
  refine obstruction hG hr hv
    ![(.obs 3, .blank), (.blank, .blank), (.obs 3, .blank), (.obs 1, .blank)]
    (by decide +kernel) ![r 0, r 0, r 0] ?_
  exact onFour ⟨e9, trivial⟩ ⟨trivial, trivial⟩ ⟨e11, trivial⟩ ⟨e5, trivial⟩

-- Y>B B>T Y*A
theorem forbid67 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e5 : D G r 1 3) (e9 : D G r 3 0) (e15 : B G r 1 2) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e15
  refine obstruction hG hr hv
    ![(.obs 3, .blank), (.hid 0, .blank), (.hid 0, .blank), (.obs 1, .blank)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨e9, trivial⟩ ⟨⟨hu0, h0a⟩, trivial⟩ ⟨⟨hu0, h0b⟩, trivial⟩ ⟨e5, trivial⟩

-- Y>B T*A A*B
theorem forbid68 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e5 : D G r 1 3) (e13 : B G r 0 2) (e17 : B G r 2 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e13
  obtain ⟨u1,hu1,h1a,h1b⟩ := e17
  refine obstruction hG hr hv
    ![(.hid 0, .blank), (.blank, .blank), (.hid 0, .hid 1), (.obs 1, .hid 1)]
    (by decide +kernel) ![u0, u1, r 0] ?_
  exact onFour ⟨⟨hu0, h0a⟩, trivial⟩ ⟨trivial, trivial⟩ ⟨⟨hu0, h0b⟩, ⟨hu1, h1a⟩⟩ ⟨e5, ⟨hu1, h1b⟩⟩

-- A>T A>Y A>B
theorem forbid69 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e6 : D G r 2 0) (e7 : D G r 2 1) (e8 : D G r 2 3) : False := by
  refine obstruction hG hr hv
    ![(.obs 2, .blank), (.obs 2, .blank), (.blank, .blank), (.obs 2, .blank)]
    (by decide +kernel) ![r 0, r 0, r 0] ?_
  exact onFour ⟨e6, trivial⟩ ⟨e7, trivial⟩ ⟨trivial, trivial⟩ ⟨e8, trivial⟩

-- A>T A>Y B>A
theorem forbid70 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e6 : D G r 2 0) (e7 : D G r 2 1) (e11 : D G r 3 2) : False := by
  refine obstruction hG hr hv
    ![(.obs 2, .blank), (.obs 2, .blank), (.obs 3, .blank), (.blank, .blank)]
    (by decide +kernel) ![r 0, r 0, r 0] ?_
  exact onFour ⟨e6, trivial⟩ ⟨e7, trivial⟩ ⟨e11, trivial⟩ ⟨trivial, trivial⟩

-- A>T A>Y A*B
theorem forbid71 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e6 : D G r 2 0) (e7 : D G r 2 1) (e17 : B G r 2 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e17
  refine obstruction hG hr hv
    ![(.obs 2, .blank), (.obs 2, .blank), (.hid 0, .blank), (.hid 0, .blank)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨e6, trivial⟩ ⟨e7, trivial⟩ ⟨⟨hu0, h0a⟩, trivial⟩ ⟨⟨hu0, h0b⟩, trivial⟩

-- A>T A>B B>Y
theorem forbid72 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e6 : D G r 2 0) (e8 : D G r 2 3) (e10 : D G r 3 1) : False := by
  refine obstruction hG hr hv
    ![(.obs 2, .blank), (.obs 3, .blank), (.blank, .blank), (.obs 2, .blank)]
    (by decide +kernel) ![r 0, r 0, r 0] ?_
  exact onFour ⟨e6, trivial⟩ ⟨e10, trivial⟩ ⟨trivial, trivial⟩ ⟨e8, trivial⟩

-- A>T A>B Y*A
theorem forbid73 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e6 : D G r 2 0) (e8 : D G r 2 3) (e15 : B G r 1 2) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e15
  refine obstruction hG hr hv
    ![(.obs 2, .blank), (.hid 0, .blank), (.hid 0, .blank), (.obs 2, .blank)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨e6, trivial⟩ ⟨⟨hu0, h0a⟩, trivial⟩ ⟨⟨hu0, h0b⟩, trivial⟩ ⟨e8, trivial⟩

-- A>T B>Y B>A
theorem forbid74 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e6 : D G r 2 0) (e10 : D G r 3 1) (e11 : D G r 3 2) : False := by
  refine obstruction hG hr hv
    ![(.obs 2, .blank), (.obs 3, .blank), (.obs 3, .blank), (.blank, .blank)]
    (by decide +kernel) ![r 0, r 0, r 0] ?_
  exact onFour ⟨e6, trivial⟩ ⟨e10, trivial⟩ ⟨e11, trivial⟩ ⟨trivial, trivial⟩

-- A>T B>Y A*B
theorem forbid75 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e6 : D G r 2 0) (e10 : D G r 3 1) (e17 : B G r 2 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e17
  refine obstruction hG hr hv
    ![(.obs 2, .blank), (.obs 3, .blank), (.hid 0, .blank), (.hid 0, .blank)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨e6, trivial⟩ ⟨e10, trivial⟩ ⟨⟨hu0, h0a⟩, trivial⟩ ⟨⟨hu0, h0b⟩, trivial⟩

-- A>T B>A Y*A
theorem forbid76 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e6 : D G r 2 0) (e11 : D G r 3 2) (e15 : B G r 1 2) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e15
  refine obstruction hG hr hv
    ![(.obs 2, .blank), (.hid 0, .blank), (.obs 3, .hid 0), (.blank, .blank)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨e6, trivial⟩ ⟨⟨hu0, h0a⟩, trivial⟩ ⟨e11, ⟨hu0, h0b⟩⟩ ⟨trivial, trivial⟩

-- A>T B>A Y*B
theorem forbid77 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e6 : D G r 2 0) (e11 : D G r 3 2) (e16 : B G r 1 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e16
  refine obstruction hG hr hv
    ![(.obs 2, .blank), (.hid 0, .blank), (.obs 3, .blank), (.hid 0, .blank)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨e6, trivial⟩ ⟨⟨hu0, h0a⟩, trivial⟩ ⟨e11, trivial⟩ ⟨⟨hu0, h0b⟩, trivial⟩

-- A>T Y*A A*B
theorem forbid78 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e6 : D G r 2 0) (e15 : B G r 1 2) (e17 : B G r 2 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e15
  obtain ⟨u1,hu1,h1a,h1b⟩ := e17
  refine obstruction hG hr hv
    ![(.obs 2, .blank), (.hid 0, .blank), (.hid 0, .hid 1), (.hid 1, .blank)]
    (by decide +kernel) ![u0, u1, r 0] ?_
  exact onFour ⟨e6, trivial⟩ ⟨⟨hu0, h0a⟩, trivial⟩ ⟨⟨hu0, h0b⟩, ⟨hu1, h1a⟩⟩ ⟨⟨hu1, h1b⟩, trivial⟩

-- A>Y A>B B>T
theorem forbid79 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e7 : D G r 2 1) (e8 : D G r 2 3) (e9 : D G r 3 0) : False := by
  refine obstruction hG hr hv
    ![(.obs 3, .blank), (.obs 2, .blank), (.blank, .blank), (.obs 2, .blank)]
    (by decide +kernel) ![r 0, r 0, r 0] ?_
  exact onFour ⟨e9, trivial⟩ ⟨e7, trivial⟩ ⟨trivial, trivial⟩ ⟨e8, trivial⟩

-- A>Y A>B T*A
theorem forbid80 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e7 : D G r 2 1) (e8 : D G r 2 3) (e13 : B G r 0 2) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e13
  refine obstruction hG hr hv
    ![(.hid 0, .blank), (.obs 2, .blank), (.hid 0, .blank), (.obs 2, .blank)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨⟨hu0, h0a⟩, trivial⟩ ⟨e7, trivial⟩ ⟨⟨hu0, h0b⟩, trivial⟩ ⟨e8, trivial⟩

-- A>Y A>B T*B
theorem forbid81 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e7 : D G r 2 1) (e8 : D G r 2 3) (e14 : B G r 0 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e14
  refine obstruction hG hr hv
    ![(.hid 0, .blank), (.obs 2, .blank), (.blank, .blank), (.obs 2, .hid 0)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨⟨hu0, h0a⟩, trivial⟩ ⟨e7, trivial⟩ ⟨trivial, trivial⟩ ⟨e8, ⟨hu0, h0b⟩⟩

-- A>Y B>T B>A
theorem forbid82 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e7 : D G r 2 1) (e9 : D G r 3 0) (e11 : D G r 3 2) : False := by
  refine obstruction hG hr hv
    ![(.obs 3, .blank), (.obs 2, .blank), (.obs 3, .blank), (.blank, .blank)]
    (by decide +kernel) ![r 0, r 0, r 0] ?_
  exact onFour ⟨e9, trivial⟩ ⟨e7, trivial⟩ ⟨e11, trivial⟩ ⟨trivial, trivial⟩

-- A>Y B>T A*B
theorem forbid83 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e7 : D G r 2 1) (e9 : D G r 3 0) (e17 : B G r 2 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e17
  refine obstruction hG hr hv
    ![(.obs 3, .blank), (.obs 2, .blank), (.hid 0, .blank), (.hid 0, .blank)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨e9, trivial⟩ ⟨e7, trivial⟩ ⟨⟨hu0, h0a⟩, trivial⟩ ⟨⟨hu0, h0b⟩, trivial⟩

-- A>Y B>A T*B
theorem forbid84 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e7 : D G r 2 1) (e11 : D G r 3 2) (e14 : B G r 0 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e14
  refine obstruction hG hr hv
    ![(.hid 0, .blank), (.obs 2, .blank), (.obs 3, .blank), (.hid 0, .blank)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨⟨hu0, h0a⟩, trivial⟩ ⟨e7, trivial⟩ ⟨e11, trivial⟩ ⟨⟨hu0, h0b⟩, trivial⟩

-- A>Y T*B A*B
theorem forbid85 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e7 : D G r 2 1) (e14 : B G r 0 3) (e17 : B G r 2 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e14
  obtain ⟨u1,hu1,h1a,h1b⟩ := e17
  refine obstruction hG hr hv
    ![(.hid 0, .blank), (.obs 2, .blank), (.hid 1, .blank), (.hid 0, .hid 1)]
    (by decide +kernel) ![u0, u1, r 0] ?_
  exact onFour ⟨⟨hu0, h0a⟩, trivial⟩ ⟨e7, trivial⟩ ⟨⟨hu1, h1a⟩, trivial⟩ ⟨⟨hu0, h0b⟩, ⟨hu1, h1b⟩⟩

-- A>B B>T B>Y
theorem forbid86 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e8 : D G r 2 3) (e9 : D G r 3 0) (e10 : D G r 3 1) : False := by
  refine obstruction hG hr hv
    ![(.obs 3, .blank), (.obs 3, .blank), (.blank, .blank), (.obs 2, .blank)]
    (by decide +kernel) ![r 0, r 0, r 0] ?_
  exact onFour ⟨e9, trivial⟩ ⟨e10, trivial⟩ ⟨trivial, trivial⟩ ⟨e8, trivial⟩

-- A>B B>T Y*A
theorem forbid87 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e8 : D G r 2 3) (e9 : D G r 3 0) (e15 : B G r 1 2) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e15
  refine obstruction hG hr hv
    ![(.obs 3, .blank), (.hid 0, .blank), (.hid 0, .blank), (.obs 2, .blank)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨e9, trivial⟩ ⟨⟨hu0, h0a⟩, trivial⟩ ⟨⟨hu0, h0b⟩, trivial⟩ ⟨e8, trivial⟩

-- A>B B>Y T*A
theorem forbid88 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e8 : D G r 2 3) (e10 : D G r 3 1) (e13 : B G r 0 2) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e13
  refine obstruction hG hr hv
    ![(.hid 0, .blank), (.obs 3, .blank), (.hid 0, .blank), (.obs 2, .blank)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨⟨hu0, h0a⟩, trivial⟩ ⟨e10, trivial⟩ ⟨⟨hu0, h0b⟩, trivial⟩ ⟨e8, trivial⟩

-- A>B B>Y T*B
theorem forbid89 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e8 : D G r 2 3) (e10 : D G r 3 1) (e14 : B G r 0 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e14
  refine obstruction hG hr hv
    ![(.hid 0, .blank), (.obs 3, .blank), (.blank, .blank), (.obs 2, .hid 0)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨⟨hu0, h0a⟩, trivial⟩ ⟨e10, trivial⟩ ⟨trivial, trivial⟩ ⟨e8, ⟨hu0, h0b⟩⟩

-- A>B T*B Y*A
theorem forbid90 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e8 : D G r 2 3) (e14 : B G r 0 3) (e15 : B G r 1 2) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e14
  obtain ⟨u1,hu1,h1a,h1b⟩ := e15
  refine obstruction hG hr hv
    ![(.hid 0, .blank), (.hid 1, .blank), (.hid 1, .blank), (.obs 2, .hid 0)]
    (by decide +kernel) ![u0, u1, r 0] ?_
  exact onFour ⟨⟨hu0, h0a⟩, trivial⟩ ⟨⟨hu1, h1a⟩, trivial⟩ ⟨⟨hu1, h1b⟩, trivial⟩ ⟨e8, ⟨hu0, h0b⟩⟩

-- B>T B>Y B>A
theorem forbid91 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e9 : D G r 3 0) (e10 : D G r 3 1) (e11 : D G r 3 2) : False := by
  refine obstruction hG hr hv
    ![(.obs 3, .blank), (.obs 3, .blank), (.obs 3, .blank), (.blank, .blank)]
    (by decide +kernel) ![r 0, r 0, r 0] ?_
  exact onFour ⟨e9, trivial⟩ ⟨e10, trivial⟩ ⟨e11, trivial⟩ ⟨trivial, trivial⟩

-- B>T B>Y A*B
theorem forbid92 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e9 : D G r 3 0) (e10 : D G r 3 1) (e17 : B G r 2 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e17
  refine obstruction hG hr hv
    ![(.obs 3, .blank), (.obs 3, .blank), (.hid 0, .blank), (.hid 0, .blank)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨e9, trivial⟩ ⟨e10, trivial⟩ ⟨⟨hu0, h0a⟩, trivial⟩ ⟨⟨hu0, h0b⟩, trivial⟩

-- B>T B>A Y*A
theorem forbid93 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e9 : D G r 3 0) (e11 : D G r 3 2) (e15 : B G r 1 2) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e15
  refine obstruction hG hr hv
    ![(.obs 3, .blank), (.hid 0, .blank), (.obs 3, .hid 0), (.blank, .blank)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨e9, trivial⟩ ⟨⟨hu0, h0a⟩, trivial⟩ ⟨e11, ⟨hu0, h0b⟩⟩ ⟨trivial, trivial⟩

-- B>T B>A Y*B
theorem forbid94 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e9 : D G r 3 0) (e11 : D G r 3 2) (e16 : B G r 1 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e16
  refine obstruction hG hr hv
    ![(.obs 3, .blank), (.hid 0, .blank), (.obs 3, .blank), (.hid 0, .blank)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨e9, trivial⟩ ⟨⟨hu0, h0a⟩, trivial⟩ ⟨e11, trivial⟩ ⟨⟨hu0, h0b⟩, trivial⟩

-- B>T Y*A A*B
theorem forbid95 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e9 : D G r 3 0) (e15 : B G r 1 2) (e17 : B G r 2 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e15
  obtain ⟨u1,hu1,h1a,h1b⟩ := e17
  refine obstruction hG hr hv
    ![(.obs 3, .blank), (.hid 0, .blank), (.hid 0, .hid 1), (.hid 1, .blank)]
    (by decide +kernel) ![u0, u1, r 0] ?_
  exact onFour ⟨e9, trivial⟩ ⟨⟨hu0, h0a⟩, trivial⟩ ⟨⟨hu0, h0b⟩, ⟨hu1, h1a⟩⟩ ⟨⟨hu1, h1b⟩, trivial⟩

-- B>Y B>A T*B
theorem forbid96 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e10 : D G r 3 1) (e11 : D G r 3 2) (e14 : B G r 0 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e14
  refine obstruction hG hr hv
    ![(.hid 0, .blank), (.obs 3, .blank), (.obs 3, .blank), (.hid 0, .blank)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨⟨hu0, h0a⟩, trivial⟩ ⟨e10, trivial⟩ ⟨e11, trivial⟩ ⟨⟨hu0, h0b⟩, trivial⟩

-- B>Y T*B A*B
theorem forbid97 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e10 : D G r 3 1) (e14 : B G r 0 3) (e17 : B G r 2 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e14
  obtain ⟨u1,hu1,h1a,h1b⟩ := e17
  refine obstruction hG hr hv
    ![(.hid 0, .blank), (.obs 3, .blank), (.hid 1, .blank), (.hid 0, .hid 1)]
    (by decide +kernel) ![u0, u1, r 0] ?_
  exact onFour ⟨⟨hu0, h0a⟩, trivial⟩ ⟨e10, trivial⟩ ⟨⟨hu1, h1a⟩, trivial⟩ ⟨⟨hu0, h0b⟩, ⟨hu1, h1b⟩⟩

-- B>A T*B Y*A
theorem forbid98 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e11 : D G r 3 2) (e14 : B G r 0 3) (e15 : B G r 1 2) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e14
  obtain ⟨u1,hu1,h1a,h1b⟩ := e15
  refine obstruction hG hr hv
    ![(.hid 0, .blank), (.hid 1, .blank), (.obs 3, .hid 1), (.hid 0, .blank)]
    (by decide +kernel) ![u0, u1, r 0] ?_
  exact onFour ⟨⟨hu0, h0a⟩, trivial⟩ ⟨⟨hu1, h1a⟩, trivial⟩ ⟨e11, ⟨hu1, h1b⟩⟩ ⟨⟨hu0, h0b⟩, trivial⟩

-- T*A Y*B A*B
theorem forbid99 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e13 : B G r 0 2) (e16 : B G r 1 3) (e17 : B G r 2 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e13
  obtain ⟨u1,hu1,h1a,h1b⟩ := e16
  obtain ⟨u2,hu2,h2a,h2b⟩ := e17
  refine obstruction hG hr hv
    ![(.hid 0, .blank), (.hid 1, .blank), (.hid 0, .hid 2), (.hid 1, .hid 2)]
    (by decide +kernel) ![u0, u1, u2] ?_
  exact onFour ⟨⟨hu0, h0a⟩, trivial⟩ ⟨⟨hu1, h1a⟩, trivial⟩ ⟨⟨hu0, h0b⟩, ⟨hu2, h2a⟩⟩ ⟨⟨hu1, h1b⟩, ⟨hu2, h2b⟩⟩

-- T*B Y*A A*B
theorem forbid100 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e14 : B G r 0 3) (e15 : B G r 1 2) (e17 : B G r 2 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e14
  obtain ⟨u1,hu1,h1a,h1b⟩ := e15
  obtain ⟨u2,hu2,h2a,h2b⟩ := e17
  refine obstruction hG hr hv
    ![(.hid 0, .blank), (.hid 1, .blank), (.hid 1, .hid 2), (.hid 0, .hid 2)]
    (by decide +kernel) ![u0, u1, u2] ?_
  exact onFour ⟨⟨hu0, h0a⟩, trivial⟩ ⟨⟨hu1, h1a⟩, trivial⟩ ⟨⟨hu1, h1b⟩, ⟨hu2, h2a⟩⟩ ⟨⟨hu0, h0b⟩, ⟨hu2, h2b⟩⟩

-- T>Y Y>B B>A A*B
theorem forbid101 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e0 : D G r 0 1) (e5 : D G r 1 3) (e11 : D G r 3 2) (e17 : B G r 2 3) : False := by
  obtain ⟨u0,hu0,h0a,h0b⟩ := e17
  refine obstruction hG hr hv
    ![(.blank, .blank), (.obs 0, .blank), (.obs 3, .hid 0), (.obs 1, .hid 0)]
    (by decide +kernel) ![u0, r 0, r 0] ?_
  exact onFour ⟨trivial, trivial⟩ ⟨e0, trivial⟩ ⟨e11, ⟨hu0, h0a⟩⟩ ⟨e5, ⟨hu0, h0b⟩⟩

theorem ab_cycle (hG : Acyclic G) (h : D G r 2 3) (g : D G r 3 2) : False := by
  obtain ⟨rank,hr⟩ := hG
  exact (Link.lt h hr).not_ge (Link.lt g hr).le
end


/-! ### Certificates for negative path conditions -/

section
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

theorem dirCut {c : Colour} {Z U : Finset R}
    (h : ∀ i j, if c j ≠ 0 ∧ c i ≠ c j ∧ i ∉ Z ∧ i ∉ U then ¬ D G r i j else True) :
    DirOK G r c Z U := by
  intro i j e hj hz hu
  by_contra hn
  have hh := h i j
  rw [ite_eq_left (show c j ≠ 0 ∧ c i ≠ c j ∧ i ∉ Z ∧ i ∉ U from ⟨hj,hn,hz,hu⟩)] at hh
  exact hh e

theorem forkCut {c : Colour}
    (h : ∀ i j, if i < j ∧ c i ≠ 0 ∧ c j ≠ 0 ∧ c i ≠ c j then ¬ B G r i j else True) :
    ForkOK G r c := by
  intro i j hij e hi hj
  by_contra hn
  have hh := h i j
  rw [ite_eq_left (show i < j ∧ c i ≠ 0 ∧ c j ≠ 0 ∧ c i ≠ c j from ⟨hij,hi,hj,hn⟩)] at hh
  exact hh e
end

theorem cert0_0111 (hr : Function.Injective r)
    (n0 : ¬ D G r 0 1) (n1 : ¬ D G r 0 2) (n2 : ¬ D G r 0 3) :
    r 0 ∉ ancestors G {r 1} := by
  refine noAnc hr ![0, 1, 1, 1] rfl (by decide) ?_
  apply dirCut
  exact onFour
    (onFour trivial n0 n1 n2)
    (onFour trivial trivial trivial trivial)
    (onFour trivial trivial trivial trivial)
    (onFour trivial trivial trivial trivial)

theorem cert1_1222 (hr : Function.Injective r)
    (n0 : ¬ D G r 0 1) (n1 : ¬ D G r 0 2) (n2 : ¬ D G r 0 3) (n3 : ¬ D G r 1 0) (n12 : ¬ B G r 0 1) (n13 : ¬ B G r 0 2) (n14 : ¬ B G r 0 3) :
    DSep G {r 0} {r 1} {r 2,r 3} := by
  have h := colourSep (G := G) (x := 0) (y := 1) (Z := {2,3}) (U := ∅) hr ![1, 2, 2, 2]
    rfl rfl (by decide)
  suffices hd : DirOK G r ![1, 2, 2, 2] {2,3} ∅ by
    have hb : ForkOK G r ![1, 2, 2, 2] := by
      apply forkCut
      exact onFour
        (onFour trivial n12 n13 n14)
        (onFour trivial trivial trivial trivial)
        (onFour trivial trivial trivial trivial)
        (onFour trivial trivial trivial trivial)
    simpa only [image_empty,image_insert,image_singleton,under_empty] using h hd hb
  apply dirCut
  exact onFour
    (onFour trivial n0 n1 n2)
    (onFour n3 trivial trivial trivial)
    (onFour trivial trivial trivial trivial)
    (onFour trivial trivial trivial trivial)

theorem cert2_1222 (hr : Function.Injective r)
    (n0 : ¬ D G r 0 1) (n1 : ¬ D G r 0 2) (n2 : ¬ D G r 0 3) (n3 : ¬ D G r 1 0) (n6 : ¬ D G r 2 0) (n9 : ¬ D G r 3 0) (n12 : ¬ B G r 0 1) (n13 : ¬ B G r 0 2) (n14 : ¬ B G r 0 3) :
    DSep G {r 0} {r 3} ∅ := by
  have h := colourSep (G := G) (x := 0) (y := 3) (Z := ∅) (U := ∅) hr ![1, 2, 2, 2]
    rfl rfl (by decide)
  suffices hd : DirOK G r ![1, 2, 2, 2] ∅ ∅ by
    have hb : ForkOK G r ![1, 2, 2, 2] := by
      apply forkCut
      exact onFour
        (onFour trivial n12 n13 n14)
        (onFour trivial trivial trivial trivial)
        (onFour trivial trivial trivial trivial)
        (onFour trivial trivial trivial trivial)
    simpa only [image_empty,image_insert,image_singleton,under_empty] using h hd hb
  apply dirCut
  exact onFour
    (onFour trivial n0 n1 n2)
    (onFour n3 trivial trivial trivial)
    (onFour n6 trivial trivial trivial)
    (onFour n9 trivial trivial trivial)

theorem cover0 (hr : Function.Injective r)
    (n0 : ¬ D G r 0 1) (n1 : ¬ D G r 0 2) (n2 : ¬ D G r 0 3) (n3 : ¬ D G r 1 0) (n6 : ¬ D G r 2 0) (n9 : ¬ D G r 3 0) (n12 : ¬ B G r 0 1) (n13 : ¬ B G r 0 2) (n14 : ¬ B G r 0 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact (Or.inl (⟨cert0_0111 hr n0 n1 n2, cert1_1222 hr n0 n1 n2 n3 n12 n13 n14, (Or.inl (cert2_1222 hr n0 n1 n2 n3 n6 n9 n12 n13 n14))⟩))

theorem cert0_0100 (hr : Function.Injective r)
    (n0 : ¬ D G r 0 1) (n7 : ¬ D G r 2 1) (n10 : ¬ D G r 3 1) :
    r 0 ∉ ancestors G {r 1} := by
  refine noAnc hr ![0, 1, 0, 0] rfl (by decide) ?_
  apply dirCut
  exact onFour
    (onFour trivial n0 trivial trivial)
    (onFour trivial trivial trivial trivial)
    (onFour trivial n7 trivial trivial)
    (onFour trivial n10 trivial trivial)

theorem cert1_1211 (hr : Function.Injective r)
    (n0 : ¬ D G r 0 1) (n3 : ¬ D G r 1 0) (n4 : ¬ D G r 1 2) (n5 : ¬ D G r 1 3) (n12 : ¬ B G r 0 1) (n15 : ¬ B G r 1 2) (n16 : ¬ B G r 1 3) :
    DSep G {r 0} {r 1} {r 2,r 3} := by
  have h := colourSep (G := G) (x := 0) (y := 1) (Z := {2,3}) (U := ∅) hr ![1, 2, 1, 1]
    rfl rfl (by decide)
  suffices hd : DirOK G r ![1, 2, 1, 1] {2,3} ∅ by
    have hb : ForkOK G r ![1, 2, 1, 1] := by
      apply forkCut
      exact onFour
        (onFour trivial n12 trivial trivial)
        (onFour trivial trivial n15 n16)
        (onFour trivial trivial trivial trivial)
        (onFour trivial trivial trivial trivial)
    simpa only [image_empty,image_insert,image_singleton,under_empty] using h hd hb
  apply dirCut
  exact onFour
    (onFour trivial n0 trivial trivial)
    (onFour n3 trivial n4 n5)
    (onFour trivial trivial trivial trivial)
    (onFour trivial trivial trivial trivial)

theorem cert4_2122 (hr : Function.Injective r)
    (n0 : ¬ D G r 0 1) (n3 : ¬ D G r 1 0) (n4 : ¬ D G r 1 2) (n5 : ¬ D G r 1 3) (n7 : ¬ D G r 2 1) (n10 : ¬ D G r 3 1) (n12 : ¬ B G r 0 1) (n15 : ¬ B G r 1 2) (n16 : ¬ B G r 1 3) :
    DSep G {r 1} {r 2} ∅ := by
  have h := colourSep (G := G) (x := 1) (y := 2) (Z := ∅) (U := ∅) hr ![2, 1, 2, 2]
    rfl rfl (by decide)
  suffices hd : DirOK G r ![2, 1, 2, 2] ∅ ∅ by
    have hb : ForkOK G r ![2, 1, 2, 2] := by
      apply forkCut
      exact onFour
        (onFour trivial n12 trivial trivial)
        (onFour trivial trivial n15 n16)
        (onFour trivial trivial trivial trivial)
        (onFour trivial trivial trivial trivial)
    simpa only [image_empty,image_insert,image_singleton,under_empty] using h hd hb
  apply dirCut
  exact onFour
    (onFour trivial n0 trivial trivial)
    (onFour n3 trivial n4 n5)
    (onFour trivial n7 trivial trivial)
    (onFour trivial n10 trivial trivial)

theorem cover1 (hr : Function.Injective r)
    (n0 : ¬ D G r 0 1) (n3 : ¬ D G r 1 0) (n4 : ¬ D G r 1 2) (n5 : ¬ D G r 1 3) (n7 : ¬ D G r 2 1) (n10 : ¬ D G r 3 1) (n12 : ¬ B G r 0 1) (n15 : ¬ B G r 1 2) (n16 : ¬ B G r 1 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact (Or.inl (⟨cert0_0100 hr n0 n7 n10, cert1_1211 hr n0 n3 n4 n5 n12 n15 n16, (Or.inr (Or.inr (cert4_2122 hr n0 n3 n4 n5 n7 n10 n12 n15 n16)))⟩))

theorem cert3_0012 (hr : Function.Injective r)
    (n1 : ¬ D G r 0 2) (n2 : ¬ D G r 0 3) (n4 : ¬ D G r 1 2) (n5 : ¬ D G r 1 3) (n8 : ¬ D G r 2 3) (n11 : ¬ D G r 3 2) (n17 : ¬ B G r 2 3) :
    DSep G {r 2} {r 3} ∅ := by
  have h := colourSep (G := G) (x := 2) (y := 3) (Z := ∅) (U := ∅) hr ![0, 0, 1, 2]
    rfl rfl (by decide)
  suffices hd : DirOK G r ![0, 0, 1, 2] ∅ ∅ by
    have hb : ForkOK G r ![0, 0, 1, 2] := by
      apply forkCut
      exact onFour
        (onFour trivial trivial trivial trivial)
        (onFour trivial trivial trivial trivial)
        (onFour trivial trivial trivial n17)
        (onFour trivial trivial trivial trivial)
    simpa only [image_empty,image_insert,image_singleton,under_empty] using h hd hb
  apply dirCut
  exact onFour
    (onFour trivial trivial n1 n2)
    (onFour trivial trivial n4 n5)
    (onFour trivial trivial trivial n8)
    (onFour trivial trivial n11 trivial)

theorem cover2 (hr : Function.Injective r)
    (n0 : ¬ D G r 0 1) (n1 : ¬ D G r 0 2) (n2 : ¬ D G r 0 3) (n3 : ¬ D G r 1 0) (n4 : ¬ D G r 1 2) (n5 : ¬ D G r 1 3) (n8 : ¬ D G r 2 3) (n11 : ¬ D G r 3 2) (n12 : ¬ B G r 0 1) (n13 : ¬ B G r 0 2) (n14 : ¬ B G r 0 3) (n17 : ¬ B G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact (Or.inl (⟨cert0_0111 hr n0 n1 n2, cert1_1222 hr n0 n1 n2 n3 n12 n13 n14, (Or.inr (Or.inl (cert3_0012 hr n1 n2 n4 n5 n8 n11 n17)))⟩))

theorem cert1_1221 (hr : Function.Injective r)
    (n0 : ¬ D G r 0 1) (n1 : ¬ D G r 0 2) (n3 : ¬ D G r 1 0) (n5 : ¬ D G r 1 3) (n12 : ¬ B G r 0 1) (n13 : ¬ B G r 0 2) (n16 : ¬ B G r 1 3) (n17 : ¬ B G r 2 3) :
    DSep G {r 0} {r 1} {r 2,r 3} := by
  have h := colourSep (G := G) (x := 0) (y := 1) (Z := {2,3}) (U := ∅) hr ![1, 2, 2, 1]
    rfl rfl (by decide)
  suffices hd : DirOK G r ![1, 2, 2, 1] {2,3} ∅ by
    have hb : ForkOK G r ![1, 2, 2, 1] := by
      apply forkCut
      exact onFour
        (onFour trivial n12 n13 trivial)
        (onFour trivial trivial trivial n16)
        (onFour trivial trivial trivial n17)
        (onFour trivial trivial trivial trivial)
    simpa only [image_empty,image_insert,image_singleton,under_empty] using h hd hb
  apply dirCut
  exact onFour
    (onFour trivial n0 n1 trivial)
    (onFour n3 trivial trivial n5)
    (onFour trivial trivial trivial trivial)
    (onFour trivial trivial trivial trivial)

theorem cover3 (hr : Function.Injective r)
    (n0 : ¬ D G r 0 1) (n1 : ¬ D G r 0 2) (n2 : ¬ D G r 0 3) (n3 : ¬ D G r 1 0) (n4 : ¬ D G r 1 2) (n5 : ¬ D G r 1 3) (n8 : ¬ D G r 2 3) (n11 : ¬ D G r 3 2) (n12 : ¬ B G r 0 1) (n13 : ¬ B G r 0 2) (n16 : ¬ B G r 1 3) (n17 : ¬ B G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact (Or.inl (⟨cert0_0111 hr n0 n1 n2, cert1_1221 hr n0 n1 n3 n5 n12 n13 n16 n17, (Or.inr (Or.inl (cert3_0012 hr n1 n2 n4 n5 n8 n11 n17)))⟩))

theorem cert1_1212 (hr : Function.Injective r)
    (n0 : ¬ D G r 0 1) (n2 : ¬ D G r 0 3) (n3 : ¬ D G r 1 0) (n4 : ¬ D G r 1 2) (n12 : ¬ B G r 0 1) (n14 : ¬ B G r 0 3) (n15 : ¬ B G r 1 2) (n17 : ¬ B G r 2 3) :
    DSep G {r 0} {r 1} {r 2,r 3} := by
  have h := colourSep (G := G) (x := 0) (y := 1) (Z := {2,3}) (U := ∅) hr ![1, 2, 1, 2]
    rfl rfl (by decide)
  suffices hd : DirOK G r ![1, 2, 1, 2] {2,3} ∅ by
    have hb : ForkOK G r ![1, 2, 1, 2] := by
      apply forkCut
      exact onFour
        (onFour trivial n12 trivial n14)
        (onFour trivial trivial n15 trivial)
        (onFour trivial trivial trivial n17)
        (onFour trivial trivial trivial trivial)
    simpa only [image_empty,image_insert,image_singleton,under_empty] using h hd hb
  apply dirCut
  exact onFour
    (onFour trivial n0 trivial n2)
    (onFour n3 trivial n4 trivial)
    (onFour trivial trivial trivial trivial)
    (onFour trivial trivial trivial trivial)

theorem cover4 (hr : Function.Injective r)
    (n0 : ¬ D G r 0 1) (n1 : ¬ D G r 0 2) (n2 : ¬ D G r 0 3) (n3 : ¬ D G r 1 0) (n4 : ¬ D G r 1 2) (n5 : ¬ D G r 1 3) (n8 : ¬ D G r 2 3) (n11 : ¬ D G r 3 2) (n12 : ¬ B G r 0 1) (n14 : ¬ B G r 0 3) (n15 : ¬ B G r 1 2) (n17 : ¬ B G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact (Or.inl (⟨cert0_0111 hr n0 n1 n2, cert1_1212 hr n0 n2 n3 n4 n12 n14 n15 n17, (Or.inr (Or.inl (cert3_0012 hr n1 n2 n4 n5 n8 n11 n17)))⟩))

theorem cover5 (hr : Function.Injective r)
    (n0 : ¬ D G r 0 1) (n1 : ¬ D G r 0 2) (n2 : ¬ D G r 0 3) (n3 : ¬ D G r 1 0) (n4 : ¬ D G r 1 2) (n5 : ¬ D G r 1 3) (n8 : ¬ D G r 2 3) (n11 : ¬ D G r 3 2) (n12 : ¬ B G r 0 1) (n15 : ¬ B G r 1 2) (n16 : ¬ B G r 1 3) (n17 : ¬ B G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact (Or.inl (⟨cert0_0111 hr n0 n1 n2, cert1_1211 hr n0 n3 n4 n5 n12 n15 n16, (Or.inr (Or.inl (cert3_0012 hr n1 n2 n4 n5 n8 n11 n17)))⟩))

theorem cert0_0101 (hr : Function.Injective r)
    (n0 : ¬ D G r 0 1) (n2 : ¬ D G r 0 3) (n7 : ¬ D G r 2 1) (n8 : ¬ D G r 2 3) :
    r 0 ∉ ancestors G {r 1} := by
  refine noAnc hr ![0, 1, 0, 1] rfl (by decide) ?_
  apply dirCut
  exact onFour
    (onFour trivial n0 trivial n2)
    (onFour trivial trivial trivial trivial)
    (onFour trivial n7 trivial n8)
    (onFour trivial trivial trivial trivial)

theorem cert3_0212 (hr : Function.Injective r)
    (n0 : ¬ D G r 0 1) (n1 : ¬ D G r 0 2) (n2 : ¬ D G r 0 3) (n4 : ¬ D G r 1 2) (n7 : ¬ D G r 2 1) (n8 : ¬ D G r 2 3) (n11 : ¬ D G r 3 2) (n15 : ¬ B G r 1 2) (n17 : ¬ B G r 2 3) :
    DSep G {r 2} {r 3} ∅ := by
  have h := colourSep (G := G) (x := 2) (y := 3) (Z := ∅) (U := ∅) hr ![0, 2, 1, 2]
    rfl rfl (by decide)
  suffices hd : DirOK G r ![0, 2, 1, 2] ∅ ∅ by
    have hb : ForkOK G r ![0, 2, 1, 2] := by
      apply forkCut
      exact onFour
        (onFour trivial trivial trivial trivial)
        (onFour trivial trivial n15 trivial)
        (onFour trivial trivial trivial n17)
        (onFour trivial trivial trivial trivial)
    simpa only [image_empty,image_insert,image_singleton,under_empty] using h hd hb
  apply dirCut
  exact onFour
    (onFour trivial n0 n1 n2)
    (onFour trivial trivial n4 trivial)
    (onFour trivial n7 trivial n8)
    (onFour trivial trivial n11 trivial)

theorem cover6 (hr : Function.Injective r)
    (n0 : ¬ D G r 0 1) (n1 : ¬ D G r 0 2) (n2 : ¬ D G r 0 3) (n3 : ¬ D G r 1 0) (n4 : ¬ D G r 1 2) (n7 : ¬ D G r 2 1) (n8 : ¬ D G r 2 3) (n11 : ¬ D G r 3 2) (n12 : ¬ B G r 0 1) (n14 : ¬ B G r 0 3) (n15 : ¬ B G r 1 2) (n17 : ¬ B G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact (Or.inl (⟨cert0_0101 hr n0 n2 n7 n8, cert1_1212 hr n0 n2 n3 n4 n12 n14 n15 n17, (Or.inr (Or.inl (cert3_0212 hr n0 n1 n2 n4 n7 n8 n11 n15 n17)))⟩))

theorem cert4_0120 (hr : Function.Injective r)
    (n0 : ¬ D G r 0 1) (n1 : ¬ D G r 0 2) (n4 : ¬ D G r 1 2) (n7 : ¬ D G r 2 1) (n10 : ¬ D G r 3 1) (n11 : ¬ D G r 3 2) (n15 : ¬ B G r 1 2) :
    DSep G {r 1} {r 2} ∅ := by
  have h := colourSep (G := G) (x := 1) (y := 2) (Z := ∅) (U := ∅) hr ![0, 1, 2, 0]
    rfl rfl (by decide)
  suffices hd : DirOK G r ![0, 1, 2, 0] ∅ ∅ by
    have hb : ForkOK G r ![0, 1, 2, 0] := by
      apply forkCut
      exact onFour
        (onFour trivial trivial trivial trivial)
        (onFour trivial trivial n15 trivial)
        (onFour trivial trivial trivial trivial)
        (onFour trivial trivial trivial trivial)
    simpa only [image_empty,image_insert,image_singleton,under_empty] using h hd hb
  apply dirCut
  exact onFour
    (onFour trivial n0 n1 trivial)
    (onFour trivial trivial n4 trivial)
    (onFour trivial n7 trivial trivial)
    (onFour trivial n10 n11 trivial)

theorem cover7 (hr : Function.Injective r)
    (n0 : ¬ D G r 0 1) (n1 : ¬ D G r 0 2) (n2 : ¬ D G r 0 3) (n3 : ¬ D G r 1 0) (n4 : ¬ D G r 1 2) (n7 : ¬ D G r 2 1) (n10 : ¬ D G r 3 1) (n11 : ¬ D G r 3 2) (n12 : ¬ B G r 0 1) (n13 : ¬ B G r 0 2) (n14 : ¬ B G r 0 3) (n15 : ¬ B G r 1 2) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact (Or.inl (⟨cert0_0100 hr n0 n7 n10, cert1_1222 hr n0 n1 n2 n3 n12 n13 n14, (Or.inr (Or.inr (cert4_0120 hr n0 n1 n4 n7 n10 n11 n15)))⟩))

theorem cover8 (hr : Function.Injective r)
    (n0 : ¬ D G r 0 1) (n1 : ¬ D G r 0 2) (n2 : ¬ D G r 0 3) (n3 : ¬ D G r 1 0) (n4 : ¬ D G r 1 2) (n7 : ¬ D G r 2 1) (n10 : ¬ D G r 3 1) (n11 : ¬ D G r 3 2) (n12 : ¬ B G r 0 1) (n14 : ¬ B G r 0 3) (n15 : ¬ B G r 1 2) (n17 : ¬ B G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact (Or.inl (⟨cert0_0100 hr n0 n7 n10, cert1_1212 hr n0 n2 n3 n4 n12 n14 n15 n17, (Or.inr (Or.inr (cert4_0120 hr n0 n1 n4 n7 n10 n11 n15)))⟩))

theorem cert0_0110 (hr : Function.Injective r)
    (n0 : ¬ D G r 0 1) (n1 : ¬ D G r 0 2) (n10 : ¬ D G r 3 1) (n11 : ¬ D G r 3 2) :
    r 0 ∉ ancestors G {r 1} := by
  refine noAnc hr ![0, 1, 1, 0] rfl (by decide) ?_
  apply dirCut
  exact onFour
    (onFour trivial n0 n1 trivial)
    (onFour trivial trivial trivial trivial)
    (onFour trivial trivial trivial trivial)
    (onFour trivial n10 n11 trivial)

theorem cert3_0112 (hr : Function.Injective r)
    (n0 : ¬ D G r 0 1) (n1 : ¬ D G r 0 2) (n2 : ¬ D G r 0 3) (n5 : ¬ D G r 1 3) (n8 : ¬ D G r 2 3) (n10 : ¬ D G r 3 1) (n11 : ¬ D G r 3 2) (n16 : ¬ B G r 1 3) (n17 : ¬ B G r 2 3) :
    DSep G {r 2} {r 3} ∅ := by
  have h := colourSep (G := G) (x := 2) (y := 3) (Z := ∅) (U := ∅) hr ![0, 1, 1, 2]
    rfl rfl (by decide)
  suffices hd : DirOK G r ![0, 1, 1, 2] ∅ ∅ by
    have hb : ForkOK G r ![0, 1, 1, 2] := by
      apply forkCut
      exact onFour
        (onFour trivial trivial trivial trivial)
        (onFour trivial trivial trivial n16)
        (onFour trivial trivial trivial n17)
        (onFour trivial trivial trivial trivial)
    simpa only [image_empty,image_insert,image_singleton,under_empty] using h hd hb
  apply dirCut
  exact onFour
    (onFour trivial n0 n1 n2)
    (onFour trivial trivial trivial n5)
    (onFour trivial trivial trivial n8)
    (onFour trivial n10 n11 trivial)

theorem cover9 (hr : Function.Injective r)
    (n0 : ¬ D G r 0 1) (n1 : ¬ D G r 0 2) (n2 : ¬ D G r 0 3) (n3 : ¬ D G r 1 0) (n5 : ¬ D G r 1 3) (n8 : ¬ D G r 2 3) (n10 : ¬ D G r 3 1) (n11 : ¬ D G r 3 2) (n12 : ¬ B G r 0 1) (n13 : ¬ B G r 0 2) (n16 : ¬ B G r 1 3) (n17 : ¬ B G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact (Or.inl (⟨cert0_0110 hr n0 n1 n10 n11, cert1_1221 hr n0 n1 n3 n5 n12 n13 n16 n17, (Or.inr (Or.inl (cert3_0112 hr n0 n1 n2 n5 n8 n10 n11 n16 n17)))⟩))

theorem cert3_2112 (hr : Function.Injective r)
    (n0 : ¬ D G r 0 1) (n1 : ¬ D G r 0 2) (n3 : ¬ D G r 1 0) (n5 : ¬ D G r 1 3) (n6 : ¬ D G r 2 0) (n8 : ¬ D G r 2 3) (n10 : ¬ D G r 3 1) (n11 : ¬ D G r 3 2) (n12 : ¬ B G r 0 1) (n13 : ¬ B G r 0 2) (n16 : ¬ B G r 1 3) (n17 : ¬ B G r 2 3) :
    DSep G {r 2} {r 3} ∅ := by
  have h := colourSep (G := G) (x := 2) (y := 3) (Z := ∅) (U := ∅) hr ![2, 1, 1, 2]
    rfl rfl (by decide)
  suffices hd : DirOK G r ![2, 1, 1, 2] ∅ ∅ by
    have hb : ForkOK G r ![2, 1, 1, 2] := by
      apply forkCut
      exact onFour
        (onFour trivial n12 n13 trivial)
        (onFour trivial trivial trivial n16)
        (onFour trivial trivial trivial n17)
        (onFour trivial trivial trivial trivial)
    simpa only [image_empty,image_insert,image_singleton,under_empty] using h hd hb
  apply dirCut
  exact onFour
    (onFour trivial n0 n1 trivial)
    (onFour n3 trivial trivial n5)
    (onFour n6 trivial trivial n8)
    (onFour trivial n10 n11 trivial)

theorem cover10 (hr : Function.Injective r)
    (n0 : ¬ D G r 0 1) (n1 : ¬ D G r 0 2) (n3 : ¬ D G r 1 0) (n5 : ¬ D G r 1 3) (n6 : ¬ D G r 2 0) (n8 : ¬ D G r 2 3) (n10 : ¬ D G r 3 1) (n11 : ¬ D G r 3 2) (n12 : ¬ B G r 0 1) (n13 : ¬ B G r 0 2) (n16 : ¬ B G r 1 3) (n17 : ¬ B G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact (Or.inl (⟨cert0_0110 hr n0 n1 n10 n11, cert1_1221 hr n0 n1 n3 n5 n12 n13 n16 n17, (Or.inr (Or.inl (cert3_2112 hr n0 n1 n3 n5 n6 n8 n10 n11 n12 n13 n16 n17)))⟩))

theorem cert2_1202 (hr : Function.Injective r)
    (n0 : ¬ D G r 0 1) (n2 : ¬ D G r 0 3) (n3 : ¬ D G r 1 0) (n6 : ¬ D G r 2 0) (n7 : ¬ D G r 2 1) (n8 : ¬ D G r 2 3) (n9 : ¬ D G r 3 0) (n12 : ¬ B G r 0 1) (n14 : ¬ B G r 0 3) :
    DSep G {r 0} {r 3} ∅ := by
  have h := colourSep (G := G) (x := 0) (y := 3) (Z := ∅) (U := ∅) hr ![1, 2, 0, 2]
    rfl rfl (by decide)
  suffices hd : DirOK G r ![1, 2, 0, 2] ∅ ∅ by
    have hb : ForkOK G r ![1, 2, 0, 2] := by
      apply forkCut
      exact onFour
        (onFour trivial n12 trivial n14)
        (onFour trivial trivial trivial trivial)
        (onFour trivial trivial trivial trivial)
        (onFour trivial trivial trivial trivial)
    simpa only [image_empty,image_insert,image_singleton,under_empty] using h hd hb
  apply dirCut
  exact onFour
    (onFour trivial n0 trivial n2)
    (onFour n3 trivial trivial trivial)
    (onFour n6 n7 trivial n8)
    (onFour n9 trivial trivial trivial)

theorem cover11 (hr : Function.Injective r)
    (n0 : ¬ D G r 0 1) (n2 : ¬ D G r 0 3) (n3 : ¬ D G r 1 0) (n4 : ¬ D G r 1 2) (n6 : ¬ D G r 2 0) (n7 : ¬ D G r 2 1) (n8 : ¬ D G r 2 3) (n9 : ¬ D G r 3 0) (n12 : ¬ B G r 0 1) (n14 : ¬ B G r 0 3) (n15 : ¬ B G r 1 2) (n17 : ¬ B G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact (Or.inl (⟨cert0_0101 hr n0 n2 n7 n8, cert1_1212 hr n0 n2 n3 n4 n12 n14 n15 n17, (Or.inl (cert2_1202 hr n0 n2 n3 n6 n7 n8 n9 n12 n14))⟩))

theorem cert2_1212 (hr : Function.Injective r)
    (n0 : ¬ D G r 0 1) (n2 : ¬ D G r 0 3) (n3 : ¬ D G r 1 0) (n4 : ¬ D G r 1 2) (n7 : ¬ D G r 2 1) (n8 : ¬ D G r 2 3) (n9 : ¬ D G r 3 0) (n11 : ¬ D G r 3 2) (n12 : ¬ B G r 0 1) (n14 : ¬ B G r 0 3) (n15 : ¬ B G r 1 2) (n17 : ¬ B G r 2 3) :
    DSep G {r 0} {r 3} ∅ := by
  have h := colourSep (G := G) (x := 0) (y := 3) (Z := ∅) (U := ∅) hr ![1, 2, 1, 2]
    rfl rfl (by decide)
  suffices hd : DirOK G r ![1, 2, 1, 2] ∅ ∅ by
    have hb : ForkOK G r ![1, 2, 1, 2] := by
      apply forkCut
      exact onFour
        (onFour trivial n12 trivial n14)
        (onFour trivial trivial n15 trivial)
        (onFour trivial trivial trivial n17)
        (onFour trivial trivial trivial trivial)
    simpa only [image_empty,image_insert,image_singleton,under_empty] using h hd hb
  apply dirCut
  exact onFour
    (onFour trivial n0 trivial n2)
    (onFour n3 trivial n4 trivial)
    (onFour trivial n7 trivial n8)
    (onFour n9 trivial n11 trivial)

theorem cover12 (hr : Function.Injective r)
    (n0 : ¬ D G r 0 1) (n2 : ¬ D G r 0 3) (n3 : ¬ D G r 1 0) (n4 : ¬ D G r 1 2) (n7 : ¬ D G r 2 1) (n8 : ¬ D G r 2 3) (n9 : ¬ D G r 3 0) (n11 : ¬ D G r 3 2) (n12 : ¬ B G r 0 1) (n14 : ¬ B G r 0 3) (n15 : ¬ B G r 1 2) (n17 : ¬ B G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact (Or.inl (⟨cert0_0101 hr n0 n2 n7 n8, cert1_1212 hr n0 n2 n3 n4 n12 n14 n15 n17, (Or.inl (cert2_1212 hr n0 n2 n3 n4 n7 n8 n9 n11 n12 n14 n15 n17))⟩))

theorem cert4_2120 (hr : Function.Injective r)
    (n0 : ¬ D G r 0 1) (n3 : ¬ D G r 1 0) (n4 : ¬ D G r 1 2) (n7 : ¬ D G r 2 1) (n9 : ¬ D G r 3 0) (n10 : ¬ D G r 3 1) (n11 : ¬ D G r 3 2) (n12 : ¬ B G r 0 1) (n15 : ¬ B G r 1 2) :
    DSep G {r 1} {r 2} ∅ := by
  have h := colourSep (G := G) (x := 1) (y := 2) (Z := ∅) (U := ∅) hr ![2, 1, 2, 0]
    rfl rfl (by decide)
  suffices hd : DirOK G r ![2, 1, 2, 0] ∅ ∅ by
    have hb : ForkOK G r ![2, 1, 2, 0] := by
      apply forkCut
      exact onFour
        (onFour trivial n12 trivial trivial)
        (onFour trivial trivial n15 trivial)
        (onFour trivial trivial trivial trivial)
        (onFour trivial trivial trivial trivial)
    simpa only [image_empty,image_insert,image_singleton,under_empty] using h hd hb
  apply dirCut
  exact onFour
    (onFour trivial n0 trivial trivial)
    (onFour n3 trivial n4 trivial)
    (onFour trivial n7 trivial trivial)
    (onFour n9 n10 n11 trivial)

theorem cover13 (hr : Function.Injective r)
    (n0 : ¬ D G r 0 1) (n2 : ¬ D G r 0 3) (n3 : ¬ D G r 1 0) (n4 : ¬ D G r 1 2) (n7 : ¬ D G r 2 1) (n9 : ¬ D G r 3 0) (n10 : ¬ D G r 3 1) (n11 : ¬ D G r 3 2) (n12 : ¬ B G r 0 1) (n14 : ¬ B G r 0 3) (n15 : ¬ B G r 1 2) (n17 : ¬ B G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact (Or.inl (⟨cert0_0100 hr n0 n7 n10, cert1_1212 hr n0 n2 n3 n4 n12 n14 n15 n17, (Or.inr (Or.inr (cert4_2120 hr n0 n3 n4 n7 n9 n10 n11 n12 n15)))⟩))

theorem cert5_1112 (hr : Function.Injective r)
    (n2 : ¬ D G r 0 3) (n9 : ¬ D G r 3 0) (n10 : ¬ D G r 3 1) (n11 : ¬ D G r 3 2) (n14 : ¬ B G r 0 3) (n16 : ¬ B G r 1 3) (n17 : ¬ B G r 2 3) :
    DSep G {r 0} {r 3} {r 2,r 1} := by
  have h := colourSep (G := G) (x := 0) (y := 3) (Z := {2,1}) (U := ∅) hr ![1, 1, 1, 2]
    rfl rfl (by decide)
  suffices hd : DirOK G r ![1, 1, 1, 2] {2,1} ∅ by
    have hb : ForkOK G r ![1, 1, 1, 2] := by
      apply forkCut
      exact onFour
        (onFour trivial trivial trivial n14)
        (onFour trivial trivial trivial n16)
        (onFour trivial trivial trivial n17)
        (onFour trivial trivial trivial trivial)
    simpa only [image_empty,image_insert,image_singleton,under_empty] using h hd hb
  apply dirCut
  exact onFour
    (onFour trivial trivial trivial n2)
    (onFour trivial trivial trivial trivial)
    (onFour trivial trivial trivial trivial)
    (onFour n9 n10 n11 trivial)

theorem cert6_1210 (hr : Function.Injective r)
    (n3 : ¬ D G r 1 0) (n4 : ¬ D G r 1 2) (n7 : ¬ D G r 2 1) (n9 : ¬ D G r 3 0) (n10 : ¬ D G r 3 1) (n11 : ¬ D G r 3 2) (n12 : ¬ B G r 0 1) (n15 : ¬ B G r 1 2) :
    DSep G {r 2} {r 1} {r 0} := by
  have h := colourSep (G := G) (x := 2) (y := 1) (Z := {0}) (U := ∅) hr ![1, 2, 1, 0]
    rfl rfl (by decide)
  suffices hd : DirOK G r ![1, 2, 1, 0] {0} ∅ by
    have hb : ForkOK G r ![1, 2, 1, 0] := by
      apply forkCut
      exact onFour
        (onFour trivial n12 trivial trivial)
        (onFour trivial trivial n15 trivial)
        (onFour trivial trivial trivial trivial)
        (onFour trivial trivial trivial trivial)
    simpa only [image_empty,image_insert,image_singleton,under_empty] using h hd hb
  apply dirCut
  exact onFour
    (onFour trivial trivial trivial trivial)
    (onFour n3 trivial n4 trivial)
    (onFour trivial n7 trivial trivial)
    (onFour n9 n10 n11 trivial)

theorem cert7_1210 (hr : Function.Injective r)
    (n3 : ¬ D G r 1 0) (n4 : ¬ D G r 1 2) (n7 : ¬ D G r 2 1) (n9 : ¬ D G r 3 0) (n10 : ¬ D G r 3 1) (n11 : ¬ D G r 3 2) (n12 : ¬ B G r 0 1) (n15 : ¬ B G r 1 2) :
    DSep (under G {r 0}) {r 0} {r 1} ∅ := by
  have h := colourSep (G := G) (x := 0) (y := 1) (Z := ∅) (U := {0}) hr ![1, 2, 1, 0]
    rfl rfl (by decide)
  suffices hd : DirOK G r ![1, 2, 1, 0] ∅ {0} by
    have hb : ForkOK G r ![1, 2, 1, 0] := by
      apply forkCut
      exact onFour
        (onFour trivial n12 trivial trivial)
        (onFour trivial trivial n15 trivial)
        (onFour trivial trivial trivial trivial)
        (onFour trivial trivial trivial trivial)
    simpa only [image_empty,image_insert,image_singleton,under_empty] using h hd hb
  apply dirCut
  exact onFour
    (onFour trivial trivial trivial trivial)
    (onFour n3 trivial n4 trivial)
    (onFour trivial n7 trivial trivial)
    (onFour n9 n10 n11 trivial)

theorem cover14 (hr : Function.Injective r)
    (n2 : ¬ D G r 0 3) (n3 : ¬ D G r 1 0) (n4 : ¬ D G r 1 2) (n7 : ¬ D G r 2 1) (n9 : ¬ D G r 3 0) (n10 : ¬ D G r 3 1) (n11 : ¬ D G r 3 2) (n12 : ¬ B G r 0 1) (n14 : ¬ B G r 0 3) (n15 : ¬ B G r 1 2) (n16 : ¬ B G r 1 3) (n17 : ¬ B G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact (Or.inr (Or.inl (⟨cert5_1112 hr n2 n9 n10 n11 n14 n16 n17, cert6_1210 hr n3 n4 n7 n9 n10 n11 n12 n15, cert7_1210 hr n3 n4 n7 n9 n10 n11 n12 n15⟩)))

theorem cert2_1002 (hr : Function.Injective r)
    (n2 : ¬ D G r 0 3) (n3 : ¬ D G r 1 0) (n5 : ¬ D G r 1 3) (n6 : ¬ D G r 2 0) (n8 : ¬ D G r 2 3) (n9 : ¬ D G r 3 0) (n14 : ¬ B G r 0 3) :
    DSep G {r 0} {r 3} ∅ := by
  have h := colourSep (G := G) (x := 0) (y := 3) (Z := ∅) (U := ∅) hr ![1, 0, 0, 2]
    rfl rfl (by decide)
  suffices hd : DirOK G r ![1, 0, 0, 2] ∅ ∅ by
    have hb : ForkOK G r ![1, 0, 0, 2] := by
      apply forkCut
      exact onFour
        (onFour trivial trivial trivial n14)
        (onFour trivial trivial trivial trivial)
        (onFour trivial trivial trivial trivial)
        (onFour trivial trivial trivial trivial)
    simpa only [image_empty,image_insert,image_singleton,under_empty] using h hd hb
  apply dirCut
  exact onFour
    (onFour trivial trivial trivial n2)
    (onFour n3 trivial trivial n5)
    (onFour n6 trivial trivial n8)
    (onFour n9 trivial trivial trivial)

theorem cover15 (hr : Function.Injective r)
    (n0 : ¬ D G r 0 1) (n1 : ¬ D G r 0 2) (n2 : ¬ D G r 0 3) (n3 : ¬ D G r 1 0) (n4 : ¬ D G r 1 2) (n5 : ¬ D G r 1 3) (n6 : ¬ D G r 2 0) (n8 : ¬ D G r 2 3) (n9 : ¬ D G r 3 0) (n12 : ¬ B G r 0 1) (n14 : ¬ B G r 0 3) (n15 : ¬ B G r 1 2) (n16 : ¬ B G r 1 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact (Or.inl (⟨cert0_0111 hr n0 n1 n2, cert1_1211 hr n0 n3 n4 n5 n12 n15 n16, (Or.inl (cert2_1002 hr n2 n3 n5 n6 n8 n9 n14))⟩))

theorem cover16 (hr : Function.Injective r)
    (n0 : ¬ D G r 0 1) (n1 : ¬ D G r 0 2) (n2 : ¬ D G r 0 3) (n3 : ¬ D G r 1 0) (n4 : ¬ D G r 1 2) (n5 : ¬ D G r 1 3) (n6 : ¬ D G r 2 0) (n8 : ¬ D G r 2 3) (n9 : ¬ D G r 3 0) (n12 : ¬ B G r 0 1) (n14 : ¬ B G r 0 3) (n15 : ¬ B G r 1 2) (n17 : ¬ B G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact (Or.inl (⟨cert0_0111 hr n0 n1 n2, cert1_1212 hr n0 n2 n3 n4 n12 n14 n15 n17, (Or.inl (cert2_1002 hr n2 n3 n5 n6 n8 n9 n14))⟩))

theorem cover17 (hr : Function.Injective r)
    (n0 : ¬ D G r 0 1) (n2 : ¬ D G r 0 3) (n3 : ¬ D G r 1 0) (n4 : ¬ D G r 1 2) (n5 : ¬ D G r 1 3) (n6 : ¬ D G r 2 0) (n7 : ¬ D G r 2 1) (n8 : ¬ D G r 2 3) (n9 : ¬ D G r 3 0) (n12 : ¬ B G r 0 1) (n14 : ¬ B G r 0 3) (n15 : ¬ B G r 1 2) (n16 : ¬ B G r 1 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact (Or.inl (⟨cert0_0101 hr n0 n2 n7 n8, cert1_1211 hr n0 n3 n4 n5 n12 n15 n16, (Or.inl (cert2_1002 hr n2 n3 n5 n6 n8 n9 n14))⟩))

theorem cert5_1122 (hr : Function.Injective r)
    (n1 : ¬ D G r 0 2) (n2 : ¬ D G r 0 3) (n9 : ¬ D G r 3 0) (n10 : ¬ D G r 3 1) (n13 : ¬ B G r 0 2) (n14 : ¬ B G r 0 3) (n15 : ¬ B G r 1 2) (n16 : ¬ B G r 1 3) :
    DSep G {r 0} {r 3} {r 2,r 1} := by
  have h := colourSep (G := G) (x := 0) (y := 3) (Z := {2,1}) (U := ∅) hr ![1, 1, 2, 2]
    rfl rfl (by decide)
  suffices hd : DirOK G r ![1, 1, 2, 2] {2,1} ∅ by
    have hb : ForkOK G r ![1, 1, 2, 2] := by
      apply forkCut
      exact onFour
        (onFour trivial trivial n13 n14)
        (onFour trivial trivial n15 n16)
        (onFour trivial trivial trivial trivial)
        (onFour trivial trivial trivial trivial)
    simpa only [image_empty,image_insert,image_singleton,under_empty] using h hd hb
  apply dirCut
  exact onFour
    (onFour trivial trivial n1 n2)
    (onFour trivial trivial trivial trivial)
    (onFour trivial trivial trivial trivial)
    (onFour n9 n10 trivial trivial)

theorem cert8_0011 (hr : Function.Injective r)
    (n1 : ¬ D G r 0 2) (n2 : ¬ D G r 0 3) (n4 : ¬ D G r 1 2) (n5 : ¬ D G r 1 3) :
    r 0 ∉ ancestors G {r 2} := by
  refine noAnc hr ![0, 0, 1, 1] rfl (by decide) ?_
  apply dirCut
  exact onFour
    (onFour trivial trivial n1 n2)
    (onFour trivial trivial n4 n5)
    (onFour trivial trivial trivial trivial)
    (onFour trivial trivial trivial trivial)

theorem cert9_1211 (hr : Function.Injective r)
    (n3 : ¬ D G r 1 0) (n4 : ¬ D G r 1 2) (n5 : ¬ D G r 1 3) (n10 : ¬ D G r 3 1) (n12 : ¬ B G r 0 1) (n15 : ¬ B G r 1 2) (n16 : ¬ B G r 1 3) :
    DSep (under G {r 0}) {r 0} {r 1} {r 2} := by
  have h := colourSep (G := G) (x := 0) (y := 1) (Z := {2}) (U := {0}) hr ![1, 2, 1, 1]
    rfl rfl (by decide)
  suffices hd : DirOK G r ![1, 2, 1, 1] {2} {0} by
    have hb : ForkOK G r ![1, 2, 1, 1] := by
      apply forkCut
      exact onFour
        (onFour trivial n12 trivial trivial)
        (onFour trivial trivial n15 n16)
        (onFour trivial trivial trivial trivial)
        (onFour trivial trivial trivial trivial)
    simpa only [image_empty,image_insert,image_singleton,under_empty] using h hd hb
  apply dirCut
  exact onFour
    (onFour trivial trivial trivial trivial)
    (onFour n3 trivial n4 n5)
    (onFour trivial trivial trivial trivial)
    (onFour trivial n10 trivial trivial)

theorem cert2_1022 (hr : Function.Injective r)
    (n1 : ¬ D G r 0 2) (n2 : ¬ D G r 0 3) (n3 : ¬ D G r 1 0) (n4 : ¬ D G r 1 2) (n5 : ¬ D G r 1 3) (n6 : ¬ D G r 2 0) (n9 : ¬ D G r 3 0) (n13 : ¬ B G r 0 2) (n14 : ¬ B G r 0 3) :
    DSep G {r 0} {r 3} ∅ := by
  have h := colourSep (G := G) (x := 0) (y := 3) (Z := ∅) (U := ∅) hr ![1, 0, 2, 2]
    rfl rfl (by decide)
  suffices hd : DirOK G r ![1, 0, 2, 2] ∅ ∅ by
    have hb : ForkOK G r ![1, 0, 2, 2] := by
      apply forkCut
      exact onFour
        (onFour trivial trivial n13 n14)
        (onFour trivial trivial trivial trivial)
        (onFour trivial trivial trivial trivial)
        (onFour trivial trivial trivial trivial)
    simpa only [image_empty,image_insert,image_singleton,under_empty] using h hd hb
  apply dirCut
  exact onFour
    (onFour trivial trivial n1 n2)
    (onFour n3 trivial n4 n5)
    (onFour n6 trivial trivial trivial)
    (onFour n9 trivial trivial trivial)

theorem cover18 (hr : Function.Injective r)
    (n1 : ¬ D G r 0 2) (n2 : ¬ D G r 0 3) (n3 : ¬ D G r 1 0) (n4 : ¬ D G r 1 2) (n5 : ¬ D G r 1 3) (n6 : ¬ D G r 2 0) (n9 : ¬ D G r 3 0) (n10 : ¬ D G r 3 1) (n12 : ¬ B G r 0 1) (n13 : ¬ B G r 0 2) (n14 : ¬ B G r 0 3) (n15 : ¬ B G r 1 2) (n16 : ¬ B G r 1 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact (Or.inr (Or.inr (Or.inl (⟨cert5_1122 hr n1 n2 n9 n10 n13 n14 n15 n16, cert8_0011 hr n1 n2 n4 n5, cert9_1211 hr n3 n4 n5 n10 n12 n15 n16, (Or.inl (cert2_1022 hr n1 n2 n3 n4 n5 n6 n9 n13 n14))⟩))))

theorem cert6_1211 (hr : Function.Injective r)
    (n3 : ¬ D G r 1 0) (n4 : ¬ D G r 1 2) (n5 : ¬ D G r 1 3) (n7 : ¬ D G r 2 1) (n10 : ¬ D G r 3 1) (n12 : ¬ B G r 0 1) (n15 : ¬ B G r 1 2) (n16 : ¬ B G r 1 3) :
    DSep G {r 2} {r 1} {r 0} := by
  have h := colourSep (G := G) (x := 2) (y := 1) (Z := {0}) (U := ∅) hr ![1, 2, 1, 1]
    rfl rfl (by decide)
  suffices hd : DirOK G r ![1, 2, 1, 1] {0} ∅ by
    have hb : ForkOK G r ![1, 2, 1, 1] := by
      apply forkCut
      exact onFour
        (onFour trivial n12 trivial trivial)
        (onFour trivial trivial n15 n16)
        (onFour trivial trivial trivial trivial)
        (onFour trivial trivial trivial trivial)
    simpa only [image_empty,image_insert,image_singleton,under_empty] using h hd hb
  apply dirCut
  exact onFour
    (onFour trivial trivial trivial trivial)
    (onFour n3 trivial n4 n5)
    (onFour trivial n7 trivial trivial)
    (onFour trivial n10 trivial trivial)

theorem cert7_1211 (hr : Function.Injective r)
    (n3 : ¬ D G r 1 0) (n4 : ¬ D G r 1 2) (n5 : ¬ D G r 1 3) (n7 : ¬ D G r 2 1) (n10 : ¬ D G r 3 1) (n12 : ¬ B G r 0 1) (n15 : ¬ B G r 1 2) (n16 : ¬ B G r 1 3) :
    DSep (under G {r 0}) {r 0} {r 1} ∅ := by
  have h := colourSep (G := G) (x := 0) (y := 1) (Z := ∅) (U := {0}) hr ![1, 2, 1, 1]
    rfl rfl (by decide)
  suffices hd : DirOK G r ![1, 2, 1, 1] ∅ {0} by
    have hb : ForkOK G r ![1, 2, 1, 1] := by
      apply forkCut
      exact onFour
        (onFour trivial n12 trivial trivial)
        (onFour trivial trivial n15 n16)
        (onFour trivial trivial trivial trivial)
        (onFour trivial trivial trivial trivial)
    simpa only [image_empty,image_insert,image_singleton,under_empty] using h hd hb
  apply dirCut
  exact onFour
    (onFour trivial trivial trivial trivial)
    (onFour n3 trivial n4 n5)
    (onFour trivial n7 trivial trivial)
    (onFour trivial n10 trivial trivial)

theorem cover19 (hr : Function.Injective r)
    (n1 : ¬ D G r 0 2) (n2 : ¬ D G r 0 3) (n3 : ¬ D G r 1 0) (n4 : ¬ D G r 1 2) (n5 : ¬ D G r 1 3) (n7 : ¬ D G r 2 1) (n9 : ¬ D G r 3 0) (n10 : ¬ D G r 3 1) (n12 : ¬ B G r 0 1) (n13 : ¬ B G r 0 2) (n14 : ¬ B G r 0 3) (n15 : ¬ B G r 1 2) (n16 : ¬ B G r 1 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact (Or.inr (Or.inl (⟨cert5_1122 hr n1 n2 n9 n10 n13 n14 n15 n16, cert6_1211 hr n3 n4 n5 n7 n10 n12 n15 n16, cert7_1211 hr n3 n4 n5 n7 n10 n12 n15 n16⟩)))

theorem cover20 (hr : Function.Injective r)
    (n1 : ¬ D G r 0 2) (n2 : ¬ D G r 0 3) (n3 : ¬ D G r 1 0) (n4 : ¬ D G r 1 2) (n7 : ¬ D G r 2 1) (n9 : ¬ D G r 3 0) (n10 : ¬ D G r 3 1) (n11 : ¬ D G r 3 2) (n12 : ¬ B G r 0 1) (n13 : ¬ B G r 0 2) (n14 : ¬ B G r 0 3) (n15 : ¬ B G r 1 2) (n16 : ¬ B G r 1 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact (Or.inr (Or.inl (⟨cert5_1122 hr n1 n2 n9 n10 n13 n14 n15 n16, cert6_1210 hr n3 n4 n7 n9 n10 n11 n12 n15, cert7_1210 hr n3 n4 n7 n9 n10 n11 n12 n15⟩)))

theorem cert8_0010 (hr : Function.Injective r)
    (n1 : ¬ D G r 0 2) (n4 : ¬ D G r 1 2) (n11 : ¬ D G r 3 2) :
    r 0 ∉ ancestors G {r 2} := by
  refine noAnc hr ![0, 0, 1, 0] rfl (by decide) ?_
  apply dirCut
  exact onFour
    (onFour trivial trivial n1 trivial)
    (onFour trivial trivial n4 trivial)
    (onFour trivial trivial trivial trivial)
    (onFour trivial trivial n11 trivial)

theorem cert9_1220 (hr : Function.Injective r)
    (n3 : ¬ D G r 1 0) (n9 : ¬ D G r 3 0) (n10 : ¬ D G r 3 1) (n11 : ¬ D G r 3 2) (n12 : ¬ B G r 0 1) (n13 : ¬ B G r 0 2) :
    DSep (under G {r 0}) {r 0} {r 1} {r 2} := by
  have h := colourSep (G := G) (x := 0) (y := 1) (Z := {2}) (U := {0}) hr ![1, 2, 2, 0]
    rfl rfl (by decide)
  suffices hd : DirOK G r ![1, 2, 2, 0] {2} {0} by
    have hb : ForkOK G r ![1, 2, 2, 0] := by
      apply forkCut
      exact onFour
        (onFour trivial n12 n13 trivial)
        (onFour trivial trivial trivial trivial)
        (onFour trivial trivial trivial trivial)
        (onFour trivial trivial trivial trivial)
    simpa only [image_empty,image_insert,image_singleton,under_empty] using h hd hb
  apply dirCut
  exact onFour
    (onFour trivial trivial trivial trivial)
    (onFour n3 trivial trivial trivial)
    (onFour trivial trivial trivial trivial)
    (onFour n9 n10 n11 trivial)

theorem cover21 (hr : Function.Injective r)
    (n1 : ¬ D G r 0 2) (n2 : ¬ D G r 0 3) (n3 : ¬ D G r 1 0) (n4 : ¬ D G r 1 2) (n5 : ¬ D G r 1 3) (n6 : ¬ D G r 2 0) (n9 : ¬ D G r 3 0) (n10 : ¬ D G r 3 1) (n11 : ¬ D G r 3 2) (n12 : ¬ B G r 0 1) (n13 : ¬ B G r 0 2) (n14 : ¬ B G r 0 3) (n16 : ¬ B G r 1 3) (n17 : ¬ B G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact (Or.inr (Or.inr (Or.inl (⟨cert5_1112 hr n2 n9 n10 n11 n14 n16 n17, cert8_0010 hr n1 n4 n11, cert9_1220 hr n3 n9 n10 n11 n12 n13, (Or.inl (cert2_1022 hr n1 n2 n3 n4 n5 n6 n9 n13 n14))⟩))))

theorem cert2_1012 (hr : Function.Injective r)
    (n2 : ¬ D G r 0 3) (n3 : ¬ D G r 1 0) (n4 : ¬ D G r 1 2) (n5 : ¬ D G r 1 3) (n8 : ¬ D G r 2 3) (n9 : ¬ D G r 3 0) (n11 : ¬ D G r 3 2) (n14 : ¬ B G r 0 3) (n17 : ¬ B G r 2 3) :
    DSep G {r 0} {r 3} ∅ := by
  have h := colourSep (G := G) (x := 0) (y := 3) (Z := ∅) (U := ∅) hr ![1, 0, 1, 2]
    rfl rfl (by decide)
  suffices hd : DirOK G r ![1, 0, 1, 2] ∅ ∅ by
    have hb : ForkOK G r ![1, 0, 1, 2] := by
      apply forkCut
      exact onFour
        (onFour trivial trivial trivial n14)
        (onFour trivial trivial trivial trivial)
        (onFour trivial trivial trivial n17)
        (onFour trivial trivial trivial trivial)
    simpa only [image_empty,image_insert,image_singleton,under_empty] using h hd hb
  apply dirCut
  exact onFour
    (onFour trivial trivial trivial n2)
    (onFour n3 trivial n4 n5)
    (onFour trivial trivial trivial n8)
    (onFour n9 trivial n11 trivial)

theorem cover22 (hr : Function.Injective r)
    (n1 : ¬ D G r 0 2) (n2 : ¬ D G r 0 3) (n3 : ¬ D G r 1 0) (n4 : ¬ D G r 1 2) (n5 : ¬ D G r 1 3) (n8 : ¬ D G r 2 3) (n9 : ¬ D G r 3 0) (n10 : ¬ D G r 3 1) (n11 : ¬ D G r 3 2) (n12 : ¬ B G r 0 1) (n13 : ¬ B G r 0 2) (n14 : ¬ B G r 0 3) (n16 : ¬ B G r 1 3) (n17 : ¬ B G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact (Or.inr (Or.inr (Or.inl (⟨cert5_1112 hr n2 n9 n10 n11 n14 n16 n17, cert8_0010 hr n1 n4 n11, cert9_1220 hr n3 n9 n10 n11 n12 n13, (Or.inl (cert2_1012 hr n2 n3 n4 n5 n8 n9 n11 n14 n17))⟩))))

theorem cert9_1210 (hr : Function.Injective r)
    (n3 : ¬ D G r 1 0) (n4 : ¬ D G r 1 2) (n9 : ¬ D G r 3 0) (n10 : ¬ D G r 3 1) (n11 : ¬ D G r 3 2) (n12 : ¬ B G r 0 1) (n15 : ¬ B G r 1 2) :
    DSep (under G {r 0}) {r 0} {r 1} {r 2} := by
  have h := colourSep (G := G) (x := 0) (y := 1) (Z := {2}) (U := {0}) hr ![1, 2, 1, 0]
    rfl rfl (by decide)
  suffices hd : DirOK G r ![1, 2, 1, 0] {2} {0} by
    have hb : ForkOK G r ![1, 2, 1, 0] := by
      apply forkCut
      exact onFour
        (onFour trivial n12 trivial trivial)
        (onFour trivial trivial n15 trivial)
        (onFour trivial trivial trivial trivial)
        (onFour trivial trivial trivial trivial)
    simpa only [image_empty,image_insert,image_singleton,under_empty] using h hd hb
  apply dirCut
  exact onFour
    (onFour trivial trivial trivial trivial)
    (onFour n3 trivial n4 trivial)
    (onFour trivial trivial trivial trivial)
    (onFour n9 n10 n11 trivial)

theorem cover23 (hr : Function.Injective r)
    (n1 : ¬ D G r 0 2) (n2 : ¬ D G r 0 3) (n3 : ¬ D G r 1 0) (n4 : ¬ D G r 1 2) (n5 : ¬ D G r 1 3) (n8 : ¬ D G r 2 3) (n9 : ¬ D G r 3 0) (n10 : ¬ D G r 3 1) (n11 : ¬ D G r 3 2) (n12 : ¬ B G r 0 1) (n14 : ¬ B G r 0 3) (n15 : ¬ B G r 1 2) (n16 : ¬ B G r 1 3) (n17 : ¬ B G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact (Or.inr (Or.inr (Or.inl (⟨cert5_1112 hr n2 n9 n10 n11 n14 n16 n17, cert8_0010 hr n1 n4 n11, cert9_1210 hr n3 n4 n9 n10 n11 n12 n15, (Or.inl (cert2_1012 hr n2 n3 n4 n5 n8 n9 n11 n14 n17))⟩))))

theorem cert7_1222 (hr : Function.Injective r)
    (n3 : ¬ D G r 1 0) (n6 : ¬ D G r 2 0) (n9 : ¬ D G r 3 0) (n12 : ¬ B G r 0 1) (n13 : ¬ B G r 0 2) (n14 : ¬ B G r 0 3) :
    DSep (under G {r 0}) {r 0} {r 1} ∅ := by
  have h := colourSep (G := G) (x := 0) (y := 1) (Z := ∅) (U := {0}) hr ![1, 2, 2, 2]
    rfl rfl (by decide)
  suffices hd : DirOK G r ![1, 2, 2, 2] ∅ {0} by
    have hb : ForkOK G r ![1, 2, 2, 2] := by
      apply forkCut
      exact onFour
        (onFour trivial n12 n13 n14)
        (onFour trivial trivial trivial trivial)
        (onFour trivial trivial trivial trivial)
        (onFour trivial trivial trivial trivial)
    simpa only [image_empty,image_insert,image_singleton,under_empty] using h hd hb
  apply dirCut
  exact onFour
    (onFour trivial trivial trivial trivial)
    (onFour n3 trivial trivial trivial)
    (onFour n6 trivial trivial trivial)
    (onFour n9 trivial trivial trivial)

theorem cert10_2012 (hr : Function.Injective r)
    (n1 : ¬ D G r 0 2) (n3 : ¬ D G r 1 0) (n4 : ¬ D G r 1 2) (n5 : ¬ D G r 1 3) (n6 : ¬ D G r 2 0) (n8 : ¬ D G r 2 3) (n13 : ¬ B G r 0 2) (n17 : ¬ B G r 2 3) :
    DSep G {r 2} {r 0} {r 3} := by
  have h := colourSep (G := G) (x := 2) (y := 0) (Z := {3}) (U := ∅) hr ![2, 0, 1, 2]
    rfl rfl (by decide)
  suffices hd : DirOK G r ![2, 0, 1, 2] {3} ∅ by
    have hb : ForkOK G r ![2, 0, 1, 2] := by
      apply forkCut
      exact onFour
        (onFour trivial trivial n13 trivial)
        (onFour trivial trivial trivial trivial)
        (onFour trivial trivial trivial n17)
        (onFour trivial trivial trivial trivial)
    simpa only [image_empty,image_insert,image_singleton,under_empty] using h hd hb
  apply dirCut
  exact onFour
    (onFour trivial trivial n1 trivial)
    (onFour n3 trivial n4 n5)
    (onFour n6 trivial trivial n8)
    (onFour trivial trivial trivial trivial)

theorem cert11_1211 (hr : Function.Injective r)
    (n0 : ¬ D G r 0 1) (n3 : ¬ D G r 1 0) (n4 : ¬ D G r 1 2) (n5 : ¬ D G r 1 3) (n10 : ¬ D G r 3 1) (n12 : ¬ B G r 0 1) (n15 : ¬ B G r 1 2) (n16 : ¬ B G r 1 3) :
    DSep G {r 3} {r 1} {r 2} := by
  have h := colourSep (G := G) (x := 3) (y := 1) (Z := {2}) (U := ∅) hr ![1, 2, 1, 1]
    rfl rfl (by decide)
  suffices hd : DirOK G r ![1, 2, 1, 1] {2} ∅ by
    have hb : ForkOK G r ![1, 2, 1, 1] := by
      apply forkCut
      exact onFour
        (onFour trivial n12 trivial trivial)
        (onFour trivial trivial n15 n16)
        (onFour trivial trivial trivial trivial)
        (onFour trivial trivial trivial trivial)
    simpa only [image_empty,image_insert,image_singleton,under_empty] using h hd hb
  apply dirCut
  exact onFour
    (onFour trivial n0 trivial trivial)
    (onFour n3 trivial n4 n5)
    (onFour trivial trivial trivial trivial)
    (onFour trivial n10 trivial trivial)

theorem cover24 (hr : Function.Injective r)
    (n0 : ¬ D G r 0 1) (n1 : ¬ D G r 0 2) (n3 : ¬ D G r 1 0) (n4 : ¬ D G r 1 2) (n5 : ¬ D G r 1 3) (n6 : ¬ D G r 2 0) (n8 : ¬ D G r 2 3) (n9 : ¬ D G r 3 0) (n10 : ¬ D G r 3 1) (n12 : ¬ B G r 0 1) (n13 : ¬ B G r 0 2) (n14 : ¬ B G r 0 3) (n15 : ¬ B G r 1 2) (n16 : ¬ B G r 1 3) (n17 : ¬ B G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact (Or.inr (Or.inr (Or.inr (⟨cert7_1222 hr n3 n6 n9 n12 n13 n14, cert10_2012 hr n1 n3 n4 n5 n6 n8 n13 n17, (Or.inr (cert11_1211 hr n0 n3 n4 n5 n10 n12 n15 n16))⟩))))

theorem cert7_1200 (hr : Function.Injective r)
    (n3 : ¬ D G r 1 0) (n6 : ¬ D G r 2 0) (n7 : ¬ D G r 2 1) (n9 : ¬ D G r 3 0) (n10 : ¬ D G r 3 1) (n12 : ¬ B G r 0 1) :
    DSep (under G {r 0}) {r 0} {r 1} ∅ := by
  have h := colourSep (G := G) (x := 0) (y := 1) (Z := ∅) (U := {0}) hr ![1, 2, 0, 0]
    rfl rfl (by decide)
  suffices hd : DirOK G r ![1, 2, 0, 0] ∅ {0} by
    have hb : ForkOK G r ![1, 2, 0, 0] := by
      apply forkCut
      exact onFour
        (onFour trivial n12 trivial trivial)
        (onFour trivial trivial trivial trivial)
        (onFour trivial trivial trivial trivial)
        (onFour trivial trivial trivial trivial)
    simpa only [image_empty,image_insert,image_singleton,under_empty] using h hd hb
  apply dirCut
  exact onFour
    (onFour trivial trivial trivial trivial)
    (onFour n3 trivial trivial trivial)
    (onFour n6 n7 trivial trivial)
    (onFour n9 n10 trivial trivial)

theorem cert10_2212 (hr : Function.Injective r)
    (n1 : ¬ D G r 0 2) (n4 : ¬ D G r 1 2) (n6 : ¬ D G r 2 0) (n7 : ¬ D G r 2 1) (n8 : ¬ D G r 2 3) (n13 : ¬ B G r 0 2) (n15 : ¬ B G r 1 2) (n17 : ¬ B G r 2 3) :
    DSep G {r 2} {r 0} {r 3} := by
  have h := colourSep (G := G) (x := 2) (y := 0) (Z := {3}) (U := ∅) hr ![2, 2, 1, 2]
    rfl rfl (by decide)
  suffices hd : DirOK G r ![2, 2, 1, 2] {3} ∅ by
    have hb : ForkOK G r ![2, 2, 1, 2] := by
      apply forkCut
      exact onFour
        (onFour trivial trivial n13 trivial)
        (onFour trivial trivial n15 trivial)
        (onFour trivial trivial trivial n17)
        (onFour trivial trivial trivial trivial)
    simpa only [image_empty,image_insert,image_singleton,under_empty] using h hd hb
  apply dirCut
  exact onFour
    (onFour trivial trivial n1 trivial)
    (onFour trivial trivial n4 trivial)
    (onFour n6 n7 trivial n8)
    (onFour trivial trivial trivial trivial)

theorem cover25 (hr : Function.Injective r)
    (n1 : ¬ D G r 0 2) (n2 : ¬ D G r 0 3) (n3 : ¬ D G r 1 0) (n4 : ¬ D G r 1 2) (n6 : ¬ D G r 2 0) (n7 : ¬ D G r 2 1) (n8 : ¬ D G r 2 3) (n9 : ¬ D G r 3 0) (n10 : ¬ D G r 3 1) (n12 : ¬ B G r 0 1) (n13 : ¬ B G r 0 2) (n14 : ¬ B G r 0 3) (n15 : ¬ B G r 1 2) (n16 : ¬ B G r 1 3) (n17 : ¬ B G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact (Or.inr (Or.inr (Or.inr (⟨cert7_1200 hr n3 n6 n7 n9 n10 n12, cert10_2212 hr n1 n4 n6 n7 n8 n13 n15 n17, (Or.inl (cert5_1122 hr n1 n2 n9 n10 n13 n14 n15 n16))⟩))))
-- Resolve the exclusions against the separation certificates.
theorem necessary : Formula.Necessary F C := by
  intro n G hG r hr hv
  by_contra hn
  have n3 : ¬ D G r 1 0 := fun e3 => forbid0 hG hr hv e3
  have n12 : ¬ B G r 0 1 := fun e12 => forbid1 hG hr hv e12
  refine Classical.byCases (p := D G r 1 2) (fun e4 => ?_) (fun n4 => ?_)
  ·
    have n0 : ¬ D G r 0 1 := fun e0 => forbid3 hG hr hv e0 e4
    have n1 : ¬ D G r 0 2 := fun e1 => forbid8 hG hr hv e1 e4
    have n13 : ¬ B G r 0 2 := fun e13 => forbid14 hG hr hv e4 e13
    refine Classical.byCases (p := D G r 2 0) (fun e6 => ?_) (fun n6 => ?_)
    ·
      exact hn (cover9 hr
        n0 n1 (fun e2 => forbid33 hG hr hv e2 e4 e6) n3 (fun e5 => forbid45 hG hr hv e4 e5 e6) (fun e8 => forbid47 hG hr hv e4 e6 e8) (fun e10 => forbid48 hG hr hv e4 e6 e10) (fun e11 => forbid49 hG hr hv e4 e6 e11) n12 n13 (fun e16 => forbid50 hG hr hv e4 e6 e16) (fun e17 => forbid51 hG hr hv e4 e6 e17))
    ·
      refine Classical.byCases (p := D G r 3 0) (fun e9 => ?_) (fun n9 => ?_)
      ·
        exact hn (cover10 hr
          n0 n1 n3 (fun e5 => forbid46 hG hr hv e4 e5 e9) n6 (fun e8 => forbid52 hG hr hv e4 e8 e9) (fun e10 => forbid54 hG hr hv e4 e9 e10) (fun e11 => forbid55 hG hr hv e4 e9 e11) n12 n13 (fun e16 => forbid56 hG hr hv e4 e9 e16) (fun e17 => forbid57 hG hr hv e4 e9 e17))
      ·
        refine Classical.byCases (p := B G r 0 3) (fun e14 => ?_) (fun n14 => ?_)
        ·
          exact hn (cover10 hr
            n0 n1 n3 (fun e5 => forbid15 hG hr hv e5 e14) n6 (fun e8 => forbid53 hG hr hv e4 e8 e14) (fun e10 => forbid58 hG hr hv e4 e10 e14) (fun e11 => forbid59 hG hr hv e4 e11 e14) n12 n13 (fun e16 => forbid17 hG hr hv e14 e16) (fun e17 => forbid60 hG hr hv e4 e14 e17))
        ·
          refine Classical.byCases (p := D G r 0 3) (fun e2 => ?_) (fun n2 => ?_)
          ·
            exact hn (cover10 hr
              n0 n1 n3 (fun e5 => forbid11 hG hr hv e2 e5) n6 (fun e8 => forbid34 hG hr hv e2 e4 e8) (fun e10 => forbid12 hG hr hv e2 e10) (fun e11 => forbid35 hG hr hv e2 e4 e11) n12 n13 (fun e16 => forbid13 hG hr hv e2 e16) (fun e17 => forbid36 hG hr hv e2 e4 e17))
          ·
            exact hn (cover0 hr
              n0 n1 n2 n3 n6 n9 n12 n13 n14)
  ·
    refine Classical.byCases (p := D G r 0 1) (fun e0 => ?_) (fun n0 => ?_)
    ·
      have n2 : ¬ D G r 0 3 := fun e2 => forbid2 hG hr hv e0 e2
      have n9 : ¬ D G r 3 0 := fun e9 => forbid4 hG hr hv e0 e9
      have n10 : ¬ D G r 3 1 := fun e10 => forbid5 hG hr hv e0 e10
      have n14 : ¬ B G r 0 3 := fun e14 => forbid6 hG hr hv e0 e14
      have n16 : ¬ B G r 1 3 := fun e16 => forbid7 hG hr hv e0 e16
      refine Classical.byCases (p := B G r 1 2) (fun e15 => ?_) (fun n15 => ?_)
      ·
        have n1 : ¬ D G r 0 2 := fun e1 => forbid10 hG hr hv e1 e15
        have n5 : ¬ D G r 1 3 := fun e5 => forbid21 hG hr hv e0 e5 e15
        have n11 : ¬ D G r 3 2 := fun e11 => forbid23 hG hr hv e0 e11 e15
        have n13 : ¬ B G r 0 2 := fun e13 => forbid16 hG hr hv e13 e15
        have n17 : ¬ B G r 2 3 := fun e17 => forbid25 hG hr hv e0 e15 e17
        refine Classical.byCases (p := D G r 2 0) (fun e6 => ?_) (fun n6 => ?_)
        ·
          exact hn (cover22 hr
            n1 n2 n3 n4 n5 (fun e8 => forbid73 hG hr hv e6 e8 e15) n9 n10 n11 n12 n13 n14 n16 n17)
        ·
          exact hn (cover21 hr
            n1 n2 n3 n4 n5 n6 n9 n10 n11 n12 n13 n14 n16 n17)
      ·
        refine Classical.byCases (p := D G r 3 2) (fun e11 => ?_) (fun n11 => ?_)
        ·
          have n1 : ¬ D G r 0 2 := fun e1 => forbid18 hG hr hv e0 e1 e11
          have n8 : ¬ D G r 2 3 := fun e8 => ab_cycle hG e8 e11
          have n13 : ¬ B G r 0 2 := fun e13 => forbid22 hG hr hv e0 e11 e13
          refine Classical.byCases (p := D G r 1 3) (fun e5 => ?_) (fun n5 => ?_)
          ·
            exact hn (cover25 hr
              n1 n2 n3 n4 (fun e6 => forbid62 hG hr hv e5 e6 e11) (fun e7 => forbid20 hG hr hv e0 e5 e7) n8 n9 n10 n12 n13 n14 n15 n16 (fun e17 => forbid101 hG hr hv e0 e5 e11 e17))
          ·
            refine Classical.byCases (p := D G r 2 0) (fun e6 => ?_) (fun n6 => ?_)
            ·
              exact hn (cover19 hr
                n1 n2 n3 n4 n5 (fun e7 => forbid70 hG hr hv e6 e7 e11) n9 n10 n12 n13 n14 n15 n16)
            ·
              exact hn (cover18 hr
                n1 n2 n3 n4 n5 n6 n9 n10 n12 n13 n14 n15 n16)
        ·
          refine Classical.byCases (p := D G r 2 1) (fun e7 => ?_) (fun n7 => ?_)
          ·
            have n1 : ¬ D G r 0 2 := fun e1 => forbid9 hG hr hv e1 e7
            have n5 : ¬ D G r 1 3 := fun e5 => forbid20 hG hr hv e0 e5 e7
            refine Classical.byCases (p := B G r 0 2) (fun e13 => ?_) (fun n13 => ?_)
            ·
              exact hn (cover23 hr
                n1 n2 n3 n4 n5 (fun e8 => forbid80 hG hr hv e7 e8 e13) n9 n10 n11 n12 n14 n15 n16 (fun e17 => forbid24 hG hr hv e0 e13 e17))
            ·
              refine Classical.byCases (p := D G r 2 0) (fun e6 => ?_) (fun n6 => ?_)
              ·
                exact hn (cover22 hr
                  n1 n2 n3 n4 n5 (fun e8 => forbid69 hG hr hv e6 e7 e8) n9 n10 n11 n12 n13 n14 n16 (fun e17 => forbid71 hG hr hv e6 e7 e17))
              ·
                exact hn (cover18 hr
                  n1 n2 n3 n4 n5 n6 n9 n10 n12 n13 n14 n15 n16)
          ·
            refine Classical.byCases (p := B G r 2 3) (fun e17 => ?_) (fun n17 => ?_)
            ·
              exact hn (cover20 hr
                (fun e1 => forbid19 hG hr hv e0 e1 e17) n2 n3 n4 n7 n9 n10 n11 n12 (fun e13 => forbid24 hG hr hv e0 e13 e17) n14 n15 n16)
            ·
              exact hn (cover14 hr
                n2 n3 n4 n7 n9 n10 n11 n12 n14 n15 n16 n17)
    ·
      refine Classical.byCases (p := B G r 1 2) (fun e15 => ?_) (fun n15 => ?_)
      ·
        have n1 : ¬ D G r 0 2 := fun e1 => forbid10 hG hr hv e1 e15
        have n13 : ¬ B G r 0 2 := fun e13 => forbid16 hG hr hv e13 e15
        refine Classical.byCases (p := D G r 0 3) (fun e2 => ?_) (fun n2 => ?_)
        ·
          exact hn (cover10 hr
            n0 n1 n3 (fun e5 => forbid11 hG hr hv e2 e5) (fun e6 => forbid38 hG hr hv e2 e6 e15) (fun e8 => forbid42 hG hr hv e2 e8 e15) (fun e10 => forbid12 hG hr hv e2 e10) (fun e11 => forbid43 hG hr hv e2 e11 e15) n12 n13 (fun e16 => forbid13 hG hr hv e2 e16) (fun e17 => forbid44 hG hr hv e2 e15 e17))
        ·
          refine Classical.byCases (p := D G r 3 2) (fun e11 => ?_) (fun n11 => ?_)
          ·
            exact hn (cover0 hr
              n0 n1 n2 n3 (fun e6 => forbid76 hG hr hv e6 e11 e15) (fun e9 => forbid93 hG hr hv e9 e11 e15) n12 n13 (fun e14 => forbid98 hG hr hv e11 e14 e15))
          ·
            refine Classical.byCases (p := B G r 0 3) (fun e14 => ?_) (fun n14 => ?_)
            ·
              exact hn (cover3 hr
                n0 n1 n2 n3 n4 (fun e5 => forbid15 hG hr hv e5 e14) (fun e8 => forbid90 hG hr hv e8 e14 e15) n11 n12 n13 (fun e16 => forbid17 hG hr hv e14 e16) (fun e17 => forbid100 hG hr hv e14 e15 e17))
            ·
              refine Classical.byCases (p := D G r 2 0) (fun e6 => ?_) (fun n6 => ?_)
              ·
                exact hn (cover2 hr
                  n0 n1 n2 n3 n4 (fun e5 => forbid63 hG hr hv e5 e6 e15) (fun e8 => forbid73 hG hr hv e6 e8 e15) n11 n12 n13 n14 (fun e17 => forbid78 hG hr hv e6 e15 e17))
              ·
                refine Classical.byCases (p := D G r 3 0) (fun e9 => ?_) (fun n9 => ?_)
                ·
                  exact hn (cover2 hr
                    n0 n1 n2 n3 n4 (fun e5 => forbid67 hG hr hv e5 e9 e15) (fun e8 => forbid87 hG hr hv e8 e9 e15) n11 n12 n13 n14 (fun e17 => forbid95 hG hr hv e9 e15 e17))
                ·
                  exact hn (cover0 hr
                    n0 n1 n2 n3 n6 n9 n12 n13 n14)
      ·
        refine Classical.byCases (p := D G r 2 1) (fun e7 => ?_) (fun n7 => ?_)
        ·
          have n1 : ¬ D G r 0 2 := fun e1 => forbid9 hG hr hv e1 e7
          refine Classical.byCases (p := D G r 2 3) (fun e8 => ?_) (fun n8 => ?_)
          ·
            exact hn (cover0 hr
              n0 n1 (fun e2 => forbid39 hG hr hv e2 e7 e8) n3 (fun e6 => forbid69 hG hr hv e6 e7 e8) (fun e9 => forbid79 hG hr hv e7 e8 e9) n12 (fun e13 => forbid80 hG hr hv e7 e8 e13) (fun e14 => forbid81 hG hr hv e7 e8 e14))
          ·
            refine Classical.byCases (p := D G r 0 3) (fun e2 => ?_) (fun n2 => ?_)
            ·
              have n5 : ¬ D G r 1 3 := fun e5 => forbid11 hG hr hv e2 e5
              have n6 : ¬ D G r 2 0 := fun e6 => forbid37 hG hr hv e2 e6 e7
              have n10 : ¬ D G r 3 1 := fun e10 => forbid12 hG hr hv e2 e10
              have n13 : ¬ B G r 0 2 := fun e13 => forbid40 hG hr hv e2 e7 e13
              have n16 : ¬ B G r 1 3 := fun e16 => forbid13 hG hr hv e2 e16
              have n17 : ¬ B G r 2 3 := fun e17 => forbid41 hG hr hv e2 e7 e17
              refine Classical.byCases (p := D G r 3 2) (fun e11 => ?_) (fun n11 => ?_)
              ·
                exact hn (cover24 hr
                  n0 n1 n3 n4 n5 n6 n8 (fun e9 => forbid82 hG hr hv e7 e9 e11) n10 n12 n13 (fun e14 => forbid84 hG hr hv e7 e11 e14) n15 n16 n17)
              ·
                exact hn (cover10 hr
                  n0 n1 n3 n5 n6 n8 n10 n11 n12 n13 n16 n17)
            ·
              refine Classical.byCases (p := D G r 3 2) (fun e11 => ?_) (fun n11 => ?_)
              ·
                have n6 : ¬ D G r 2 0 := fun e6 => forbid70 hG hr hv e6 e7 e11
                have n9 : ¬ D G r 3 0 := fun e9 => forbid82 hG hr hv e7 e9 e11
                have n14 : ¬ B G r 0 3 := fun e14 => forbid84 hG hr hv e7 e11 e14
                refine Classical.byCases (p := B G r 0 2) (fun e13 => ?_) (fun n13 => ?_)
                ·
                  have n5 : ¬ D G r 1 3 := fun e5 => forbid65 hG hr hv e5 e7 e13
                  refine Classical.byCases (p := B G r 1 3) (fun e16 => ?_) (fun n16 => ?_)
                  ·
                    exact hn (cover16 hr
                      n0 n1 n2 n3 n4 n5 n6 n8 n9 n12 n14 n15 (fun e17 => forbid99 hG hr hv e13 e16 e17))
                  ·
                    exact hn (cover15 hr
                      n0 n1 n2 n3 n4 n5 n6 n8 n9 n12 n14 n15 n16)
                ·
                  exact hn (cover0 hr
                    n0 n1 n2 n3 n6 n9 n12 n13 n14)
              ·
                refine Classical.byCases (p := B G r 2 3) (fun e17 => ?_) (fun n17 => ?_)
                ·
                  have n6 : ¬ D G r 2 0 := fun e6 => forbid71 hG hr hv e6 e7 e17
                  have n9 : ¬ D G r 3 0 := fun e9 => forbid83 hG hr hv e7 e9 e17
                  have n14 : ¬ B G r 0 3 := fun e14 => forbid85 hG hr hv e7 e14 e17
                  refine Classical.byCases (p := B G r 0 2) (fun e13 => ?_) (fun n13 => ?_)
                  ·
                    exact hn (cover15 hr
                      n0 n1 n2 n3 n4 (fun e5 => forbid68 hG hr hv e5 e13 e17) n6 n8 n9 n12 n14 n15 (fun e16 => forbid99 hG hr hv e13 e16 e17))
                  ·
                    exact hn (cover0 hr
                      n0 n1 n2 n3 n6 n9 n12 n13 n14)
                ·
                  refine Classical.byCases (p := D G r 1 3) (fun e5 => ?_) (fun n5 => ?_)
                  ·
                    exact hn (cover0 hr
                      n0 n1 n2 n3 (fun e6 => forbid61 hG hr hv e5 e6 e7) (fun e9 => forbid64 hG hr hv e5 e7 e9) n12 (fun e13 => forbid65 hG hr hv e5 e7 e13) (fun e14 => forbid15 hG hr hv e5 e14))
                  ·
                    refine Classical.byCases (p := B G r 0 3) (fun e14 => ?_) (fun n14 => ?_)
                    ·
                      exact hn (cover5 hr
                        n0 n1 n2 n3 n4 n5 n8 n11 n12 n15 (fun e16 => forbid17 hG hr hv e14 e16) n17)
                    ·
                      exact hn (cover4 hr
                        n0 n1 n2 n3 n4 n5 n8 n11 n12 n14 n15 n17)
        ·
          refine Classical.byCases (p := D G r 3 1) (fun e10 => ?_) (fun n10 => ?_)
          ·
            have n2 : ¬ D G r 0 3 := fun e2 => forbid12 hG hr hv e2 e10
            refine Classical.byCases (p := B G r 0 3) (fun e14 => ?_) (fun n14 => ?_)
            ·
              exact hn (cover5 hr
                n0 (fun e1 => forbid31 hG hr hv e1 e10 e14) n2 n3 n4 (fun e5 => forbid15 hG hr hv e5 e14) (fun e8 => forbid89 hG hr hv e8 e10 e14) (fun e11 => forbid96 hG hr hv e10 e11 e14) n12 n15 (fun e16 => forbid17 hG hr hv e14 e16) (fun e17 => forbid97 hG hr hv e10 e14 e17))
            ·
              refine Classical.byCases (p := D G r 3 0) (fun e9 => ?_) (fun n9 => ?_)
              ·
                exact hn (cover6 hr
                  n0 (fun e1 => forbid29 hG hr hv e1 e9 e10) n2 n3 n4 n7 (fun e8 => forbid86 hG hr hv e8 e9 e10) (fun e11 => forbid91 hG hr hv e9 e10 e11) n12 n14 n15 (fun e17 => forbid92 hG hr hv e9 e10 e17))
              ·
                refine Classical.byCases (p := D G r 2 3) (fun e8 => ?_) (fun n8 => ?_)
                ·
                  exact hn (cover0 hr
                    n0 (fun e1 => forbid28 hG hr hv e1 e8 e10) n2 n3 (fun e6 => forbid72 hG hr hv e6 e8 e10) n9 n12 (fun e13 => forbid88 hG hr hv e8 e10 e13) n14)
                ·
                  refine Classical.byCases (p := B G r 2 3) (fun e17 => ?_) (fun n17 => ?_)
                  ·
                    have n6 : ¬ D G r 2 0 := fun e6 => forbid75 hG hr hv e6 e10 e17
                    refine Classical.byCases (p := D G r 0 2) (fun e1 => ?_) (fun n1 => ?_)
                    ·
                      exact hn (cover17 hr
                        n0 n2 n3 n4 (fun e5 => forbid27 hG hr hv e1 e5 e17) n6 n7 n8 n9 n12 n14 n15 (fun e16 => forbid32 hG hr hv e1 e16 e17))
                    ·
                      refine Classical.byCases (p := B G r 0 2) (fun e13 => ?_) (fun n13 => ?_)
                      ·
                        exact hn (cover15 hr
                          n0 n1 n2 n3 n4 (fun e5 => forbid68 hG hr hv e5 e13 e17) n6 n8 n9 n12 n14 n15 (fun e16 => forbid99 hG hr hv e13 e16 e17))
                      ·
                        exact hn (cover0 hr
                          n0 n1 n2 n3 n6 n9 n12 n13 n14)
                  ·
                    refine Classical.byCases (p := D G r 3 2) (fun e11 => ?_) (fun n11 => ?_)
                    ·
                      exact hn (cover11 hr
                        n0 n2 n3 n4 (fun e6 => forbid74 hG hr hv e6 e10 e11) n7 n8 n9 n12 n14 n15 n17)
                    ·
                      exact hn (cover12 hr
                        n0 n2 n3 n4 n7 n8 n9 n11 n12 n14 n15 n17)
          ·
            refine Classical.byCases (p := B G r 1 3) (fun e16 => ?_) (fun n16 => ?_)
            ·
              have n2 : ¬ D G r 0 3 := fun e2 => forbid13 hG hr hv e2 e16
              have n14 : ¬ B G r 0 3 := fun e14 => forbid17 hG hr hv e14 e16
              refine Classical.byCases (p := D G r 3 2) (fun e11 => ?_) (fun n11 => ?_)
              ·
                have n6 : ¬ D G r 2 0 := fun e6 => forbid77 hG hr hv e6 e11 e16
                have n8 : ¬ D G r 2 3 := fun e8 => ab_cycle hG e8 e11
                have n9 : ¬ D G r 3 0 := fun e9 => forbid94 hG hr hv e9 e11 e16
                refine Classical.byCases (p := B G r 2 3) (fun e17 => ?_) (fun n17 => ?_)
                ·
                  exact hn (cover0 hr
                    n0 (fun e1 => forbid32 hG hr hv e1 e16 e17) n2 n3 n6 n9 n12 (fun e13 => forbid99 hG hr hv e13 e16 e17) n14)
                ·
                  exact hn (cover11 hr
                    n0 n2 n3 n4 n6 n7 n8 n9 n12 n14 n15 n17)
              ·
                refine Classical.byCases (p := B G r 2 3) (fun e17 => ?_) (fun n17 => ?_)
                ·
                  exact hn (cover7 hr
                    n0 (fun e1 => forbid32 hG hr hv e1 e16 e17) n2 n3 n4 n7 n10 n11 n12 (fun e13 => forbid99 hG hr hv e13 e16 e17) n14 n15)
                ·
                  refine Classical.byCases (p := D G r 0 2) (fun e1 => ?_) (fun n1 => ?_)
                  ·
                    exact hn (cover13 hr
                      n0 n2 n3 n4 n7 (fun e9 => forbid30 hG hr hv e1 e9 e16) n10 n11 n12 n14 n15 n17)
                  ·
                    exact hn (cover8 hr
                      n0 n1 n2 n3 n4 n7 n10 n11 n12 n14 n15 n17)
            ·
              refine Classical.byCases (p := D G r 1 3) (fun e5 => ?_) (fun n5 => ?_)
              ·
                have n2 : ¬ D G r 0 3 := fun e2 => forbid11 hG hr hv e2 e5
                have n14 : ¬ B G r 0 3 := fun e14 => forbid15 hG hr hv e5 e14
                refine Classical.byCases (p := D G r 3 2) (fun e11 => ?_) (fun n11 => ?_)
                ·
                  have n6 : ¬ D G r 2 0 := fun e6 => forbid62 hG hr hv e5 e6 e11
                  have n8 : ¬ D G r 2 3 := fun e8 => ab_cycle hG e8 e11
                  have n9 : ¬ D G r 3 0 := fun e9 => forbid66 hG hr hv e5 e9 e11
                  refine Classical.byCases (p := B G r 2 3) (fun e17 => ?_) (fun n17 => ?_)
                  ·
                    exact hn (cover0 hr
                      n0 (fun e1 => forbid27 hG hr hv e1 e5 e17) n2 n3 n6 n9 n12 (fun e13 => forbid68 hG hr hv e5 e13 e17) n14)
                  ·
                    exact hn (cover11 hr
                      n0 n2 n3 n4 n6 n7 n8 n9 n12 n14 n15 n17)
                ·
                  refine Classical.byCases (p := B G r 2 3) (fun e17 => ?_) (fun n17 => ?_)
                  ·
                    exact hn (cover7 hr
                      n0 (fun e1 => forbid27 hG hr hv e1 e5 e17) n2 n3 n4 n7 n10 n11 n12 (fun e13 => forbid68 hG hr hv e5 e13 e17) n14 n15)
                  ·
                    refine Classical.byCases (p := D G r 3 0) (fun e9 => ?_) (fun n9 => ?_)
                    ·
                      exact hn (cover8 hr
                        n0 (fun e1 => forbid26 hG hr hv e1 e5 e9) n2 n3 n4 n7 n10 n11 n12 n14 n15 n17)
                    ·
                      exact hn (cover13 hr
                        n0 n2 n3 n4 n7 n9 n10 n11 n12 n14 n15 n17)
              ·
                exact hn (cover1 hr
                  n0 n3 n4 n5 n7 n10 n12 n15 n16)

end

end IdTheory.Discovered.Shape64

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape64.F IdTheory.Discovered.Shape64.C :=
  IdTheory.Discovered.Shape64.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape64.F IdTheory.Discovered.Shape64.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape64.necessary

#print axioms IdTheory.Discovered.Shape64.necessary
