import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape24

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(y | a, b, t) (sum_{t} P(b | a, t) P(t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 1 {0, 2, 3}) (.sum {0} (.mul (.prob 3 {0, 2}) (.prob 0 ∅))))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ (({B} ⊥ {T} | {A} in G) ∨ ({B} ⊥ {Y} | {T, A} in G))) ∨ (({T} ⊥ {Y} | {A, B} in G[under T]) ∧ ({T} ⊥ {B} | {} in G[bar A,T]) ∧ (({T} ⊥ {A} | {} in G) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G[under A]))))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [3] [0] [2]) (.dsep ⟨[], []⟩ [3] [1] [0, 2]))) (.and (.dsep ⟨[], [0]⟩ [0] [1] [2, 3]) (.and (.dsep ⟨[2, 0], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], [2]⟩ [2] [3] [0]))))))

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
noncomputable section


/- Proof outline

Write each role as a binary variable. A directed path avoiding internal
roles transmits one bit. A common source outside the roles can supply
a fair bit to both ends of a fork. Three coordinates suffice for every
witness used below, even when the paths overlap.

The numeric test uses integer weights for both the observational and
interventional tables. The lemmas through 'forbid' prove that a failing
test on realizable wires contradicts validity on the original DAG.

The second part propagates partitions through the ancestor and moral
graph operations. The propositional lemma 'cover' links the forbidden
wire patterns to the partitions that certify C.
-/

abbrev R := Fin 4
abbrev J := Fin 3
abbrev Bits := J → Bool

def tri {α : Type} (x y z : α) (i : J) := if i = 0 then x else if i = 1 then y else z
def quad {α : Type} (t y a b : α) (i : R) :=
  if i = 0 then t else if i = 1 then y else if i = 2 then a else b

structure Wire where
  src : Option R
  dst : R → Bool

def arrow (i j : R) : Wire := ⟨some i, fun k => k == j⟩
def fork (i j : R) : Wire := ⟨none, fun k => k == i || k == j⟩
def idle : Wire := ⟨some 0, fun _ => false⟩
abbrev Net := J → Wire

/- A role gives weight 1 to each value, then adds 2 for each matching
input, 0 for a mismatch, and 1 for each unused input. The two weights
sum to 8. The intervention fixes the treatment to true. -/
def point (w : Wire) (i : R) (b v : Bool) : ℕ :=
  if w.dst i then if b == v then 2 else 0 else 1
def score (e : Net) (i : R) (q : Bits) (v : Bool) : ℕ :=
  1 + point (e 0) i (q 0) v + point (e 1) i (q 1) v + point (e 2) i (q 2) v
def send (e : Net) (x : R → Bool) (h : Bits) (k : J) :=
  match (e k).src with
  | some i => x i
  | none => h k
def unitWt (e : Net) (x : R → Bool) (h : Bits) (d : Bool) (i : R) : ℕ :=
  if d && i == 0 then if x i then 8 else 0 else score e i (send e x h) (x i)
def plusB (f : Bool → ℕ) := f true + f false

/- The common denominator is 8^5, one factor per role and one for the
eight equally likely choices of the three source bits. -/
abbrev Table := Bool → Bool → Bool → Bool → ℕ
def mass (e : Net) (d : Bool) : Table := fun t y a b =>
  plusB fun l => plusB fun m => plusB fun n =>
    let u := unitWt e (quad t y a b) (tri l m n) d
    u 0 * u 1 * u 2 * u 3

def mb (p : Table) (t a b : Bool) := plusB fun y => p t y a b
def ma (p : Table) (t a : Bool) := plusB (mb p t a)
def mt (p : Table) (t : Bool) := plusB (ma p t)
def total (p : Table) := plusB (mt p)
def my (p : Table) := plusB fun t => plusB fun a => plusB fun b => p t true a b

/- Unreduced fractions keep the test in natural number arithmetic.
'Represents' will justify every division at a positive margin. -/
abbrev Fr := ℕ × ℕ
def times (x y : Fr) : Fr := (x.1 * y.1, x.2 * y.2)
def both (f : Bool → Fr) : Fr :=
  let x := f true
  let y := f false
  (x.1 * y.2 + x.2 * y.1, x.2 * y.2)
def calcF (p : Table) := both fun b => both fun a =>
  times (ma p true a, mt p true) (times (p true true a b, mb p true a b)
    (both fun t => times (mb p t a b, ma p t a) (mt p t, total p)))
def fails (e : Net) : Bool :=
  let f := calcF (mass e false)
  f.1 * 32768 != my (mass e true) * f.2

def Represents (x : Fr) (v : ℝ) : Prop := (x.2 : ℝ) ≠ 0 ∧ (x.1 : ℝ) / x.2 = v

theorem rep_times {x y : Fr} {v w : ℝ} (a : Represents x v) (b : Represents y w) :
    Represents (times x y) (v * w) := by
  rcases a with ⟨ha,rfl⟩
  rcases b with ⟨hb,rfl⟩
  simp only [Represents, times, Nat.cast_mul, div_mul_div_comm]
  exact ⟨mul_ne_zero ha hb, trivial⟩

theorem rep_both {f : Bool → Fr} {v : Bool → ℝ} (h : ∀ b, Represents (f b) (v b)) :
    Represents (both f) (∑ b, v b) := by
  obtain ⟨ha,ea⟩ := h true
  obtain ⟨hb,eb⟩ := h false
  simp only [Represents, both, Nat.cast_mul, Nat.cast_add, Fintype.sum_bool, ← ea, ← eb,
    div_add_div _ _ ha hb]
  exact ⟨mul_ne_zero ha hb, trivial⟩

theorem rep_false {e : Net} (h : fails e = true)
    (p : Represents (calcF (mass e false)) ((my (mass e true) : ℝ) / 32768)) : False := by
  have eq := (div_eq_div_iff p.1 (by norm_num : (32768:ℝ) ≠ 0)).mp p.2
  have en : (calcF (mass e false)).1 * 32768 = my (mass e true) * (calcF (mass e false)).2 :=
    by exact_mod_cast eq
  simp [fails, en] at h

/- Extension of the identity to deterministic relays. -/
def Reg (f : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, 0 < x → x < δ → |f x - f 0| < ε

namespace Reg
variable {f g : ℝ → ℝ}

theorem const (a : ℝ) : Reg (fun _ => a) := by
  intro ε he
  exact ⟨1, one_pos, fun _ _ _ => by simpa⟩

theorem ident : Reg (fun x => x) := by
  intro ε he
  exact ⟨ε, he, fun x hx h => by simpa [abs_of_pos hx]⟩

theorem add (hf : Reg f) (hg : Reg g) : Reg (fun x => f x + g x) := by
  intro ε he
  obtain ⟨a,ha,u⟩ := hf (ε/2) (half_pos he)
  obtain ⟨b,hb,v⟩ := hg (ε/2) (half_pos he)
  refine ⟨min a b, lt_min ha hb, fun x hx h => ?_⟩
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans_lt (by linarith [u x hx (lt_min_iff.mp h).1, v x hx (lt_min_iff.mp h).2])

theorem mul (hf : Reg f) (hg : Reg g) : Reg (fun x => f x * g x) := by
  intro ε he
  have h1 : 0 < |g 0| + 1 := by linarith [abs_nonneg (g 0)]
  have h2 : 0 < |f 0| + 1 := by linarith [abs_nonneg (f 0)]
  obtain ⟨a,ha,u⟩ := hf _ (div_pos (half_pos he) h1)
  obtain ⟨b,hb,v⟩ := hg _ (lt_min one_pos (div_pos (half_pos he) h2))
  refine ⟨min a b, lt_min ha hb, fun x hx h => ?_⟩
  have p := (lt_div_iff₀ h1).mp (u x hx (lt_min_iff.mp h).1)
  obtain ⟨q,r⟩ := lt_min_iff.mp (v x hx (lt_min_iff.mp h).2)
  have s := (lt_div_iff₀ h2).mp r
  rw [show f x * g x - f 0 * g 0 = (f x - f 0) * g x + (g x - g 0) * f 0 by ring]
  apply (abs_add_le _ _).trans_lt
  rw [abs_mul, abs_mul]
  have p' := (mul_le_mul_of_nonneg_left
    (show |g x| ≤ |g 0| + 1 by linarith [abs_sub_abs_le_abs_sub (g x) (g 0)])
    (abs_nonneg _)).trans_lt p
  have s' := (mul_le_mul_of_nonneg_left
    (show |f 0| ≤ |f 0| + 1 by linarith) (abs_nonneg _)).trans_lt s
  linarith

theorem div (hf : Reg f) (hg : Reg g) (h : g 0 ≠ 0) : Reg (fun x => f x / g x) := by
  simp only [div_eq_mul_inv]
  apply hf.mul
  intro ε he
  have h0 := abs_pos.mpr h
  obtain ⟨a,ha,u⟩ := hg _ (lt_min (half_pos h0) (mul_pos he (mul_pos (half_pos h0) h0)))
  refine ⟨a, ha, fun x hx hxa => ?_⟩
  obtain ⟨p,q⟩ := lt_min_iff.mp (u x hx hxa)
  rw [abs_sub_comm] at p q
  have hb : |g 0|/2 < |g x| := by linarith [abs_sub_abs_le_abs_sub (g 0) (g x)]
  have hp := (half_pos h0).trans hb
  rw [inv_sub_inv (abs_pos.mp hp) h, abs_div, abs_mul, div_lt_iff₀ (mul_pos hp h0)]
  exact q.trans (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hb h0) he)

theorem sum {α : Type} (s : Finset α) {u : ℝ → α → ℝ}
    (h : ∀ i, Reg (fun x => u x i)) : Reg (fun x => ∑ i ∈ s, u x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih => simp only [sum_insert hi]; exact (h i).add ih

theorem prod {α : Type} (s : Finset α) {u : ℝ → α → ℝ}
    (h : ∀ i, Reg (fun x => u x i)) : Reg (fun x => ∏ i ∈ s, u x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | @insert i s hi ih => simp only [prod_insert hi]; exact (h i).mul ih

theorem transfer (hf : Reg f) (hg : Reg g) (h : ∀ x, 0 < x → x < 1 → f x = g x) :
    f 0 = g 0 := by
  by_contra ne
  have he := half_pos (abs_pos.mpr (sub_ne_zero.mpr ne))
  obtain ⟨a,ha,u⟩ := hf _ he
  obtain ⟨b,hb,v⟩ := hg _ he
  obtain ⟨x,hx,hxx⟩ := exists_between (lt_min one_pos (lt_min ha hb))
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hxx
  have p := u x hx (lt_min_iff.mp h2).1
  have q := v x hx (lt_min_iff.mp h2).2
  rw [abs_sub_comm, h x hx h1] at p
  linarith [abs_sub_le (f 0) (g x) (g 0)]
end Reg

section
variable {I : Type} [Fintype I] [DecidableEq I] {G : Graph I}
  {V : I → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

structure Kernel (G : Graph I) (V : I → Type) [∀ i, Fintype (V i)] where
  c : ∀ i, (∀ j, V j) → V i → ℝ
  loc : ∀ i x x', (∀ j ∈ G i, x j = x' j) → c i x = c i x'
  nn : ∀ i x v, 0 ≤ c i x v
  norm : ∀ i x, ∑ v, c i x v = 1

def law (c : ∀ i, (∀ j, V j) → V i → ℝ) (T : I) (x0 : ∀ i, V i)
    (d : Bool) (x : ∀ i, V i) :=
  ∏ i, if d = true ∧ i = T then (if x i = x0 i then (1:ℝ) else 0) else c i x (x i)

def Kernel.mix (m : Kernel G V) (u : ℝ) (i : I) (x : ∀ j, V j) (v : V i) :=
  (1 + u * (-1)) * m.c i x v + u * (Fintype.card (V i) : ℝ)⁻¹

def Kernel.pert (m : Kernel G V) (u : ℝ) (hu : 0 < u) (hu' : u < 1) : Model G V where
  cpt := m.mix u
  local_ i x x' e := by funext v; simp [Kernel.mix, m.loc i x x' e]
  pos i x v := by
    have : Nonempty (V i) := ⟨v⟩
    have hc : 0 < (Fintype.card (V i) : ℝ) := by exact_mod_cast Fintype.card_pos
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (m.nn i x v))
      (mul_pos hu (inv_pos.mpr hc))
  norm i x := by
    have : Nonempty (V i) := ⟨x i⟩
    have hc : 0 < (Fintype.card (V i) : ℝ) := by exact_mod_cast Fintype.card_pos
    simp only [Kernel.mix, Finset.sum_add_distrib, ← Finset.mul_sum, m.norm, sum_const,
      card_univ, nsmul_eq_mul]
    rw [mul_inv_cancel₀ hc.ne']
    ring

theorem law_true (m : Model G V) (T : I) (x0 : ∀ i, V i) :
    law m.cpt T x0 true = m.doJoint {T} x0 := by
  funext x
  unfold law Model.doJoint
  rw [← prod_erase_mul _ _ (mem_univ T)]
  simp only [true_and, ite_true, mem_singleton, forall_eq, sdiff_singleton_eq_erase]
  have he : (∏ i ∈ univ.erase T, if i = T then (if x i = x0 i then (1:ℝ) else 0)
      else m.cpt i x (x i)) = ∏ i ∈ univ.erase T, m.cpt i x (x i) :=
    prod_congr rfl fun _ hi => ite_eq_right (mem_erase.mp hi).1
  rw [he]
  split <;> simp

theorem reg_marg (m : Kernel G V) (T : I) (x0 : ∀ i, V i) (d : Bool)
    (S : Finset I) (x : ∀ i, V i) : Reg (fun u => marg (law (m.mix u) T x0 d) S x) := by
  unfold marg law
  apply Reg.sum
  intro y
  apply Reg.prod
  intro i
  by_cases h : d = true ∧ i = T
  · simp only [ite_eq_left h]; apply Reg.const
  · simp only [ite_eq_right h, Kernel.mix]
    exact (((Reg.const _).add (Reg.ident.mul (Reg.const _))).mul (Reg.const _)).add
      (Reg.ident.mul (Reg.const _))

theorem extend (m : Kernel G V) (r : R → I) (x0 : ∀ i, V i)
    (hv : Formula.Valid G V (F.map r) (r 0) (r 1))
    (hp : ∀ S : Finset I, S ⊆ univ.image r → ∀ x : ∀ i, V i,
      marg (law m.c (r 0) x0 false) S x ≠ 0) :
    (F.map r).eval (law m.c (r 0) x0 false) x0 =
      marg (law m.c (r 0) x0 true) {r 1} x0 := by
  have mix0 : m.mix 0 = m.c := by funext i x v; simp [Kernel.mix]
  rw [← mix0]
  apply Reg.transfer (f := fun u => (F.map r).eval (law (m.mix u) (r 0) x0 false) x0)
    (g := fun u => marg (law (m.mix u) (r 0) x0 true) {r 1} x0)
  · have cp (i : R) (S : Finset R) (x : ∀ j, V j) :
        Reg (fun u => cond (law (m.mix u) (r 0) x0 false) {r i} (S.image r) x) := by
      apply Reg.div (reg_marg _ _ _ _ _ _) (reg_marg _ _ _ _ _ _)
      rw [mix0]
      exact hp _ (image_mono r (subset_univ S)) x
    simp only [F, Formula.map, Formula.eval_sum, Formula.eval_mul, Formula.eval_prob]
    apply Reg.sum
    intro z
    apply Reg.mul (cp _ _ _)
    apply Reg.mul (cp _ _ _)
    apply Reg.sum
    exact fun _ => (cp _ _ _).mul (cp _ _ _)
  · apply reg_marg
  · intro u hu h1
    let M := m.pert u hu h1
    have ho : law (m.mix u) (r 0) x0 false = M.joint := by
      funext x
      simp [law, Model.joint, M, Kernel.pert]
    rw [ho, show law (m.mix u) (r 0) x0 true = _ from law_true M _ _]
    exact hv M x0
end

/- Reading the four binary margins. -/
section
variable {I : Type} [Fintype I] [DecidableEq I] {G : Graph I}
  {V : I → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  {r : R → I} (re : ∀ i, Bool ≃ V (r i))

def readB (x : ∀ i, V i) (i : R) := (re i).symm (x (r i))

def Full (f : (∀ i, V i) → ℝ) (p : Table) : Prop :=
  ∀ x, marg f (univ.image r) x =
    (p (readB re x 0) (readB re x 1) (readB re x 2) (readB re x 3) : ℝ) / 32768

omit [Fintype I] in
theorem allR (r : R → I) : univ.image r = {r 1,r 0,r 2,r 3} := by
  rw [show (univ : Finset R) = {1,0,2,3} by decide]
  simp

theorem splitM (f : (∀ i, V i) → ℝ) (i : R) (S : Finset I) (hi : r i ∉ S)
    (x : ∀ j, V j) :
    marg f S x = ∑ b, marg f (insert (r i) S) (Function.update x (r i) (re i b)) := by
  rw [← sum_marg_insert f hi x]
  exact ((re i).sum_comp (fun v => marg f (insert (r i) S) (Function.update x (r i) v))).symm

theorem rep_div {f : (∀ i, V i) → ℝ} {x : ∀ i, V i} {S D : Finset I} {m n : ℕ}
    (u : marg f (S ∪ D) x = (m : ℝ) / 32768) (v : marg f D x = (n : ℝ) / 32768)
    (h : marg f D x ≠ 0) : Represents (m,n) (cond f S D x) := by
  rw [v] at h
  unfold Represents cond
  rw [u,v]
  exact ⟨fun e => h (by rw [e, zero_div]), (div_div_div_cancel_right₀ (by norm_num : (32768:ℝ) ≠ 0) _ _).symm⟩

theorem read_formula (hr : Function.Injective r) (f : (∀ i, V i) → ℝ) (p : Table)
    (hp : Full re f p) (x : ∀ i, V i) (ht : readB re x 0 = true) (hy : readB re x 1 = true)
    (hn : ∀ S : Finset I, S ⊆ univ.image r → ∀ z : ∀ i, V i, marg f S z ≠ 0) :
    Represents (calcF p) ((F.map r).eval f x) := by
  unfold Full at hp
  have hb (z : ∀ i, V i) : marg f {r 0,r 2,r 3} z =
      (mb p (readB re z 0) (readB re z 2) (readB re z 3) : ℝ) / 32768 := by
    rw [splitM re f 1 _ (by simp [hr.eq_iff]), ← allR]
    simp only [Fintype.sum_bool, hp]
    simp [mb, plusB, readB, Function.update_of_ne, hr.eq_iff, add_div]
  have ha (z : ∀ i, V i) : marg f {r 0,r 2} z =
      (ma p (readB re z 0) (readB re z 2) : ℝ) / 32768 := by
    rw [splitM re f 3 _ (by simp [hr.eq_iff]),
      show ({r 3,r 0,r 2} : Finset I) = {r 0,r 2,r 3} by ext; simp; tauto]
    simp only [Fintype.sum_bool, hb]
    simp [ma, plusB, readB, Function.update_of_ne, hr.eq_iff, add_div]
  have hm (z : ∀ i, V i) : marg f {r 0} z =
      (mt p (readB re z 0) : ℝ) / 32768 := by
    rw [splitM re f 2 _ (by simp [hr.eq_iff]), Finset.pair_comm]
    simp only [Fintype.sum_bool, ha]
    simp [mt, plusB, readB, Function.update_of_ne, hr.eq_iff, add_div]
  have he (z : ∀ i, V i) : marg f ∅ z = (total p : ℝ) / 32768 := by
    rw [splitM re f 0 _ (by simp)]
    simp [hm, total, plusB, readB, add_div]
  have inn (z : ∀ i, V i) (a b : Bool) (za : readB re z 2 = a) (zb : readB re z 3 = b) :
      Represents (both fun t => times (mb p t a b, ma p t a) (mt p t, total p))
        (∑ w ∈ off {r 0} z, cond f {r 3} {r 0,r 2} w * cond f {r 0} ∅ w) := by
    rw [show ({r 0} : Finset I) = insert (r 0) ∅ by simp,
      sum_off_insert (notMem_empty _), off_empty, sum_singleton]
    simp only [insert_empty_eq]
    rw [← Equiv.sum_comp (re 0)]
    apply rep_both
    intro t
    let w := Function.update z (r 0) (re 0 t)
    have wt : readB re w 0 = t := by simp [readB,w]
    have wa : readB re w 2 = a := by simpa [readB,w,Function.update_of_ne,hr.eq_iff] using za
    have wb : readB re w 3 = b := by simpa [readB,w,Function.update_of_ne,hr.eq_iff] using zb
    apply rep_times
    · refine rep_div ?_ ?_ (hn _ (by simp [insert_subset_iff]) w)
      · rw [show ({r 3} ∪ {r 0,r 2} : Finset I) = {r 0,r 2,r 3} by ext; simp; tauto,
          hb,wt,wa,wb]
      · rw [ha,wt,wa]
    · refine rep_div ?_ (he w) (hn _ (by simp) w)
      rw [union_empty,hm,wt]
  simp only [F, Formula.map, image_insert, image_singleton, image_empty,
    Formula.eval_sum, Formula.eval_mul, Formula.eval_prob, ← off.eq_def]
  rw [sum_off_insert (show r 2 ∉ ({r 3} : Finset I) by simp [hr.eq_iff]),
    show ({r 3} : Finset I) = insert (r 3) ∅ by simp,
    sum_off_insert (notMem_empty _), off_empty, sum_singleton]
  simp only [insert_empty_eq]
  rw [← Equiv.sum_comp (re 3)]
  apply rep_both
  intro b
  rw [← Equiv.sum_comp (re 2)]
  apply rep_both
  intro a
  let w := Function.update (Function.update x (r 3) (re 3 b)) (r 2) (re 2 a)
  have wt : readB re w 0 = true := by simpa [readB,w,Function.update_of_ne,hr.eq_iff] using ht
  have wy : readB re w 1 = true := by simpa [readB,w,Function.update_of_ne,hr.eq_iff] using hy
  have wa : readB re w 2 = a := by simp [readB,w]
  have wb : readB re w 3 = b := by simp [readB,w,Function.update_of_ne,hr.eq_iff]
  apply rep_times
  · refine rep_div ?_ ?_ (hn _ (by simp) w)
    · rw [← insert_eq, Finset.pair_comm, ha, wt, wa]
    · rw [hm,wt]
  · refine rep_times ?_ (inn w a b wa wb)
    refine rep_div ?_ ?_ (hn _ (by simp [insert_subset_iff]) w)
    · rw [← insert_eq, ← allR, hp, wt,wy,wa,wb]
    · rw [hb,wt,wa,wb]

theorem read_effect (hr : Function.Injective r) (f : (∀ i, V i) → ℝ) (p : Table)
    (hp : Full re f p) (x : ∀ i, V i) (hy : readB re x 1 = true) :
    marg f {r 1} x = (my p : ℝ) / 32768 := by
  rw [splitM re f 0 _ (by simp [hr.eq_iff])]
  unfold Full at hp
  have h2 := splitM re f 2 {r 0,r 1} (by simp [hr.eq_iff])
  have h3 := splitM re f 3 {r 2,r 0,r 1} (by simp [hr.eq_iff])
  have hs : ({r 3,r 2,r 0,r 1} : Finset I) = univ.image r := by rw [allR]; ext; simp; tauto
  simp only [h2,h3,hs,hp,Fintype.sum_bool]
  unfold readB at hy
  simp [readB,Function.update_of_ne,hr.eq_iff,hy,my,plusB,add_div]

end

/- A wire can use any directed path with no internal role. -/
section
variable {I : Type} [DecidableEq I] {r : R → I} {G : Graph I}

def Out (r : R → I) (v : I) := v ∉ univ.image r
theorem notOut (r : R → I) (i : R) : ¬ Out r (r i) := by simp [Out]
theorem inRole {v : I} (h : ¬ Out r v) : ∃ i, r i = v := by simpa [Out] using h

inductive Pipe (G : Graph I) (r : R → I) (u : I) : I → Prop
  | edge {v} : u ∈ G v → Pipe G r u v
  | step {p v} : Pipe G r u p → Out r p → p ∈ G v → Pipe G r u v

theorem Pipe.before {u v w : I} (h : Pipe G r u v) (a : Out r u) (b : w ∈ G u) :
    Pipe G r w v := by
  induction h with
  | edge t => exact .step (.edge b) a t
  | step _ c d ih => exact .step ih c d

theorem Pipe.last {u v : I} (h : Pipe G r u v) :
    ∃ p ∈ G v, p = u ∨ Out r p ∧ Pipe G r u p := by
  cases h with
  | edge t => exact ⟨_,t,.inl rfl⟩
  | step a b c => exact ⟨_,c,.inr ⟨b,a⟩⟩

def Directed (G : Graph I) (r : R → I) (i j : R) := Pipe G r (r i) (r j)
def Shared (G : Graph I) (r : R → I) (i j : R) :=
  ∃ v, Out r v ∧ Pipe G r v (r i) ∧ Pipe G r v (r j)

def Origin (r : R → I) (w : Wire) (u : I) : Prop :=
  match w.src with
  | some i => u = r i
  | none => Out r u

def Fits (G : Graph I) (r : R → I) (w : Wire) :=
  ∃ u, Origin r w u ∧ ∀ i, w.dst i = true → Pipe G r u (r i)

theorem fits_arrow {i j} (h : Directed G r i j) : Fits G r (arrow i j) := by
  refine ⟨r i,rfl,?_⟩
  simp [arrow]
  exact h
theorem fits_fork {i j} (h : Shared G r i j) : Fits G r (fork i j) := by
  obtain ⟨v,hv,a,b⟩ := h
  refine ⟨v,hv,?_⟩
  intro k hk
  simp [fork] at hk
  rcases hk with rfl | rfl
  · exact a
  · exact b
theorem fits_idle : Fits G r idle := ⟨r 0,rfl,by simp [idle]⟩

def assemble {P : I → Type} (r : R → I) (f : ∀ i, P (r i))
    (g : ∀ v, Out r v → P v) (v : I) : P v := by
  classical
  exact if h : Out r v then g v h else
    (Function.invFun_eq (inRole h)) ▸ f (Function.invFun r v)

theorem asOut {P : I → Type} (f : ∀ i, P (r i)) (g : ∀ v, Out r v → P v)
    {v : I} (hv : Out r v) : assemble r f g v = g v hv := by
  simp [assemble,hv]

theorem asRole {P : I → Type} (hr : Function.Injective r)
    (f : ∀ i, P (r i)) (g : ∀ v, Out r v → P v) (i : R) :
    assemble r f g (r i) = f i := by
  classical
  unfold assemble
  rw [dite_eq_right (notOut r i)]
  generalize_proofs h
  generalize he : Function.invFun r (r i) = j at *
  have e := Function.leftInverse_invFun hr i
  rw [he] at e
  clear he
  subst j
  rfl

variable {V : I → Type} (re : ∀ i, Bool ≃ V (r i)) (oe : ∀ v, Out r v → Bits ≃ V v)

def output : ∀ v, V v → Bits :=
  assemble (P := fun v => V v → Bits) r (fun i a _ => (re i).symm a)
    (fun v hv a => (oe v hv).symm a)

theorem outR (hr : Function.Injective r) (i : R) (a : V (r i)) (k : J) :
    output re oe (r i) a k = (re i).symm a := by unfold output; rw [asRole hr]

theorem outH {v : I} (hv : Out r v) (a : V v) :
    output re oe v a = (oe v hv).symm a := by unfold output; rw [asOut _ _ hv]

variable (G) (u : J → I)
def recv (x : ∀ v, V v) (v : I) (k : J) : Bool := by
  classical
  exact if h : Pipe G r (u k) v then
    output re oe h.last.choose (x h.last.choose) k else false

theorem recv_loc {x y : ∀ v, V v} {v : I} (h : ∀ j ∈ G v, x j = y j) :
    recv G re oe u x v = recv G re oe u y v := by
  funext k
  unfold recv
  split
  · rename_i p
    rw [h _ p.last.choose_spec.1]
  · rfl
end

/- Coordinatewise sampling allows several paths to use the same relay. -/
def coin {I : Type} [DecidableEq I] (u : J → I) (q : I → Bits)
    (v : I) (k : J) (b : Bool) := if v = u k then b else q v k

def deltaB (a b : Bool) : ℝ := if a = b then 1 else 0

def relay {I : Type} [DecidableEq I] (u : J → I) (q : I → Bits) (v : I) (z : Bits) :=
  ∏ k, ∑ b, deltaB (z k) (coin u q v k b) / 2

theorem relay_nn {I : Type} [DecidableEq I] (u : J → I) (q : I → Bits) (v : I) (z : Bits) :
    0 ≤ relay u q v z := by
  apply prod_nonneg
  intro k _
  apply sum_nonneg
  intro b _
  unfold deltaB
  split <;> norm_num

theorem relay_sum {I : Type} [DecidableEq I] (u : J → I) (q : I → Bits) (v : I) :
    ∑ z : Bits, relay u q v z = 1 := by
  unfold relay
  rw [← Fintype.prod_sum (κ := fun _ : J => Bool)
    (fun k a => ∑ b, deltaB a (coin u q v k b) / 2)]
  apply prod_eq_one
  intro k _
  rw [sum_comm]
  simp [deltaB, ← sum_div]

/- In one coordinate at most one vertex samples the bit. Thus averaging
at each vertex gives the same product law as averaging once globally. -/
theorem move_coin {I : Type} [DecidableEq I] (s : Finset I) (a : I)
    (f : I → Bool → ℝ) (hf : ∀ v, v ≠ a → ∀ b, f v b = f v false) :
    (∏ v ∈ s, ∑ b, f v b / 2) = ∑ b, (∏ v ∈ s, f v b) / 2 := by
  have aux (t : Finset I) (h : a ∉ t) :
      (∏ v ∈ t, ∑ b, f v b / 2) = ∏ v ∈ t, f v false := by
    apply prod_congr rfl
    intro v hv
    rw [Fintype.sum_bool, hf v (by rintro rfl; contradiction) true]
    ring
  have eq (t : Finset I) (h : a ∉ t) :
      (∏ v ∈ t, f v true) = ∏ v ∈ t, f v false :=
    prod_congr rfl fun v hv => hf v (by rintro rfl; contradiction) _
  by_cases h : a ∈ s
  · rw [← prod_erase_mul _ _ h, aux _ (notMem_erase _ _), Fintype.sum_bool, Fintype.sum_bool,
      ← prod_erase_mul s (fun v => f v true) h, ← prod_erase_mul s (fun v => f v false) h,
      eq _ (notMem_erase _ _)]
    ring
  · rw [aux _ h, Fintype.sum_bool, eq _ h]
    ring

theorem relay_joint {I : Type} [DecidableEq I] (s : Finset I) (u : J → I)
    (q z : I → Bits) :
    (∏ v ∈ s, relay u q v (z v)) =
    ∑ h : Bits, (if ∀ v ∈ s, ∀ k, z v k = coin u q v k (h k) then (1:ℝ) else 0) / 8 := by
  unfold relay
  rw [prod_comm]
  let f (k : J) (b : Bool) := ∏ v ∈ s, deltaB (z v k) (coin u q v k b)
  have he (k : J) : (∏ v ∈ s, ∑ b, deltaB (z v k) (coin u q v k b) / 2) =
      ∑ b, f k b / 2 := by
    apply move_coin s (u k)
    intro v hv b
    simp [coin,hv]
  simp only [he]
  rw [Fintype.prod_sum (κ := fun _ : J => Bool) (fun k b => f k b / 2)]
  apply sum_congr rfl
  intro h _
  rw [prod_div_distrib]
  have hd : (∏ _ : J, (2:ℝ)) = 8 := by norm_num [J]
  rw [hd]
  unfold f deltaB
  rw [prod_comm]
  simp only [prod_boole, mem_univ, forall_const]

theorem score_sum (e : Net) (i : R) (q : Bits) :
    ∑ b, (score e i q b : ℝ) / 8 = 1 := by
  have hp (k : J) : (point (e k) i (q k) true : ℝ) + point (e k) i (q k) false = 2 := by
    unfold point
    cases (e k).dst i <;> cases q k <;> norm_num
  rw [Fintype.sum_bool]
  simp only [score, Nat.cast_add, Nat.cast_one]
  linarith [hp 0,hp 1,hp 2]

theorem score_eq {e : Net} {i : R} {q z : Bits} (v : Bool)
    (h : ∀ k, (e k).dst i = true → q k = z k) :
    score e i q v = score e i z v := by
  have hp (k : J) : point (e k) i (q k) v = point (e k) i (z k) v := by
    by_cases he : (e k).dst i = true
    · rw [h k he]
    · simp [point,he]
  simp only [score,hp]

section
variable {I : Type} [Fintype I] [DecidableEq I] {r : R → I} (G : Graph I)
  {V : I → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (re : ∀ i, Bool ≃ V (r i)) (oe : ∀ v, Out r v → Bits ≃ V v)
  (e : Net) (u : J → I)

def tab (x : ∀ v, V v) : ∀ v, V v → ℝ :=
  assemble (P := fun v => V v → ℝ) r
    (fun i b => (score e i (recv G re oe u x (r i)) ((re i).symm b) : ℝ) / 8)
    (fun v hv b => relay u (recv G re oe u x) v ((oe v hv).symm b))

omit [Fintype I] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem tab_role (hr : Function.Injective r) (x : ∀ v, V v) (i : R) (b : V (r i)) :
    tab G re oe e u x (r i) b =
    (score e i (recv G re oe u x (r i)) ((re i).symm b) : ℝ) / 8 := by
  unfold tab; rw [asRole hr]

omit [Fintype I] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem tab_out (x : ∀ v, V v) {v : I} (hv : Out r v) (b : V v) :
    tab G re oe e u x v b = relay u (recv G re oe u x) v ((oe v hv).symm b) := by
  unfold tab; rw [asOut _ _ hv]

def device (hr : Function.Injective r) : Kernel G V where
  c v x := tab G re oe e u x v
  loc v x y h := by
    funext b
    have he := recv_loc G re oe u h
    by_cases hv : Out r v
    · rw [tab_out _ _ _ _ _ _ hv, tab_out _ _ _ _ _ _ hv]
      simp only [relay,coin,he]
    · obtain ⟨i,rfl⟩ := inRole hv
      rw [tab_role _ _ _ _ _ hr,tab_role _ _ _ _ _ hr,he]
  nn v x b := by
    by_cases hv : Out r v
    · rw [tab_out _ _ _ _ _ _ hv]
      exact relay_nn _ _ _ _
    · obtain ⟨i,rfl⟩ := inRole hv
      rw [tab_role _ _ _ _ _ hr]
      exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
  norm v x := by
    by_cases hv : Out r v
    · simp only [tab_out G re oe e u x hv]
      exact ((oe v hv).symm.sum_comp _).trans (relay_sum _ _ _)
    · obtain ⟨i,rfl⟩ := inRole hv
      simp only [tab_role G re oe e u hr]
      exact ((re i).symm.sum_comp _).trans (score_sum _ _ _)

/- For fixed role values and source bits, fill in all relay values.
The ranking of the DAG makes this the unique consistent extension. -/
def fill (z : ∀ v, V v) (h : Bits) : ∀ v, V v :=
  assemble (P := V) r (fun i => z (r i)) (fun v hv =>
    oe v hv (fun k => by
      classical
      exact if v = u k ∨ Pipe G r (u k) v then send e (readB re z) h k else false))

def Good (x : ∀ v, V v) (h : Bits) :=
  ∀ v ∈ univ \ univ.image r, ∀ k,
    output re oe v (x v) k = coin u (recv G re oe u x) v k (h k)

variable (hr : Function.Injective r)
  (ho : ∀ k, Origin r (e k) (u k))
  (hp : ∀ k i, (e k).dst i = true → Pipe G r (u k) (r i))

omit [Fintype I] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
include hr in
theorem fill_role (z : ∀ v, V v) (h : Bits) (i : R) :
    fill G re oe e u z h (r i) = z (r i) := by unfold fill; rw [asRole hr]

omit [Fintype I] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem fill_out (z : ∀ v, V v) (h : Bits) {v : I} (hv : Out r v) (k : J) :
    output re oe v (fill G re oe e u z h v) k =
      (open Classical in if v = u k ∨ Pipe G r (u k) v then send e (readB re z) h k else false) := by
  unfold fill
  rw [asOut _ _ hv, outH _ _ hv, Equiv.symm_apply_apply]

omit [Fintype I] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
include hr ho in
theorem recv_fill (z : ∀ v, V v) (h : Bits) {v : I} {k : J} (p : Pipe G r (u k) v) :
    recv G re oe u (fill G re oe e u z h) v k = send e (readB re z) h k := by
  classical
  unfold recv
  rw [dite_eq_left p]
  rcases p.last.choose_spec.2 with he | ⟨hv,hp'⟩
  · rw [he]
    have hk := ho k
    unfold Origin at hk
    unfold send
    cases hs : (e k).src with
    | some j =>
      rw [hs] at hk
      change u k = r j at hk
      rw [hk,fill_role _ _ _ _ _ hr, outR _ _ hr]
      rfl
    | none =>
      rw [hs] at hk
      change Out r (u k) at hk
      rw [fill_out _ _ _ _ _ _ _ hk, ite_eq_left (.inl rfl)]
      simp [send,hs]
  · rw [fill_out _ _ _ _ _ _ _ hv, ite_eq_left (.inr hp')]

omit [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
include hr ho in
theorem fill_good (z : ∀ v, V v) (h : Bits) :
    Good G re oe u (fill G re oe e u z h) h := by
  classical
  intro v hv k
  have hh : Out r v := (mem_sdiff.mp hv).2
  rw [fill_out _ _ _ _ _ _ _ hh]
  unfold coin
  by_cases he : v = u k
  · rw [ite_eq_left he, ite_eq_left (.inl he)]
    have hk := ho k
    unfold Origin at hk
    unfold send
    cases hs : (e k).src with
    | none => rfl
    | some j =>
      rw [hs] at hk
      change u k = r j at hk
      exact (notOut r j ((he.trans hk) ▸ hh)).elim
  · rw [ite_eq_right he]
    by_cases p : Pipe G r (u k) v
    · rw [ite_eq_left (.inr p), recv_fill G re oe e u hr ho _ _ p]
    · rw [ite_eq_right (not_or.mpr ⟨he,p⟩)]
      unfold recv
      rw [dite_eq_right p]

omit [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
include hr ho in
theorem good_unique (acy : Acyclic G) (z x : ∀ v, V v) (h : Bits)
    (hx : ∀ v ∈ univ.image r, x v = z v) (hg : Good G re oe u x h) :
    x = fill G re oe e u z h := by
  obtain ⟨rank,rank_lt⟩ := acy
  have hg' := fill_good G re oe e u hr ho z h
  funext v
  induction v using (measure rank).wf.induction with
  | h v ih =>
    by_cases hv : Out r v
    · have hm : v ∈ univ \ univ.image r := mem_sdiff.mpr ⟨mem_univ _,hv⟩
      apply (oe v hv).symm.injective
      rw [← outH re oe hv, ← outH re oe hv]
      funext k
      have he : recv G re oe u x v = recv G re oe u (fill G re oe e u z h) v :=
        recv_loc _ _ _ _ fun j hj => ih j (rank_lt v j hj)
      rw [hg v hm k, hg' v hm k]
      simp only [coin,he]
    · obtain ⟨i,rfl⟩ := inRole hv
      rw [fill_role _ _ _ _ _ hr,hx _ (by simp)]

end

theorem mass_eq (e : Net) (d : Bool) (z : R → Bool) :
    (mass e d (z 0) (z 1) (z 2) (z 3) : ℝ) / 32768 =
      ∑ h : Bits, (1:ℝ) / 8 * ∏ i, ((unitWt e z h d i : ℝ) / 8) := by
  let eqv : Bool × Bool × Bool ≃ Bits :=
    { toFun := fun p => tri p.1 p.2.1 p.2.2
      invFun := fun h => (h 0,h 1,h 2)
      left_inv := fun _ => rfl
      right_inv := by
        intro h
        funext i
        have hi : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ j : J, j = 0 ∨ j = 1 ∨ j = 2) i
        rcases hi with rfl | rfl | rfl <;> rfl }
  have hq : quad (z 0) (z 1) (z 2) (z 3) = z := by
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases hi with rfl | rfl | rfl | rfl <;> rfl
  rw [← Equiv.sum_comp eqv]
  have hw (h : Bits) : (1:ℝ) / 8 * (∏ i, ((unitWt e z h d i : ℝ) / 8)) =
      ((unitWt e z h d 0 * unitWt e z h d 1 * unitWt e z h d 2 * unitWt e z h d 3 : ℕ) : ℝ)
        / 32768 := by
    rw [Fin.prod_univ_four]
    simp only [Nat.cast_mul]
    ring
  simp only [Fintype.sum_prod_type,hw,Fintype.sum_bool,mass,hq,plusB,Nat.cast_add,add_div]
  rfl

theorem mass_pos (e : Net) (t y a b : Bool) : 0 < mass e false t y a b := by
  have hw (h : Bits) (i : R) : 0 < unitWt e (quad t y a b) h false i := by
    simp only [unitWt, Bool.false_and, Bool.false_eq_true, ite_false, score]
    omega
  unfold mass
  apply Nat.add_pos_left
  apply Nat.add_pos_left
  apply Nat.add_pos_left
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hw _ _) (hw _ _)) (hw _ _)) (hw _ _)

section
variable {I : Type} [Fintype I] [DecidableEq I] {r : R → I} (G : Graph I)
  {V : I → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (re : ∀ i, Bool ≃ V (r i)) (oe : ∀ v, Out r v → Bits ≃ V v)
  (e : Net) (u : J → I) (hr : Function.Injective r)
  (ho : ∀ k, Origin r (e k) (u k))
  (hp : ∀ k i, (e k).dst i = true → Pipe G r (u k) (r i))

def part (x0 : ∀ v, V v) (d : Bool) (x : ∀ v, V v) (v : I) : ℝ :=
  if d = true ∧ v = r 0 then (if x v = x0 v then 1 else 0) else tab G re oe e u x v (x v)

omit [Fintype I] [∀ i, Fintype (V i)] in
include hr ho hp in
theorem part_role (x0 : ∀ v, V v) (ht : readB re x0 0 = true)
    (d : Bool) (z : ∀ v, V v) (h : Bits) (i : R) :
    part G re oe e u x0 d (fill G re oe e u z h) (r i) =
      (unitWt e (readB re z) h d i : ℝ) / 8 := by
  have he := score_eq (e := e) (i := i) (readB re z i)
    (fun k hh => recv_fill G re oe e u hr ho z h (hp k i hh))
  unfold part unitWt
  simp only [hr.eq_iff,fill_role _ _ _ _ _ hr,tab_role _ _ _ _ _ hr]
  simp only [Bool.and_eq_true, beq_iff_eq]
  split
  · rename_i hd
    obtain ⟨_,rfl⟩ := hd
    have ez : z (r 0) = x0 (r 0) ↔ readB re z 0 = true := by
      rw [← ht]
      exact (re 0).symm.injective.eq_iff.symm
    simp only [ez]
    split <;> norm_num
  · exact congrArg (fun n : ℕ => (n : ℝ) / 8) he

/- Sum first over source bits. For each choice, only the assignment
given by 'fill' contributes to the full role margin. -/
include hr ho hp in
theorem device_full (acy : Acyclic G) (x0 : ∀ v, V v) (ht : readB re x0 0 = true) (d : Bool) :
    Full re (law (device G re oe e u hr).c (r 0) x0 d) (mass e d) := by
  classical
  intro z
  let s := univ \ univ.image r
  let p := part G re oe e u x0 d
  let w (x : ∀ v, V v) := ∏ i, p x (r i)
  have he (x : ∀ v, V v) : law (device G re oe e u hr).c (r 0) x0 d x =
      ∑ h : Bits, (if Good G re oe u x h then (1:ℝ) else 0) / 8 * w x := by
    change (∏ v, p x v) = _
    rw [← prod_sdiff (subset_univ (univ.image r)),prod_image hr.injOn]
    have ha : (∏ v ∈ s, p x v) =
        ∏ v ∈ s, relay u (recv G re oe u x) v (output re oe v (x v)) := by
      apply prod_congr rfl
      intro v hv
      have hv' : Out r v := (mem_sdiff.mp hv).2
      have hn : v ≠ r 0 := fun eq => notOut r 0 (eq ▸ hv')
      simp only [p,part,hn,and_false,ite_false,tab_out G re oe e u x hv',outH re oe hv']
    rw [ha,relay_joint s u (recv G re oe u x) (fun v => output re oe v (x v)),sum_mul]
    apply sum_congr rfl
    intro h _
    split
    · rename_i hh
      rw [ite_eq_left (show Good G re oe u x h from hh)]
    · rename_i hh
      rw [ite_eq_right (show ¬ Good G re oe u x h from hh)]
  unfold marg
  simp only [he]
  rw [sum_comm,mass_eq e d (readB re z)]
  apply sum_congr rfl
  intro h _
  have hm : fill G re oe e u z h ∈ univ.filter (fun x : ∀ v, V v =>
      ∀ v ∈ univ.image r, x v = z v) := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact fill_role _ _ _ _ _ hr _ _ _
  rw [sum_eq_single_of_mem _ hm]
  · rw [ite_eq_left (fill_good _ _ _ _ _ hr ho _ _)]
    exact congrArg (fun a : ℝ => 1/8 * a) (Fintype.prod_congr _ _
      (part_role G re oe e u hr ho hp x0 ht d z h))
  · intro x hx ne
    have n : ¬ Good G re oe u x h := fun hg =>
      ne (good_unique G re oe e u hr ho acy z x h (mem_filter.mp hx).2 hg)
    rw [ite_eq_right n,zero_div,zero_mul]

include hr ho hp in
include re oe in
theorem exclude (acy : Acyclic G) (hv : Formula.Valid G V (F.map r) (r 0) (r 1))
    (hf : fails e = true) : False := by
  let x0 : ∀ v, V v := assemble (P := V) r (fun i => re i true)
    (fun v hv => oe v hv (fun _ => false))
  have ht (i) : readB re x0 i = true := by
    unfold readB x0
    rw [asRole hr, Equiv.symm_apply_apply]
  let m := device G re oe e u hr
  let f := law m.c (r 0) x0 false
  have hm := device_full G re oe e u hr ho hp acy x0 (ht 0)
  have hn (S : Finset I) (hs : S ⊆ univ.image r) (x : ∀ i, V i) : marg f S x ≠ 0 := by
    have hpos : 0 < marg f (univ.image r) x := by
      rw [show marg f _ x = _ from hm false x]
      exact div_pos (Nat.cast_pos.mpr (mass_pos _ _ _ _ _)) (by norm_num)
    apply (hpos.trans_le _).ne'
    apply sum_le_sum_of_subset_of_nonneg
    · intro y hy
      exact mem_filter.mpr ⟨mem_univ _,fun i hi => (mem_filter.mp hy).2 i (hs hi)⟩
    · intro y _ _
      simp only [f, law, Bool.false_eq_true, false_and, ite_false]
      exact prod_nonneg fun _ _ => m.nn _ _ _
  have h := read_formula re hr f _ (hm false) x0 (ht 0) (ht 1) hn
  unfold f at h
  rw [extend m r x0 hv hn,read_effect re hr _ _ (hm true) x0 (ht 1)] at h
  exact rep_false hf h
end

theorem forbid {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n} (acy : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (e : Net) (he : ∀ k, Fits G r (e k)) (hf : fails e = true) : False := by
  classical
  let card (v : Fin n) := if Out r v then Fintype.card Bits else Fintype.card Bool
  let re (i : R) : Bool ≃ Fin (card (r i)) :=
    Fintype.equivFinOfCardEq (by simp [card,notOut])
  let oe (v : Fin n) (h : Out r v) : Bits ≃ Fin (card v) :=
    Fintype.equivFinOfCardEq (by simp [card,h])
  unfold Fits at he
  let u := fun k => (he k).choose
  exact exclude G (V := fun v => Fin (card v)) re oe e u hr (fun k => (he k).choose_spec.1)
    (fun k => (he k).choose_spec.2) acy (hv card) hf

/- Separation certificates. An active node has a color. At a conditioned
node the color describes its parents, since the node itself is blocked. -/
section
variable {I : Type} [Fintype I] [DecidableEq I] {G : Graph I} {r : R → I}

theorem separate_dir (g : Graph I) (x y : I) (S : Finset I) (L : I → ℕ → Prop)
    (unique : ∀ v a b, L v a → L v b → a = b)
    (parent : ∀ v w a, L v a → w ∈ g v → ∃ b, L w b ∧ (w ∉ S → b = a))
    (init : ∀ v ∈ S, ∃ a, L v a)
    (a b : ℕ) (hx : L x a) (hy : L y b) (hne : a ≠ b) :
    DSepDir g {x} {y} S := by
  let A := ancestors g ({x} ∪ {y} ∪ S)
  have active : ∀ v ∈ A, ∃ c, L v c := by
    unfold A ancestors
    generalize Fintype.card I = n
    induction n with
    | zero =>
      intro v hv
      simp only [Function.iterate_zero_apply,mem_union,mem_singleton] at hv
      rcases hv with (rfl | rfl) | h
      · exact ⟨_,hx⟩
      · exact ⟨_,hy⟩
      · exact init _ h
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro v hv
      rcases mem_union.mp hv with h | h
      · exact ih v h
      obtain ⟨w,hw,hvw⟩ := (mem_filter.mp h).2
      obtain ⟨c,hc⟩ := ih w hw
      obtain ⟨d,hd,_⟩ := parent w v c hc hvw
      exact ⟨_,hd⟩
  have same (v w : I) (c : ℕ) (hv : L v c) (he : w ∈ g v) (hw : w ∉ S) :
      L w c := by
    obtain ⟨d,hd,h⟩ := parent v w c hv he
    rwa [← h hw]
  have walk : ∀ n : ℕ, ∀ v ∈ (addNeighbours g A S)^[n] ({x} \ S), v ∉ S ∧ L v a := by
    intro n
    induction n with
    | zero =>
      intro v hv
      have hv' := mem_sdiff.mp hv
      rw [mem_singleton.mp hv'.1]
      exact ⟨(mem_singleton.mp hv'.1) ▸ hv'.2,hx⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro v hv
      rcases mem_union.mp hv with h | h
      · exact ih v h
      obtain ⟨hvs,w,hw,_,hva,edge⟩ := (mem_filter.mp h).2
      obtain ⟨hws,hl⟩ := ih w hw
      refine ⟨hvs,?_⟩
      rcases edge with p | p | ⟨u,hu,pu,qu⟩
      · exact same w v _ hl p hvs
      · obtain ⟨c,hc⟩ := active v hva
        rw [unique w _ _ hl (same v w c hc p hws)]
        exact hc
      · obtain ⟨c,hc⟩ := active u hu
        rw [unique w _ _ hl (same u w c hc pu hws)]
        exact same u v c hc qu hvs
  apply disjoint_left.mpr
  intro v hv hy'
  have hl := (walk (Fintype.card I) v hv).2
  rw [mem_singleton.mp (mem_sdiff.mp hy').1] at hl
  exact hne (unique _ _ _ hl hy)

/- Color 0 excludes a role from the proposed ancestral set. A hidden
ancestor inherits the color of the first active role it reaches along
a surviving path. BadH detects ambiguity in this choice. BadD detects
failure of closure or of color agreement across an unblocked edge. -/
def Mark (G : Graph I) (r : R → I) (B : Finset R) (c : R → ℕ) (v : I) (a : ℕ) :=
  ∃ i, c i ≠ 0 ∧ a = c i ∧ (v = r i ∨ Out r v ∧ i ∉ B ∧ Pipe G r v (r i))

def BadD (B U Z : Finset R) (c : R → ℕ) (i j : R) :=
  c j ≠ 0 ∧ j ∉ B ∧ i ∉ U ∧ (c i = 0 ∨ i ∉ Z ∧ c i ≠ c j)

def BadH (B : Finset R) (c : R → ℕ) (i j : R) :=
  c i ≠ 0 ∧ c j ≠ 0 ∧ i ∉ B ∧ j ∉ B ∧ c i ≠ c j

theorem colored (hr : Function.Injective r)
    (x y : R) (B U Z : Finset R) (c : R → ℕ)
    (hx : c x ≠ 0) (hy : c y ≠ 0) (hn : c x ≠ c y)
    (hz : ∀ i ∈ Z, c i ≠ 0)
    (hd : ∀ i j, BadD B U Z c i j → ¬ Directed G r i j)
    (hh : ∀ i j, BadH B c i j → ¬ Shared G r i j) :
    DSep (under (bar G (B.image r)) (U.image r)) {r x} {r y} (Z.image r) := by
  let L := Mark G r B c
  have role (i) (hi : c i ≠ 0) : L (r i) (c i) := ⟨i,hi,rfl,.inl rfl⟩
  have unique : ∀ v a b, L v a → L v b → a = b := by
    rintro v _ _ ⟨i,hi,rfl,ei⟩ ⟨j,hj,rfl,ej⟩
    rcases ei with rfl | ⟨hvi,hbi,hpi⟩ <;> rcases ej with e | ⟨hvj,hbj,hpj⟩
    · rw [hr e]
    · exact (notOut _ _ hvj).elim
    · exact (notOut r j (e ▸ hvi)).elim
    · by_contra ne
      exact hh i j ⟨hi,hj,hbi,hbj,ne⟩ ⟨v,hvi,hpi,hpj⟩
  have par : ∀ v w a, L v a → w ∈ under (bar G (B.image r)) (U.image r) v →
      ∃ b, L w b ∧ (w ∉ Z.image r → b = a) := by
    rintro v w _ ⟨j,hj,rfl,ej⟩ he
    obtain ⟨h1,h2⟩ := mem_sdiff.mp he
    unfold bar at h1
    split at h1
    · simp at h1
    rename_i h3
    have reach : j ∉ B ∧ Pipe G r w (r j) := by
      rcases ej with rfl | ⟨hv,hb,hp⟩
      · exact ⟨fun h => h3 (mem_image_of_mem r h), .edge h1⟩
      · exact ⟨hb,hp.before hv h1⟩
    by_cases hw : Out r w
    · exact ⟨_,⟨j,hj,rfl,.inr ⟨hw,reach⟩⟩,fun _ => rfl⟩
    obtain ⟨i,rfl⟩ := inRole hw
    have no (bad : c i = 0 ∨ i ∉ Z ∧ c i ≠ c j) : False :=
      hd i j ⟨hj,reach.1,fun h => h2 (mem_image_of_mem r h),bad⟩ reach.2
    refine ⟨_,role i (fun h => no (.inl h)),fun h => ?_⟩
    by_contra ne
    exact no (.inr ⟨fun a => h (mem_image_of_mem r a),ne⟩)
  have init : ∀ v ∈ Z.image r, ∃ a, L v a := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact ⟨_,role _ (hz i hi)⟩
  exact ⟨separate_dir _ _ _ _ L unique par init _ _ (role x hx) (role y hy) hn,
    separate_dir _ _ _ _ L unique par init _ _ (role y hy) (role x hx) hn.symm⟩

omit [Fintype I] in
theorem rev_shared {i j} (h : ¬ Shared G r i j) : ¬ Shared G r j i := by
  rintro ⟨v,hv,a,b⟩
  exact h ⟨v,hv,b,a⟩

theorem all4 (p : R → Prop) : (∀ i, p i) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 := by
  constructor
  · exact fun h => ⟨h 0,h 1,h 2,h 3⟩
  · rintro ⟨a,b,c,d⟩ i
    rcases (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i with rfl|rfl|rfl|rfl
    · exact a
    · exact b
    · exact c
    · exact d
end

/- Symbolic case split on paths and forks. For instance dTA stands
for a directed path from T to A, and sTA for a shared source of T and A.
Each k rules out a witness by validity. Each m rules out a collection
of missing paths and forks under the assumption that C fails. -/
theorem cover (dTY dTA dTB dYT dYA dYB dAT dAY dAB dBT dBY dBA sTY sTA sTB sYA sYB sAB : Prop)
    (k0 : dYT → False)
    (k1 : sTY → False)
    (k2 : dTY → dYB → False)
    (k3 : dTB → dYB → False)
    (k4 : dTB → dBY → False)
    (k5 : dTB → sYB → False)
    (k6 : dYA → dAT → False)
    (k7 : dYB → sTB → False)
    (k8 : dAT → dAY → False)
    (k9 : dAT → sYA → False)
    (k10 : dAY → sTA → False)
    (k11 : sTB → sYB → False)
    (k12 : dTY → dYA → dBY → False)
    (k13 : dTY → dYA → dBA → False)
    (k14 : dTY → dYA → sYB → False)
    (k15 : dTY → dYA → sAB → False)
    (k16 : dTA → dYA → dYB → False)
    (k17 : dTA → dYA → dBY → False)
    (k18 : dTA → dYA → dBA → False)
    (k19 : dTA → dYA → sYB → False)
    (k20 : dTA → dYA → sAB → False)
    (k21 : dTA → dYB → dBA → False)
    (k22 : dTA → dYB → sYA → False)
    (k23 : dTA → dYB → sAB → False)
    (k24 : dTA → dBY → dBA → False)
    (k25 : dTA → dBY → sAB → False)
    (k26 : dTA → dBA → sYA → False)
    (k27 : dTA → dBA → sYB → False)
    (k28 : dTA → sYA → sAB → False)
    (k29 : dTA → sYB → sAB → False)
    (k30 : dTB → dYA → dBA → False)
    (k31 : dTB → dYA → sAB → False)
    (k32 : dTB → dBA → sYA → False)
    (k33 : dTB → sYA → sAB → False)
    (k34 : dYA → dYB → dBT → False)
    (k35 : dYA → dYB → sTA → False)
    (k36 : dYA → dAB → dBT → False)
    (k37 : dYA → dBT → dBY → False)
    (k38 : dYA → dBT → dBA → False)
    (k39 : dYA → dBT → sTA → False)
    (k40 : dYA → dBT → sYB → False)
    (k41 : dYA → dBT → sAB → False)
    (k42 : dYA → dBY → sTA → False)
    (k43 : dYA → dBY → sTB → False)
    (k44 : dYA → dBA → sTA → False)
    (k45 : dYA → dBA → sTB → False)
    (k46 : dYA → sTA → sTB → False)
    (k47 : dYA → sTA → sYB → False)
    (k48 : dYA → sTA → sAB → False)
    (k49 : dYA → sTB → sAB → False)
    (k50 : dYB → dAT → dBT → False)
    (k51 : dYB → dAT → dBA → False)
    (k52 : dYB → dAY → dBT → False)
    (k53 : dYB → dAB → dBT → False)
    (k54 : dYB → dBT → dBA → False)
    (k55 : dYB → dBT → sTA → False)
    (k56 : dYB → dBT → sYA → False)
    (k57 : dYB → dBT → sAB → False)
    (k58 : dYB → dBA → sTA → False)
    (k59 : dYB → sTA → sYA → False)
    (k60 : dYB → sTA → sAB → False)
    (k61 : dAT → dAB → dBY → False)
    (k62 : dAT → dBT → dBY → False)
    (k63 : dAT → dBT → sYB → False)
    (k64 : dAT → dBY → dBA → False)
    (k65 : dAT → dBY → sTB → False)
    (k66 : dAT → dBY → sAB → False)
    (k67 : dAT → dBA → sYB → False)
    (k68 : dAY → dAB → dBT → False)
    (k69 : dAY → dBT → dBA → False)
    (k70 : dAY → dBT → sAB → False)
    (k71 : dAY → dBA → sTB → False)
    (k72 : dAB → dBT → dBY → False)
    (k73 : dAB → dBT → sYA → False)
    (k74 : dAB → dBT → sYB → False)
    (k75 : dAB → dBY → sTA → False)
    (k76 : dBT → dBY → dBA → False)
    (k77 : dBT → dBY → sTA → False)
    (k78 : dBT → dBY → sAB → False)
    (k79 : dBT → dBA → sYA → False)
    (k80 : dBT → dBA → sYB → False)
    (k81 : dBT → sTA → sYA → False)
    (k82 : dBT → sTA → sYB → False)
    (k83 : dBT → sYA → sAB → False)
    (k84 : dBT → sYB → sAB → False)
    (k85 : dBY → dBA → sTA → False)
    (k86 : dBY → dBA → sTB → False)
    (k87 : dBY → sTA → sTB → False)
    (k88 : dBY → sTA → sAB → False)
    (k89 : dBA → sTA → sYA → False)
    (k90 : dBA → sTA → sYB → False)
    (k91 : dBA → sTB → sYA → False)
    (k92 : sTA → sTB → sYA → False)
    (k93 : sTA → sYA → sAB → False)
    (k94 : sTA → sYB → sAB → False)
    (k95 : sTB → sYA → sAB → False)
    (m0 : ¬ dTB → ¬ dYT → ¬ dYA → ¬ dYB → ¬ dAT → ¬ dAY → ¬ dBT → ¬ dBY → ¬ dBA → ¬ sTY → ¬ sTB → ¬ sAB → False)
    (m1 : ¬ dTB → ¬ dYT → ¬ dYA → ¬ dYB → ¬ dAT → ¬ dAY → ¬ dAB → ¬ dBT → ¬ dBA → ¬ sTY → ¬ sTB → ¬ sAB → False)
    (m2 : ¬ dTA → ¬ dTB → ¬ dYT → ¬ dYA → ¬ dYB → ¬ dAY → ¬ dBT → ¬ dBY → ¬ dBA → ¬ sTY → ¬ sTA → ¬ sTB → ¬ sYA → False)
    (m3 : ¬ dTB → ¬ dYT → ¬ dYA → ¬ dYB → ¬ dAY → ¬ dBT → ¬ dBY → ¬ dBA → ¬ sTY → ¬ sTB → ¬ sYA → ¬ sAB → False)
    (m4 : ¬ dTY → ¬ dTA → ¬ dTB → ¬ dYT → ¬ dYA → ¬ dAY → ¬ dBT → ¬ dBY → ¬ dBA → ¬ sTY → ¬ sTA → ¬ sTB → ¬ sYA → False)
    (m5 : ¬ dTY → ¬ dTB → ¬ dYT → ¬ dYA → ¬ dAY → ¬ dBT → ¬ dBY → ¬ dBA → ¬ sTY → ¬ sTB → ¬ sYA → ¬ sAB → False)
    (m6 : ¬ dTB → ¬ dYT → ¬ dYA → ¬ dYB → ¬ dAY → ¬ dAB → ¬ dBT → ¬ dBA → ¬ sTY → ¬ sTB → ¬ sYA → ¬ sAB → False)
    (m7 : ¬ dTY → ¬ dTB → ¬ dYT → ¬ dYA → ¬ dAY → ¬ dAB → ¬ dBT → ¬ dBA → ¬ sTY → ¬ sTB → ¬ sYA → ¬ sAB → False)
    (m8 : ¬ dTA → ¬ dTB → ¬ dYT → ¬ dYA → ¬ dYB → ¬ dAT → ¬ dBT → ¬ sTY → ¬ sTA → ¬ sTB → False)
    (m9 : ¬ dTB → ¬ dYT → ¬ dYA → ¬ dYB → ¬ dAT → ¬ dBT → ¬ dBA → ¬ sTY → ¬ sTA → ¬ sTB → ¬ sAB → False)
    (m10 : ¬ dTY → ¬ dTA → ¬ dTB → ¬ dYT → ¬ dAT → ¬ dBT → ¬ sTY → ¬ sTA → ¬ sTB → False)
    (m11 : ¬ dTY → ¬ dTB → ¬ dYT → ¬ dYA → ¬ dAT → ¬ dBT → ¬ dBA → ¬ sTY → ¬ sTA → ¬ sTB → ¬ sYA → ¬ sAB → False)
    (m12 : ¬ dYT → ¬ dYB → ¬ dAT → ¬ dAY → ¬ dBT → ¬ dBY → ¬ dBA → ¬ sTY → ¬ sTB → ¬ sYB → ¬ sAB → False)
    (m13 : ¬ dYT → ¬ dYA → ¬ dYB → ¬ dAY → ¬ dBY → ¬ sTY → ¬ sYA → ¬ sYB → False)
    (m14 : ¬ dYT → ¬ dYA → ¬ dYB → ¬ dAT → ¬ dBT → ¬ dBY → ¬ dBA → ¬ sTY → ¬ sTA → ¬ sYA → ¬ sYB → False)
    (m15 : ¬ dYT → ¬ dYB → ¬ dAT → ¬ dBT → ¬ dBY → ¬ dBA → ¬ sTY → ¬ sTA → ¬ sYB → ¬ sAB → False)
    (m16 : ¬ dYT → ¬ dYB → ¬ dAT → ¬ dAB → ¬ dBY → ¬ dBA → ¬ sTY → ¬ sTA → ¬ sYB → ¬ sAB → False)
    (m17 : ¬ dYT → ¬ dYA → ¬ dYB → ¬ dAT → ¬ dBT → ¬ dBY → ¬ sTY → ¬ sTA → ¬ sTB → ¬ sYA → ¬ sYB → False)
    (m18 : ¬ dTA → ¬ dTB → ¬ dYT → ¬ dYA → ¬ dYB → ¬ dAT → ¬ dBT → ¬ dBA → ¬ sTY → ¬ sTA → ¬ sYA → ¬ sYB → False)
    (m19 : ¬ dTY → ¬ dTB → ¬ dYT → ¬ dYA → ¬ dAT → ¬ dAY → ¬ dAB → ¬ dBA → ¬ sTY → ¬ sTA → ¬ sTB → ¬ sYA → ¬ sAB → False)
    (m20 : ¬ dTB → ¬ dYT → ¬ dYA → ¬ dYB → ¬ dAT → ¬ dBT → ¬ dBA → ¬ sTY → ¬ sTA → ¬ sYB → ¬ sAB → False)
    (m21 : ¬ dTB → ¬ dYT → ¬ dYA → ¬ dYB → ¬ dAT → ¬ dAB → ¬ dBA → ¬ sTY → ¬ sTA → ¬ sYB → ¬ sAB → False)
    (m22 : ¬ dTB → ¬ dYT → ¬ dYA → ¬ dYB → ¬ dAT → ¬ dAB → ¬ dBA → ¬ sTY → ¬ sTA → ¬ sTB → ¬ sAB → False)
    : False := by
  exact (let hdYT : ¬ dYT := fun hdYT => k0 hdYT
   (let hsTY : ¬ sTY := fun hsTY => k1 hsTY
    (Classical.byCases (p := dBT)
      (fun hdBT => (Classical.byCases (p := dYA)
        (fun hdYA => (let hdAT : ¬ dAT := fun hdAT => k6 hdYA hdAT
         (let hdYB : ¬ dYB := fun hdYB => k34 hdYA hdYB hdBT
          (let hdAB : ¬ dAB := fun hdAB => k36 hdYA hdAB hdBT
           (let hdBY : ¬ dBY := fun hdBY => k37 hdYA hdBT hdBY
            (let hdBA : ¬ dBA := fun hdBA => k38 hdYA hdBT hdBA
             (let hsTA : ¬ sTA := fun hsTA => k39 hdYA hdBT hsTA
              (let hsYB : ¬ sYB := fun hsYB => k40 hdYA hdBT hsYB
               (let hsAB : ¬ sAB := fun hsAB => k41 hdYA hdBT hsAB
                m16 hdYT hdYB hdAT hdAB hdBY hdBA hsTY hsTA hsYB hsAB)))))))))
        (fun hdYA => (Classical.byCases (p := dYB)
          (fun hdYB => (let hdTY : ¬ dTY := fun hdTY => k2 hdTY hdYB
           (let hdTB : ¬ dTB := fun hdTB => k3 hdTB hdYB
            (let hsTB : ¬ sTB := fun hsTB => k7 hdYB hsTB
             (let hdAT : ¬ dAT := fun hdAT => k50 hdYB hdAT hdBT
              (let hdAY : ¬ dAY := fun hdAY => k52 hdYB hdAY hdBT
               (let hdAB : ¬ dAB := fun hdAB => k53 hdYB hdAB hdBT
                (let hdBA : ¬ dBA := fun hdBA => k54 hdYB hdBT hdBA
                 (let hsTA : ¬ sTA := fun hsTA => k55 hdYB hdBT hsTA
                  (let hsYA : ¬ sYA := fun hsYA => k56 hdYB hdBT hsYA
                   (let hsAB : ¬ sAB := fun hsAB => k57 hdYB hdBT hsAB
                    m19 hdTY hdTB hdYT hdYA hdAT hdAY hdAB hdBA hsTY hsTA hsTB hsYA hsAB)))))))))))
          (fun hdYB => (Classical.byCases (p := dBA)
            (fun hdBA => (let hdAY : ¬ dAY := fun hdAY => k69 hdAY hdBT hdBA
             (let hdBY : ¬ dBY := fun hdBY => k76 hdBT hdBY hdBA
              (let hsYA : ¬ sYA := fun hsYA => k79 hdBT hdBA hsYA
               (let hsYB : ¬ sYB := fun hsYB => k80 hdBT hdBA hsYB
                m13 hdYT hdYA hdYB hdAY hdBY hsTY hsYA hsYB)))))
            (fun hdBA => (Classical.byCases (p := sAB)
              (fun hsAB => (let hdAY : ¬ dAY := fun hdAY => k70 hdAY hdBT hsAB
               (let hdBY : ¬ dBY := fun hdBY => k78 hdBT hdBY hsAB
                (let hsYA : ¬ sYA := fun hsYA => k83 hdBT hsYA hsAB
                 (let hsYB : ¬ sYB := fun hsYB => k84 hdBT hsYB hsAB
                  m13 hdYT hdYA hdYB hdAY hdBY hsTY hsYA hsYB)))))
              (fun hsAB => (Classical.byCases (p := sTA)
                (fun hsTA => (let hdAY : ¬ dAY := fun hdAY => k10 hdAY hsTA
                 (let hdBY : ¬ dBY := fun hdBY => k77 hdBT hdBY hsTA
                  (let hsYA : ¬ sYA := fun hsYA => k81 hdBT hsTA hsYA
                   (let hsYB : ¬ sYB := fun hsYB => k82 hdBT hsTA hsYB
                    m13 hdYT hdYA hdYB hdAY hdBY hsTY hsYA hsYB)))))
                (fun hsTA => (Classical.byCases (p := dAT)
                  (fun hdAT => (let hdAY : ¬ dAY := fun hdAY => k8 hdAT hdAY
                   (let hsYA : ¬ sYA := fun hsYA => k9 hdAT hsYA
                    (let hdBY : ¬ dBY := fun hdBY => k62 hdAT hdBT hdBY
                     (let hsYB : ¬ sYB := fun hsYB => k63 hdAT hdBT hsYB
                      m13 hdYT hdYA hdYB hdAY hdBY hsTY hsYA hsYB)))))
                  (fun hdAT => (Classical.byCases (p := dAB)
                    (fun hdAB => (let hdAY : ¬ dAY := fun hdAY => k68 hdAY hdAB hdBT
                     (let hdBY : ¬ dBY := fun hdBY => k72 hdAB hdBT hdBY
                      (let hsYA : ¬ sYA := fun hsYA => k73 hdAB hdBT hsYA
                       (let hsYB : ¬ sYB := fun hsYB => k74 hdAB hdBT hsYB
                        m13 hdYT hdYA hdYB hdAY hdBY hsTY hsYA hsYB)))))
                    (fun hdAB => (Classical.byCases (p := dTB)
                      (fun hdTB => (let hdBY : ¬ dBY := fun hdBY => k4 hdTB hdBY
                       (let hsYB : ¬ sYB := fun hsYB => k5 hdTB hsYB
                        m16 hdYT hdYB hdAT hdAB hdBY hdBA hsTY hsTA hsYB hsAB)))
                      (fun hdTB => (Classical.byCases (p := sYB)
                        (fun hsYB => (let hsTB : ¬ sTB := fun hsTB => k11 hsTB hsYB
                         m22 hdTB hdYT hdYA hdYB hdAT hdAB hdBA hsTY hsTA hsTB hsAB))
                        (fun hsYB => m21 hdTB hdYT hdYA hdYB hdAT hdAB hdBA hsTY hsTA hsYB hsAB)))))))))))))))))))
      (fun hdBT => (Classical.byCases (p := dYA)
        (fun hdYA => (let hdAT : ¬ dAT := fun hdAT => k6 hdYA hdAT
         (Classical.byCases (p := sTA)
           (fun hsTA => (let hdAY : ¬ dAY := fun hdAY => k10 hdAY hsTA
            (let hdYB : ¬ dYB := fun hdYB => k35 hdYA hdYB hsTA
             (let hdBY : ¬ dBY := fun hdBY => k42 hdYA hdBY hsTA
              (let hdBA : ¬ dBA := fun hdBA => k44 hdYA hdBA hsTA
               (let hsTB : ¬ sTB := fun hsTB => k46 hdYA hsTA hsTB
                (let hsYB : ¬ sYB := fun hsYB => k47 hdYA hsTA hsYB
                 (let hsAB : ¬ sAB := fun hsAB => k48 hdYA hsTA hsAB
                  m12 hdYT hdYB hdAT hdAY hdBT hdBY hdBA hsTY hsTB hsYB hsAB))))))))
           (fun hsTA => (Classical.byCases (p := dBA)
             (fun hdBA => (let hdTY : ¬ dTY := fun hdTY => k13 hdTY hdYA hdBA
              (let hdTA : ¬ dTA := fun hdTA => k18 hdTA hdYA hdBA
               (let hdTB : ¬ dTB := fun hdTB => k30 hdTB hdYA hdBA
                (let hsTB : ¬ sTB := fun hsTB => k45 hdYA hdBA hsTB
                 m10 hdTY hdTA hdTB hdYT hdAT hdBT hsTY hsTA hsTB)))))
             (fun hdBA => (Classical.byCases (p := sAB)
               (fun hsAB => (let hdTY : ¬ dTY := fun hdTY => k15 hdTY hdYA hsAB
                (let hdTA : ¬ dTA := fun hdTA => k20 hdTA hdYA hsAB
                 (let hdTB : ¬ dTB := fun hdTB => k31 hdTB hdYA hsAB
                  (let hsTB : ¬ sTB := fun hsTB => k49 hdYA hsTB hsAB
                   m10 hdTY hdTA hdTB hdYT hdAT hdBT hsTY hsTA hsTB)))))
               (fun hsAB => (Classical.byCases (p := dYB)
                 (fun hdYB => (let hdTY : ¬ dTY := fun hdTY => k2 hdTY hdYB
                  (let hdTB : ¬ dTB := fun hdTB => k3 hdTB hdYB
                   (let hsTB : ¬ sTB := fun hsTB => k7 hdYB hsTB
                    (let hdTA : ¬ dTA := fun hdTA => k16 hdTA hdYA hdYB
                     m10 hdTY hdTA hdTB hdYT hdAT hdBT hsTY hsTA hsTB)))))
                 (fun hdYB => (Classical.byCases (p := dBY)
                   (fun hdBY => (let hdTB : ¬ dTB := fun hdTB => k4 hdTB hdBY
                    (let hdTY : ¬ dTY := fun hdTY => k12 hdTY hdYA hdBY
                     (let hdTA : ¬ dTA := fun hdTA => k17 hdTA hdYA hdBY
                      (let hsTB : ¬ sTB := fun hsTB => k43 hdYA hdBY hsTB
                       m10 hdTY hdTA hdTB hdYT hdAT hdBT hsTY hsTA hsTB)))))
                   (fun hdBY => (Classical.byCases (p := sYB)
                     (fun hsYB => (let hdTB : ¬ dTB := fun hdTB => k5 hdTB hsYB
                      (let hsTB : ¬ sTB := fun hsTB => k11 hsTB hsYB
                       (let hdTY : ¬ dTY := fun hdTY => k14 hdTY hdYA hsYB
                        (let hdTA : ¬ dTA := fun hdTA => k19 hdTA hdYA hsYB
                         m10 hdTY hdTA hdTB hdYT hdAT hdBT hsTY hsTA hsTB)))))
                     (fun hsYB => m15 hdYT hdYB hdAT hdBT hdBY hdBA hsTY hsTA hsYB hsAB))))))))))))))
        (fun hdYA => (Classical.byCases (p := dBA)
          (fun hdBA => (Classical.byCases (p := sTA)
            (fun hsTA => (let hdAY : ¬ dAY := fun hdAY => k10 hdAY hsTA
             (let hdYB : ¬ dYB := fun hdYB => k58 hdYB hdBA hsTA
              (let hdBY : ¬ dBY := fun hdBY => k85 hdBY hdBA hsTA
               (let hsYA : ¬ sYA := fun hsYA => k89 hdBA hsTA hsYA
                (let hsYB : ¬ sYB := fun hsYB => k90 hdBA hsTA hsYB
                 m13 hdYT hdYA hdYB hdAY hdBY hsTY hsYA hsYB))))))
            (fun hsTA => (Classical.byCases (p := dAT)
              (fun hdAT => (let hdAY : ¬ dAY := fun hdAY => k8 hdAT hdAY
               (let hsYA : ¬ sYA := fun hsYA => k9 hdAT hsYA
                (let hdYB : ¬ dYB := fun hdYB => k51 hdYB hdAT hdBA
                 (let hdBY : ¬ dBY := fun hdBY => k64 hdAT hdBY hdBA
                  (let hsYB : ¬ sYB := fun hsYB => k67 hdAT hdBA hsYB
                   m13 hdYT hdYA hdYB hdAY hdBY hsTY hsYA hsYB))))))
              (fun hdAT => (Classical.byCases (p := sTB)
                (fun hsTB => (let hdYB : ¬ dYB := fun hdYB => k7 hdYB hsTB
                 (let hsYB : ¬ sYB := fun hsYB => k11 hsTB hsYB
                  (let hdAY : ¬ dAY := fun hdAY => k71 hdAY hdBA hsTB
                   (let hdBY : ¬ dBY := fun hdBY => k86 hdBY hdBA hsTB
                    (let hsYA : ¬ sYA := fun hsYA => k91 hdBA hsTB hsYA
                     m13 hdYT hdYA hdYB hdAY hdBY hsTY hsYA hsYB))))))
                (fun hsTB => (Classical.byCases (p := dTA)
                  (fun hdTA => (let hdYB : ¬ dYB := fun hdYB => k21 hdTA hdYB hdBA
                   (let hdBY : ¬ dBY := fun hdBY => k24 hdTA hdBY hdBA
                    (let hsYA : ¬ sYA := fun hsYA => k26 hdTA hdBA hsYA
                     (let hsYB : ¬ sYB := fun hsYB => k27 hdTA hdBA hsYB
                      m17 hdYT hdYA hdYB hdAT hdBT hdBY hsTY hsTA hsTB hsYA hsYB)))))
                  (fun hdTA => (Classical.byCases (p := dTB)
                    (fun hdTB => (let hdYB : ¬ dYB := fun hdYB => k3 hdTB hdYB
                     (let hdBY : ¬ dBY := fun hdBY => k4 hdTB hdBY
                      (let hsYB : ¬ sYB := fun hsYB => k5 hdTB hsYB
                       (let hsYA : ¬ sYA := fun hsYA => k32 hdTB hdBA hsYA
                        m17 hdYT hdYA hdYB hdAT hdBT hdBY hsTY hsTA hsTB hsYA hsYB)))))
                    (fun hdTB => (Classical.byCases (p := dYB)
                      (fun hdYB => (let hdTY : ¬ dTY := fun hdTY => k2 hdTY hdYB
                       m10 hdTY hdTA hdTB hdYT hdAT hdBT hsTY hsTA hsTB))
                      (fun hdYB => m8 hdTA hdTB hdYT hdYA hdYB hdAT hdBT hsTY hsTA hsTB)))))))))))))
          (fun hdBA => (Classical.byCases (p := dYB)
            (fun hdYB => (let hdTY : ¬ dTY := fun hdTY => k2 hdTY hdYB
             (let hdTB : ¬ dTB := fun hdTB => k3 hdTB hdYB
              (let hsTB : ¬ sTB := fun hsTB => k7 hdYB hsTB
               (Classical.byCases (p := sAB)
                 (fun hsAB => (let hdTA : ¬ dTA := fun hdTA => k23 hdTA hdYB hsAB
                  (let hsTA : ¬ sTA := fun hsTA => k60 hdYB hsTA hsAB
                   (Classical.byCases (p := dAT)
                     (fun hdAT => (let hdAY : ¬ dAY := fun hdAY => k8 hdAT hdAY
                      (let hsYA : ¬ sYA := fun hsYA => k9 hdAT hsYA
                       (let hdBY : ¬ dBY := fun hdBY => k66 hdAT hdBY hsAB
                        m4 hdTY hdTA hdTB hdYT hdYA hdAY hdBT hdBY hdBA hsTY hsTA hsTB hsYA))))
                     (fun hdAT => m10 hdTY hdTA hdTB hdYT hdAT hdBT hsTY hsTA hsTB)))))
                 (fun hsAB => (Classical.byCases (p := sYA)
                   (fun hsYA => (let hdAT : ¬ dAT := fun hdAT => k9 hdAT hsYA
                    (let hdTA : ¬ dTA := fun hdTA => k22 hdTA hdYB hsYA
                     (let hsTA : ¬ sTA := fun hsTA => k59 hdYB hsTA hsYA
                      m10 hdTY hdTA hdTB hdYT hdAT hdBT hsTY hsTA hsTB))))
                   (fun hsYA => (Classical.byCases (p := dAY)
                     (fun hdAY => (let hdAT : ¬ dAT := fun hdAT => k8 hdAT hdAY
                      (let hsTA : ¬ sTA := fun hsTA => k10 hdAY hsTA
                       m11 hdTY hdTB hdYT hdYA hdAT hdBT hdBA hsTY hsTA hsTB hsYA hsAB)))
                     (fun hdAY => (Classical.byCases (p := dAB)
                       (fun hdAB => (Classical.byCases (p := dBY)
                         (fun hdBY => (let hdAT : ¬ dAT := fun hdAT => k61 hdAT hdAB hdBY
                          (let hsTA : ¬ sTA := fun hsTA => k75 hdAB hdBY hsTA
                           m11 hdTY hdTB hdYT hdYA hdAT hdBT hdBA hsTY hsTA hsTB hsYA hsAB)))
                         (fun hdBY => m5 hdTY hdTB hdYT hdYA hdAY hdBT hdBY hdBA hsTY hsTB hsYA hsAB)))
                       (fun hdAB => m7 hdTY hdTB hdYT hdYA hdAY hdAB hdBT hdBA hsTY hsTB hsYA hsAB))))))))))))
            (fun hdYB => (Classical.byCases (p := sAB)
              (fun hsAB => (Classical.byCases (p := sTA)
                (fun hsTA => (let hdAY : ¬ dAY := fun hdAY => k10 hdAY hsTA
                 (let hdBY : ¬ dBY := fun hdBY => k88 hdBY hsTA hsAB
                  (let hsYA : ¬ sYA := fun hsYA => k93 hsTA hsYA hsAB
                   (let hsYB : ¬ sYB := fun hsYB => k94 hsTA hsYB hsAB
                    m13 hdYT hdYA hdYB hdAY hdBY hsTY hsYA hsYB)))))
                (fun hsTA => (Classical.byCases (p := sYA)
                  (fun hsYA => (let hdAT : ¬ dAT := fun hdAT => k9 hdAT hsYA
                   (let hdTA : ¬ dTA := fun hdTA => k28 hdTA hsYA hsAB
                    (let hdTB : ¬ dTB := fun hdTB => k33 hdTB hsYA hsAB
                     (let hsTB : ¬ sTB := fun hsTB => k95 hsTB hsYA hsAB
                      m8 hdTA hdTB hdYT hdYA hdYB hdAT hdBT hsTY hsTA hsTB)))))
                  (fun hsYA => (Classical.byCases (p := dBY)
                    (fun hdBY => (let hdTB : ¬ dTB := fun hdTB => k4 hdTB hdBY
                     (let hdTA : ¬ dTA := fun hdTA => k25 hdTA hdBY hsAB
                      (let hdAT : ¬ dAT := fun hdAT => k66 hdAT hdBY hsAB
                       (Classical.byCases (p := sTB)
                         (fun hsTB => (let hsYB : ¬ sYB := fun hsYB => k11 hsTB hsYB
                          m18 hdTA hdTB hdYT hdYA hdYB hdAT hdBT hdBA hsTY hsTA hsYA hsYB))
                         (fun hsTB => m8 hdTA hdTB hdYT hdYA hdYB hdAT hdBT hsTY hsTA hsTB))))))
                    (fun hdBY => (Classical.byCases (p := sYB)
                      (fun hsYB => (let hdTB : ¬ dTB := fun hdTB => k5 hdTB hsYB
                       (let hsTB : ¬ sTB := fun hsTB => k11 hsTB hsYB
                        (let hdTA : ¬ dTA := fun hdTA => k29 hdTA hsYB hsAB
                         (Classical.byCases (p := dAT)
                           (fun hdAT => (let hdAY : ¬ dAY := fun hdAY => k8 hdAT hdAY
                            m2 hdTA hdTB hdYT hdYA hdYB hdAY hdBT hdBY hdBA hsTY hsTA hsTB hsYA))
                           (fun hdAT => m8 hdTA hdTB hdYT hdYA hdYB hdAT hdBT hsTY hsTA hsTB))))))
                      (fun hsYB => (Classical.byCases (p := dAT)
                        (fun hdAT => (let hdAY : ¬ dAY := fun hdAY => k8 hdAT hdAY
                         m13 hdYT hdYA hdYB hdAY hdBY hsTY hsYA hsYB))
                        (fun hdAT => m14 hdYT hdYA hdYB hdAT hdBT hdBY hdBA hsTY hsTA hsYA hsYB)))))))))))
              (fun hsAB => (Classical.byCases (p := dAT)
                (fun hdAT => (let hdAY : ¬ dAY := fun hdAY => k8 hdAT hdAY
                 (let hsYA : ¬ sYA := fun hsYA => k9 hdAT hsYA
                  (Classical.byCases (p := dBY)
                    (fun hdBY => (let hdTB : ¬ dTB := fun hdTB => k4 hdTB hdBY
                     (let hdAB : ¬ dAB := fun hdAB => k61 hdAT hdAB hdBY
                      (let hsTB : ¬ sTB := fun hsTB => k65 hdAT hdBY hsTB
                       m6 hdTB hdYT hdYA hdYB hdAY hdAB hdBT hdBA hsTY hsTB hsYA hsAB))))
                    (fun hdBY => (Classical.byCases (p := dTB)
                      (fun hdTB => (let hsYB : ¬ sYB := fun hsYB => k5 hdTB hsYB
                       m13 hdYT hdYA hdYB hdAY hdBY hsTY hsYA hsYB))
                      (fun hdTB => (Classical.byCases (p := sTB)
                        (fun hsTB => (let hsYB : ¬ sYB := fun hsYB => k11 hsTB hsYB
                         m13 hdYT hdYA hdYB hdAY hdBY hsTY hsYA hsYB))
                        (fun hsTB => m3 hdTB hdYT hdYA hdYB hdAY hdBT hdBY hdBA hsTY hsTB hsYA hsAB)))))))))
                (fun hdAT => (Classical.byCases (p := sTA)
                  (fun hsTA => (let hdAY : ¬ dAY := fun hdAY => k10 hdAY hsTA
                   (Classical.byCases (p := sTB)
                     (fun hsTB => (let hsYB : ¬ sYB := fun hsYB => k11 hsTB hsYB
                      (let hdBY : ¬ dBY := fun hdBY => k87 hdBY hsTA hsTB
                       (let hsYA : ¬ sYA := fun hsYA => k92 hsTA hsTB hsYA
                        m13 hdYT hdYA hdYB hdAY hdBY hsTY hsYA hsYB))))
                     (fun hsTB => (Classical.byCases (p := dTB)
                       (fun hdTB => (let hdBY : ¬ dBY := fun hdBY => k4 hdTB hdBY
                        (let hsYB : ¬ sYB := fun hsYB => k5 hdTB hsYB
                         m12 hdYT hdYB hdAT hdAY hdBT hdBY hdBA hsTY hsTB hsYB hsAB)))
                       (fun hdTB => (Classical.byCases (p := dBY)
                         (fun hdBY => (let hdAB : ¬ dAB := fun hdAB => k75 hdAB hdBY hsTA
                          m1 hdTB hdYT hdYA hdYB hdAT hdAY hdAB hdBT hdBA hsTY hsTB hsAB))
                         (fun hdBY => m0 hdTB hdYT hdYA hdYB hdAT hdAY hdBT hdBY hdBA hsTY hsTB hsAB))))))))
                  (fun hsTA => (Classical.byCases (p := dTB)
                    (fun hdTB => (let hdBY : ¬ dBY := fun hdBY => k4 hdTB hdBY
                     (let hsYB : ¬ sYB := fun hsYB => k5 hdTB hsYB
                      m15 hdYT hdYB hdAT hdBT hdBY hdBA hsTY hsTA hsYB hsAB)))
                    (fun hdTB => (Classical.byCases (p := sTB)
                      (fun hsTB => (let hsYB : ¬ sYB := fun hsYB => k11 hsTB hsYB
                       m20 hdTB hdYT hdYA hdYB hdAT hdBT hdBA hsTY hsTA hsYB hsAB))
                      (fun hsTB => m9 hdTB hdYT hdYA hdYB hdAT hdBT hdBA hsTY hsTA hsTB hsAB))))))))))))))))))))

/- Particular colorings of T, Y, A, B. In each cut only the missing
paths and forks required by 'colored' are used. -/
section
variable {I : Type} [Fintype I] [DecidableEq I] {G : Graph I} {r : R → I}

theorem cut0 (hr : Function.Injective r)
    (hdYT : ¬ Directed G r 1 0) (hdAT : ¬ Directed G r 2 0) (hdAY : ¬ Directed G r 2 1)
    (hdBT : ¬ Directed G r 3 0) (hdBY : ¬ Directed G r 3 1) (hsTY : ¬ Shared G r 0 1) :
    DSep (under (bar G ((∅ : Finset R).image r)) (({0} : Finset R).image r))
      {r 0} {r 1} ((∅ : Finset R).image r) := by
  apply colored hr 0 1 ∅ {0} ∅ (quad 1 2 0 0) (by decide) (by decide) (by decide) (by decide)
  · simp [all4, BadD, quad]
    exact ⟨hdYT, ⟨hdAT, hdAY⟩, ⟨hdBT, hdBY⟩⟩
  · simp [all4, BadH, quad]
    exact ⟨hsTY, rev_shared hsTY⟩

theorem cut1 (hr : Function.Injective r)
    (hdTB : ¬ Directed G r 0 3) (hdYT : ¬ Directed G r 1 0) (hdYA : ¬ Directed G r 1 2)
    (hdYB : ¬ Directed G r 1 3) (hdBT : ¬ Directed G r 3 0) (hdBA : ¬ Directed G r 3 2)
    (hsTB : ¬ Shared G r 0 3) (hsAB : ¬ Shared G r 2 3) :
    DSep (under (bar G ((∅ : Finset R).image r)) ((∅ : Finset R).image r))
      {r 3} {r 0} (({2} : Finset R).image r) := by
  apply colored hr 3 0 ∅ ∅ {2} (quad 2 0 2 1) (by decide) (by decide) (by decide) (by decide)
  · simp [all4, BadD, quad]
    exact ⟨hdTB, ⟨hdYT, hdYA, hdYB⟩, ⟨hdBT, hdBA⟩⟩
  · simp [all4, BadH, quad]
    exact ⟨hsTB, hsAB, ⟨rev_shared hsTB, rev_shared hsAB⟩⟩

theorem cut2 (hr : Function.Injective r)
    (hdYT : ¬ Directed G r 1 0) (hdAT : ¬ Directed G r 2 0) (hdAY : ¬ Directed G r 2 1)
    (hdAB : ¬ Directed G r 2 3) (hdBT : ¬ Directed G r 3 0) (hsTY : ¬ Shared G r 0 1)
    (hsTB : ¬ Shared G r 0 3) :
    DSep (under (bar G ((∅ : Finset R).image r)) (({0} : Finset R).image r))
      {r 0} {r 1} ((∅ : Finset R).image r) := by
  apply colored hr 0 1 ∅ {0} ∅ (quad 1 2 0 2) (by decide) (by decide) (by decide) (by decide)
  · simp [all4, BadD, quad]
    exact ⟨hdYT, ⟨hdAT, hdAY, hdAB⟩, hdBT⟩
  · simp [all4, BadH, quad]
    exact ⟨⟨hsTY, hsTB⟩, rev_shared hsTY, rev_shared hsTB⟩

theorem cut3 (hr : Function.Injective r)
    (hdYT : ¬ Directed G r 1 0) (hdYA : ¬ Directed G r 1 2) (hdAY : ¬ Directed G r 2 1)
    (hdBT : ¬ Directed G r 3 0) (hdBY : ¬ Directed G r 3 1) (hdBA : ¬ Directed G r 3 2)
    (hsTY : ¬ Shared G r 0 1) (hsYA : ¬ Shared G r 1 2) :
    DSep (under (bar G ((∅ : Finset R).image r)) (({0} : Finset R).image r))
      {r 0} {r 1} ((∅ : Finset R).image r) := by
  apply colored hr 0 1 ∅ {0} ∅ (quad 1 2 1 0) (by decide) (by decide) (by decide) (by decide)
  · simp [all4, BadD, quad]
    exact ⟨⟨hdYT, hdYA⟩, hdAY, ⟨hdBT, hdBY, hdBA⟩⟩
  · simp [all4, BadH, quad]
    exact ⟨hsTY, ⟨rev_shared hsTY, hsYA⟩, rev_shared hsYA⟩

theorem cut4 (hr : Function.Injective r)
    (hdTA : ¬ Directed G r 0 2) (hdTB : ¬ Directed G r 0 3) (hdYT : ¬ Directed G r 1 0)
    (hdYA : ¬ Directed G r 1 2) (hdYB : ¬ Directed G r 1 3) (hdBT : ¬ Directed G r 3 0)
    (hsTA : ¬ Shared G r 0 2) (hsTB : ¬ Shared G r 0 3) :
    DSep (under (bar G ((∅ : Finset R).image r)) ((∅ : Finset R).image r))
      {r 3} {r 0} (({2} : Finset R).image r) := by
  apply colored hr 3 0 ∅ ∅ {2} (quad 2 0 1 1) (by decide) (by decide) (by decide) (by decide)
  · simp [all4, BadD, quad]
    exact ⟨⟨hdTA, hdTB⟩, ⟨hdYT, hdYA, hdYB⟩, hdBT⟩
  · simp [all4, BadH, quad]
    exact ⟨⟨hsTA, hsTB⟩, rev_shared hsTA, rev_shared hsTB⟩

theorem cut5 (hr : Function.Injective r)
    (hdTY : ¬ Directed G r 0 1) (hdTA : ¬ Directed G r 0 2) (hdTB : ¬ Directed G r 0 3)
    (hdYT : ¬ Directed G r 1 0) (hdBT : ¬ Directed G r 3 0) (hsTY : ¬ Shared G r 0 1)
    (hsTA : ¬ Shared G r 0 2) (hsTB : ¬ Shared G r 0 3) :
    DSep (under (bar G ((∅ : Finset R).image r)) ((∅ : Finset R).image r))
      {r 3} {r 0} (({2} : Finset R).image r) := by
  apply colored hr 3 0 ∅ ∅ {2} (quad 2 1 1 1) (by decide) (by decide) (by decide) (by decide)
  · simp [all4, BadD, quad]
    exact ⟨⟨hdTY, hdTA, hdTB⟩, hdYT, hdBT⟩
  · simp [all4, BadH, quad]
    exact ⟨⟨hsTY, hsTA, hsTB⟩, rev_shared hsTY, rev_shared hsTA, rev_shared hsTB⟩

theorem cut6 (hr : Function.Injective r)
    (hdTY : ¬ Directed G r 0 1) (hdTB : ¬ Directed G r 0 3) (hdYT : ¬ Directed G r 1 0)
    (hdYA : ¬ Directed G r 1 2) (hdBT : ¬ Directed G r 3 0) (hdBA : ¬ Directed G r 3 2)
    (hsTY : ¬ Shared G r 0 1) (hsTB : ¬ Shared G r 0 3) (hsYA : ¬ Shared G r 1 2)
    (hsAB : ¬ Shared G r 2 3) :
    DSep (under (bar G ((∅ : Finset R).image r)) ((∅ : Finset R).image r))
      {r 3} {r 0} (({2} : Finset R).image r) := by
  apply colored hr 3 0 ∅ ∅ {2} (quad 2 1 2 1) (by decide) (by decide) (by decide) (by decide)
  · simp [all4, BadD, quad]
    exact ⟨⟨hdTY, hdTB⟩, ⟨hdYT, hdYA⟩, ⟨hdBT, hdBA⟩⟩
  · simp [all4, BadH, quad]
    exact ⟨⟨hsTY, hsTB⟩, ⟨rev_shared hsTY, hsYA⟩, ⟨rev_shared hsYA, hsAB⟩, ⟨rev_shared hsTB, rev_shared hsAB⟩⟩

theorem cut7 (hr : Function.Injective r)
    (hdYT : ¬ Directed G r 1 0) (hdYA : ¬ Directed G r 1 2) (hdAY : ¬ Directed G r 2 1)
    (hdAB : ¬ Directed G r 2 3) (hdBT : ¬ Directed G r 3 0) (hdBA : ¬ Directed G r 3 2)
    (hsTY : ¬ Shared G r 0 1) (hsTB : ¬ Shared G r 0 3) (hsYA : ¬ Shared G r 1 2)
    (hsAB : ¬ Shared G r 2 3) :
    DSep (under (bar G ((∅ : Finset R).image r)) (({0} : Finset R).image r))
      {r 0} {r 1} ((∅ : Finset R).image r) := by
  apply colored hr 0 1 ∅ {0} ∅ (quad 1 2 1 2) (by decide) (by decide) (by decide) (by decide)
  · simp [all4, BadD, quad]
    exact ⟨⟨hdYT, hdYA⟩, ⟨hdAY, hdAB⟩, ⟨hdBT, hdBA⟩⟩
  · simp [all4, BadH, quad]
    exact ⟨⟨hsTY, hsTB⟩, ⟨rev_shared hsTY, hsYA⟩, ⟨rev_shared hsYA, hsAB⟩, ⟨rev_shared hsTB, rev_shared hsAB⟩⟩

theorem cut8 (hr : Function.Injective r)
    (hdYT : ¬ Directed G r 1 0) (hdAT : ¬ Directed G r 2 0) (hdBT : ¬ Directed G r 3 0)
    (hsTY : ¬ Shared G r 0 1) (hsTA : ¬ Shared G r 0 2) (hsTB : ¬ Shared G r 0 3) :
    DSep (under (bar G ((∅ : Finset R).image r)) (({0} : Finset R).image r))
      {r 0} {r 1} ((∅ : Finset R).image r) := by
  apply colored hr 0 1 ∅ {0} ∅ (quad 1 2 2 2) (by decide) (by decide) (by decide) (by decide)
  · simp [all4, BadD, quad]
    exact ⟨hdYT, hdAT, hdBT⟩
  · simp [all4, BadH, quad]
    exact ⟨⟨hsTY, hsTA, hsTB⟩, rev_shared hsTY, rev_shared hsTA, rev_shared hsTB⟩

theorem cut9 (hr : Function.Injective r)
    (hdYB : ¬ Directed G r 1 3) (hdBT : ¬ Directed G r 3 0) (hdBY : ¬ Directed G r 3 1)
    (hdBA : ¬ Directed G r 3 2) (hsTB : ¬ Shared G r 0 3) (hsYB : ¬ Shared G r 1 3)
    (hsAB : ¬ Shared G r 2 3) :
    DSep (under (bar G ((∅ : Finset R).image r)) ((∅ : Finset R).image r))
      {r 3} {r 1} (({0,2} : Finset R).image r) := by
  apply colored hr 3 1 ∅ ∅ {0,2} (quad 2 2 2 1) (by decide) (by decide) (by decide) (by decide)
  · simp [all4, BadD, quad]
    exact ⟨hdYB, ⟨hdBT, hdBY, hdBA⟩⟩
  · simp [all4, BadH, quad]
    exact ⟨hsTB, hsYB, hsAB, ⟨rev_shared hsTB, rev_shared hsYB, rev_shared hsAB⟩⟩

theorem cut10 (hr : Function.Injective r)
    (hdYT : ¬ Directed G r 1 0) (hdYA : ¬ Directed G r 1 2) (hdYB : ¬ Directed G r 1 3)
    (hdAY : ¬ Directed G r 2 1) (hdBY : ¬ Directed G r 3 1) (hsTY : ¬ Shared G r 0 1)
    (hsYA : ¬ Shared G r 1 2) (hsYB : ¬ Shared G r 1 3) :
    DSep (under (bar G ((∅ : Finset R).image r)) (({0} : Finset R).image r))
      {r 0} {r 1} ((∅ : Finset R).image r) := by
  apply colored hr 0 1 ∅ {0} ∅ (quad 1 2 1 1) (by decide) (by decide) (by decide) (by decide)
  · simp [all4, BadD, quad]
    exact ⟨⟨hdYT, hdYA, hdYB⟩, hdAY, hdBY⟩
  · simp [all4, BadH, quad]
    exact ⟨hsTY, ⟨rev_shared hsTY, hsYA, hsYB⟩, rev_shared hsYA, rev_shared hsYB⟩

theorem cut11 (hr : Function.Injective r)
    (hdYT : ¬ Directed G r 1 0) (hdYA : ¬ Directed G r 1 2) (hdYB : ¬ Directed G r 1 3)
    (hdBY : ¬ Directed G r 3 1) (hsTY : ¬ Shared G r 0 1) (hsYA : ¬ Shared G r 1 2)
    (hsYB : ¬ Shared G r 1 3) :
    DSep (under (bar G ((∅ : Finset R).image r)) ((∅ : Finset R).image r))
      {r 3} {r 1} (({0,2} : Finset R).image r) := by
  apply colored hr 3 1 ∅ ∅ {0,2} (quad 1 2 1 1) (by decide) (by decide) (by decide) (by decide)
  · simp [all4, BadD, quad]
    exact ⟨⟨hdYT, hdYA, hdYB⟩, hdBY⟩
  · simp [all4, BadH, quad]
    exact ⟨hsTY, ⟨rev_shared hsTY, hsYA, hsYB⟩, rev_shared hsYA, rev_shared hsYB⟩

theorem cut12 (hr : Function.Injective r)
    (hdYT : ¬ Directed G r 1 0) (hdAT : ¬ Directed G r 2 0) (hdBT : ¬ Directed G r 3 0)
    (hdBY : ¬ Directed G r 3 1) (hdBA : ¬ Directed G r 3 2) (hsTY : ¬ Shared G r 0 1)
    (hsTA : ¬ Shared G r 0 2) :
    DSep (under (bar G ((∅ : Finset R).image r)) (({0} : Finset R).image r))
      {r 0} {r 1} ((∅ : Finset R).image r) := by
  apply colored hr 0 1 ∅ {0} ∅ (quad 1 2 2 0) (by decide) (by decide) (by decide) (by decide)
  · simp [all4, BadD, quad]
    exact ⟨hdYT, hdAT, ⟨hdBT, hdBY, hdBA⟩⟩
  · simp [all4, BadH, quad]
    exact ⟨⟨hsTY, hsTA⟩, rev_shared hsTY, rev_shared hsTA⟩

theorem cut13 (hr : Function.Injective r)
    (hdYT : ¬ Directed G r 1 0) (hdYB : ¬ Directed G r 1 3) (hdBY : ¬ Directed G r 3 1)
    (hdBA : ¬ Directed G r 3 2) (hsTY : ¬ Shared G r 0 1) (hsTA : ¬ Shared G r 0 2)
    (hsYB : ¬ Shared G r 1 3) (hsAB : ¬ Shared G r 2 3) :
    DSep (under (bar G ((∅ : Finset R).image r)) ((∅ : Finset R).image r))
      {r 3} {r 1} (({0,2} : Finset R).image r) := by
  apply colored hr 3 1 ∅ ∅ {0,2} (quad 1 2 2 1) (by decide) (by decide) (by decide) (by decide)
  · simp [all4, BadD, quad]
    exact ⟨⟨hdYT, hdYB⟩, ⟨hdBY, hdBA⟩⟩
  · simp [all4, BadH, quad]
    exact ⟨⟨hsTY, hsTA⟩, ⟨rev_shared hsTY, hsYB⟩, ⟨rev_shared hsTA, hsAB⟩, ⟨rev_shared hsYB, rev_shared hsAB⟩⟩

theorem cut14 (hr : Function.Injective r)
    (hdYT : ¬ Directed G r 1 0) (hdYB : ¬ Directed G r 1 3) (hdAT : ¬ Directed G r 2 0)
    (hdAB : ¬ Directed G r 2 3) (hdBY : ¬ Directed G r 3 1) (hdBA : ¬ Directed G r 3 2)
    (hsTY : ¬ Shared G r 0 1) (hsTA : ¬ Shared G r 0 2) (hsYB : ¬ Shared G r 1 3)
    (hsAB : ¬ Shared G r 2 3) :
    DSep (under (bar G ((∅ : Finset R).image r)) (({0} : Finset R).image r))
      {r 0} {r 1} ((∅ : Finset R).image r) := by
  apply colored hr 0 1 ∅ {0} ∅ (quad 1 2 2 1) (by decide) (by decide) (by decide) (by decide)
  · simp [all4, BadD, quad]
    exact ⟨⟨hdYT, hdYB⟩, ⟨hdAT, hdAB⟩, ⟨hdBY, hdBA⟩⟩
  · simp [all4, BadH, quad]
    exact ⟨⟨hsTY, hsTA⟩, ⟨rev_shared hsTY, hsYB⟩, ⟨rev_shared hsTA, hsAB⟩, ⟨rev_shared hsYB, rev_shared hsAB⟩⟩

theorem cut15 (hr : Function.Injective r)
    (hdYT : ¬ Directed G r 1 0) (hdYA : ¬ Directed G r 1 2) (hdYB : ¬ Directed G r 1 3)
    (hsTY : ¬ Shared G r 0 1) (hsYA : ¬ Shared G r 1 2) (hsYB : ¬ Shared G r 1 3) :
    DSep (under (bar G ((∅ : Finset R).image r)) (({0} : Finset R).image r))
      {r 0} {r 1} (({2,3} : Finset R).image r) := by
  apply colored hr 0 1 ∅ {0} {2,3} (quad 1 2 1 1) (by decide) (by decide) (by decide) (by decide)
  · simp [all4, BadD, quad]
    exact ⟨hdYT, hdYA, hdYB⟩
  · simp [all4, BadH, quad]
    exact ⟨hsTY, ⟨rev_shared hsTY, hsYA, hsYB⟩, rev_shared hsYA, rev_shared hsYB⟩

theorem cut16 (hr : Function.Injective r)
    (hdTB : ¬ Directed G r 0 3) (hdYB : ¬ Directed G r 1 3) :
    DSep (under (bar G (({2,0} : Finset R).image r)) ((∅ : Finset R).image r))
      {r 0} {r 3} ((∅ : Finset R).image r) := by
  apply colored hr 0 3 {2,0} ∅ ∅ (quad 1 0 2 2) (by decide) (by decide) (by decide) (by decide)
  · simp [all4, BadD, quad]
    exact ⟨hdTB, hdYB⟩
  · simp [all4, BadH, quad]

theorem cut17 (hr : Function.Injective r)
    (hdTA : ¬ Directed G r 0 2) (hdYT : ¬ Directed G r 1 0) (hdYA : ¬ Directed G r 1 2)
    (hdAT : ¬ Directed G r 2 0) (hdBT : ¬ Directed G r 3 0) (hdBA : ¬ Directed G r 3 2)
    (hsTA : ¬ Shared G r 0 2) :
    DSep (under (bar G ((∅ : Finset R).image r)) ((∅ : Finset R).image r))
      {r 0} {r 2} ((∅ : Finset R).image r) := by
  apply colored hr 0 2 ∅ ∅ ∅ (quad 1 0 2 0) (by decide) (by decide) (by decide) (by decide)
  · simp [all4, BadD, quad]
    exact ⟨hdTA, ⟨hdYT, hdYA⟩, hdAT, ⟨hdBT, hdBA⟩⟩
  · simp [all4, BadH, quad]
    exact ⟨hsTA, rev_shared hsTA⟩

theorem cut18 (hr : Function.Injective r)
    (hdYT : ¬ Directed G r 1 0) (hdYA : ¬ Directed G r 1 2) (hsTY : ¬ Shared G r 0 1)
    (hsTB : ¬ Shared G r 0 3) (hsYA : ¬ Shared G r 1 2) (hsAB : ¬ Shared G r 2 3) :
    DSep (under (bar G ((∅ : Finset R).image r)) (({0} : Finset R).image r))
      {r 0} {r 1} (({2,3} : Finset R).image r) := by
  apply colored hr 0 1 ∅ {0} {2,3} (quad 1 2 1 2) (by decide) (by decide) (by decide) (by decide)
  · simp [all4, BadD, quad]
    exact ⟨hdYT, hdYA⟩
  · simp [all4, BadH, quad]
    exact ⟨⟨hsTY, hsTB⟩, ⟨rev_shared hsTY, hsYA⟩, ⟨rev_shared hsYA, hsAB⟩, ⟨rev_shared hsTB, rev_shared hsAB⟩⟩

theorem cut19 (hr : Function.Injective r)
    (hdTY : ¬ Directed G r 0 1) (hdTB : ¬ Directed G r 0 3) :
    DSep (under (bar G (({2,0} : Finset R).image r)) ((∅ : Finset R).image r))
      {r 0} {r 3} ((∅ : Finset R).image r) := by
  apply colored hr 0 3 {2,0} ∅ ∅ (quad 1 2 2 2) (by decide) (by decide) (by decide) (by decide)
  · simp [all4, BadD, quad]
    exact ⟨hdTY, hdTB⟩
  · simp [all4, BadH, quad]

theorem cut20 (hr : Function.Injective r)
    (hdYA : ¬ Directed G r 1 2) (hdAT : ¬ Directed G r 2 0) (hdAY : ¬ Directed G r 2 1)
    (hdAB : ¬ Directed G r 2 3) (hdBA : ¬ Directed G r 3 2) (hsTA : ¬ Shared G r 0 2)
    (hsYA : ¬ Shared G r 1 2) (hsAB : ¬ Shared G r 2 3) :
    DSep (under (bar G ((∅ : Finset R).image r)) (({0} : Finset R).image r))
      {r 0} {r 2} ((∅ : Finset R).image r) := by
  apply colored hr 0 2 ∅ {0} ∅ (quad 1 1 2 1) (by decide) (by decide) (by decide) (by decide)
  · simp [all4, BadD, quad]
    exact ⟨hdYA, ⟨hdAT, hdAY, hdAB⟩, hdBA⟩
  · simp [all4, BadH, quad]
    exact ⟨hsTA, hsYA, ⟨rev_shared hsTA, rev_shared hsYA, hsAB⟩, rev_shared hsAB⟩

theorem cut21 (hr : Function.Injective r)
    (hdYA : ¬ Directed G r 1 2) (hdBA : ¬ Directed G r 3 2) (hsTA : ¬ Shared G r 0 2)
    (hsYA : ¬ Shared G r 1 2) (hsAB : ¬ Shared G r 2 3) :
    DSep (under (bar G ((∅ : Finset R).image r)) (({2} : Finset R).image r))
      {r 2} {r 3} (({0} : Finset R).image r) := by
  apply colored hr 2 3 ∅ {2} {0} (quad 2 2 1 2) (by decide) (by decide) (by decide) (by decide)
  · simp [all4, BadD, quad]
    exact ⟨hdYA, hdBA⟩
  · simp [all4, BadH, quad]
    exact ⟨hsTA, hsYA, ⟨rev_shared hsTA, rev_shared hsYA, hsAB⟩, rev_shared hsAB⟩

theorem cut22 (hr : Function.Injective r)
    (hdYT : ¬ Directed G r 1 0) (hdYB : ¬ Directed G r 1 3) (hsTY : ¬ Shared G r 0 1)
    (hsTA : ¬ Shared G r 0 2) (hsYB : ¬ Shared G r 1 3) (hsAB : ¬ Shared G r 2 3) :
    DSep (under (bar G ((∅ : Finset R).image r)) (({0} : Finset R).image r))
      {r 0} {r 1} (({2,3} : Finset R).image r) := by
  apply colored hr 0 1 ∅ {0} {2,3} (quad 1 2 2 1) (by decide) (by decide) (by decide) (by decide)
  · simp [all4, BadD, quad]
    exact ⟨hdYT, hdYB⟩
  · simp [all4, BadH, quad]
    exact ⟨⟨hsTY, hsTA⟩, ⟨rev_shared hsTY, hsYB⟩, ⟨rev_shared hsTA, hsAB⟩, ⟨rev_shared hsYB, rev_shared hsAB⟩⟩

theorem cut23 (hr : Function.Injective r)
    (hdYT : ¬ Directed G r 1 0) (hdYA : ¬ Directed G r 1 2) (hdAT : ¬ Directed G r 2 0)
    (hdBT : ¬ Directed G r 3 0) (hdBA : ¬ Directed G r 3 2) (hsTA : ¬ Shared G r 0 2) :
    DSep (under (bar G ((∅ : Finset R).image r)) (({0} : Finset R).image r))
      {r 0} {r 2} ((∅ : Finset R).image r) := by
  apply colored hr 0 2 ∅ {0} ∅ (quad 1 0 2 0) (by decide) (by decide) (by decide) (by decide)
  · simp [all4, BadD, quad]
    exact ⟨⟨hdYT, hdYA⟩, hdAT, ⟨hdBT, hdBA⟩⟩
  · simp [all4, BadH, quad]
    exact ⟨hsTA, rev_shared hsTA⟩

theorem cut24 (hr : Function.Injective r)
    (hdYT : ¬ Directed G r 1 0) (hdYA : ¬ Directed G r 1 2) (hdYB : ¬ Directed G r 1 3)
    (hdBA : ¬ Directed G r 3 2) (hsTA : ¬ Shared G r 0 2) (hsAB : ¬ Shared G r 2 3) :
    DSep (under (bar G ((∅ : Finset R).image r)) (({2} : Finset R).image r))
      {r 2} {r 3} (({0} : Finset R).image r) := by
  apply colored hr 2 3 ∅ {2} {0} (quad 2 0 1 2) (by decide) (by decide) (by decide) (by decide)
  · simp [all4, BadD, quad]
    exact ⟨⟨hdYT, hdYA, hdYB⟩, hdBA⟩
  · simp [all4, BadH, quad]
    exact ⟨hsTA, ⟨rev_shared hsTA, hsAB⟩, rev_shared hsAB⟩

theorem cut25 (hr : Function.Injective r)
    (hdYT : ¬ Directed G r 1 0) (hdYA : ¬ Directed G r 1 2) (hdYB : ¬ Directed G r 1 3)
    (hdAT : ¬ Directed G r 2 0) (hdAB : ¬ Directed G r 2 3) (hdBA : ¬ Directed G r 3 2)
    (hsTA : ¬ Shared G r 0 2) (hsAB : ¬ Shared G r 2 3) :
    DSep (under (bar G ((∅ : Finset R).image r)) (({0} : Finset R).image r))
      {r 0} {r 2} ((∅ : Finset R).image r) := by
  apply colored hr 0 2 ∅ {0} ∅ (quad 1 0 2 1) (by decide) (by decide) (by decide) (by decide)
  · simp [all4, BadD, quad]
    exact ⟨⟨hdYT, hdYA, hdYB⟩, ⟨hdAT, hdAB⟩, hdBA⟩
  · simp [all4, BadH, quad]
    exact ⟨hsTA, ⟨rev_shared hsTA, hsAB⟩, rev_shared hsAB⟩

theorem cut26 (hr : Function.Injective r)
    (hdYT : ¬ Directed G r 1 0) (hsTY : ¬ Shared G r 0 1) (hsTA : ¬ Shared G r 0 2)
    (hsTB : ¬ Shared G r 0 3) :
    DSep (under (bar G ((∅ : Finset R).image r)) (({0} : Finset R).image r))
      {r 0} {r 1} (({2,3} : Finset R).image r) := by
  apply colored hr 0 1 ∅ {0} {2,3} (quad 1 2 2 2) (by decide) (by decide) (by decide) (by decide)
  · simp [all4, BadD, quad]
    exact hdYT
  · simp [all4, BadH, quad]
    exact ⟨⟨hsTY, hsTA, hsTB⟩, rev_shared hsTY, rev_shared hsTA, rev_shared hsTB⟩
end

theorem three {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n} (acy : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    {a b c : Wire} (ha : Fits G r a) (hb : Fits G r b) (hc : Fits G r c)
    (hf : fails (tri a b c) = true) : False :=
  forbid acy hr hv _ (by
    intro k
    rcases (by decide : ∀ j : J, j = 0 ∨ j = 1 ∨ j = 2) k with rfl|rfl|rfl
    · exact ha
    · exact hb
    · exact hc) hf

theorem necessary : Formula.Necessary F C := by
  intro n G acy r hr hv
  by_contra hn
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, insert_empty_eq,
    bar_empty, under_empty] at hn
  apply cover
    (Directed G r 0 1) (Directed G r 0 2) (Directed G r 0 3)
    (Directed G r 1 0) (Directed G r 1 2) (Directed G r 1 3)
    (Directed G r 2 0) (Directed G r 2 1) (Directed G r 2 3)
    (Directed G r 3 0) (Directed G r 3 1) (Directed G r 3 2)
    (Shared G r 0 1) (Shared G r 0 2) (Shared G r 0 3)
    (Shared G r 1 2) (Shared G r 1 3) (Shared G r 2 3)
  -- Each witness has its exact discrepancy checked by the kernel.
  · intro hdYT
    exact three acy hr hv (fits_arrow hdYT) fits_idle fits_idle (by decide +kernel)
  · intro hsTY
    exact three acy hr hv (fits_fork hsTY) fits_idle fits_idle (by decide +kernel)
  · intro hdTY hdYB
    exact three acy hr hv (fits_arrow hdTY) (fits_arrow hdYB) fits_idle (by decide +kernel)
  · intro hdTB hdYB
    exact three acy hr hv (fits_arrow hdTB) (fits_arrow hdYB) fits_idle (by decide +kernel)
  · intro hdTB hdBY
    exact three acy hr hv (fits_arrow hdTB) (fits_arrow hdBY) fits_idle (by decide +kernel)
  · intro hdTB hsYB
    exact three acy hr hv (fits_arrow hdTB) (fits_fork hsYB) fits_idle (by decide +kernel)
  · intro hdYA hdAT
    exact three acy hr hv (fits_arrow hdYA) (fits_arrow hdAT) fits_idle (by decide +kernel)
  · intro hdYB hsTB
    exact three acy hr hv (fits_arrow hdYB) (fits_fork hsTB) fits_idle (by decide +kernel)
  · intro hdAT hdAY
    exact three acy hr hv (fits_arrow hdAT) (fits_arrow hdAY) fits_idle (by decide +kernel)
  · intro hdAT hsYA
    exact three acy hr hv (fits_arrow hdAT) (fits_fork hsYA) fits_idle (by decide +kernel)
  · intro hdAY hsTA
    exact three acy hr hv (fits_arrow hdAY) (fits_fork hsTA) fits_idle (by decide +kernel)
  · intro hsTB hsYB
    exact three acy hr hv (fits_fork hsTB) (fits_fork hsYB) fits_idle (by decide +kernel)
  · intro hdTY hdYA hdBY
    exact three acy hr hv (fits_arrow hdTY) (fits_arrow hdYA) (fits_arrow hdBY) (by decide +kernel)
  · intro hdTY hdYA hdBA
    exact three acy hr hv (fits_arrow hdTY) (fits_arrow hdYA) (fits_arrow hdBA) (by decide +kernel)
  · intro hdTY hdYA hsYB
    exact three acy hr hv (fits_arrow hdTY) (fits_arrow hdYA) (fits_fork hsYB) (by decide +kernel)
  · intro hdTY hdYA hsAB
    exact three acy hr hv (fits_arrow hdTY) (fits_arrow hdYA) (fits_fork hsAB) (by decide +kernel)
  · intro hdTA hdYA hdYB
    exact three acy hr hv (fits_arrow hdTA) (fits_arrow hdYA) (fits_arrow hdYB) (by decide +kernel)
  · intro hdTA hdYA hdBY
    exact three acy hr hv (fits_arrow hdTA) (fits_arrow hdYA) (fits_arrow hdBY) (by decide +kernel)
  · intro hdTA hdYA hdBA
    exact three acy hr hv (fits_arrow hdTA) (fits_arrow hdYA) (fits_arrow hdBA) (by decide +kernel)
  · intro hdTA hdYA hsYB
    exact three acy hr hv (fits_arrow hdTA) (fits_arrow hdYA) (fits_fork hsYB) (by decide +kernel)
  · intro hdTA hdYA hsAB
    exact three acy hr hv (fits_arrow hdTA) (fits_arrow hdYA) (fits_fork hsAB) (by decide +kernel)
  · intro hdTA hdYB hdBA
    exact three acy hr hv (fits_arrow hdTA) (fits_arrow hdYB) (fits_arrow hdBA) (by decide +kernel)
  · intro hdTA hdYB hsYA
    exact three acy hr hv (fits_arrow hdTA) (fits_arrow hdYB) (fits_fork hsYA) (by decide +kernel)
  · intro hdTA hdYB hsAB
    exact three acy hr hv (fits_arrow hdTA) (fits_arrow hdYB) (fits_fork hsAB) (by decide +kernel)
  · intro hdTA hdBY hdBA
    exact three acy hr hv (fits_arrow hdTA) (fits_arrow hdBY) (fits_arrow hdBA) (by decide +kernel)
  · intro hdTA hdBY hsAB
    exact three acy hr hv (fits_arrow hdTA) (fits_arrow hdBY) (fits_fork hsAB) (by decide +kernel)
  · intro hdTA hdBA hsYA
    exact three acy hr hv (fits_arrow hdTA) (fits_arrow hdBA) (fits_fork hsYA) (by decide +kernel)
  · intro hdTA hdBA hsYB
    exact three acy hr hv (fits_arrow hdTA) (fits_arrow hdBA) (fits_fork hsYB) (by decide +kernel)
  · intro hdTA hsYA hsAB
    exact three acy hr hv (fits_arrow hdTA) (fits_fork hsYA) (fits_fork hsAB) (by decide +kernel)
  · intro hdTA hsYB hsAB
    exact three acy hr hv (fits_arrow hdTA) (fits_fork hsYB) (fits_fork hsAB) (by decide +kernel)
  · intro hdTB hdYA hdBA
    exact three acy hr hv (fits_arrow hdTB) (fits_arrow hdYA) (fits_arrow hdBA) (by decide +kernel)
  · intro hdTB hdYA hsAB
    exact three acy hr hv (fits_arrow hdTB) (fits_arrow hdYA) (fits_fork hsAB) (by decide +kernel)
  · intro hdTB hdBA hsYA
    exact three acy hr hv (fits_arrow hdTB) (fits_arrow hdBA) (fits_fork hsYA) (by decide +kernel)
  · intro hdTB hsYA hsAB
    exact three acy hr hv (fits_arrow hdTB) (fits_fork hsYA) (fits_fork hsAB) (by decide +kernel)
  · intro hdYA hdYB hdBT
    exact three acy hr hv (fits_arrow hdYA) (fits_arrow hdYB) (fits_arrow hdBT) (by decide +kernel)
  · intro hdYA hdYB hsTA
    exact three acy hr hv (fits_arrow hdYA) (fits_arrow hdYB) (fits_fork hsTA) (by decide +kernel)
  · intro hdYA hdAB hdBT
    exact three acy hr hv (fits_arrow hdYA) (fits_arrow hdAB) (fits_arrow hdBT) (by decide +kernel)
  · intro hdYA hdBT hdBY
    exact three acy hr hv (fits_arrow hdYA) (fits_arrow hdBT) (fits_arrow hdBY) (by decide +kernel)
  · intro hdYA hdBT hdBA
    exact three acy hr hv (fits_arrow hdYA) (fits_arrow hdBT) (fits_arrow hdBA) (by decide +kernel)
  · intro hdYA hdBT hsTA
    exact three acy hr hv (fits_arrow hdYA) (fits_arrow hdBT) (fits_fork hsTA) (by decide +kernel)
  · intro hdYA hdBT hsYB
    exact three acy hr hv (fits_arrow hdYA) (fits_arrow hdBT) (fits_fork hsYB) (by decide +kernel)
  · intro hdYA hdBT hsAB
    exact three acy hr hv (fits_arrow hdYA) (fits_arrow hdBT) (fits_fork hsAB) (by decide +kernel)
  · intro hdYA hdBY hsTA
    exact three acy hr hv (fits_arrow hdYA) (fits_arrow hdBY) (fits_fork hsTA) (by decide +kernel)
  · intro hdYA hdBY hsTB
    exact three acy hr hv (fits_arrow hdYA) (fits_arrow hdBY) (fits_fork hsTB) (by decide +kernel)
  · intro hdYA hdBA hsTA
    exact three acy hr hv (fits_arrow hdYA) (fits_arrow hdBA) (fits_fork hsTA) (by decide +kernel)
  · intro hdYA hdBA hsTB
    exact three acy hr hv (fits_arrow hdYA) (fits_arrow hdBA) (fits_fork hsTB) (by decide +kernel)
  · intro hdYA hsTA hsTB
    exact three acy hr hv (fits_arrow hdYA) (fits_fork hsTA) (fits_fork hsTB) (by decide +kernel)
  · intro hdYA hsTA hsYB
    exact three acy hr hv (fits_arrow hdYA) (fits_fork hsTA) (fits_fork hsYB) (by decide +kernel)
  · intro hdYA hsTA hsAB
    exact three acy hr hv (fits_arrow hdYA) (fits_fork hsTA) (fits_fork hsAB) (by decide +kernel)
  · intro hdYA hsTB hsAB
    exact three acy hr hv (fits_arrow hdYA) (fits_fork hsTB) (fits_fork hsAB) (by decide +kernel)
  · intro hdYB hdAT hdBT
    exact three acy hr hv (fits_arrow hdYB) (fits_arrow hdAT) (fits_arrow hdBT) (by decide +kernel)
  · intro hdYB hdAT hdBA
    exact three acy hr hv (fits_arrow hdYB) (fits_arrow hdAT) (fits_arrow hdBA) (by decide +kernel)
  · intro hdYB hdAY hdBT
    exact three acy hr hv (fits_arrow hdYB) (fits_arrow hdAY) (fits_arrow hdBT) (by decide +kernel)
  · intro hdYB hdAB hdBT
    exact three acy hr hv (fits_arrow hdYB) (fits_arrow hdAB) (fits_arrow hdBT) (by decide +kernel)
  · intro hdYB hdBT hdBA
    exact three acy hr hv (fits_arrow hdYB) (fits_arrow hdBT) (fits_arrow hdBA) (by decide +kernel)
  · intro hdYB hdBT hsTA
    exact three acy hr hv (fits_arrow hdYB) (fits_arrow hdBT) (fits_fork hsTA) (by decide +kernel)
  · intro hdYB hdBT hsYA
    exact three acy hr hv (fits_arrow hdYB) (fits_arrow hdBT) (fits_fork hsYA) (by decide +kernel)
  · intro hdYB hdBT hsAB
    exact three acy hr hv (fits_arrow hdYB) (fits_arrow hdBT) (fits_fork hsAB) (by decide +kernel)
  · intro hdYB hdBA hsTA
    exact three acy hr hv (fits_arrow hdYB) (fits_arrow hdBA) (fits_fork hsTA) (by decide +kernel)
  · intro hdYB hsTA hsYA
    exact three acy hr hv (fits_arrow hdYB) (fits_fork hsTA) (fits_fork hsYA) (by decide +kernel)
  · intro hdYB hsTA hsAB
    exact three acy hr hv (fits_arrow hdYB) (fits_fork hsTA) (fits_fork hsAB) (by decide +kernel)
  · intro hdAT hdAB hdBY
    exact three acy hr hv (fits_arrow hdAT) (fits_arrow hdAB) (fits_arrow hdBY) (by decide +kernel)
  · intro hdAT hdBT hdBY
    exact three acy hr hv (fits_arrow hdAT) (fits_arrow hdBT) (fits_arrow hdBY) (by decide +kernel)
  · intro hdAT hdBT hsYB
    exact three acy hr hv (fits_arrow hdAT) (fits_arrow hdBT) (fits_fork hsYB) (by decide +kernel)
  · intro hdAT hdBY hdBA
    exact three acy hr hv (fits_arrow hdAT) (fits_arrow hdBY) (fits_arrow hdBA) (by decide +kernel)
  · intro hdAT hdBY hsTB
    exact three acy hr hv (fits_arrow hdAT) (fits_arrow hdBY) (fits_fork hsTB) (by decide +kernel)
  · intro hdAT hdBY hsAB
    exact three acy hr hv (fits_arrow hdAT) (fits_arrow hdBY) (fits_fork hsAB) (by decide +kernel)
  · intro hdAT hdBA hsYB
    exact three acy hr hv (fits_arrow hdAT) (fits_arrow hdBA) (fits_fork hsYB) (by decide +kernel)
  · intro hdAY hdAB hdBT
    exact three acy hr hv (fits_arrow hdAY) (fits_arrow hdAB) (fits_arrow hdBT) (by decide +kernel)
  · intro hdAY hdBT hdBA
    exact three acy hr hv (fits_arrow hdAY) (fits_arrow hdBT) (fits_arrow hdBA) (by decide +kernel)
  · intro hdAY hdBT hsAB
    exact three acy hr hv (fits_arrow hdAY) (fits_arrow hdBT) (fits_fork hsAB) (by decide +kernel)
  · intro hdAY hdBA hsTB
    exact three acy hr hv (fits_arrow hdAY) (fits_arrow hdBA) (fits_fork hsTB) (by decide +kernel)
  · intro hdAB hdBT hdBY
    exact three acy hr hv (fits_arrow hdAB) (fits_arrow hdBT) (fits_arrow hdBY) (by decide +kernel)
  · intro hdAB hdBT hsYA
    exact three acy hr hv (fits_arrow hdAB) (fits_arrow hdBT) (fits_fork hsYA) (by decide +kernel)
  · intro hdAB hdBT hsYB
    exact three acy hr hv (fits_arrow hdAB) (fits_arrow hdBT) (fits_fork hsYB) (by decide +kernel)
  · intro hdAB hdBY hsTA
    exact three acy hr hv (fits_arrow hdAB) (fits_arrow hdBY) (fits_fork hsTA) (by decide +kernel)
  · intro hdBT hdBY hdBA
    exact three acy hr hv (fits_arrow hdBT) (fits_arrow hdBY) (fits_arrow hdBA) (by decide +kernel)
  · intro hdBT hdBY hsTA
    exact three acy hr hv (fits_arrow hdBT) (fits_arrow hdBY) (fits_fork hsTA) (by decide +kernel)
  · intro hdBT hdBY hsAB
    exact three acy hr hv (fits_arrow hdBT) (fits_arrow hdBY) (fits_fork hsAB) (by decide +kernel)
  · intro hdBT hdBA hsYA
    exact three acy hr hv (fits_arrow hdBT) (fits_arrow hdBA) (fits_fork hsYA) (by decide +kernel)
  · intro hdBT hdBA hsYB
    exact three acy hr hv (fits_arrow hdBT) (fits_arrow hdBA) (fits_fork hsYB) (by decide +kernel)
  · intro hdBT hsTA hsYA
    exact three acy hr hv (fits_arrow hdBT) (fits_fork hsTA) (fits_fork hsYA) (by decide +kernel)
  · intro hdBT hsTA hsYB
    exact three acy hr hv (fits_arrow hdBT) (fits_fork hsTA) (fits_fork hsYB) (by decide +kernel)
  · intro hdBT hsYA hsAB
    exact three acy hr hv (fits_arrow hdBT) (fits_fork hsYA) (fits_fork hsAB) (by decide +kernel)
  · intro hdBT hsYB hsAB
    exact three acy hr hv (fits_arrow hdBT) (fits_fork hsYB) (fits_fork hsAB) (by decide +kernel)
  · intro hdBY hdBA hsTA
    exact three acy hr hv (fits_arrow hdBY) (fits_arrow hdBA) (fits_fork hsTA) (by decide +kernel)
  · intro hdBY hdBA hsTB
    exact three acy hr hv (fits_arrow hdBY) (fits_arrow hdBA) (fits_fork hsTB) (by decide +kernel)
  · intro hdBY hsTA hsTB
    exact three acy hr hv (fits_arrow hdBY) (fits_fork hsTA) (fits_fork hsTB) (by decide +kernel)
  · intro hdBY hsTA hsAB
    exact three acy hr hv (fits_arrow hdBY) (fits_fork hsTA) (fits_fork hsAB) (by decide +kernel)
  · intro hdBA hsTA hsYA
    exact three acy hr hv (fits_arrow hdBA) (fits_fork hsTA) (fits_fork hsYA) (by decide +kernel)
  · intro hdBA hsTA hsYB
    exact three acy hr hv (fits_arrow hdBA) (fits_fork hsTA) (fits_fork hsYB) (by decide +kernel)
  · intro hdBA hsTB hsYA
    exact three acy hr hv (fits_arrow hdBA) (fits_fork hsTB) (fits_fork hsYA) (by decide +kernel)
  · intro hsTA hsTB hsYA
    exact three acy hr hv (fits_fork hsTA) (fits_fork hsTB) (fits_fork hsYA) (by decide +kernel)
  · intro hsTA hsYA hsAB
    exact three acy hr hv (fits_fork hsTA) (fits_fork hsYA) (fits_fork hsAB) (by decide +kernel)
  · intro hsTA hsYB hsAB
    exact three acy hr hv (fits_fork hsTA) (fits_fork hsYB) (fits_fork hsAB) (by decide +kernel)
  · intro hsTB hsYA hsAB
    exact three acy hr hv (fits_fork hsTB) (fits_fork hsYA) (fits_fork hsAB) (by decide +kernel)
  -- In each remaining case the cuts supply a branch of C.
  · intro hdTB hdYT hdYA hdYB hdAT hdAY hdBT hdBY hdBA hsTY hsTB hsAB
    apply hn
    refine Or.inl ⟨?_, Or.inl ?_⟩
    · simpa using cut0 hr hdYT hdAT hdAY hdBT hdBY hsTY
    · simpa using cut1 hr hdTB hdYT hdYA hdYB hdBT hdBA hsTB hsAB
  · intro hdTB hdYT hdYA hdYB hdAT hdAY hdAB hdBT hdBA hsTY hsTB hsAB
    apply hn
    refine Or.inl ⟨?_, Or.inl ?_⟩
    · simpa using cut2 hr hdYT hdAT hdAY hdAB hdBT hsTY hsTB
    · simpa using cut1 hr hdTB hdYT hdYA hdYB hdBT hdBA hsTB hsAB
  · intro hdTA hdTB hdYT hdYA hdYB hdAY hdBT hdBY hdBA hsTY hsTA hsTB hsYA
    apply hn
    refine Or.inl ⟨?_, Or.inl ?_⟩
    · simpa using cut3 hr hdYT hdYA hdAY hdBT hdBY hdBA hsTY hsYA
    · simpa using cut4 hr hdTA hdTB hdYT hdYA hdYB hdBT hsTA hsTB
  · intro hdTB hdYT hdYA hdYB hdAY hdBT hdBY hdBA hsTY hsTB hsYA hsAB
    apply hn
    refine Or.inl ⟨?_, Or.inl ?_⟩
    · simpa using cut3 hr hdYT hdYA hdAY hdBT hdBY hdBA hsTY hsYA
    · simpa using cut1 hr hdTB hdYT hdYA hdYB hdBT hdBA hsTB hsAB
  · intro hdTY hdTA hdTB hdYT hdYA hdAY hdBT hdBY hdBA hsTY hsTA hsTB hsYA
    apply hn
    refine Or.inl ⟨?_, Or.inl ?_⟩
    · simpa using cut3 hr hdYT hdYA hdAY hdBT hdBY hdBA hsTY hsYA
    · simpa using cut5 hr hdTY hdTA hdTB hdYT hdBT hsTY hsTA hsTB
  · intro hdTY hdTB hdYT hdYA hdAY hdBT hdBY hdBA hsTY hsTB hsYA hsAB
    apply hn
    refine Or.inl ⟨?_, Or.inl ?_⟩
    · simpa using cut3 hr hdYT hdYA hdAY hdBT hdBY hdBA hsTY hsYA
    · simpa using cut6 hr hdTY hdTB hdYT hdYA hdBT hdBA hsTY hsTB hsYA hsAB
  · intro hdTB hdYT hdYA hdYB hdAY hdAB hdBT hdBA hsTY hsTB hsYA hsAB
    apply hn
    refine Or.inl ⟨?_, Or.inl ?_⟩
    · simpa using cut7 hr hdYT hdYA hdAY hdAB hdBT hdBA hsTY hsTB hsYA hsAB
    · simpa using cut1 hr hdTB hdYT hdYA hdYB hdBT hdBA hsTB hsAB
  · intro hdTY hdTB hdYT hdYA hdAY hdAB hdBT hdBA hsTY hsTB hsYA hsAB
    apply hn
    refine Or.inl ⟨?_, Or.inl ?_⟩
    · simpa using cut7 hr hdYT hdYA hdAY hdAB hdBT hdBA hsTY hsTB hsYA hsAB
    · simpa using cut6 hr hdTY hdTB hdYT hdYA hdBT hdBA hsTY hsTB hsYA hsAB
  · intro hdTA hdTB hdYT hdYA hdYB hdAT hdBT hsTY hsTA hsTB
    apply hn
    refine Or.inl ⟨?_, Or.inl ?_⟩
    · simpa using cut8 hr hdYT hdAT hdBT hsTY hsTA hsTB
    · simpa using cut4 hr hdTA hdTB hdYT hdYA hdYB hdBT hsTA hsTB
  · intro hdTB hdYT hdYA hdYB hdAT hdBT hdBA hsTY hsTA hsTB hsAB
    apply hn
    refine Or.inl ⟨?_, Or.inl ?_⟩
    · simpa using cut8 hr hdYT hdAT hdBT hsTY hsTA hsTB
    · simpa using cut1 hr hdTB hdYT hdYA hdYB hdBT hdBA hsTB hsAB
  · intro hdTY hdTA hdTB hdYT hdAT hdBT hsTY hsTA hsTB
    apply hn
    refine Or.inl ⟨?_, Or.inl ?_⟩
    · simpa using cut8 hr hdYT hdAT hdBT hsTY hsTA hsTB
    · simpa using cut5 hr hdTY hdTA hdTB hdYT hdBT hsTY hsTA hsTB
  · intro hdTY hdTB hdYT hdYA hdAT hdBT hdBA hsTY hsTA hsTB hsYA hsAB
    apply hn
    refine Or.inl ⟨?_, Or.inl ?_⟩
    · simpa using cut8 hr hdYT hdAT hdBT hsTY hsTA hsTB
    · simpa using cut6 hr hdTY hdTB hdYT hdYA hdBT hdBA hsTY hsTB hsYA hsAB
  · intro hdYT hdYB hdAT hdAY hdBT hdBY hdBA hsTY hsTB hsYB hsAB
    apply hn
    refine Or.inl ⟨?_, Or.inr ?_⟩
    · simpa using cut0 hr hdYT hdAT hdAY hdBT hdBY hsTY
    · simpa using cut9 hr hdYB hdBT hdBY hdBA hsTB hsYB hsAB
  · intro hdYT hdYA hdYB hdAY hdBY hsTY hsYA hsYB
    apply hn
    refine Or.inl ⟨?_, Or.inr ?_⟩
    · simpa using cut10 hr hdYT hdYA hdYB hdAY hdBY hsTY hsYA hsYB
    · simpa using cut11 hr hdYT hdYA hdYB hdBY hsTY hsYA hsYB
  · intro hdYT hdYA hdYB hdAT hdBT hdBY hdBA hsTY hsTA hsYA hsYB
    apply hn
    refine Or.inl ⟨?_, Or.inr ?_⟩
    · simpa using cut12 hr hdYT hdAT hdBT hdBY hdBA hsTY hsTA
    · simpa using cut11 hr hdYT hdYA hdYB hdBY hsTY hsYA hsYB
  · intro hdYT hdYB hdAT hdBT hdBY hdBA hsTY hsTA hsYB hsAB
    apply hn
    refine Or.inl ⟨?_, Or.inr ?_⟩
    · simpa using cut12 hr hdYT hdAT hdBT hdBY hdBA hsTY hsTA
    · simpa using cut13 hr hdYT hdYB hdBY hdBA hsTY hsTA hsYB hsAB
  · intro hdYT hdYB hdAT hdAB hdBY hdBA hsTY hsTA hsYB hsAB
    apply hn
    refine Or.inl ⟨?_, Or.inr ?_⟩
    · simpa using cut14 hr hdYT hdYB hdAT hdAB hdBY hdBA hsTY hsTA hsYB hsAB
    · simpa using cut13 hr hdYT hdYB hdBY hdBA hsTY hsTA hsYB hsAB
  · intro hdYT hdYA hdYB hdAT hdBT hdBY hsTY hsTA hsTB hsYA hsYB
    apply hn
    refine Or.inl ⟨?_, Or.inr ?_⟩
    · simpa using cut8 hr hdYT hdAT hdBT hsTY hsTA hsTB
    · simpa using cut11 hr hdYT hdYA hdYB hdBY hsTY hsYA hsYB
  · intro hdTA hdTB hdYT hdYA hdYB hdAT hdBT hdBA hsTY hsTA hsYA hsYB
    apply hn
    refine Or.inr ⟨?_, ?_, Or.inl ?_⟩
    · simpa using cut15 hr hdYT hdYA hdYB hsTY hsYA hsYB
    · simpa using cut16 hr hdTB hdYB
    · simpa using cut17 hr hdTA hdYT hdYA hdAT hdBT hdBA hsTA
  · intro hdTY hdTB hdYT hdYA hdAT hdAY hdAB hdBA hsTY hsTA hsTB hsYA hsAB
    apply hn
    refine Or.inr ⟨?_, ?_, Or.inr ⟨?_, ?_⟩⟩
    · simpa using cut18 hr hdYT hdYA hsTY hsTB hsYA hsAB
    · simpa using cut19 hr hdTY hdTB
    · simpa using cut20 hr hdYA hdAT hdAY hdAB hdBA hsTA hsYA hsAB
    · simpa using cut21 hr hdYA hdBA hsTA hsYA hsAB
  · intro hdTB hdYT hdYA hdYB hdAT hdBT hdBA hsTY hsTA hsYB hsAB
    apply hn
    refine Or.inr ⟨?_, ?_, Or.inr ⟨?_, ?_⟩⟩
    · simpa using cut22 hr hdYT hdYB hsTY hsTA hsYB hsAB
    · simpa using cut16 hr hdTB hdYB
    · simpa using cut23 hr hdYT hdYA hdAT hdBT hdBA hsTA
    · simpa using cut24 hr hdYT hdYA hdYB hdBA hsTA hsAB
  · intro hdTB hdYT hdYA hdYB hdAT hdAB hdBA hsTY hsTA hsYB hsAB
    apply hn
    refine Or.inr ⟨?_, ?_, Or.inr ⟨?_, ?_⟩⟩
    · simpa using cut22 hr hdYT hdYB hsTY hsTA hsYB hsAB
    · simpa using cut16 hr hdTB hdYB
    · simpa using cut25 hr hdYT hdYA hdYB hdAT hdAB hdBA hsTA hsAB
    · simpa using cut24 hr hdYT hdYA hdYB hdBA hsTA hsAB
  · intro hdTB hdYT hdYA hdYB hdAT hdAB hdBA hsTY hsTA hsTB hsAB
    apply hn
    refine Or.inr ⟨?_, ?_, Or.inr ⟨?_, ?_⟩⟩
    · simpa using cut26 hr hdYT hsTY hsTA hsTB
    · simpa using cut16 hr hdTB hdYB
    · simpa using cut25 hr hdYT hdYA hdYB hdAT hdAB hdBA hsTA hsAB
    · simpa using cut24 hr hdYT hdYA hdYB hdBA hsTA hsAB

end

end IdTheory.Discovered.Shape24

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape24.F IdTheory.Discovered.Shape24.C :=
  IdTheory.Discovered.Shape24.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape24.F IdTheory.Discovered.Shape24.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape24.necessary

#print axioms IdTheory.Discovered.Shape24.necessary
