import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape34

open IdTheory Finset

/-- The shape: (sum_{a} P(a) ((sum_{b} P(b) P(t | a, y) P(y | a, b))) / ((sum_{b, y} P(b) P(t | a, y) P(y | a, b)))). -/
def F : Formula (Fin 4) := (.sum {2} (.mul (.prob 2 ∅) (.div (.sum {3} (.mul (.prob 3 ∅) (.mul (.prob 0 {1, 2}) (.prob 1 {2, 3})))) (.sum {1, 3} (.mul (.prob 3 ∅) (.mul (.prob 0 {1, 2}) (.prob 1 {2, 3})))))))

/-- The criterion: (((({A} ⊥ {B} | {} in G) ∨ ({B} ⊥ {Y} | {A} in G)) ∧ ((¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G[under T])) ∨ (({A} ⊥ {Y} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])))) ∨ (({A} ⊥ {Y} | {B} in G) ∧ ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {A} in G)) ∨ (({A} ⊥ {T} | {Y} in G) ∧ ({T} ⊥ {Y} | {} in G[under T]))))). -/
def C : Crit 4 := (.or (.and (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [3] [1] [2])) (.or (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [0] [1] [2])) (.and (.dsep ⟨[], []⟩ [2] [1] [0]) (.dsep ⟨[], [0]⟩ [0] [1] [])))) (.and (.dsep ⟨[], []⟩ [2] [1] [3]) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [1] [2])) (.and (.dsep ⟨[], []⟩ [2] [0] [1]) (.dsep ⟨[], [0]⟩ [0] [1] [])))))

/- Binary calculations. A plan lists the inputs used at each role. The
first summand of Sig indexes role bits, the second two independent fair
bits. A row and a seed together have mass given by the four integer
weights divided by 4 * 5^4. The flag d replaces the first weight by
a point mass for the intervention. Fr keeps exact positive fractions. -/
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

abbrev R := Fin 4
abbrev H := Fin 2
abbrev Sig := R ⊕ H
abbrev Plan := R → List Sig
abbrev Row := R → Bool
abbrev Seed := H → Bool

def four {α : Type} (a b c d : α) (i : R) : α :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d

def two {α : Type} (a b : α) (i : H) : α := if i = 0 then a else b

theorem all4 {P : R → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  simp [R, Fin.forall_fin_succ]

theorem all2 {P : H → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 := by
  simp [H, Fin.forall_fin_succ]

def input (x : Row) (u : Seed) : Sig → Bool := Sum.elim x u

def weight (d : Bool) (j : R) (bits : List Bool) (v : Bool) : ℕ :=
  if d && j == 0 then (if v then 5 else 0)
  else if bits.all id then (if v then 3 else 2) else (if v then 1 else 4)

def cell (p : Plan) (d : Bool) (x : Row) (u : Seed) (j : R) :=
  weight d j ((p j).map (input x u)) (x j)

def pairSum (f : Bool → ℕ) := f true + f false

def matchesOn (s : Finset R) (x z : Row) : Bool :=
  decide (∀ i : R, i ∈ s → z i = x i)

def countRows (p : Plan) (d : Bool) (s : Finset R) (x : Row) :=
  pairSum fun t => pairSum fun y => pairSum fun a => pairSum fun b =>
    let z := four t y a b
    if matchesOn s x z then
      pairSum fun h => pairSum fun k =>
        let w := cell p d z (two h k)
        w 0 * w 1 * w 2 * w 3
    else 0

theorem sumRow {M : Type} [AddCommMonoid M] (f : Row → M) :
    ∑ x, f x = ∑ t, ∑ y, ∑ a, ∑ b, f (four t y a b) := by
  let e : Row ≃ Bool × Bool × Bool × Bool :=
    ⟨fun x => (x 0,x 1,x 2,x 3), fun v => four v.1 v.2.1 v.2.2.1 v.2.2.2,
     fun x => by funext i; revert i; rw [all4]; exact ⟨rfl,rfl,rfl,rfl⟩,
     fun _ => rfl⟩
  rw [← e.symm.sum_comp f]
  simp only [Fintype.sum_prod_type]
  rfl

theorem sumSeed {M : Type} [AddCommMonoid M] (f : Seed → M) :
    ∑ u, f u = ∑ h, ∑ k, f (two h k) := by
  let e : Seed ≃ Bool × Bool :=
    ⟨fun x => (x 0,x 1), fun v => two v.1 v.2,
     fun x => by funext i; revert i; rw [all2]; exact ⟨rfl,rfl⟩, fun _ => rfl⟩
  rw [← e.symm.sum_comp f, Fintype.sum_prod_type]
  rfl

theorem count_eq (p : Plan) (d : Bool) (s : Finset R) (x : Row) :
    countRows p d s x =
      ∑ z : Row, if ∀ i ∈ s, z i = x i then ∑ u : Seed, ∏ j, cell p d z u j else 0 := by
  rw [sumRow]
  simp only [countRows, pairSum, matchesOn, decide_eq_true_eq, sumSeed,
    Fintype.sum_bool, Fin.prod_univ_four, R]

theorem count_pos (p : Plan) (s : Finset R) (x : Row) :
    0 < countRows p false s x := by
  rw [count_eq]
  refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨x,mem_univ _,?_⟩
  rw [ite_eq_left (by intros; rfl)]
  refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨fun _ => true,mem_univ _,?_⟩
  apply prod_pos
  intro j _
  simp only [cell, weight, Bool.false_and, Bool.false_eq_true, ite_false]
  split_ifs <;> decide

structure Fr where
  num : ℕ
  den : ℕ
  hn : 0 < num
  hd : 0 < den

namespace Fr

def val (a : Fr) : ℝ := a.num / (a.den : ℝ)

def add (a b : Fr) : Fr :=
  ⟨a.num * b.den + a.den * b.num, a.den * b.den,
   Nat.add_pos_left (Nat.mul_pos a.hn b.hd) _, Nat.mul_pos a.hd b.hd⟩

def mul (a b : Fr) : Fr :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.hn b.hn, Nat.mul_pos a.hd b.hd⟩

def div (a b : Fr) : Fr :=
  ⟨a.num * b.den, a.den * b.num, Nat.mul_pos a.hn b.hd, Nat.mul_pos a.hd b.hn⟩

theorem dn (a : Fr) : (a.den : ℝ) ≠ 0 := (Nat.cast_pos.mpr a.hd).ne'
theorem pos (a : Fr) : 0 < a.val := div_pos (Nat.cast_pos.mpr a.hn) (Nat.cast_pos.mpr a.hd)

theorem val_add (a b : Fr) : (a.add b).val = a.val + b.val := by
  simp only [val, add, Nat.cast_add, Nat.cast_mul, div_add_div _ _ a.dn b.dn]

theorem val_mul (a b : Fr) : (a.mul b).val = a.val * b.val := by
  simp only [val, mul, Nat.cast_mul, div_mul_div_comm]

theorem val_div (a b : Fr) : (a.div b).val = a.val / b.val := by
  unfold val div
  rw [Nat.cast_mul, Nat.cast_mul, div_div_eq_mul_div, div_mul_eq_mul_div, div_div]

def both (f : Bool → Fr) := (f true).add (f false)

theorem val_both (f : Bool → Fr) : (both f).val = ∑ b, (f b).val := by
  rw [Fintype.sum_bool, both, val_add]

end Fr

def probN (p : Plan) (j : R) (s : Finset R) (x : Row) : Fr :=
  ⟨countRows p false (insert j s) x, countRows p false s x, count_pos .., count_pos ..⟩

def innerN (p : Plan) (x : Row) :=
  (probN p 3 ∅ x).mul ((probN p 0 {1,2} x).mul (probN p 1 {2,3} x))

def answerN (p : Plan) := Fr.both fun a =>
  (probN p 2 ∅ (four true true a true)).mul
    ((Fr.both fun b => innerN p (four true true a b)).div
      (Fr.both fun b => Fr.both fun y => innerN p (four true y a b)))

def effectN (p : Plan) := countRows p true {1} (fun _ => true)

def discrepancy (p : Plan) : Bool :=
  (answerN p).num * 2500 != effectN p * (answerN p).den

end

/- Elementary limit lemmas used to pass from positive tables to deterministic
transmission. Only positive denominators occur in the limit. -/
noncomputable section

set_option maxHeartbeats 2000000

-- Right-hand limits at zero, in the elementary epsilon-delta form.
def Lim (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → |f t - x| < e

namespace Lim
variable {f g : ℝ → ℝ} {x y : ℝ}

theorem const (x : ℝ) : Lim (fun _ => x) x :=
  fun _ he => ⟨1,one_pos,fun _ _ _ => by simpa⟩

theorem var : Lim (fun t => t) 0 :=
  fun e he => ⟨e, he, fun _ ht h => by simpa [abs_of_pos ht]⟩

theorem add (a : Lim f x) (b : Lim g y) : Lim (fun t => f t + g t) (x+y) := by
  intro e he
  obtain ⟨d, hd, h⟩ := a (e/2) (half_pos he)
  obtain ⟨c, hc, k⟩ := b (e/2) (half_pos he)
  refine ⟨min d c, lt_min hd hc, fun t ht ht' => ?_⟩
  rw [show f t + g t - (x+y) = (f t - x) + (g t - y) by ring]
  exact (abs_add_le _ _).trans_lt ((add_lt_add (h t ht (lt_min_iff.mp ht').1)
    (k t ht (lt_min_iff.mp ht').2)).trans_eq (add_halves e))

theorem mul (a : Lim f x) (b : Lim g y) : Lim (fun t => f t * g t) (x*y) := by
  intro e he
  have hx : 0 < |x| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
  have hy : 0 < |y| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
  obtain ⟨d,hd,h⟩ := a (min 1 (e/2/(|y| + 1))) (lt_min one_pos (div_pos (half_pos he) hy))
  obtain ⟨c,hc,k⟩ := b (e/2/(|x|+1)) (div_pos (half_pos he) hx)
  refine ⟨min d c, lt_min hd hc, fun t ht ht' => ?_⟩
  obtain ⟨h1,h2⟩ := lt_min_iff.mp (h t ht (lt_min_iff.mp ht').1)
  have k1 := (lt_div_iff₀ hx).mp (k t ht (lt_min_iff.mp ht').2)
  have h3 := (lt_div_iff₀ hy).mp h2
  have h4 : |f t| ≤ |x| + 1 := by
    have l := abs_add_le x (f t - x)
    rw [add_sub_cancel] at l
    exact l.trans (by gcongr)
  rw [show f t * g t - x*y = (g t - y)*f t + (f t-x)*y by ring]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, abs_mul]
  have j1 := (mul_le_mul_of_nonneg_left h4 (abs_nonneg (g t - y))).trans_lt k1
  have j2 := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (zero_le_one' ℝ) : |y| ≤ |y|+1)
    (abs_nonneg (f t - x))).trans_lt h3
  exact (add_lt_add j1 j2).trans_eq (add_halves e)

theorem inv (a : Lim f x) (hx : 0 < x) : Lim (fun t => (f t)⁻¹) x⁻¹ := by
  intro e he
  obtain ⟨d,hd,h⟩ := a (min (x/2) (e*(x*(x/2)))) (lt_min (half_pos hx)
    (mul_pos he (mul_pos hx (half_pos hx))))
  refine ⟨d, hd, fun t ht ht' => ?_⟩
  obtain ⟨h1,h2⟩ := lt_min_iff.mp (h t ht ht')
  have h3 : x/2 < f t := by linarith [(abs_lt.mp h1).1]
  have h4 := (half_pos hx).trans h3
  dsimp only
  rw [inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ h4.ne' hx.ne',
    one_mul, mul_one, abs_div, abs_sub_comm, abs_of_pos (mul_pos h4 hx),
    div_lt_iff₀ (mul_pos h4 hx), mul_comm (f t)]
  exact h2.trans (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h3 hx) he)

theorem div (a : Lim f x) (b : Lim g y) (hy : 0 < y) :
    Lim (fun t => f t / g t) (x/y) := by
  simp only [div_eq_mul_inv]
  exact a.mul (b.inv hy)

theorem sum {I : Type} (s : Finset I) {a : ℝ → I → ℝ} {b : I → ℝ}
    (h : ∀ i, Lim (fun t => a t i) (b i)) :
    Lim (fun t => ∑ i ∈ s, a t i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const _
  | @insert i s hi ih => simp only [sum_insert hi]; exact (h i).add ih

theorem prod {I : Type} (s : Finset I) {a : ℝ → I → ℝ} {b : I → ℝ}
    (h : ∀ i, Lim (fun t => a t i) (b i)) :
    Lim (fun t => ∏ i ∈ s, a t i) (∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact const _
  | @insert i s hi ih => simp only [prod_insert hi]; exact (h i).mul ih

theorem eq (a : Lim f x) (b : Lim g y) (h : ∀ t, 0 < t → t < 1 → f t = g t) : x = y := by
  by_contra hn
  let e := |x-y|
  have he : 0 < e := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨d,hd,h1⟩ := a (e/2) (half_pos he)
  obtain ⟨c,hc,h2⟩ := b (e/2) (half_pos he)
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min (lt_min hd hc) (zero_lt_one' ℝ))
  simp only [lt_min_iff] at ht'
  have u := h1 t ht ht'.1.1
  rw [h t ht ht'.2, abs_sub_comm] at u
  have v := (add_lt_add u (h2 t ht ht'.1.2)).trans_eq (add_halves e)
  exact (abs_add_le (x-g t) (g t-y) |>.trans_lt v).ne (by unfold e; ring_nf)

end Lim

end

/- Simulation on the given DAG. D is a directed path with non-role interior.
B is a non-role origin with paths to both roles. The two seed coordinates
can originate at the same vertex. Hidden vertices carry a vector indexed
by Sig so the paths may share vertices.

For a prescribed row and seed, pack is the canonical full assignment.
A local table chooses any row and seed compatible with the parent
values and its own seed coordinates. The lemmas copy_ok and bits_ok
show independence of that choice on canonical inputs. -/
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {I : Type} [Fintype I] [DecidableEq I]

def Hidden (r : R → I) (i : I) := ¬ ∃ j, r j = i
instance (r : R → I) (i : I) : Decidable (Hidden r i) := by
  unfold Hidden
  infer_instance

-- A bit can be stored at its origin and subsequently copied by non-role nodes.
inductive Carry (G : Graph I) (r : R → I) (o : I) : I → Prop
  | start : Carry G r o o
  | copy {i j} : Carry G r o i → i ∈ G j → Hidden r j → Carry G r o j

def Feed (G : Graph I) (r : R → I) (o : I) (j : R) :=
  ∃ i ∈ G (r j), Carry G r o i

def D (G : Graph I) (r : R → I) (a b : R) := Feed G r (r a) b
def B (G : Graph I) (r : R → I) (a b : R) :=
  ∃ i, Hidden r i ∧ Feed G r i a ∧ Feed G r i b

def Can (G : Graph I) (r : R → I) (s : H → I) (j : R) : Sig → Prop
  | .inl a => D G r a j
  | .inr k => Hidden r (s k) ∧ Feed G r (s k) j

structure Net (I : Type) [Fintype I] [DecidableEq I] where
  G : Graph I
  ac : Acyclic G
  r : R → I
  inj : Function.Injective r
  s : H → I
  p : Plan
  ok : ∀ j a, a ∈ p j → Can G r s j a

namespace Net
variable (N : Net I)

def size (i : I) :=
  if Hidden N.r i then Fintype.card (Sig → Bool) else Fintype.card Bool

abbrev V (i : I) := Fin (N.size i)
abbrev State := ∀ i, N.V i

theorem vis (j : R) : ¬ Hidden N.r (N.r j) := fun h => h ⟨j,rfl⟩

def bit (i : I) (h : ¬ Hidden N.r i) : N.V i ≃ Bool :=
  (finCongr (show N.size i = Fintype.card Bool by simp [size,h])).trans
    (Fintype.equivFin Bool).symm

def bundle (i : I) (h : Hidden N.r i) : N.V i ≃ (Sig → Bool) :=
  (finCongr (show N.size i = Fintype.card (Sig → Bool) by simp [size,h])).trans
    (Fintype.equivFin _).symm

def read (z : N.State) (j : R) : Bool := N.bit _ (N.vis j) (z (N.r j))

def available (i : I) : Sig → Prop
  | .inl j => Carry N.G N.r (N.r j) i
  | .inr k => Hidden N.r (N.s k) ∧ Carry N.G N.r (N.s k) i

open Classical in
def pack (x : Row) (u : Seed) : N.State := fun i =>
  if h : Hidden N.r i then
    (N.bundle i h).symm (fun a => if N.available i a then input x u a else false)
  else (N.bit i h).symm (Function.extend N.r x (fun _ => false) i)

theorem read_pack (x : Row) (u : Seed) : N.read (N.pack x u) = x := by
  funext j
  simp [read,pack,N.vis,N.inj.extend_apply]

theorem available_eq {i : I} {a : Sig} (ha : N.available i a) {x y : Row} {u v : Seed}
    (he : N.pack x u i = N.pack y v i) : input x u a = input y v a := by
  classical
  by_cases hi : Hidden N.r i
  · have h := congrArg (fun w => N.bundle i hi w a) he
    simpa [pack, hi, ha] using h
  · cases a with
    | inl j =>
      change Carry _ _ _ i at ha
      cases ha with
      | start =>
        have h := congrArg (N.bit _ (N.vis j)) he
        change N.read (N.pack x u) j = N.read (N.pack y v) j at h
        rw [read_pack, read_pack] at h
        exact h
      | copy _ _ hh => exact (hi hh).elim
    | inr k =>
      obtain ⟨hh,hc⟩ := ha
      cases hc with
      | start => exact (hi hh).elim
      | copy _ _ h => exact (hi h).elim

abbrev Coin (i : I) := {k : H // N.s k = i} → Bool
def coins (u : Seed) (i : I) : N.Coin i := fun k => u k.val

def coinEquiv : Seed ≃ (∀ i, N.Coin i) where
  toFun := N.coins
  invFun := fun z k => z (N.s k) ⟨k,rfl⟩
  left_inv _ := rfl
  right_inv z := by
    funext i k
    rcases k with ⟨k,rfl⟩
    rfl

def fits (i : I) (z : N.State) (l : N.Coin i) (w : Row × Seed) : Prop :=
  (∀ a ∈ N.G i, N.pack w.1 w.2 a = z a) ∧ N.coins w.2 i = l

open Classical in
def chooseFit (q : Row × Seed → Prop) :=
  if h : ∃ w, q w then Classical.choose h else ((fun _ => false, fun _ => false) : Row × Seed)

def pick (i : I) (z : N.State) (l : N.Coin i) : Row × Seed :=
  chooseFit (N.fits i z l)

theorem pick_ok (i : I) (x : Row) (u : Seed) :
    N.fits i (N.pack x u) (N.coins u i) (N.pick i (N.pack x u) (N.coins u i)) := by
  have h : ∃ w, N.fits i (N.pack x u) (N.coins u i) w := ⟨(x,u), fun _ _ => rfl, rfl⟩
  rw [pick, chooseFit, dite_eq_left h]
  exact Classical.choose_spec h

theorem local_pick (i : I) {z z' : N.State} (l : N.Coin i)
    (e : ∀ j ∈ N.G i, z j = z' j) : N.pick i z l = N.pick i z' l := by
  have h : N.fits i z l = N.fits i z' l := by
    funext w
    unfold fits
    exact congrArg (· ∧ N.coins w.2 i = l) (propext (forall₂_congr fun j hj => by rw [e j hj]))
  unfold pick
  simp only [h]

theorem copy_ok {i : I} (hi : Hidden N.r i) {x y : Row} {u v : Seed}
    (h : N.fits i (N.pack x u) (N.coins u i) (y,v)) :
    N.pack y v i = N.pack x u i := by
  classical
  simp only [pack, dite_eq_left hi]
  congr 1
  funext a
  by_cases ha : N.available i a
  · rw [ite_eq_left ha, ite_eq_left ha]
    cases a with
    | inl j =>
      change Carry _ _ _ i at ha
      cases ha with
      | start => exact (N.vis j hi).elim
      | copy hc he _ => exact N.available_eq (a := .inl j) hc (h.1 _ he)
    | inr k =>
      obtain ⟨hh,hc⟩ := ha
      cases hc with
      | start => exact congrFun h.2 ⟨k,rfl⟩
      | copy hc he _ => exact N.available_eq (a := .inr k) ⟨hh,hc⟩ (h.1 _ he)
  · simp [ha]

theorem bits_ok (j : R) {x y : Row} {u v : Seed}
    (h : N.fits (N.r j) (N.pack x u) (N.coins u (N.r j)) (y,v)) :
    (N.p j).map (input y v) = (N.p j).map (input x u) := by
  apply List.map_congr_left
  intro a ha
  have hc := N.ok j a ha
  cases a with
  | inl b =>
    obtain ⟨i,hi,he⟩ := hc
    exact N.available_eq (a := .inl b) he (h.1 i hi)
  | inr k =>
    obtain ⟨hh,i,hi,he⟩ := hc
    exact N.available_eq (a := .inr k) ⟨hh,he⟩ (h.1 i hi)

def table (d : Bool) (i : I) (z : N.State) (l : N.Coin i) (v : N.V i) : ℝ :=
  let w := N.pick i z l
  if h : Hidden N.r i then
    if v = N.pack w.1 w.2 i then 1 else 0
  else
    let j := Function.extend N.r id (fun _ => 0) i
    (weight d j ((N.p j).map (input w.1 w.2)) (N.bit i h v) : ℝ) / 5

theorem table_role (d : Bool) (j : R) (x : Row) (u : Seed) :
    N.table d (N.r j) (N.pack x u) (N.coins u (N.r j)) (N.pack x u (N.r j)) =
      (cell N.p d x u j : ℝ) / 5 := by
  have b : N.bit _ (N.vis j) (N.pack x u (N.r j)) = x j := congrFun (N.read_pack x u) j
  have h := N.pick_ok (N.r j) x u
  simp only [table, dite_eq_right (N.vis j), N.inj.extend_apply, id_eq, b, cell]
  let w := N.pick (N.r j) (N.pack x u) (N.coins u (N.r j))
  rw [N.bits_ok j (y := w.1) (v := w.2) h]

theorem table_hidden (d : Bool) {i : I} (hi : Hidden N.r i) (x : Row) (u : Seed)
    (v : N.V i) :
    N.table d i (N.pack x u) (N.coins u i) v =
      if v = N.pack x u i then 1 else 0 := by
  simp only [table, dite_eq_left hi]
  let w := N.pick i (N.pack x u) (N.coins u i)
  rw [N.copy_ok hi (y := w.1) (v := w.2) (N.pick_ok i x u)]

theorem table_local (d : Bool) (i : I) {z z' : N.State} (l : N.Coin i) (v : N.V i)
    (e : ∀ j ∈ N.G i, z j = z' j) : N.table d i z l v = N.table d i z' l v := by
  unfold table
  rw [N.local_pick i l e]

theorem table_norm (d : Bool) (i : I) (z : N.State) (l : N.Coin i) :
    ∑ v, N.table d i z l v = 1 := by
  by_cases hi : Hidden N.r i
  · simp [table,hi]
  · simp only [table,dite_eq_right hi]
    rw [← (N.bit i hi).symm.sum_comp, Fintype.sum_bool]
    simp only [Equiv.apply_symm_apply, weight]
    split_ifs <;> norm_num <;> contradiction

theorem table_nn (d : Bool) (i : I) (z : N.State) (l : N.Coin i) (v : N.V i) :
    0 ≤ N.table d i z l v := by
  unfold table
  dsimp only
  split_ifs <;> first | exact le_rfl | exact zero_le_one | exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
end Net

end

/- Expand the local averages as a sum over seeds. Acyclicity forces every
assignment of nonzero weight to be canonical for its row and seed.
This gives both the observational and interventional margins. -/
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

namespace Net
variable {I : Type} [Fintype I] [DecidableEq I] (N : Net I)

def avg (d : Bool) (i : I) (z : N.State) (v : N.V i) : ℝ :=
  (∑ l, N.table d i z l v) / (Fintype.card (N.Coin i) : ℝ)

theorem coins_pos (i : I) : 0 < (Fintype.card (N.Coin i) : ℝ) :=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ => true⟩)

theorem avg_norm (d : Bool) (i : I) (z : N.State) :
    ∑ v, N.avg d i z v = 1 := by
  unfold avg
  rw [← sum_div, sum_comm]
  simp [table_norm]

def law (d : Bool) (z : N.State) : ℝ := ∏ i, N.avg d i z (z i)
def wt (d : Bool) (z : N.State) (u : Seed) : ℝ :=
  ∏ i, N.table d i z (N.coins u i) (z i)

theorem expand_law (d : Bool) (z : N.State) :
    N.law d z = (∑ u, N.wt d z u) / 4 := by
  have h : (∏ i, (Fintype.card (N.Coin i) : ℝ)) = 4 := by
    rw [← Nat.cast_prod, ← Fintype.card_pi, ← Fintype.card_congr N.coinEquiv]
    norm_num [Seed, H, Fintype.card_fun]
  unfold law avg
  rw [prod_div_distrib, h, Fintype.prod_sum]
  congr 1
  exact (N.coinEquiv.sum_comp (fun z' => ∏ i, N.table d i z (z' i) (z i))).symm

theorem support (d : Bool) (z : N.State) (u : Seed) (h : N.wt d z u ≠ 0) :
    z = N.pack (N.read z) u := by
  obtain ⟨rank,hr⟩ := N.ac
  suffices ∀ n, ∀ i, rank i = n → z i = N.pack (N.read z) u i by
    funext i; exact this _ i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i hi
    by_cases hv : Hidden N.r i
    · have he : ∀ j ∈ N.G i, z j = N.pack (N.read z) u j :=
        fun j hj => ih _ (hi ▸ hr i j hj : rank j < n) j rfl
      by_contra hn
      apply h
      unfold wt
      apply prod_eq_zero (mem_univ i)
      rw [N.table_local d i _ _ he, N.table_hidden d hv, ite_eq_right hn]
    · unfold Hidden at hv
      obtain ⟨j,rfl⟩ := not_not.mp hv
      apply (N.bit _ (N.vis j)).injective
      exact (congrFun (N.read_pack (N.read z) u) j).symm

theorem wt_pack (d : Bool) (x : Row) (u : Seed) :
    N.wt d (N.pack x u) u = (↑(∏ j, cell N.p d x u j) : ℝ) / 625 := by
  unfold wt
  rw [← prod_subset (subset_univ (univ.image N.r)), prod_image N.inj.injOn]
  · simp only [table_role,prod_div_distrib, Nat.cast_prod,prod_const,card_univ]
    norm_num [R]
  · intro i _ hi
    have hv : Hidden N.r i := by simpa [Hidden] using hi
    rw [N.table_hidden d hv]
    simp

theorem sum_wt (d : Bool) (x : Row) (u : Seed) :
    ∑ z ∈ univ.filter (fun z => N.read z = x), N.wt d z u =
      (↑(∏ j, cell N.p d x u j) : ℝ) / 625 := by
  rw [sum_eq_single (N.pack x u), wt_pack]
  · intro z hz hn
    by_contra he
    apply hn
    exact (N.support d z u he).trans (by rw [(mem_filter.mp hz).2])
  · simp [read_pack]

theorem role_mass (d : Bool) (x : Row) :
    ∑ z ∈ univ.filter (fun z => N.read z = x), N.law d z =
      (↑(∑ u, ∏ j, cell N.p d x u j) : ℝ) / 2500 := by
  simp only [expand_law, ← sum_div]
  rw [sum_comm]
  simp only [sum_wt, ← sum_div, Nat.cast_sum, div_div]
  norm_num

theorem same_roles (s : Finset R) (z z' : N.State) :
    (∀ i ∈ s.image N.r, z i = z' i) ↔ (∀ j ∈ s, N.read z j = N.read z' j) := by
  simp [read]

theorem margin (d : Bool) (s : Finset R) (z : N.State) :
    marg (N.law d) (s.image N.r) z =
      (countRows N.p d s (N.read z) : ℝ) / 2500 := by
  rw [marg, sum_filter, ← sum_fiberwise univ N.read, count_eq, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun x _ => ?_
  simp only [N.same_roles]
  trans ∑ w ∈ univ.filter (fun w => N.read w = x),
    if ∀ j ∈ s, x j = N.read z j then N.law d w else 0
  · exact sum_congr rfl fun w hw => by rw [(mem_filter.mp hw).2]
  · split_ifs <;> simp [N.role_mass]

def base : N.State := N.pack (fun _ => true) (fun _ => true)

theorem avg_do (i : I) (z : N.State) (v : N.V i) :
    N.avg true i z v =
      if _h : i = N.r 0 then (if v = N.base i then 1 else 0) else N.avg false i z v := by
  by_cases hi : i = N.r 0
  · subst i
    have hb : N.bit _ (N.vis 0) (N.base (N.r 0)) = true :=
      congrFun (N.read_pack (fun _ => true) (fun _ => true)) 0
    have hh : N.bit _ (N.vis 0) v = true ↔ v = N.base (N.r 0) := by
      rw [← hb, Equiv.apply_eq_iff_eq]
    simp only [dite_eq_left rfl, avg, table, dite_eq_right (N.vis 0), N.inj.extend_apply,
      id_eq, weight, beq_self_eq_true, Bool.and_true, ite_true, hh]
    split_ifs <;> simp
  · simp only [dite_eq_right hi, avg]
    congr 1
    apply sum_congr rfl
    intro l _
    by_cases hv : Hidden N.r i
    · simp [table,hv]
    · unfold Hidden at hv
      obtain ⟨j,rfl⟩ := not_not.mp hv
      have hj : j ≠ 0 := fun e => hi (congrArg N.r e)
      simp [table, N.vis, N.inj.extend_apply, weight,hj]

theorem law_do (z : N.State) :
    N.law true z = if ∀ i ∈ ({N.r 0} : Finset I), z i = N.base i then
      ∏ i ∈ univ \ {N.r 0}, N.avg false i z (z i) else 0 := by
  unfold law
  rw [← prod_sdiff (subset_univ ({N.r 0} : Finset I)), prod_singleton]
  have e : ∀ i ∈ univ \ ({N.r 0} : Finset I), N.avg true i z (z i) = N.avg false i z (z i) := by
    intro i hi
    rw [N.avg_do, dite_eq_right (by simpa using hi)]
  rw [prod_congr rfl e, N.avg_do]
  simp
end Net

end

/- Add uniform noise to each table. Validity at every positive noise
level below one forces equality of the limiting binary calculations. -/
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace Net
variable {I : Type} [Fintype I] [DecidableEq I] (N : Net I)

def smooth (t : ℝ) (i : I) (z : N.State) (v : N.V i) : ℝ :=
  (1 + t * (-1)) * N.avg false i z v + t * (Fintype.card (N.V i) : ℝ)⁻¹

theorem size_pos (i : I) : 0 < (Fintype.card (N.V i) : ℝ) :=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨N.base i⟩)

def model (t : ℝ) (ht : 0 < t) (ht' : t < 1) : Model N.G N.V where
  cpt := N.smooth t
  local_ := by
    intro i z w e
    funext v
    simp only [smooth, avg, N.table_local false i _ _ e]
  pos := by
    intro i z v
    have h : 0 ≤ N.avg false i z v :=
      div_nonneg (sum_nonneg fun a _ => N.table_nn ..) (N.coins_pos i).le
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith : 0 ≤ 1 + t * (-1)) h)
      (mul_pos ht (inv_pos.mpr (N.size_pos i)))
  norm := by
    intro i z
    simp only [smooth,sum_add_distrib,← mul_sum, avg_norm,mul_one,sum_const,card_univ,nsmul_eq_mul,
      mul_inv_cancel₀ (N.size_pos i).ne']
    ring

theorem lim_smooth (i : I) (z : N.State) (v : N.V i) :
    Lim (fun t => N.smooth t i z v) (N.avg false i z v) := by
  have h := (((Lim.const 1).add (Lim.var.mul (Lim.const (-1)))).mul
    (Lim.const (N.avg false i z v))).add (Lim.var.mul (Lim.const (Fintype.card (N.V i) : ℝ)⁻¹))
  simpa only [smooth,zero_mul,add_zero,one_mul] using h

def obs (t : ℝ) (z : N.State) := ∏ i, N.smooth t i z (z i)
def act (t : ℝ) (z : N.State) :=
  if ∀ i ∈ ({N.r 0} : Finset I), z i = N.base i then
    ∏ i ∈ univ \ {N.r 0}, N.smooth t i z (z i) else 0

theorem lim_obs (z : N.State) : Lim (fun t => N.obs t z) (N.law false z) := by
  unfold obs law
  exact Lim.prod _ fun i => N.lim_smooth i z (z i)

theorem lim_act (z : N.State) : Lim (fun t => N.act t z) (N.law true z) := by
  rw [law_do]
  unfold act
  split_ifs
  · exact Lim.prod _ fun i => N.lim_smooth i z (z i)
  · exact Lim.const _

theorem lim_effect :
    Lim (fun t => marg (N.act t) {N.r 1} N.base) ((effectN N.p : ℝ) / 2500) := by
  have h := N.margin true {1} N.base
  simp only [base, read_pack, image_singleton] at h
  rw [effectN, ← h]
  exact Lim.sum _ N.lim_act

theorem lim_margin (s : Finset R) (z : N.State) :
    Lim (fun t => marg (N.obs t) (s.image N.r) z)
      ((countRows N.p false s (N.read z) : ℝ) / 2500) := by
  rw [← N.margin]
  exact Lim.sum _ N.lim_obs

theorem lim_cond (j : R) (s : Finset R) (z : N.State) :
    Lim (fun t => cond (N.obs t) {N.r j} (s.image N.r) z)
      (probN N.p j s (N.read z)).val := by
  have h := (N.lim_margin (insert j s) z).div (N.lim_margin s z)
    (div_pos (Nat.cast_pos.mpr (count_pos ..)) (by norm_num))
  rw [div_div_div_cancel_right₀ (by norm_num : (2500 : ℝ) ≠ 0)] at h
  simpa only [cond,← Finset.insert_eq,image_insert,probN, Fr.val] using h

def inner (t : ℝ) (z : N.State) : ℝ :=
  cond (N.obs t) {N.r 3} ∅ z *
    (cond (N.obs t) {N.r 0} {N.r 1,N.r 2} z * cond (N.obs t) {N.r 1} {N.r 2,N.r 3} z)

theorem lim_inner (z : N.State) :
    Lim (fun t => N.inner t z) (innerN N.p (N.read z)).val := by
  simpa only [inner,innerN,Fr.val_mul,image_empty,image_insert,image_singleton] using
    (N.lim_cond 3 ∅ z).mul ((N.lim_cond 0 {1,2} z).mul (N.lim_cond 1 {2,3} z))

def put (z : N.State) (j : R) (v : Bool) : N.State :=
  Function.update z (N.r j) ((N.bit _ (N.vis j)).symm v)

theorem read_put (z : N.State) (j : R) (v : Bool) (k : R) :
    N.read (N.put z j v) k = if k = j then v else N.read z k := by
  by_cases h : k = j
  · subst k; simp [put,read]
  · simp [put,read,Function.update_of_ne (N.inj.ne h),h]

theorem readA (a : Bool) : N.read (N.put N.base 2 a) = four true true a true := by
  funext i
  revert i
  rw [all4]
  simp [read_put,base,read_pack,four]

theorem readAB (a b : Bool) :
    N.read (N.put (N.put N.base 2 a) 3 b) = four true true a b := by
  funext i
  revert i
  rw [all4]
  simp [read_put,base,read_pack,four]

theorem readABY (a b y : Bool) :
    N.read (N.put (N.put (N.put N.base 2 a) 3 b) 1 y) = four true y a b := by
  funext i
  revert i
  rw [all4]
  simp [read_put,base,read_pack,four]

theorem sum_put (z : N.State) (j : R) (s : Finset R) (hj : j ∉ s) (f : N.State → ℝ) :
    ∑ w ∈ off (insert (N.r j) (s.image N.r)) z, f w =
      ∑ w ∈ off (s.image N.r) z, ∑ v : Bool, f (N.put w j v) := by
  rw [sum_off_insert (by simpa [N.inj.eq_iff] using hj : N.r j ∉ s.image N.r)]
  refine sum_congr rfl fun w _ => ?_
  exact ((N.bit _ (N.vis j)).symm.sum_comp (fun v => f (Function.update w (N.r j) v))).symm

theorem sum_put_one (z : N.State) (j : R) (f : N.State → ℝ) :
    ∑ w ∈ off {N.r j} z, f w = ∑ v, f (N.put z j v) := by
  simpa only [image_empty, LawfulSingleton.insert_empty_eq, off_empty, sum_singleton]
    using N.sum_put z j ∅ (notMem_empty _) f

theorem sum_put_two (z : N.State) (f : N.State → ℝ) :
    ∑ w ∈ off {N.r 1,N.r 3} z, f w =
      ∑ b, ∑ y, f (N.put (N.put z 3 b) 1 y) := by
  have h := N.sum_put z 1 {3} (by decide) f
  rw [image_singleton, N.sum_put_one] at h
  exact h

theorem eval_F (t : ℝ) :
    (F.map N.r).eval (N.obs t) N.base =
      ∑ a, let z := N.put N.base 2 a
           cond (N.obs t) {N.r 2} ∅ z * ((∑ b, N.inner t (N.put z 3 b)) /
             (∑ b, ∑ y, N.inner t (N.put (N.put z 3 b) 1 y))) := by
  simp only [F,Formula.map, image_insert,image_empty,image_singleton, Formula.eval_sum,
    Formula.eval_mul, Formula.eval_div, Formula.eval_prob, ← off.eq_def, N.sum_put_two, N.sum_put_one,inner]

theorem lim_F :
    Lim (fun t => (F.map N.r).eval (N.obs t) N.base) (answerN N.p).val := by
  simp only [N.eval_F, answerN, Fr.val_both, Fr.val_mul, Fr.val_div]
  apply Lim.sum
  intro a
  apply Lim.mul
  · simpa only [readA, image_empty] using N.lim_cond 2 ∅ (N.put N.base 2 a)
  · apply Lim.div
    · apply Lim.sum
      intro b
      simpa only [readAB] using N.lim_inner (N.put (N.put N.base 2 a) 3 b)
    · apply Lim.sum
      intro b
      apply Lim.sum
      intro y
      simpa only [readABY] using N.lim_inner (N.put (N.put (N.put N.base 2 a) 3 b) 1 y)
    · exact sum_pos (fun _ _ => sum_pos (fun _ _ => Fr.pos _) univ_nonempty) univ_nonempty

end Net

theorem no_witness {n : ℕ} (N : Net (Fin n))
    (hv : Formula.ValidAll N.G (F.map N.r) (N.r 0) (N.r 1))
    (hd : discrepancy N.p = true) : False := by
  have e := N.lim_F.eq N.lim_effect fun t ht h => hv N.size (N.model t ht h) N.base
  rw [Fr.val, div_eq_div_iff (Fr.dn _) (by norm_num : (2500 : ℝ) ≠ 0)] at e
  have h : (answerN N.p).num * 2500 = effectN N.p * (answerN N.p).den := by exact_mod_cast e
  simp [discrepancy,h] at hd

end

/- Local obstructions to validity. Each implication uses only the listed
paths or forks. The integer inequality for each plan is checked by
kernel reduction. No assumption is made about the remaining edges. -/
noncomputable section

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

section
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}
variable (ac : Acyclic G) (inj : Function.Injective r)
  (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
include ac inj hv

theorem exclude0 : ¬ (D G r 1 0) := by
  rintro h0
  have hd : discrepancy (four [.inl 1] [] [] []) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two (r 0) (r 0),four [.inl 1] [] [] [],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · change ∀ a ∈ ([.inl 1] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)

theorem exclude1 : ¬ (B G r 0 1) := by
  rintro ⟨s0, v0, l0, r0⟩
  have hd : discrepancy (four [.inr 0] [.inr 0] [] []) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 (r 0),four [.inr 0] [.inr 0] [] [],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, r0⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)

theorem exclude2 : ¬ (D G r 0 1 ∧ D G r 1 2) := by
  rintro ⟨h0, h1⟩
  have hd : discrepancy (four [] [.inl 0] [.inl 1] []) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two (r 0) (r 0),four [] [.inl 0] [.inl 1] [],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0
  · change ∀ a ∈ ([.inl 1] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h1
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)

theorem exclude3 : ¬ (D G r 0 2 ∧ D G r 1 2) := by
  rintro ⟨h0, h1⟩
  have hd : discrepancy (four [] [] [.inl 0, .inl 1] []) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two (r 0) (r 0),four [] [] [.inl 0, .inl 1] [],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 0, .inl 1] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h0
    · exact h1
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)

theorem exclude4 : ¬ (D G r 0 2 ∧ D G r 2 1) := by
  rintro ⟨h0, h1⟩
  have hd : discrepancy (four [] [.inl 2] [.inl 0] []) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two (r 0) (r 0),four [] [.inl 2] [.inl 0] [],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 2] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h1
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)

theorem exclude5 : ¬ (D G r 0 2 ∧ B G r 1 2) := by
  rintro ⟨h0, ⟨s0, v0, l0, r0⟩⟩
  have hd : discrepancy (four [] [.inr 0] [.inl 0, .inr 0] []) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 (r 0),four [] [.inr 0] [.inl 0, .inr 0] [],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · change ∀ a ∈ ([.inl 0, .inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h0
    · exact ⟨v0, r0⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)

theorem exclude6 : ¬ (D G r 1 2 ∧ D G r 1 3) := by
  rintro ⟨h0, h1⟩
  have hd : discrepancy (four [] [] [.inl 1] [.inl 1]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two (r 0) (r 0),four [] [] [.inl 1] [.inl 1],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 1] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0
  · change ∀ a ∈ ([.inl 1] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h1

theorem exclude7 : ¬ (D G r 1 2 ∧ D G r 3 1) := by
  rintro ⟨h0, h1⟩
  have hd : discrepancy (four [] [.inl 3] [.inl 1] []) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two (r 0) (r 0),four [] [.inl 3] [.inl 1] [],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h1
  · change ∀ a ∈ ([.inl 1] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)

theorem exclude8 : ¬ (D G r 1 2 ∧ D G r 3 2) := by
  rintro ⟨h0, h1⟩
  have hd : discrepancy (four [] [] [.inl 1, .inl 3] []) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two (r 0) (r 0),four [] [] [.inl 1, .inl 3] [],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 1, .inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h0
    · exact h1
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)

theorem exclude9 : ¬ (D G r 1 2 ∧ B G r 0 2) := by
  rintro ⟨h0, ⟨s0, v0, l0, r0⟩⟩
  have hd : discrepancy (four [.inr 0] [] [.inl 1, .inr 0] []) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 (r 0),four [.inr 0] [] [.inl 1, .inr 0] [],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 1, .inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h0
    · exact ⟨v0, r0⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)

theorem exclude10 : ¬ (D G r 1 2 ∧ B G r 1 3) := by
  rintro ⟨h0, ⟨s0, v0, l0, r0⟩⟩
  have hd : discrepancy (four [] [.inr 0] [.inl 1] [.inr 0]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 (r 0),four [] [.inr 0] [.inl 1] [.inr 0],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · change ∀ a ∈ ([.inl 1] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, r0⟩

theorem exclude11 : ¬ (D G r 1 2 ∧ B G r 2 3) := by
  rintro ⟨h0, ⟨s0, v0, l0, r0⟩⟩
  have hd : discrepancy (four [] [] [.inl 1, .inr 0] [.inr 0]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 (r 0),four [] [] [.inl 1, .inr 0] [.inr 0],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 1, .inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h0
    · exact ⟨v0, l0⟩
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, r0⟩

theorem exclude12 : ¬ (D G r 1 3 ∧ D G r 2 1) := by
  rintro ⟨h0, h1⟩
  have hd : discrepancy (four [] [.inl 2] [] [.inl 1]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two (r 0) (r 0),four [] [.inl 2] [] [.inl 1],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 2] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h1
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 1] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0

theorem exclude13 : ¬ (D G r 1 3 ∧ D G r 2 3) := by
  rintro ⟨h0, h1⟩
  have hd : discrepancy (four [] [] [] [.inl 1, .inl 2]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two (r 0) (r 0),four [] [] [] [.inl 1, .inl 2],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 1, .inl 2] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h0
    · exact h1

theorem exclude14 : ¬ (D G r 1 3 ∧ D G r 3 0) := by
  rintro ⟨h0, h1⟩
  have hd : discrepancy (four [.inl 3] [] [] [.inl 1]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two (r 0) (r 0),four [.inl 3] [] [] [.inl 1],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · change ∀ a ∈ ([.inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h1
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 1] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0

theorem exclude15 : ¬ (D G r 1 3 ∧ B G r 1 2) := by
  rintro ⟨h0, ⟨s0, v0, l0, r0⟩⟩
  have hd : discrepancy (four [] [.inr 0] [.inr 0] [.inl 1]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 (r 0),four [] [.inr 0] [.inr 0] [.inl 1],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, r0⟩
  · change ∀ a ∈ ([.inl 1] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0

theorem exclude16 : ¬ (D G r 1 3 ∧ B G r 2 3) := by
  rintro ⟨h0, ⟨s0, v0, l0, r0⟩⟩
  have hd : discrepancy (four [] [] [.inr 0] [.inl 1, .inr 0]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 (r 0),four [] [] [.inr 0] [.inl 1, .inr 0],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · change ∀ a ∈ ([.inl 1, .inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h0
    · exact ⟨v0, r0⟩

theorem exclude17 : ¬ (D G r 2 3 ∧ B G r 1 3) := by
  rintro ⟨h0, ⟨s0, v0, l0, r0⟩⟩
  have hd : discrepancy (four [] [.inr 0] [] [.inl 2, .inr 0]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 (r 0),four [] [.inr 0] [] [.inl 2, .inr 0],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 2, .inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h0
    · exact ⟨v0, r0⟩

theorem exclude18 : ¬ (D G r 3 0 ∧ D G r 3 1) := by
  rintro ⟨h0, h1⟩
  have hd : discrepancy (four [.inl 3] [.inl 3] [] []) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two (r 0) (r 0),four [.inl 3] [.inl 3] [] [],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · change ∀ a ∈ ([.inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0
  · change ∀ a ∈ ([.inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h1
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)

theorem exclude19 : ¬ (D G r 3 0 ∧ B G r 1 3) := by
  rintro ⟨h0, ⟨s0, v0, l0, r0⟩⟩
  have hd : discrepancy (four [.inl 3] [.inr 0] [] [.inr 0]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 (r 0),four [.inl 3] [.inr 0] [] [.inr 0],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · change ∀ a ∈ ([.inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, r0⟩

theorem exclude20 : ¬ (D G r 3 1 ∧ B G r 0 3) := by
  rintro ⟨h0, ⟨s0, v0, l0, r0⟩⟩
  have hd : discrepancy (four [.inr 0] [.inl 3] [] [.inr 0]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 (r 0),four [.inr 0] [.inl 3] [] [.inr 0],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · change ∀ a ∈ ([.inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, r0⟩

theorem exclude21 : ¬ (D G r 3 2 ∧ B G r 1 2) := by
  rintro ⟨h0, ⟨s0, v0, l0, r0⟩⟩
  have hd : discrepancy (four [] [.inr 0] [.inl 3, .inr 0] []) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 (r 0),four [] [.inr 0] [.inl 3, .inr 0] [],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · change ∀ a ∈ ([.inl 3, .inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h0
    · exact ⟨v0, r0⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)

theorem exclude22 : ¬ (B G r 0 2 ∧ B G r 1 2) := by
  rintro ⟨⟨s0, v0, l0, r0⟩, ⟨s1, v1, l1, r1⟩⟩
  have hd : discrepancy (four [.inr 0] [.inr 1] [.inr 0, .inr 1] []) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 s1,four [.inr 0] [.inr 1] [.inr 0, .inr 1] [],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · change ∀ a ∈ ([.inr 1] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v1, l1⟩
  · change ∀ a ∈ ([.inr 0, .inr 1] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact ⟨v0, r0⟩
    · exact ⟨v1, r1⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)

theorem exclude23 : ¬ (B G r 1 2 ∧ B G r 2 3) := by
  rintro ⟨⟨s0, v0, l0, r0⟩, ⟨s1, v1, l1, r1⟩⟩
  have hd : discrepancy (four [] [.inr 0] [.inr 0, .inr 1] [.inr 1]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 s1,four [] [.inr 0] [.inr 0, .inr 1] [.inr 1],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · change ∀ a ∈ ([.inr 0, .inr 1] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact ⟨v0, r0⟩
    · exact ⟨v1, l1⟩
  · change ∀ a ∈ ([.inr 1] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v1, r1⟩

theorem exclude24 : ¬ (B G r 1 3 ∧ B G r 2 3) := by
  rintro ⟨⟨s0, v0, l0, r0⟩, ⟨s1, v1, l1, r1⟩⟩
  have hd : discrepancy (four [] [.inr 0] [.inr 1] [.inr 0, .inr 1]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 s1,four [] [.inr 0] [.inr 1] [.inr 0, .inr 1],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · change ∀ a ∈ ([.inr 1] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v1, l1⟩
  · change ∀ a ∈ ([.inr 0, .inr 1] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact ⟨v0, r0⟩
    · exact ⟨v1, r1⟩

theorem exclude25 : ¬ (D G r 0 1 ∧ D G r 0 2 ∧ D G r 0 3) := by
  rintro ⟨h0, h1, h2⟩
  have hd : discrepancy (four [] [.inl 0] [.inl 0] [.inl 0]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two (r 0) (r 0),four [] [.inl 0] [.inl 0] [.inl 0],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h1
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h2

theorem exclude26 : ¬ (D G r 0 1 ∧ D G r 0 2 ∧ D G r 1 3) := by
  rintro ⟨h0, h1, h2⟩
  have hd : discrepancy (four [] [.inl 0] [.inl 0] [.inl 1]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two (r 0) (r 0),four [] [.inl 0] [.inl 0] [.inl 1],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h1
  · change ∀ a ∈ ([.inl 1] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h2

theorem exclude27 : ¬ (D G r 0 1 ∧ D G r 0 2 ∧ D G r 3 0) := by
  rintro ⟨h0, h1, h2⟩
  have hd : discrepancy (four [.inl 3] [.inl 0] [.inl 0] []) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two (r 0) (r 0),four [.inl 3] [.inl 0] [.inl 0] [],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · change ∀ a ∈ ([.inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h2
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h1
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)

theorem exclude28 : ¬ (D G r 0 1 ∧ D G r 0 2 ∧ D G r 3 2) := by
  rintro ⟨h0, h1, h2⟩
  have hd : discrepancy (four [] [.inl 0] [.inl 0, .inl 3] []) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two (r 0) (r 0),four [] [.inl 0] [.inl 0, .inl 3] [],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0
  · change ∀ a ∈ ([.inl 0, .inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h1
    · exact h2
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)

theorem exclude29 : ¬ (D G r 0 1 ∧ D G r 0 2 ∧ B G r 0 3) := by
  rintro ⟨h0, h1, ⟨s0, v0, l0, r0⟩⟩
  have hd : discrepancy (four [.inr 0] [.inl 0] [.inl 0] [.inr 0]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 (r 0),four [.inr 0] [.inl 0] [.inl 0] [.inr 0],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h1
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, r0⟩

theorem exclude30 : ¬ (D G r 0 1 ∧ D G r 0 2 ∧ B G r 2 3) := by
  rintro ⟨h0, h1, ⟨s0, v0, l0, r0⟩⟩
  have hd : discrepancy (four [] [.inl 0] [.inl 0, .inr 0] [.inr 0]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 (r 0),four [] [.inl 0] [.inl 0, .inr 0] [.inr 0],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0
  · change ∀ a ∈ ([.inl 0, .inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h1
    · exact ⟨v0, l0⟩
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, r0⟩

theorem exclude31 : ¬ (D G r 0 1 ∧ D G r 0 3 ∧ D G r 2 0) := by
  rintro ⟨h0, h1, h2⟩
  have hd : discrepancy (four [.inl 2] [.inl 0] [] [.inl 0]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two (r 0) (r 0),four [.inl 2] [.inl 0] [] [.inl 0],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · change ∀ a ∈ ([.inl 2] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h2
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h1

theorem exclude32 : ¬ (D G r 0 1 ∧ D G r 0 3 ∧ D G r 2 3) := by
  rintro ⟨h0, h1, h2⟩
  have hd : discrepancy (four [] [.inl 0] [] [.inl 0, .inl 2]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two (r 0) (r 0),four [] [.inl 0] [] [.inl 0, .inl 2],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 0, .inl 2] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h1
    · exact h2

theorem exclude33 : ¬ (D G r 0 1 ∧ D G r 0 3 ∧ D G r 3 2) := by
  rintro ⟨h0, h1, h2⟩
  have hd : discrepancy (four [] [.inl 0] [.inl 3] [.inl 0]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two (r 0) (r 0),four [] [.inl 0] [.inl 3] [.inl 0],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0
  · change ∀ a ∈ ([.inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h2
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h1

theorem exclude34 : ¬ (D G r 0 1 ∧ D G r 0 3 ∧ B G r 0 2) := by
  rintro ⟨h0, h1, ⟨s0, v0, l0, r0⟩⟩
  have hd : discrepancy (four [.inr 0] [.inl 0] [.inr 0] [.inl 0]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 (r 0),four [.inr 0] [.inl 0] [.inr 0] [.inl 0],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, r0⟩
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h1

theorem exclude35 : ¬ (D G r 0 1 ∧ D G r 0 3 ∧ B G r 2 3) := by
  rintro ⟨h0, h1, ⟨s0, v0, l0, r0⟩⟩
  have hd : discrepancy (four [] [.inl 0] [.inr 0] [.inl 0, .inr 0]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 (r 0),four [] [.inl 0] [.inr 0] [.inl 0, .inr 0],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · change ∀ a ∈ ([.inl 0, .inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h1
    · exact ⟨v0, r0⟩

theorem exclude36 : ¬ (D G r 0 1 ∧ D G r 1 3 ∧ D G r 2 0) := by
  rintro ⟨h0, h1, h2⟩
  have hd : discrepancy (four [.inl 2] [.inl 0] [] [.inl 1]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two (r 0) (r 0),four [.inl 2] [.inl 0] [] [.inl 1],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · change ∀ a ∈ ([.inl 2] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h2
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 1] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h1

theorem exclude37 : ¬ (D G r 0 1 ∧ D G r 1 3 ∧ B G r 0 2) := by
  rintro ⟨h0, h1, ⟨s0, v0, l0, r0⟩⟩
  have hd : discrepancy (four [.inr 0] [.inl 0] [.inr 0] [.inl 1]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 (r 0),four [.inr 0] [.inl 0] [.inr 0] [.inl 1],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, r0⟩
  · change ∀ a ∈ ([.inl 1] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h1

theorem exclude38 : ¬ (D G r 0 1 ∧ D G r 2 3 ∧ D G r 3 0) := by
  rintro ⟨h0, h1, h2⟩
  have hd : discrepancy (four [.inl 3] [.inl 0] [] [.inl 2]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two (r 0) (r 0),four [.inl 3] [.inl 0] [] [.inl 2],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · change ∀ a ∈ ([.inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h2
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 2] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h1

theorem exclude39 : ¬ (D G r 0 1 ∧ D G r 2 3 ∧ D G r 3 1) := by
  rintro ⟨h0, h1, h2⟩
  have hd : discrepancy (four [] [.inl 0, .inl 3] [] [.inl 2]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two (r 0) (r 0),four [] [.inl 0, .inl 3] [] [.inl 2],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 0, .inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h0
    · exact h2
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 2] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h1

theorem exclude40 : ¬ (D G r 0 1 ∧ D G r 2 3 ∧ B G r 0 3) := by
  rintro ⟨h0, h1, ⟨s0, v0, l0, r0⟩⟩
  have hd : discrepancy (four [.inr 0] [.inl 0] [] [.inl 2, .inr 0]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 (r 0),four [.inr 0] [.inl 0] [] [.inl 2, .inr 0],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 2, .inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h1
    · exact ⟨v0, r0⟩

theorem exclude41 : ¬ (D G r 0 1 ∧ D G r 3 0 ∧ D G r 3 2) := by
  rintro ⟨h0, h1, h2⟩
  have hd : discrepancy (four [.inl 3] [.inl 0] [.inl 3] []) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two (r 0) (r 0),four [.inl 3] [.inl 0] [.inl 3] [],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · change ∀ a ∈ ([.inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h1
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0
  · change ∀ a ∈ ([.inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h2
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)

theorem exclude42 : ¬ (D G r 0 1 ∧ D G r 3 0 ∧ B G r 2 3) := by
  rintro ⟨h0, h1, ⟨s0, v0, l0, r0⟩⟩
  have hd : discrepancy (four [.inl 3] [.inl 0] [.inr 0] [.inr 0]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 (r 0),four [.inl 3] [.inl 0] [.inr 0] [.inr 0],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · change ∀ a ∈ ([.inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h1
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, r0⟩

theorem exclude43 : ¬ (D G r 0 1 ∧ D G r 3 1 ∧ D G r 3 2) := by
  rintro ⟨h0, h1, h2⟩
  have hd : discrepancy (four [] [.inl 0, .inl 3] [.inl 3] []) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two (r 0) (r 0),four [] [.inl 0, .inl 3] [.inl 3] [],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 0, .inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h0
    · exact h1
  · change ∀ a ∈ ([.inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h2
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)

theorem exclude44 : ¬ (D G r 0 1 ∧ D G r 3 1 ∧ B G r 2 3) := by
  rintro ⟨h0, h1, ⟨s0, v0, l0, r0⟩⟩
  have hd : discrepancy (four [] [.inl 0, .inl 3] [.inr 0] [.inr 0]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 (r 0),four [] [.inl 0, .inl 3] [.inr 0] [.inr 0],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 0, .inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h0
    · exact h1
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, r0⟩

theorem exclude45 : ¬ (D G r 0 1 ∧ D G r 3 2 ∧ B G r 0 2) := by
  rintro ⟨h0, h1, ⟨s0, v0, l0, r0⟩⟩
  have hd : discrepancy (four [.inr 0] [.inl 0] [.inl 3, .inr 0] []) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 (r 0),four [.inr 0] [.inl 0] [.inl 3, .inr 0] [],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0
  · change ∀ a ∈ ([.inl 3, .inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h1
    · exact ⟨v0, r0⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)

theorem exclude46 : ¬ (D G r 0 1 ∧ D G r 3 2 ∧ B G r 0 3) := by
  rintro ⟨h0, h1, ⟨s0, v0, l0, r0⟩⟩
  have hd : discrepancy (four [.inr 0] [.inl 0] [.inl 3] [.inr 0]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 (r 0),four [.inr 0] [.inl 0] [.inl 3] [.inr 0],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0
  · change ∀ a ∈ ([.inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h1
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, r0⟩

theorem exclude47 : ¬ (D G r 0 1 ∧ D G r 3 2 ∧ B G r 1 3) := by
  rintro ⟨h0, h1, ⟨s0, v0, l0, r0⟩⟩
  have hd : discrepancy (four [] [.inl 0, .inr 0] [.inl 3] [.inr 0]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 (r 0),four [] [.inl 0, .inr 0] [.inl 3] [.inr 0],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 0, .inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h0
    · exact ⟨v0, l0⟩
  · change ∀ a ∈ ([.inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h1
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, r0⟩

theorem exclude48 : ¬ (D G r 0 1 ∧ B G r 0 2 ∧ B G r 2 3) := by
  rintro ⟨h0, ⟨s0, v0, l0, r0⟩, ⟨s1, v1, l1, r1⟩⟩
  have hd : discrepancy (four [.inr 0] [.inl 0] [.inr 0, .inr 1] [.inr 1]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 s1,four [.inr 0] [.inl 0] [.inr 0, .inr 1] [.inr 1],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0
  · change ∀ a ∈ ([.inr 0, .inr 1] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact ⟨v0, r0⟩
    · exact ⟨v1, l1⟩
  · change ∀ a ∈ ([.inr 1] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v1, r1⟩

theorem exclude49 : ¬ (D G r 0 1 ∧ B G r 0 3 ∧ B G r 2 3) := by
  rintro ⟨h0, ⟨s0, v0, l0, r0⟩, ⟨s1, v1, l1, r1⟩⟩
  have hd : discrepancy (four [.inr 0] [.inl 0] [.inr 1] [.inr 0, .inr 1]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 s1,four [.inr 0] [.inl 0] [.inr 1] [.inr 0, .inr 1],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0
  · change ∀ a ∈ ([.inr 1] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v1, l1⟩
  · change ∀ a ∈ ([.inr 0, .inr 1] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact ⟨v0, r0⟩
    · exact ⟨v1, r1⟩

theorem exclude50 : ¬ (D G r 0 2 ∧ D G r 0 3 ∧ D G r 1 3) := by
  rintro ⟨h0, h1, h2⟩
  have hd : discrepancy (four [] [] [.inl 0] [.inl 0, .inl 1]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two (r 0) (r 0),four [] [] [.inl 0] [.inl 0, .inl 1],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0
  · change ∀ a ∈ ([.inl 0, .inl 1] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h1
    · exact h2

theorem exclude51 : ¬ (D G r 0 2 ∧ D G r 0 3 ∧ D G r 3 1) := by
  rintro ⟨h0, h1, h2⟩
  have hd : discrepancy (four [] [.inl 3] [.inl 0] [.inl 0]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two (r 0) (r 0),four [] [.inl 3] [.inl 0] [.inl 0],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h2
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h1

theorem exclude52 : ¬ (D G r 0 2 ∧ D G r 0 3 ∧ B G r 1 3) := by
  rintro ⟨h0, h1, ⟨s0, v0, l0, r0⟩⟩
  have hd : discrepancy (four [] [.inr 0] [.inl 0] [.inl 0, .inr 0]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 (r 0),four [] [.inr 0] [.inl 0] [.inl 0, .inr 0],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0
  · change ∀ a ∈ ([.inl 0, .inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h1
    · exact ⟨v0, r0⟩

theorem exclude53 : ¬ (D G r 0 2 ∧ D G r 1 3 ∧ D G r 3 2) := by
  rintro ⟨h0, h1, h2⟩
  have hd : discrepancy (four [] [] [.inl 0, .inl 3] [.inl 1]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two (r 0) (r 0),four [] [] [.inl 0, .inl 3] [.inl 1],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 0, .inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h0
    · exact h2
  · change ∀ a ∈ ([.inl 1] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h1

theorem exclude54 : ¬ (D G r 0 2 ∧ D G r 1 3 ∧ B G r 0 3) := by
  rintro ⟨h0, h1, ⟨s0, v0, l0, r0⟩⟩
  have hd : discrepancy (four [.inr 0] [] [.inl 0] [.inl 1, .inr 0]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 (r 0),four [.inr 0] [] [.inl 0] [.inl 1, .inr 0],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0
  · change ∀ a ∈ ([.inl 1, .inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h1
    · exact ⟨v0, r0⟩

theorem exclude55 : ¬ (D G r 0 2 ∧ D G r 2 3 ∧ D G r 3 1) := by
  rintro ⟨h0, h1, h2⟩
  have hd : discrepancy (four [] [.inl 3] [.inl 0] [.inl 2]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two (r 0) (r 0),four [] [.inl 3] [.inl 0] [.inl 2],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h2
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0
  · change ∀ a ∈ ([.inl 2] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h1

theorem exclude56 : ¬ (D G r 0 2 ∧ D G r 3 1 ∧ D G r 3 2) := by
  rintro ⟨h0, h1, h2⟩
  have hd : discrepancy (four [] [.inl 3] [.inl 0, .inl 3] []) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two (r 0) (r 0),four [] [.inl 3] [.inl 0, .inl 3] [],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h1
  · change ∀ a ∈ ([.inl 0, .inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h0
    · exact h2
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)

theorem exclude57 : ¬ (D G r 0 2 ∧ D G r 3 1 ∧ B G r 2 3) := by
  rintro ⟨h0, h1, ⟨s0, v0, l0, r0⟩⟩
  have hd : discrepancy (four [] [.inl 3] [.inl 0, .inr 0] [.inr 0]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 (r 0),four [] [.inl 3] [.inl 0, .inr 0] [.inr 0],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h1
  · change ∀ a ∈ ([.inl 0, .inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h0
    · exact ⟨v0, l0⟩
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, r0⟩

theorem exclude58 : ¬ (D G r 0 2 ∧ D G r 3 2 ∧ B G r 1 3) := by
  rintro ⟨h0, h1, ⟨s0, v0, l0, r0⟩⟩
  have hd : discrepancy (four [] [.inr 0] [.inl 0, .inl 3] [.inr 0]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 (r 0),four [] [.inr 0] [.inl 0, .inl 3] [.inr 0],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · change ∀ a ∈ ([.inl 0, .inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h0
    · exact h1
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, r0⟩

theorem exclude59 : ¬ (D G r 0 2 ∧ B G r 0 3 ∧ B G r 1 3) := by
  rintro ⟨h0, ⟨s0, v0, l0, r0⟩, ⟨s1, v1, l1, r1⟩⟩
  have hd : discrepancy (four [.inr 0] [.inr 1] [.inl 0] [.inr 0, .inr 1]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 s1,four [.inr 0] [.inr 1] [.inl 0] [.inr 0, .inr 1],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · change ∀ a ∈ ([.inr 1] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v1, l1⟩
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0
  · change ∀ a ∈ ([.inr 0, .inr 1] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact ⟨v0, r0⟩
    · exact ⟨v1, r1⟩

theorem exclude60 : ¬ (D G r 0 3 ∧ D G r 1 3 ∧ D G r 2 0) := by
  rintro ⟨h0, h1, h2⟩
  have hd : discrepancy (four [.inl 2] [] [] [.inl 0, .inl 1]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two (r 0) (r 0),four [.inl 2] [] [] [.inl 0, .inl 1],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · change ∀ a ∈ ([.inl 2] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h2
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 0, .inl 1] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h0
    · exact h1

theorem exclude61 : ¬ (D G r 0 3 ∧ D G r 1 3 ∧ D G r 3 2) := by
  rintro ⟨h0, h1, h2⟩
  have hd : discrepancy (four [] [] [.inl 3] [.inl 0, .inl 1]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two (r 0) (r 0),four [] [] [.inl 3] [.inl 0, .inl 1],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h2
  · change ∀ a ∈ ([.inl 0, .inl 1] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h0
    · exact h1

theorem exclude62 : ¬ (D G r 0 3 ∧ D G r 1 3 ∧ B G r 0 2) := by
  rintro ⟨h0, h1, ⟨s0, v0, l0, r0⟩⟩
  have hd : discrepancy (four [.inr 0] [] [.inr 0] [.inl 0, .inl 1]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 (r 0),four [.inr 0] [] [.inr 0] [.inl 0, .inl 1],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, r0⟩
  · change ∀ a ∈ ([.inl 0, .inl 1] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h0
    · exact h1

theorem exclude63 : ¬ (D G r 0 3 ∧ D G r 2 0 ∧ D G r 3 1) := by
  rintro ⟨h0, h1, h2⟩
  have hd : discrepancy (four [.inl 2] [.inl 3] [] [.inl 0]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two (r 0) (r 0),four [.inl 2] [.inl 3] [] [.inl 0],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · change ∀ a ∈ ([.inl 2] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h1
  · change ∀ a ∈ ([.inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h2
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0

theorem exclude64 : ¬ (D G r 0 3 ∧ D G r 2 0 ∧ B G r 1 3) := by
  rintro ⟨h0, h1, ⟨s0, v0, l0, r0⟩⟩
  have hd : discrepancy (four [.inl 2] [.inr 0] [] [.inl 0, .inr 0]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 (r 0),four [.inl 2] [.inr 0] [] [.inl 0, .inr 0],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · change ∀ a ∈ ([.inl 2] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h1
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 0, .inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h0
    · exact ⟨v0, r0⟩

theorem exclude65 : ¬ (D G r 0 3 ∧ D G r 2 1 ∧ D G r 3 2) := by
  rintro ⟨h0, h1, h2⟩
  have hd : discrepancy (four [] [.inl 2] [.inl 3] [.inl 0]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two (r 0) (r 0),four [] [.inl 2] [.inl 3] [.inl 0],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 2] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h1
  · change ∀ a ∈ ([.inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h2
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0

theorem exclude66 : ¬ (D G r 0 3 ∧ D G r 2 3 ∧ D G r 3 1) := by
  rintro ⟨h0, h1, h2⟩
  have hd : discrepancy (four [] [.inl 3] [] [.inl 0, .inl 2]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two (r 0) (r 0),four [] [.inl 3] [] [.inl 0, .inl 2],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h2
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 0, .inl 2] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h0
    · exact h1

theorem exclude67 : ¬ (D G r 0 3 ∧ D G r 3 1 ∧ D G r 3 2) := by
  rintro ⟨h0, h1, h2⟩
  have hd : discrepancy (four [] [.inl 3] [.inl 3] [.inl 0]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two (r 0) (r 0),four [] [.inl 3] [.inl 3] [.inl 0],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h1
  · change ∀ a ∈ ([.inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h2
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0

theorem exclude68 : ¬ (D G r 0 3 ∧ D G r 3 1 ∧ B G r 0 2) := by
  rintro ⟨h0, h1, ⟨s0, v0, l0, r0⟩⟩
  have hd : discrepancy (four [.inr 0] [.inl 3] [.inr 0] [.inl 0]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 (r 0),four [.inr 0] [.inl 3] [.inr 0] [.inl 0],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · change ∀ a ∈ ([.inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h1
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, r0⟩
  · change ∀ a ∈ ([.inl 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0

theorem exclude69 : ¬ (D G r 0 3 ∧ D G r 3 1 ∧ B G r 2 3) := by
  rintro ⟨h0, h1, ⟨s0, v0, l0, r0⟩⟩
  have hd : discrepancy (four [] [.inl 3] [.inr 0] [.inl 0, .inr 0]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 (r 0),four [] [.inl 3] [.inr 0] [.inl 0, .inr 0],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h1
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · change ∀ a ∈ ([.inl 0, .inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h0
    · exact ⟨v0, r0⟩

theorem exclude70 : ¬ (D G r 0 3 ∧ D G r 3 2 ∧ B G r 1 3) := by
  rintro ⟨h0, h1, ⟨s0, v0, l0, r0⟩⟩
  have hd : discrepancy (four [] [.inr 0] [.inl 3] [.inl 0, .inr 0]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 (r 0),four [] [.inr 0] [.inl 3] [.inl 0, .inr 0],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · change ∀ a ∈ ([.inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h1
  · change ∀ a ∈ ([.inl 0, .inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h0
    · exact ⟨v0, r0⟩

theorem exclude71 : ¬ (D G r 0 3 ∧ B G r 0 2 ∧ B G r 1 3) := by
  rintro ⟨h0, ⟨s0, v0, l0, r0⟩, ⟨s1, v1, l1, r1⟩⟩
  have hd : discrepancy (four [.inr 0] [.inr 1] [.inr 0] [.inl 0, .inr 1]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 s1,four [.inr 0] [.inr 1] [.inr 0] [.inl 0, .inr 1],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · change ∀ a ∈ ([.inr 1] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v1, l1⟩
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, r0⟩
  · change ∀ a ∈ ([.inl 0, .inr 1] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h0
    · exact ⟨v1, r1⟩

theorem exclude72 : ¬ (D G r 1 3 ∧ D G r 3 2 ∧ B G r 0 2) := by
  rintro ⟨h0, h1, ⟨s0, v0, l0, r0⟩⟩
  have hd : discrepancy (four [.inr 0] [] [.inl 3, .inr 0] [.inl 1]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 (r 0),four [.inr 0] [] [.inl 3, .inr 0] [.inl 1],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 3, .inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h1
    · exact ⟨v0, r0⟩
  · change ∀ a ∈ ([.inl 1] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0

theorem exclude73 : ¬ (D G r 1 3 ∧ D G r 3 2 ∧ B G r 0 3) := by
  rintro ⟨h0, h1, ⟨s0, v0, l0, r0⟩⟩
  have hd : discrepancy (four [.inr 0] [] [.inl 3] [.inl 1, .inr 0]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 (r 0),four [.inr 0] [] [.inl 3] [.inl 1, .inr 0],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h1
  · change ∀ a ∈ ([.inl 1, .inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h0
    · exact ⟨v0, r0⟩

theorem exclude74 : ¬ (D G r 2 1 ∧ D G r 2 3 ∧ D G r 3 1) := by
  rintro ⟨h0, h1, h2⟩
  have hd : discrepancy (four [] [.inl 2, .inl 3] [] [.inl 2]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two (r 0) (r 0),four [] [.inl 2, .inl 3] [] [.inl 2],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 2, .inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h0
    · exact h2
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 2] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h1

theorem exclude75 : ¬ (D G r 2 1 ∧ D G r 3 1 ∧ D G r 3 2) := by
  rintro ⟨h0, h1, h2⟩
  have hd : discrepancy (four [] [.inl 2, .inl 3] [.inl 3] []) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two (r 0) (r 0),four [] [.inl 2, .inl 3] [.inl 3] [],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 2, .inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h0
    · exact h1
  · change ∀ a ∈ ([.inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h2
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)

theorem exclude76 : ¬ (D G r 2 1 ∧ D G r 3 1 ∧ B G r 2 3) := by
  rintro ⟨h0, h1, ⟨s0, v0, l0, r0⟩⟩
  have hd : discrepancy (four [] [.inl 2, .inl 3] [.inr 0] [.inr 0]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 (r 0),four [] [.inl 2, .inl 3] [.inr 0] [.inr 0],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 2, .inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h0
    · exact h1
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, r0⟩

theorem exclude77 : ¬ (D G r 2 1 ∧ D G r 3 2 ∧ B G r 1 3) := by
  rintro ⟨h0, h1, ⟨s0, v0, l0, r0⟩⟩
  have hd : discrepancy (four [] [.inl 2, .inr 0] [.inl 3] [.inr 0]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 (r 0),four [] [.inl 2, .inr 0] [.inl 3] [.inr 0],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 2, .inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h0
    · exact ⟨v0, l0⟩
  · change ∀ a ∈ ([.inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h1
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, r0⟩

theorem exclude78 : ¬ (D G r 2 3 ∧ D G r 3 1 ∧ B G r 1 2) := by
  rintro ⟨h0, h1, ⟨s0, v0, l0, r0⟩⟩
  have hd : discrepancy (four [] [.inl 3, .inr 0] [.inr 0] [.inl 2]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 (r 0),four [] [.inl 3, .inr 0] [.inr 0] [.inl 2],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)
  · change ∀ a ∈ ([.inl 3, .inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h1
    · exact ⟨v0, l0⟩
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, r0⟩
  · change ∀ a ∈ ([.inl 2] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0

theorem exclude79 : ¬ (D G r 3 1 ∧ D G r 3 2 ∧ B G r 0 2) := by
  rintro ⟨h0, h1, ⟨s0, v0, l0, r0⟩⟩
  have hd : discrepancy (four [.inr 0] [.inl 3] [.inl 3, .inr 0] []) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 (r 0),four [.inr 0] [.inl 3] [.inl 3, .inr 0] [],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · change ∀ a ∈ ([.inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0
  · change ∀ a ∈ ([.inl 3, .inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h1
    · exact ⟨v0, r0⟩
  · exact fun _ h => nomatch (show _ ∈ ([] : List Sig) from h)

theorem exclude80 : ¬ (D G r 3 1 ∧ B G r 0 2 ∧ B G r 2 3) := by
  rintro ⟨h0, ⟨s0, v0, l0, r0⟩, ⟨s1, v1, l1, r1⟩⟩
  have hd : discrepancy (four [.inr 0] [.inl 3] [.inr 0, .inr 1] [.inr 1]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 s1,four [.inr 0] [.inl 3] [.inr 0, .inr 1] [.inr 1],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · change ∀ a ∈ ([.inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0
  · change ∀ a ∈ ([.inr 0, .inr 1] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact ⟨v0, r0⟩
    · exact ⟨v1, l1⟩
  · change ∀ a ∈ ([.inr 1] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v1, r1⟩

theorem exclude81 : ¬ (D G r 3 2 ∧ B G r 0 2 ∧ B G r 1 3) := by
  rintro ⟨h0, ⟨s0, v0, l0, r0⟩, ⟨s1, v1, l1, r1⟩⟩
  have hd : discrepancy (four [.inr 0] [.inr 1] [.inl 3, .inr 0] [.inr 1]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 s1,four [.inr 0] [.inr 1] [.inl 3, .inr 0] [.inr 1],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · change ∀ a ∈ ([.inr 1] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v1, l1⟩
  · change ∀ a ∈ ([.inl 3, .inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact h0
    · exact ⟨v0, r0⟩
  · change ∀ a ∈ ([.inr 1] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v1, r1⟩

theorem exclude82 : ¬ (D G r 3 2 ∧ B G r 0 3 ∧ B G r 1 3) := by
  rintro ⟨h0, ⟨s0, v0, l0, r0⟩, ⟨s1, v1, l1, r1⟩⟩
  have hd : discrepancy (four [.inr 0] [.inr 1] [.inl 3] [.inr 0, .inr 1]) = true := by decide +kernel
  refine no_witness ⟨G,ac,r,inj,two s0 s1,four [.inr 0] [.inr 1] [.inl 3] [.inr 0, .inr 1],?_⟩ hv hd
  rw [all4]
  refine ⟨?_,?_,?_,?_⟩
  · change ∀ a ∈ ([.inr 0] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v0, l0⟩
  · change ∀ a ∈ ([.inr 1] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact ⟨v1, l1⟩
  · change ∀ a ∈ ([.inl 3] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    · exact h0
  · change ∀ a ∈ ([.inr 0, .inr 1] : List Sig), _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl|rfl)
    · exact ⟨v0, r0⟩
    · exact ⟨v1, r1⟩

end

end

/- Separating the roles. For each side of a cut, include the hidden
ancestors that can feed a role on that side. Closure off the conditioning
set and absence of a shared hidden origin imply separation in the
ancestral moral graph. This also works after cutting arrows out of U. -/
noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
section
variable {I : Type} [Fintype I] [DecidableEq I]

-- A parent-closed predicate contains the iterated ancestral closure.
theorem ancestor_bound {G : Graph I} {s : Finset I} {A : I → Prop}
    (hs : ∀ i ∈ s, A i) (hc : ∀ i j, i ∈ G j → A j → A i) :
    ∀ i ∈ ancestors G s, A i := by
  suffices ∀ m : ℕ, ∀ i ∈ (addParents G)^[m] s, A i from this _
  intro m
  induction m with
  | zero => exact hs
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    intro i hi
    rcases mem_union.mp hi with h | h
    · exact ih i h
    obtain ⟨j,hj,hij⟩ := (mem_filter.mp h).2
    exact hc i j hij (ih j hj)

def ClosedOff (G : Graph I) (Z : Finset I) (A : I → Prop) :=
  ∀ i j, i ∈ G j → i ∉ Z → A j → A i

theorem sep_dir_bound {G : Graph I} {x y : I} {Z : Finset I} {A E : I → Prop}
    (hx : A x) (hy : E y) (hz : ∀ i ∈ Z, A i ∨ E i)
    (ha : ClosedOff G Z A) (he : ClosedOff G Z E)
    (hd : ∀ i, A i → E i → False) :
    DSepDir G {x} {y} Z := by
  let S := ancestors G ({x} ∪ {y} ∪ Z)
  have cover : ∀ i ∈ S, A i ∨ E i := by
    apply ancestor_bound
    · intro i hi
      simp only [mem_union,mem_singleton] at hi
      rcases hi with (rfl | rfl) | h
      · exact Or.inl hx
      · exact Or.inr hy
      · exact hz _ h
    · intro i j hij h
      by_cases hi : i ∈ Z
      · exact hz i hi
      · exact h.imp (ha i j hij hi) (he i j hij hi)
  have step : ∀ i j, A i → i ∉ Z → j ∉ Z → moralAdj G S i j → A j := by
    rintro i j hi iz jz ⟨_,hj,h⟩
    rcases h with h | h | ⟨k,hk,ik,jk⟩
    · exact ha j i h jz hi
    · exact (cover _ hj).resolve_right fun hj' => hd _ hi (he _ _ h iz hj')
    · exact ha j k jk jz ((cover _ hk).resolve_right fun hk' => hd _ hi (he _ _ ik iz hk'))
  have reach : ∀ m : ℕ, ∀ i ∈ (addNeighbours G S Z)^[m] ({x} \ Z), A i ∧ i ∉ Z := by
    intro m
    induction m with
    | zero =>
      intro i hi
      obtain ⟨h,h'⟩ := mem_sdiff.mp hi
      rw [mem_singleton] at h
      exact ⟨h.symm ▸ hx,h'⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      intro i hi
      rcases mem_union.mp hi with h | h
      · exact ih i h
      obtain ⟨iz,j,hj,hji⟩ := (mem_filter.mp h).2
      exact ⟨step j i (ih _ hj).1 (ih _ hj).2 iz hji, iz⟩
  apply disjoint_left.mpr
  intro i hi hj
  have e := mem_singleton.mp (mem_sdiff.mp hj).1
  exact hd i (reach _ _ hi).1 (e.symm ▸ hy)

variable {G : Graph I} {r : R → I}

def side (G : Graph I) (r : R → I) (L : Finset R) (i : I) :=
  ∃ a ∈ L, r a = i ∨ (Hidden r i ∧ Feed G r i a)

omit [Fintype I] [DecidableEq I] in
theorem on_side {L : Finset R} {a : R} (ha : a ∈ L) : side G r L (r a) :=
  ⟨a,ha,Or.inl rfl⟩

def Boundary (G : Graph I) (r : R → I) (U Z L : Finset R) :=
  ∀ a b : R, a ∉ L → a ∉ U → a ∉ Z → b ∈ L → ¬ D G r a b

omit [Fintype I] in
theorem side_closed {U Z L : Finset R} (h : Boundary G r U Z L) :
    ClosedOff (under G (U.image r)) (Z.image r) (side G r L) := by
  rintro i j hij iz ⟨b,hb,hj⟩
  obtain ⟨ig,iu⟩ := mem_sdiff.mp hij
  have f : Feed G r i b := by
    rcases hj with e | ⟨hh,k,hk,hc⟩
    · subst j; exact ⟨i,ig,.start⟩
    · have aux : ∀ w, Carry G r j w → Carry G r i w := by
        intro w hw
        induction hw with
        | start => exact .copy .start ig hh
        | copy _ a b ih => exact .copy ih a b
      exact ⟨k,hk,aux _ hc⟩
  by_cases hv : Hidden r i
  · exact ⟨b,hb,Or.inr ⟨hv,f⟩⟩
  · unfold Hidden at hv
    obtain ⟨a,rfl⟩ := not_not.mp hv
    apply on_side
    by_contra hn
    exact h a b hn (fun e => iu (mem_image_of_mem _ e)) (fun e => iz (mem_image_of_mem _ e)) hb f

omit [Fintype I] [DecidableEq I] in
theorem flipB {a b : R} (h : B G r a b) : B G r b a := by
  obtain ⟨i,hi,h1,h2⟩ := h
  exact ⟨i,hi,h2,h1⟩

def NoFork (G : Graph I) (r : R → I) (L K : Finset R) :=
  ∀ a b : R, a ∈ L → b ∈ K → ¬ B G r a b

theorem cut_sep (G : Graph I) (r : R → I) (hr : Function.Injective r)
    (U Z L K : Finset R) (x y : R) (hx : x ∈ L) (hy : y ∈ K)
    (hz : Z ⊆ L ∪ K) (hd : Disjoint L K)
    (hL : Boundary G r U Z L) (hK : Boundary G r U Z K) (hf : NoFork G r L K) :
    DSep (under G (U.image r)) {r x} {r y} (Z.image r) := by
  have h : ∀ i, side G r L i → side G r K i → False := by
    rintro i ⟨a,ha,h1⟩ ⟨b,hb,h2⟩
    rcases h1 with e | ⟨hi,h1⟩ <;> rcases h2 with e' | ⟨hi',h2⟩
    · exact disjoint_left.mp hd ha ((hr (e.trans e'.symm)).symm ▸ hb)
    · exact hi' ⟨a,e⟩
    · exact hi ⟨b,e'⟩
    · exact hf a b ha hb ⟨i,hi,h1,h2⟩
  have c : ∀ i ∈ Z.image r, side G r L i ∨ side G r K i := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (mem_union.mp (hz hj)).imp on_side on_side
  exact ⟨sep_dir_bound (on_side hx) (on_side hy) c (side_closed hL) (side_closed hK) h,
    sep_dir_bound (on_side hy) (on_side hx) (fun i hi => (c i hi).symm)
      (side_closed hK) (side_closed hL) (fun i e a => h i a e)⟩

theorem cut_anc (G : Graph I) (r : R → I) (hr : Function.Injective r)
    (L : Finset R) (x y : R) (hx : x ∉ L) (hy : y ∈ L)
    (hL : Boundary G r ∅ ∅ L) : r x ∉ ancestors G {r y} := by
  have hc := side_closed hL
  rw [image_empty, under_empty] at hc
  have h := ancestor_bound (s := {r y}) (G := G) (A := side G r L)
    (by simpa only [mem_singleton,forall_eq] using (on_side (G := G) (r := r) hy))
    (fun i j e => hc i j e (notMem_empty _))
  intro he
  obtain ⟨a,ha,h1⟩ := h _ he
  rcases h1 with h1 | h1
  · exact hx (hr h1 ▸ ha)
  · exact h1.1 ⟨x,rfl⟩
end

end

/- Apply the cut lemmas to specific partitions of the four roles.
The first index identifies the fact being proved, in order
0 AB, 1 BY|A, 2 T outside An(A), 3 TY|A under T, 4 AY|T,
5 TY under T, 6 AY|B, 7 T outside An(Y), 8 TY|A, 9 AT|Y.
The final proof splits on path and fork existence and uses the
obstructions to establish the required cuts. -/
noncomputable section

set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

section
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}
variable (hr : Function.Injective r)
include hr

theorem cut0_0 : (¬ D G r 0 2 ∧ ¬ D G r 0 3 ∧ ¬ D G r 1 2 ∧ ¬ D G r 1 3 ∧ ¬ D G r 2 3 ∧ ¬ D G r 3 2 ∧ ¬ B G r 2 3) → DSep G {r 2} {r 3} ∅ := by
  rintro ⟨hd02, hd03, hd12, hd13, hd23, hd32, hb23⟩
  simpa only [image_empty,image_singleton,under_empty] using
    (cut_sep G r hr ∅ ∅ {2} {3} 2 3
      (by decide) (by decide) (by decide) (by decide)
      (by simp [Boundary, all4]; grind only)
      (by simp [Boundary, all4]; grind only)
      (by simp [NoFork]; grind only [flipB]))

theorem cut0_2 : (¬ D G r 0 1 ∧ ¬ D G r 0 2 ∧ ¬ D G r 0 3 ∧ ¬ D G r 1 2 ∧ ¬ D G r 2 1 ∧ ¬ D G r 2 3 ∧ ¬ D G r 3 2 ∧ ¬ B G r 1 2 ∧ ¬ B G r 2 3) → DSep G {r 2} {r 3} ∅ := by
  rintro ⟨hd01, hd02, hd03, hd12, hd21, hd23, hd32, hb12, hb23⟩
  simpa only [image_empty,image_singleton,under_empty] using
    (cut_sep G r hr ∅ ∅ {2} {1,3} 2 3
      (by decide) (by decide) (by decide) (by decide)
      (by simp [Boundary, all4]; grind only)
      (by simp [Boundary, all4]; grind only)
      (by simp [NoFork]; grind only [flipB]))

theorem cut0_3 : (¬ D G r 0 3 ∧ ¬ D G r 1 0 ∧ ¬ D G r 1 2 ∧ ¬ D G r 1 3 ∧ ¬ D G r 2 3 ∧ ¬ D G r 3 0 ∧ ¬ D G r 3 2 ∧ ¬ B G r 0 3 ∧ ¬ B G r 2 3) → DSep G {r 2} {r 3} ∅ := by
  rintro ⟨hd03, hd10, hd12, hd13, hd23, hd30, hd32, hb03, hb23⟩
  simpa only [image_empty,image_singleton,under_empty] using
    (cut_sep G r hr ∅ ∅ {0,2} {3} 2 3
      (by decide) (by decide) (by decide) (by decide)
      (by simp [Boundary, all4]; grind only)
      (by simp [Boundary, all4]; grind only)
      (by simp [NoFork]; grind only [flipB]))

theorem cut0_5 : (¬ D G r 0 1 ∧ ¬ D G r 0 3 ∧ ¬ D G r 1 0 ∧ ¬ D G r 1 2 ∧ ¬ D G r 2 1 ∧ ¬ D G r 2 3 ∧ ¬ D G r 3 0 ∧ ¬ D G r 3 2 ∧ ¬ B G r 0 1 ∧ ¬ B G r 0 3 ∧ ¬ B G r 1 2 ∧ ¬ B G r 2 3) → DSep G {r 2} {r 3} ∅ := by
  rintro ⟨hd01, hd03, hd10, hd12, hd21, hd23, hd30, hd32, hb01, hb03, hb12, hb23⟩
  simpa only [image_empty,image_singleton,under_empty] using
    (cut_sep G r hr ∅ ∅ {0,2} {1,3} 2 3
      (by decide) (by decide) (by decide) (by decide)
      (by simp [Boundary, all4]; grind only)
      (by simp [Boundary, all4]; grind only)
      (by simp [NoFork]; grind only [flipB]))

theorem cut0_6 : (¬ D G r 0 2 ∧ ¬ D G r 1 0 ∧ ¬ D G r 1 2 ∧ ¬ D G r 1 3 ∧ ¬ D G r 2 0 ∧ ¬ D G r 2 3 ∧ ¬ D G r 3 2 ∧ ¬ B G r 0 2 ∧ ¬ B G r 2 3) → DSep G {r 2} {r 3} ∅ := by
  rintro ⟨hd02, hd10, hd12, hd13, hd20, hd23, hd32, hb02, hb23⟩
  simpa only [image_empty,image_singleton,under_empty] using
    (cut_sep G r hr ∅ ∅ {2} {0,3} 2 3
      (by decide) (by decide) (by decide) (by decide)
      (by simp [Boundary, all4]; grind only)
      (by simp [Boundary, all4]; grind only)
      (by simp [NoFork]; grind only [flipB]))

theorem cut0_8 : (¬ D G r 0 2 ∧ ¬ D G r 1 2 ∧ ¬ D G r 2 0 ∧ ¬ D G r 2 1 ∧ ¬ D G r 2 3 ∧ ¬ D G r 3 2 ∧ ¬ B G r 0 2 ∧ ¬ B G r 1 2 ∧ ¬ B G r 2 3) → DSep G {r 2} {r 3} ∅ := by
  rintro ⟨hd02, hd12, hd20, hd21, hd23, hd32, hb02, hb12, hb23⟩
  simpa only [image_empty,image_singleton,under_empty] using
    (cut_sep G r hr ∅ ∅ {2} {0,1,3} 2 3
      (by decide) (by decide) (by decide) (by decide)
      (by simp [Boundary, all4]; grind only)
      (by simp [Boundary, all4]; grind only)
      (by simp [NoFork]; grind only [flipB]))

theorem cut1_0 : (¬ D G r 0 1 ∧ ¬ D G r 0 2 ∧ ¬ D G r 0 3 ∧ ¬ D G r 1 2 ∧ ¬ D G r 1 3 ∧ ¬ D G r 3 1 ∧ ¬ B G r 1 2 ∧ ¬ B G r 1 3) → DSep G {r 3} {r 1} {r 2} := by
  rintro ⟨hd01, hd02, hd03, hd12, hd13, hd31, hb12, hb13⟩
  simpa only [image_empty,image_singleton,under_empty] using
    (cut_sep G r hr ∅ {2} {2,3} {1} 3 1
      (by decide) (by decide) (by decide) (by decide)
      (by simp [Boundary, all4]; grind only)
      (by simp [Boundary, all4]; grind only)
      (by simp [NoFork]; grind only [flipB]))

theorem cut1_2 : (¬ D G r 0 1 ∧ ¬ D G r 1 0 ∧ ¬ D G r 1 2 ∧ ¬ D G r 1 3 ∧ ¬ D G r 3 1 ∧ ¬ B G r 0 1 ∧ ¬ B G r 1 2 ∧ ¬ B G r 1 3) → DSep G {r 3} {r 1} {r 2} := by
  rintro ⟨hd01, hd10, hd12, hd13, hd31, hb01, hb12, hb13⟩
  simpa only [image_empty,image_singleton,under_empty] using
    (cut_sep G r hr ∅ {2} {0,2,3} {1} 3 1
      (by decide) (by decide) (by decide) (by decide)
      (by simp [Boundary, all4]; grind only)
      (by simp [Boundary, all4]; grind only)
      (by simp [NoFork]; grind only [flipB]))

theorem cut1_3 : (¬ D G r 0 1 ∧ ¬ D G r 0 2 ∧ ¬ D G r 1 0 ∧ ¬ D G r 1 3 ∧ ¬ D G r 3 1 ∧ ¬ D G r 3 2 ∧ ¬ B G r 0 1 ∧ ¬ B G r 0 2 ∧ ¬ B G r 1 3 ∧ ¬ B G r 2 3) → DSep G {r 3} {r 1} {r 2} := by
  rintro ⟨hd01, hd02, hd10, hd13, hd31, hd32, hb01, hb02, hb13, hb23⟩
  simpa only [image_empty,image_singleton,under_empty] using
    (cut_sep G r hr ∅ {2} {0,3} {1,2} 3 1
      (by decide) (by decide) (by decide) (by decide)
      (by simp [Boundary, all4]; grind only)
      (by simp [Boundary, all4]; grind only)
      (by simp [NoFork]; grind only [flipB]))

theorem cut1_4 : (¬ D G r 0 2 ∧ ¬ D G r 0 3 ∧ ¬ D G r 1 2 ∧ ¬ D G r 1 3 ∧ ¬ D G r 3 0 ∧ ¬ D G r 3 1 ∧ ¬ B G r 0 2 ∧ ¬ B G r 0 3 ∧ ¬ B G r 1 2 ∧ ¬ B G r 1 3) → DSep G {r 3} {r 1} {r 2} := by
  rintro ⟨hd02, hd03, hd12, hd13, hd30, hd31, hb02, hb03, hb12, hb13⟩
  simpa only [image_empty,image_singleton,under_empty] using
    (cut_sep G r hr ∅ {2} {2,3} {0,1} 3 1
      (by decide) (by decide) (by decide) (by decide)
      (by simp [Boundary, all4]; grind only)
      (by simp [Boundary, all4]; grind only)
      (by simp [NoFork]; grind only [flipB]))

theorem cut1_5 : (¬ D G r 0 3 ∧ ¬ D G r 1 3 ∧ ¬ D G r 3 0 ∧ ¬ D G r 3 1 ∧ ¬ D G r 3 2 ∧ ¬ B G r 0 3 ∧ ¬ B G r 1 3 ∧ ¬ B G r 2 3) → DSep G {r 3} {r 1} {r 2} := by
  rintro ⟨hd03, hd13, hd30, hd31, hd32, hb03, hb13, hb23⟩
  simpa only [image_empty,image_singleton,under_empty] using
    (cut_sep G r hr ∅ {2} {3} {0,1,2} 3 1
      (by decide) (by decide) (by decide) (by decide)
      (by simp [Boundary, all4]; grind only)
      (by simp [Boundary, all4]; grind only)
      (by simp [NoFork]; grind only [flipB]))

theorem cut2_0 : (¬ D G r 0 2 ∧ ¬ D G r 1 2 ∧ ¬ D G r 3 2) → r 0 ∉ ancestors G {r 2} := by
  rintro ⟨hd02, hd12, hd32⟩
  exact cut_anc G r hr {2} 0 2 (by decide) (by decide) (by simp [Boundary, all4]; grind only)

theorem cut2_1 : (¬ D G r 0 2 ∧ ¬ D G r 0 3 ∧ ¬ D G r 1 2 ∧ ¬ D G r 1 3) → r 0 ∉ ancestors G {r 2} := by
  rintro ⟨hd02, hd03, hd12, hd13⟩
  exact cut_anc G r hr {2,3} 0 2 (by decide) (by decide) (by simp [Boundary, all4]; grind only)

theorem cut2_2 : (¬ D G r 0 1 ∧ ¬ D G r 0 2 ∧ ¬ D G r 3 1 ∧ ¬ D G r 3 2) → r 0 ∉ ancestors G {r 2} := by
  rintro ⟨hd01, hd02, hd31, hd32⟩
  exact cut_anc G r hr {1,2} 0 2 (by decide) (by decide) (by simp [Boundary, all4]; grind only)

theorem cut3_0 : (¬ D G r 1 0 ∧ ¬ D G r 1 2 ∧ ¬ D G r 3 0 ∧ ¬ D G r 3 1 ∧ ¬ D G r 3 2 ∧ ¬ B G r 0 1 ∧ ¬ B G r 1 2) → DSep (under G {r 0}) {r 0} {r 1} {r 2} := by
  rintro ⟨hd10, hd12, hd30, hd31, hd32, hb01, hb12⟩
  simpa only [image_empty,image_singleton,under_empty] using
    (cut_sep G r hr {0} {2} {0,2} {1} 0 1
      (by decide) (by decide) (by decide) (by decide)
      (by simp [Boundary, all4]; grind only)
      (by simp [Boundary, all4]; grind only)
      (by simp [NoFork]; grind only [flipB]))

theorem cut3_1 : (¬ D G r 1 0 ∧ ¬ D G r 1 2 ∧ ¬ D G r 1 3 ∧ ¬ D G r 3 1 ∧ ¬ B G r 0 1 ∧ ¬ B G r 1 2 ∧ ¬ B G r 1 3) → DSep (under G {r 0}) {r 0} {r 1} {r 2} := by
  rintro ⟨hd10, hd12, hd13, hd31, hb01, hb12, hb13⟩
  simpa only [image_empty,image_singleton,under_empty] using
    (cut_sep G r hr {0} {2} {0,2,3} {1} 0 1
      (by decide) (by decide) (by decide) (by decide)
      (by simp [Boundary, all4]; grind only)
      (by simp [Boundary, all4]; grind only)
      (by simp [NoFork]; grind only [flipB]))

theorem cut3_2 : (¬ D G r 1 0 ∧ ¬ D G r 1 2 ∧ ¬ D G r 3 0 ∧ ¬ D G r 3 2 ∧ ¬ B G r 0 1 ∧ ¬ B G r 0 3 ∧ ¬ B G r 1 2 ∧ ¬ B G r 2 3) → DSep (under G {r 0}) {r 0} {r 1} {r 2} := by
  rintro ⟨hd10, hd12, hd30, hd32, hb01, hb03, hb12, hb23⟩
  simpa only [image_empty,image_singleton,under_empty] using
    (cut_sep G r hr {0} {2} {0,2} {1,3} 0 1
      (by decide) (by decide) (by decide) (by decide)
      (by simp [Boundary, all4]; grind only)
      (by simp [Boundary, all4])
      (by simp [NoFork]; grind only [flipB]))

theorem cut3_3 : (¬ D G r 1 0 ∧ ¬ D G r 3 0 ∧ ¬ D G r 3 1 ∧ ¬ D G r 3 2 ∧ ¬ B G r 0 1 ∧ ¬ B G r 0 2) → DSep (under G {r 0}) {r 0} {r 1} {r 2} := by
  rintro ⟨hd10, hd30, hd31, hd32, hb01, hb02⟩
  simpa only [image_empty,image_singleton,under_empty] using
    (cut_sep G r hr {0} {2} {0} {1,2} 0 1
      (by decide) (by decide) (by decide) (by decide)
      (by simp [Boundary, all4]; grind only)
      (by simp [Boundary, all4]; grind only)
      (by simp [NoFork]; grind only [flipB]))

theorem cut3_4 : (¬ D G r 1 0 ∧ ¬ D G r 1 3 ∧ ¬ D G r 3 1 ∧ ¬ D G r 3 2 ∧ ¬ B G r 0 1 ∧ ¬ B G r 0 2 ∧ ¬ B G r 1 3 ∧ ¬ B G r 2 3) → DSep (under G {r 0}) {r 0} {r 1} {r 2} := by
  rintro ⟨hd10, hd13, hd31, hd32, hb01, hb02, hb13, hb23⟩
  simpa only [image_empty,image_singleton,under_empty] using
    (cut_sep G r hr {0} {2} {0,3} {1,2} 0 1
      (by decide) (by decide) (by decide) (by decide)
      (by simp [Boundary, all4]; grind only)
      (by simp [Boundary, all4]; grind only)
      (by simp [NoFork]; grind only [flipB]))

theorem cut3_5 : (¬ D G r 1 0 ∧ ¬ D G r 3 0 ∧ ¬ B G r 0 1 ∧ ¬ B G r 0 2 ∧ ¬ B G r 0 3) → DSep (under G {r 0}) {r 0} {r 1} {r 2} := by
  rintro ⟨hd10, hd30, hb01, hb02, hb03⟩
  simpa only [image_empty,image_singleton,under_empty] using
    (cut_sep G r hr {0} {2} {0} {1,2,3} 0 1
      (by decide) (by decide) (by decide) (by decide)
      (by simp [Boundary, all4]; grind only)
      (by simp [Boundary, all4])
      (by simp [NoFork]; grind only [flipB]))

theorem cut4_0 : (¬ D G r 1 0 ∧ ¬ D G r 1 2 ∧ ¬ D G r 2 1 ∧ ¬ D G r 3 0 ∧ ¬ D G r 3 1 ∧ ¬ D G r 3 2 ∧ ¬ B G r 0 1 ∧ ¬ B G r 1 2) → DSep G {r 2} {r 1} {r 0} := by
  rintro ⟨hd10, hd12, hd21, hd30, hd31, hd32, hb01, hb12⟩
  simpa only [image_empty,image_singleton,under_empty] using
    (cut_sep G r hr ∅ {0} {0,2} {1} 2 1
      (by decide) (by decide) (by decide) (by decide)
      (by simp [Boundary, all4]; grind only)
      (by simp [Boundary, all4]; grind only)
      (by simp [NoFork]; grind only [flipB]))

theorem cut4_1 : (¬ D G r 1 0 ∧ ¬ D G r 1 2 ∧ ¬ D G r 1 3 ∧ ¬ D G r 2 1 ∧ ¬ D G r 3 1 ∧ ¬ B G r 0 1 ∧ ¬ B G r 1 2 ∧ ¬ B G r 1 3) → DSep G {r 2} {r 1} {r 0} := by
  rintro ⟨hd10, hd12, hd13, hd21, hd31, hb01, hb12, hb13⟩
  simpa only [image_empty,image_singleton,under_empty] using
    (cut_sep G r hr ∅ {0} {0,2,3} {1} 2 1
      (by decide) (by decide) (by decide) (by decide)
      (by simp [Boundary, all4]; grind only)
      (by simp [Boundary, all4]; grind only)
      (by simp [NoFork]; grind only [flipB]))

theorem cut4_2 : (¬ D G r 1 0 ∧ ¬ D G r 1 2 ∧ ¬ D G r 2 1 ∧ ¬ D G r 2 3 ∧ ¬ D G r 3 0 ∧ ¬ D G r 3 2 ∧ ¬ B G r 0 1 ∧ ¬ B G r 0 3 ∧ ¬ B G r 1 2 ∧ ¬ B G r 2 3) → DSep G {r 2} {r 1} {r 0} := by
  rintro ⟨hd10, hd12, hd21, hd23, hd30, hd32, hb01, hb03, hb12, hb23⟩
  simpa only [image_empty,image_singleton,under_empty] using
    (cut_sep G r hr ∅ {0} {0,2} {1,3} 2 1
      (by decide) (by decide) (by decide) (by decide)
      (by simp [Boundary, all4]; grind only)
      (by simp [Boundary, all4]; grind only)
      (by simp [NoFork]; grind only [flipB]))

theorem cut5_0 : (¬ D G r 1 0 ∧ ¬ D G r 2 0 ∧ ¬ D G r 2 1 ∧ ¬ D G r 3 0 ∧ ¬ D G r 3 1 ∧ ¬ B G r 0 1) → DSep (under G {r 0}) {r 0} {r 1} ∅ := by
  rintro ⟨hd10, hd20, hd21, hd30, hd31, hb01⟩
  simpa only [image_empty,image_singleton,under_empty] using
    (cut_sep G r hr {0} ∅ {0} {1} 0 1
      (by decide) (by decide) (by decide) (by decide)
      (by simp [Boundary, all4]; grind only)
      (by simp [Boundary, all4]; grind only)
      (by simp [NoFork]; grind only [flipB]))

theorem cut5_3 : (¬ D G r 1 0 ∧ ¬ D G r 1 2 ∧ ¬ D G r 2 1 ∧ ¬ D G r 3 0 ∧ ¬ D G r 3 1 ∧ ¬ D G r 3 2 ∧ ¬ B G r 0 1 ∧ ¬ B G r 1 2) → DSep (under G {r 0}) {r 0} {r 1} ∅ := by
  rintro ⟨hd10, hd12, hd21, hd30, hd31, hd32, hb01, hb12⟩
  simpa only [image_empty,image_singleton,under_empty] using
    (cut_sep G r hr {0} ∅ {0,2} {1} 0 1
      (by decide) (by decide) (by decide) (by decide)
      (by simp [Boundary, all4]; grind only)
      (by simp [Boundary, all4]; grind only)
      (by simp [NoFork]; grind only [flipB]))

theorem cut5_4 : (¬ D G r 1 0 ∧ ¬ D G r 1 2 ∧ ¬ D G r 1 3 ∧ ¬ D G r 2 1 ∧ ¬ D G r 3 1 ∧ ¬ B G r 0 1 ∧ ¬ B G r 1 2 ∧ ¬ B G r 1 3) → DSep (under G {r 0}) {r 0} {r 1} ∅ := by
  rintro ⟨hd10, hd12, hd13, hd21, hd31, hb01, hb12, hb13⟩
  simpa only [image_empty,image_singleton,under_empty] using
    (cut_sep G r hr {0} ∅ {0,2,3} {1} 0 1
      (by decide) (by decide) (by decide) (by decide)
      (by simp [Boundary, all4]; grind only)
      (by simp [Boundary, all4]; grind only)
      (by simp [NoFork]; grind only [flipB]))

theorem cut5_5 : (¬ D G r 1 0 ∧ ¬ D G r 1 2 ∧ ¬ D G r 2 1 ∧ ¬ D G r 2 3 ∧ ¬ D G r 3 0 ∧ ¬ D G r 3 2 ∧ ¬ B G r 0 1 ∧ ¬ B G r 0 3 ∧ ¬ B G r 1 2 ∧ ¬ B G r 2 3) → DSep (under G {r 0}) {r 0} {r 1} ∅ := by
  rintro ⟨hd10, hd12, hd21, hd23, hd30, hd32, hb01, hb03, hb12, hb23⟩
  simpa only [image_empty,image_singleton,under_empty] using
    (cut_sep G r hr {0} ∅ {0,2} {1,3} 0 1
      (by decide) (by decide) (by decide) (by decide)
      (by simp [Boundary, all4]; grind only)
      (by simp [Boundary, all4]; grind only)
      (by simp [NoFork]; grind only [flipB]))

theorem cut6_0 : (¬ D G r 0 1 ∧ ¬ D G r 0 2 ∧ ¬ D G r 0 3 ∧ ¬ D G r 1 2 ∧ ¬ D G r 1 3 ∧ ¬ D G r 2 1 ∧ ¬ B G r 1 2 ∧ ¬ B G r 1 3) → DSep G {r 2} {r 1} {r 3} := by
  rintro ⟨hd01, hd02, hd03, hd12, hd13, hd21, hb12, hb13⟩
  simpa only [image_empty,image_singleton,under_empty] using
    (cut_sep G r hr ∅ {3} {2,3} {1} 2 1
      (by decide) (by decide) (by decide) (by decide)
      (by simp [Boundary, all4]; grind only)
      (by simp [Boundary, all4]; grind only)
      (by simp [NoFork]; grind only [flipB]))

theorem cut6_1 : (¬ D G r 0 1 ∧ ¬ D G r 0 2 ∧ ¬ D G r 0 3 ∧ ¬ D G r 1 2 ∧ ¬ D G r 2 1 ∧ ¬ D G r 2 3 ∧ ¬ B G r 1 2 ∧ ¬ B G r 2 3) → DSep G {r 2} {r 1} {r 3} := by
  rintro ⟨hd01, hd02, hd03, hd12, hd21, hd23, hb12, hb23⟩
  simpa only [image_empty,image_singleton,under_empty] using
    (cut_sep G r hr ∅ {3} {2} {1,3} 2 1
      (by decide) (by decide) (by decide) (by decide)
      (by simp [Boundary, all4]; grind only)
      (by simp [Boundary, all4]; grind only)
      (by simp [NoFork]; grind only [flipB]))

theorem cut6_5 : (¬ D G r 0 2 ∧ ¬ D G r 1 2 ∧ ¬ D G r 2 0 ∧ ¬ D G r 2 1 ∧ ¬ D G r 2 3 ∧ ¬ B G r 0 2 ∧ ¬ B G r 1 2 ∧ ¬ B G r 2 3) → DSep G {r 2} {r 1} {r 3} := by
  rintro ⟨hd02, hd12, hd20, hd21, hd23, hb02, hb12, hb23⟩
  simpa only [image_empty,image_singleton,under_empty] using
    (cut_sep G r hr ∅ {3} {2} {0,1,3} 2 1
      (by decide) (by decide) (by decide) (by decide)
      (by simp [Boundary, all4]; grind only)
      (by simp [Boundary, all4]; grind only)
      (by simp [NoFork]; grind only [flipB]))

theorem cut7_0 : (¬ D G r 0 1 ∧ ¬ D G r 2 1 ∧ ¬ D G r 3 1) → r 0 ∉ ancestors G {r 1} := by
  rintro ⟨hd01, hd21, hd31⟩
  exact cut_anc G r hr {1} 0 1 (by decide) (by decide) (by simp [Boundary, all4]; grind only)

theorem cut7_1 : (¬ D G r 0 1 ∧ ¬ D G r 0 3 ∧ ¬ D G r 2 1 ∧ ¬ D G r 2 3) → r 0 ∉ ancestors G {r 1} := by
  rintro ⟨hd01, hd03, hd21, hd23⟩
  exact cut_anc G r hr {1,3} 0 1 (by decide) (by decide) (by simp [Boundary, all4]; grind only)

theorem cut7_3 : (¬ D G r 0 1 ∧ ¬ D G r 0 2 ∧ ¬ D G r 0 3) → r 0 ∉ ancestors G {r 1} := by
  rintro ⟨hd01, hd02, hd03⟩
  exact cut_anc G r hr {1,2,3} 0 1 (by decide) (by decide) (by simp [Boundary, all4]; grind only)

theorem cut8_2 : (¬ D G r 0 1 ∧ ¬ D G r 0 3 ∧ ¬ D G r 1 0 ∧ ¬ D G r 1 2 ∧ ¬ D G r 3 0 ∧ ¬ D G r 3 2 ∧ ¬ B G r 0 1 ∧ ¬ B G r 0 3 ∧ ¬ B G r 1 2 ∧ ¬ B G r 2 3) → DSep G {r 0} {r 1} {r 2} := by
  rintro ⟨hd01, hd03, hd10, hd12, hd30, hd32, hb01, hb03, hb12, hb23⟩
  simpa only [image_empty,image_singleton,under_empty] using
    (cut_sep G r hr ∅ {2} {0,2} {1,3} 0 1
      (by decide) (by decide) (by decide) (by decide)
      (by simp [Boundary, all4]; grind only)
      (by simp [Boundary, all4]; grind only)
      (by simp [NoFork]; grind only [flipB]))

theorem cut8_5 : (¬ D G r 0 1 ∧ ¬ D G r 0 2 ∧ ¬ D G r 0 3 ∧ ¬ D G r 1 0 ∧ ¬ D G r 3 0 ∧ ¬ B G r 0 1 ∧ ¬ B G r 0 2 ∧ ¬ B G r 0 3) → DSep G {r 0} {r 1} {r 2} := by
  rintro ⟨hd01, hd02, hd03, hd10, hd30, hb01, hb02, hb03⟩
  simpa only [image_empty,image_singleton,under_empty] using
    (cut_sep G r hr ∅ {2} {0} {1,2,3} 0 1
      (by decide) (by decide) (by decide) (by decide)
      (by simp [Boundary, all4]; grind only)
      (by simp [Boundary, all4]; grind only)
      (by simp [NoFork]; grind only [flipB]))

theorem cut9_4 : (¬ D G r 0 2 ∧ ¬ D G r 0 3 ∧ ¬ D G r 2 0 ∧ ¬ D G r 2 1 ∧ ¬ D G r 3 0 ∧ ¬ D G r 3 1 ∧ ¬ B G r 0 2 ∧ ¬ B G r 0 3 ∧ ¬ B G r 1 2 ∧ ¬ B G r 1 3) → DSep G {r 2} {r 0} {r 1} := by
  rintro ⟨hd02, hd03, hd20, hd21, hd30, hd31, hb02, hb03, hb12, hb13⟩
  simpa only [image_empty,image_singleton,under_empty] using
    (cut_sep G r hr ∅ {1} {2,3} {0,1} 2 0
      (by decide) (by decide) (by decide) (by decide)
      (by simp [Boundary, all4]; grind only)
      (by simp [Boundary, all4]; grind only)
      (by simp [NoFork]; grind only [flipB]))

end

theorem necessary : Formula.Necessary F C := by
  intro n G ac r hr hv
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq]
  have n0 := exclude0 ac hr hv
  have n1 := exclude1 ac hr hv
  have n2 := exclude2 ac hr hv
  have n3 := exclude3 ac hr hv
  have n4 := exclude4 ac hr hv
  have n5 := exclude5 ac hr hv
  have n6 := exclude6 ac hr hv
  have n7 := exclude7 ac hr hv
  have n8 := exclude8 ac hr hv
  have n9 := exclude9 ac hr hv
  have n10 := exclude10 ac hr hv
  have n11 := exclude11 ac hr hv
  have n12 := exclude12 ac hr hv
  have n13 := exclude13 ac hr hv
  have n14 := exclude14 ac hr hv
  have n15 := exclude15 ac hr hv
  have n16 := exclude16 ac hr hv
  have n17 := exclude17 ac hr hv
  have n18 := exclude18 ac hr hv
  have n19 := exclude19 ac hr hv
  have n20 := exclude20 ac hr hv
  have n21 := exclude21 ac hr hv
  have n22 := exclude22 ac hr hv
  have n23 := exclude23 ac hr hv
  have n24 := exclude24 ac hr hv
  have n25 := exclude25 ac hr hv
  have n26 := exclude26 ac hr hv
  have n27 := exclude27 ac hr hv
  have n28 := exclude28 ac hr hv
  have n29 := exclude29 ac hr hv
  have n30 := exclude30 ac hr hv
  have n31 := exclude31 ac hr hv
  have n32 := exclude32 ac hr hv
  have n33 := exclude33 ac hr hv
  have n34 := exclude34 ac hr hv
  have n35 := exclude35 ac hr hv
  have n36 := exclude36 ac hr hv
  have n37 := exclude37 ac hr hv
  have n38 := exclude38 ac hr hv
  have n39 := exclude39 ac hr hv
  have n40 := exclude40 ac hr hv
  have n41 := exclude41 ac hr hv
  have n42 := exclude42 ac hr hv
  have n43 := exclude43 ac hr hv
  have n44 := exclude44 ac hr hv
  have n45 := exclude45 ac hr hv
  have n46 := exclude46 ac hr hv
  have n47 := exclude47 ac hr hv
  have n48 := exclude48 ac hr hv
  have n49 := exclude49 ac hr hv
  have n50 := exclude50 ac hr hv
  have n51 := exclude51 ac hr hv
  have n52 := exclude52 ac hr hv
  have n53 := exclude53 ac hr hv
  have n54 := exclude54 ac hr hv
  have n55 := exclude55 ac hr hv
  have n56 := exclude56 ac hr hv
  have n57 := exclude57 ac hr hv
  have n58 := exclude58 ac hr hv
  have n59 := exclude59 ac hr hv
  have n60 := exclude60 ac hr hv
  have n61 := exclude61 ac hr hv
  have n62 := exclude62 ac hr hv
  have n63 := exclude63 ac hr hv
  have n64 := exclude64 ac hr hv
  have n65 := exclude65 ac hr hv
  have n66 := exclude66 ac hr hv
  have n67 := exclude67 ac hr hv
  have n68 := exclude68 ac hr hv
  have n69 := exclude69 ac hr hv
  have n70 := exclude70 ac hr hv
  have n71 := exclude71 ac hr hv
  have n72 := exclude72 ac hr hv
  have n73 := exclude73 ac hr hv
  have n74 := exclude74 ac hr hv
  have n75 := exclude75 ac hr hv
  have n76 := exclude76 ac hr hv
  have n77 := exclude77 ac hr hv
  have n78 := exclude78 ac hr hv
  have n79 := exclude79 ac hr hv
  have n80 := exclude80 ac hr hv
  have n81 := exclude81 ac hr hv
  have n82 := exclude82 ac hr hv
  by_cases hd13 : D G r 1 3
  · by_cases hd32 : D G r 3 2
    · by_cases hd01 : D G r 0 1
      · have zd02 : ¬ D G r 0 2 := fun u => n53 ⟨u, hd13, hd32⟩
        have zd12 : ¬ D G r 1 2 := fun u => n8 ⟨u, hd32⟩
        have zd20 : ¬ D G r 2 0 := fun u => n36 ⟨hd01, hd13, u⟩
        have zd21 : ¬ D G r 2 1 := fun u => n12 ⟨hd13, u⟩
        have zd23 : ¬ D G r 2 3 := fun u => n13 ⟨hd13, u⟩
        have zb02 : ¬ B G r 0 2 := fun u => n72 ⟨hd13, hd32, u⟩
        have zb12 : ¬ B G r 1 2 := fun u => n21 ⟨hd32, u⟩
        have zb23 : ¬ B G r 2 3 := fun u => n16 ⟨hd13, u⟩
        have p6 := cut6_5 hr ⟨zd02, zd12, zd20, zd21, zd23, zb02, zb12, zb23⟩
        have zd03 : ¬ D G r 0 3 := fun u => n61 ⟨u, hd13, hd32⟩
        have zd30 : ¬ D G r 3 0 := fun u => n41 ⟨hd01, u, hd32⟩
        have zd31 : ¬ D G r 3 1 := fun u => n43 ⟨hd01, u, hd32⟩
        have zb03 : ¬ B G r 0 3 := fun u => n73 ⟨hd13, hd32, u⟩
        have zb13 : ¬ B G r 1 3 := fun u => n47 ⟨hd01, hd32, u⟩
        have p9 := cut9_4 hr ⟨zd02, zd03, zd20, zd21, zd30, zd31, zb02, zb03, zb12, zb13⟩
        have p5 := cut5_0 hr ⟨n0, zd20, zd21, zd30, zd31, n1⟩
        exact Or.inr ⟨p6, Or.inr ⟨p9, p5⟩⟩
      · have zd02 : ¬ D G r 0 2 := fun u => n53 ⟨u, hd13, hd32⟩
        have zd03 : ¬ D G r 0 3 := fun u => n61 ⟨u, hd13, hd32⟩
        have zd12 : ¬ D G r 1 2 := fun u => n8 ⟨u, hd32⟩
        have zd21 : ¬ D G r 2 1 := fun u => n12 ⟨hd13, u⟩
        have zd23 : ¬ D G r 2 3 := fun u => n13 ⟨hd13, u⟩
        have zb12 : ¬ B G r 1 2 := fun u => n21 ⟨hd32, u⟩
        have zb23 : ¬ B G r 2 3 := fun u => n16 ⟨hd13, u⟩
        have p6 := cut6_1 hr ⟨hd01, zd02, zd03, zd12, zd21, zd23, zb12, zb23⟩
        have p7 := cut7_1 hr ⟨hd01, zd03, zd21, zd23⟩
        have zd30 : ¬ D G r 3 0 := fun u => n14 ⟨hd13, u⟩
        have zb02 : ¬ B G r 0 2 := fun u => n72 ⟨hd13, hd32, u⟩
        have zb03 : ¬ B G r 0 3 := fun u => n73 ⟨hd13, hd32, u⟩
        have p8 := cut8_5 hr ⟨hd01, zd02, zd03, n0, zd30, n1, zb02, zb03⟩
        exact Or.inr ⟨p6, Or.inl ⟨p7, p8⟩⟩
    · by_cases hd03 : D G r 0 3
      · by_cases hd31 : D G r 3 1
        · have zd02 : ¬ D G r 0 2 := fun u => n51 ⟨u, hd03, hd31⟩
          have zd12 : ¬ D G r 1 2 := fun u => n7 ⟨u, hd31⟩
          have zd20 : ¬ D G r 2 0 := fun u => n63 ⟨hd03, u, hd31⟩
          have zd21 : ¬ D G r 2 1 := fun u => n12 ⟨hd13, u⟩
          have zd23 : ¬ D G r 2 3 := fun u => n66 ⟨hd03, u, hd31⟩
          have zd32 : ¬ D G r 3 2 := fun u => n67 ⟨hd03, hd31, u⟩
          have zb02 : ¬ B G r 0 2 := fun u => n68 ⟨hd03, hd31, u⟩
          have zb12 : ¬ B G r 1 2 := fun u => n15 ⟨hd13, u⟩
          have zb23 : ¬ B G r 2 3 := fun u => n69 ⟨hd03, hd31, u⟩
          have p0 := cut0_8 hr ⟨zd02, zd12, zd20, zd21, zd23, zd32, zb02, zb12, zb23⟩
          have p2 := cut2_0 hr ⟨zd02, zd12, zd32⟩
          have zd30 : ¬ D G r 3 0 := fun u => n18 ⟨u, hd31⟩
          have zb03 : ¬ B G r 0 3 := fun u => n20 ⟨hd31, u⟩
          have p3 := cut3_2 hr ⟨n0, zd12, zd30, zd32, n1, zb03, zb12, zb23⟩
          exact Or.inl ⟨Or.inl p0, Or.inl ⟨p2, p3⟩⟩
        · have zd02 : ¬ D G r 0 2 := fun u => n50 ⟨u, hd03, hd13⟩
          have zd12 : ¬ D G r 1 2 := fun u => n6 ⟨u, hd13⟩
          have zd20 : ¬ D G r 2 0 := fun u => n60 ⟨hd03, hd13, u⟩
          have zd21 : ¬ D G r 2 1 := fun u => n12 ⟨hd13, u⟩
          have zd23 : ¬ D G r 2 3 := fun u => n13 ⟨hd13, u⟩
          have zd32 : ¬ D G r 3 2 := fun u => n61 ⟨hd03, hd13, u⟩
          have zb02 : ¬ B G r 0 2 := fun u => n62 ⟨hd03, hd13, u⟩
          have zb12 : ¬ B G r 1 2 := fun u => n15 ⟨hd13, u⟩
          have zb23 : ¬ B G r 2 3 := fun u => n16 ⟨hd13, u⟩
          have p0 := cut0_8 hr ⟨zd02, zd12, zd20, zd21, zd23, zd32, zb02, zb12, zb23⟩
          have p2 := cut2_0 hr ⟨zd02, zd12, zd32⟩
          have zd30 : ¬ D G r 3 0 := fun u => n14 ⟨hd13, u⟩
          have p3 := cut3_0 hr ⟨n0, zd12, zd30, hd31, zd32, n1, zb12⟩
          exact Or.inl ⟨Or.inl p0, Or.inl ⟨p2, p3⟩⟩
      · by_cases hd01 : D G r 0 1
        · by_cases hd31 : D G r 3 1
          · have zd02 : ¬ D G r 0 2 := fun u => n26 ⟨hd01, u, hd13⟩
            have zd12 : ¬ D G r 1 2 := fun u => n7 ⟨u, hd31⟩
            have zd20 : ¬ D G r 2 0 := fun u => n36 ⟨hd01, hd13, u⟩
            have zd21 : ¬ D G r 2 1 := fun u => n12 ⟨hd13, u⟩
            have zd23 : ¬ D G r 2 3 := fun u => n39 ⟨hd01, u, hd31⟩
            have zd32 : ¬ D G r 3 2 := fun u => n43 ⟨hd01, hd31, u⟩
            have zb02 : ¬ B G r 0 2 := fun u => n37 ⟨hd01, hd13, u⟩
            have zb12 : ¬ B G r 1 2 := fun u => n15 ⟨hd13, u⟩
            have zb23 : ¬ B G r 2 3 := fun u => n44 ⟨hd01, hd31, u⟩
            have p0 := cut0_8 hr ⟨zd02, zd12, zd20, zd21, zd23, zd32, zb02, zb12, zb23⟩
            have p2 := cut2_0 hr ⟨zd02, zd12, zd32⟩
            have zd30 : ¬ D G r 3 0 := fun u => n18 ⟨u, hd31⟩
            have zb03 : ¬ B G r 0 3 := fun u => n20 ⟨hd31, u⟩
            have p3 := cut3_2 hr ⟨n0, zd12, zd30, zd32, n1, zb03, zb12, zb23⟩
            exact Or.inl ⟨Or.inl p0, Or.inl ⟨p2, p3⟩⟩
          · have zd02 : ¬ D G r 0 2 := fun u => n26 ⟨hd01, u, hd13⟩
            have zd12 : ¬ D G r 1 2 := fun u => n6 ⟨u, hd13⟩
            have zd20 : ¬ D G r 2 0 := fun u => n36 ⟨hd01, hd13, u⟩
            have zd21 : ¬ D G r 2 1 := fun u => n12 ⟨hd13, u⟩
            have zd23 : ¬ D G r 2 3 := fun u => n13 ⟨hd13, u⟩
            have zb02 : ¬ B G r 0 2 := fun u => n37 ⟨hd01, hd13, u⟩
            have zb12 : ¬ B G r 1 2 := fun u => n15 ⟨hd13, u⟩
            have zb23 : ¬ B G r 2 3 := fun u => n16 ⟨hd13, u⟩
            have p0 := cut0_8 hr ⟨zd02, zd12, zd20, zd21, zd23, hd32, zb02, zb12, zb23⟩
            have p2 := cut2_0 hr ⟨zd02, zd12, hd32⟩
            have zd30 : ¬ D G r 3 0 := fun u => n14 ⟨hd13, u⟩
            have p3 := cut3_0 hr ⟨n0, zd12, zd30, hd31, hd32, n1, zb12⟩
            exact Or.inl ⟨Or.inl p0, Or.inl ⟨p2, p3⟩⟩
        · by_cases hb03 : B G r 0 3
          · have zd02 : ¬ D G r 0 2 := fun u => n54 ⟨u, hd13, hb03⟩
            have zd12 : ¬ D G r 1 2 := fun u => n6 ⟨u, hd13⟩
            have zd21 : ¬ D G r 2 1 := fun u => n12 ⟨hd13, u⟩
            have zd23 : ¬ D G r 2 3 := fun u => n13 ⟨hd13, u⟩
            have zd32 : ¬ D G r 3 2 := fun u => n73 ⟨hd13, u, hb03⟩
            have zb12 : ¬ B G r 1 2 := fun u => n15 ⟨hd13, u⟩
            have zb23 : ¬ B G r 2 3 := fun u => n16 ⟨hd13, u⟩
            have p0 := cut0_2 hr ⟨hd01, zd02, hd03, zd12, zd21, zd23, zd32, zb12, zb23⟩
            have p2 := cut2_0 hr ⟨zd02, zd12, zd32⟩
            have zd30 : ¬ D G r 3 0 := fun u => n14 ⟨hd13, u⟩
            have zd31 : ¬ D G r 3 1 := fun u => n20 ⟨u, hb03⟩
            have p3 := cut3_0 hr ⟨n0, zd12, zd30, zd31, zd32, n1, zb12⟩
            exact Or.inl ⟨Or.inl p0, Or.inl ⟨p2, p3⟩⟩
          · have zd12 : ¬ D G r 1 2 := fun u => n6 ⟨u, hd13⟩
            have zd21 : ¬ D G r 2 1 := fun u => n12 ⟨hd13, u⟩
            have zd23 : ¬ D G r 2 3 := fun u => n13 ⟨hd13, u⟩
            have zd30 : ¬ D G r 3 0 := fun u => n14 ⟨hd13, u⟩
            have zb12 : ¬ B G r 1 2 := fun u => n15 ⟨hd13, u⟩
            have zb23 : ¬ B G r 2 3 := fun u => n16 ⟨hd13, u⟩
            have p0 := cut0_5 hr ⟨hd01, hd03, n0, zd12, zd21, zd23, zd30, hd32, n1, hb03, zb12, zb23⟩
            have p4 := cut4_2 hr ⟨n0, zd12, zd21, zd23, zd30, hd32, n1, hb03, zb12, zb23⟩
            have p5 := cut5_5 hr ⟨n0, zd12, zd21, zd23, zd30, hd32, n1, hb03, zb12, zb23⟩
            exact Or.inl ⟨Or.inl p0, Or.inr ⟨p4, p5⟩⟩
  · by_cases hd12 : D G r 1 2
    · have zd01 : ¬ D G r 0 1 := fun u => n2 ⟨u, hd12⟩
      have zd02 : ¬ D G r 0 2 := fun u => n3 ⟨u, hd12⟩
      have zd13 : ¬ D G r 1 3 := fun u => n6 ⟨hd12, u⟩
      have zd31 : ¬ D G r 3 1 := fun u => n7 ⟨hd12, u⟩
      have zd32 : ¬ D G r 3 2 := fun u => n8 ⟨hd12, u⟩
      have zb02 : ¬ B G r 0 2 := fun u => n9 ⟨hd12, u⟩
      have zb13 : ¬ B G r 1 3 := fun u => n10 ⟨hd12, u⟩
      have zb23 : ¬ B G r 2 3 := fun u => n11 ⟨hd12, u⟩
      have p1 := cut1_3 hr ⟨zd01, zd02, n0, zd13, zd31, zd32, n1, zb02, zb13, zb23⟩
      have p2 := cut2_2 hr ⟨zd01, zd02, zd31, zd32⟩
      have p3 := cut3_4 hr ⟨n0, zd13, zd31, zd32, n1, zb02, zb13, zb23⟩
      exact Or.inl ⟨Or.inr p1, Or.inl ⟨p2, p3⟩⟩
    · by_cases hd31 : D G r 3 1
      · by_cases hd03 : D G r 0 3
        · have zd02 : ¬ D G r 0 2 := fun u => n51 ⟨u, hd03, hd31⟩
          have zd12 : ¬ D G r 1 2 := fun u => n7 ⟨u, hd31⟩
          have zd20 : ¬ D G r 2 0 := fun u => n63 ⟨hd03, u, hd31⟩
          have zd23 : ¬ D G r 2 3 := fun u => n66 ⟨hd03, u, hd31⟩
          have zd32 : ¬ D G r 3 2 := fun u => n67 ⟨hd03, hd31, u⟩
          have zb02 : ¬ B G r 0 2 := fun u => n68 ⟨hd03, hd31, u⟩
          have zb23 : ¬ B G r 2 3 := fun u => n69 ⟨hd03, hd31, u⟩
          have p0 := cut0_6 hr ⟨zd02, n0, zd12, hd13, zd20, zd23, zd32, zb02, zb23⟩
          have p2 := cut2_0 hr ⟨zd02, zd12, zd32⟩
          have zd30 : ¬ D G r 3 0 := fun u => n18 ⟨u, hd31⟩
          have zb03 : ¬ B G r 0 3 := fun u => n20 ⟨hd31, u⟩
          have p3 := cut3_5 hr ⟨n0, zd30, n1, zb02, zb03⟩
          exact Or.inl ⟨Or.inl p0, Or.inl ⟨p2, p3⟩⟩
        · by_cases hb23 : B G r 2 3
          · have zd01 : ¬ D G r 0 1 := fun u => n44 ⟨u, hd31, hb23⟩
            have zd02 : ¬ D G r 0 2 := fun u => n57 ⟨u, hd31, hb23⟩
            have zd03 : ¬ D G r 0 3 := fun u => n69 ⟨u, hd31, hb23⟩
            have zd12 : ¬ D G r 1 2 := fun u => n11 ⟨u, hb23⟩
            have zd13 : ¬ D G r 1 3 := fun u => n16 ⟨u, hb23⟩
            have zd21 : ¬ D G r 2 1 := fun u => n76 ⟨u, hd31, hb23⟩
            have zb12 : ¬ B G r 1 2 := fun u => n23 ⟨u, hb23⟩
            have zb13 : ¬ B G r 1 3 := fun u => n24 ⟨u, hb23⟩
            have p6 := cut6_0 hr ⟨zd01, zd02, zd03, zd12, zd13, zd21, zb12, zb13⟩
            have p7 := cut7_3 hr ⟨zd01, zd02, zd03⟩
            have zd30 : ¬ D G r 3 0 := fun u => n18 ⟨u, hd31⟩
            have zb02 : ¬ B G r 0 2 := fun u => n80 ⟨hd31, u, hb23⟩
            have zb03 : ¬ B G r 0 3 := fun u => n20 ⟨hd31, u⟩
            have p8 := cut8_5 hr ⟨zd01, zd02, zd03, n0, zd30, n1, zb02, zb03⟩
            exact Or.inr ⟨p6, Or.inl ⟨p7, p8⟩⟩
          · by_cases hd32 : D G r 3 2
            · by_cases hd23 : D G r 2 3
              · have zd01 : ¬ D G r 0 1 := fun u => n43 ⟨u, hd31, hd32⟩
                have zd02 : ¬ D G r 0 2 := fun u => n56 ⟨u, hd31, hd32⟩
                have zd03 : ¬ D G r 0 3 := fun u => n67 ⟨u, hd31, hd32⟩
                have zd12 : ¬ D G r 1 2 := fun u => n8 ⟨u, hd32⟩
                have zd13 : ¬ D G r 1 3 := fun u => n13 ⟨u, hd23⟩
                have zd21 : ¬ D G r 2 1 := fun u => n75 ⟨u, hd31, hd32⟩
                have zb12 : ¬ B G r 1 2 := fun u => n78 ⟨hd23, hd31, u⟩
                have zb13 : ¬ B G r 1 3 := fun u => n17 ⟨hd23, u⟩
                have p6 := cut6_0 hr ⟨zd01, zd02, zd03, zd12, zd13, zd21, zb12, zb13⟩
                have p7 := cut7_3 hr ⟨zd01, zd02, zd03⟩
                have zd30 : ¬ D G r 3 0 := fun u => n18 ⟨u, hd31⟩
                have zb02 : ¬ B G r 0 2 := fun u => n79 ⟨hd31, hd32, u⟩
                have zb03 : ¬ B G r 0 3 := fun u => n20 ⟨hd31, u⟩
                have p8 := cut8_5 hr ⟨zd01, zd02, zd03, n0, zd30, n1, zb02, zb03⟩
                exact Or.inr ⟨p6, Or.inl ⟨p7, p8⟩⟩
              · have zd01 : ¬ D G r 0 1 := fun u => n43 ⟨u, hd31, hd32⟩
                have zd02 : ¬ D G r 0 2 := fun u => n56 ⟨u, hd31, hd32⟩
                have zd03 : ¬ D G r 0 3 := fun u => n67 ⟨u, hd31, hd32⟩
                have zd12 : ¬ D G r 1 2 := fun u => n8 ⟨u, hd32⟩
                have zd21 : ¬ D G r 2 1 := fun u => n75 ⟨u, hd31, hd32⟩
                have zb12 : ¬ B G r 1 2 := fun u => n21 ⟨hd32, u⟩
                have p6 := cut6_1 hr ⟨zd01, zd02, zd03, zd12, zd21, hd23, zb12, hb23⟩
                have p7 := cut7_1 hr ⟨zd01, zd03, zd21, hd23⟩
                have zd30 : ¬ D G r 3 0 := fun u => n18 ⟨u, hd31⟩
                have zb02 : ¬ B G r 0 2 := fun u => n79 ⟨hd31, hd32, u⟩
                have zb03 : ¬ B G r 0 3 := fun u => n20 ⟨hd31, u⟩
                have p8 := cut8_5 hr ⟨zd01, zd02, zd03, n0, zd30, n1, zb02, zb03⟩
                exact Or.inr ⟨p6, Or.inl ⟨p7, p8⟩⟩
            · by_cases hd23 : D G r 2 3
              · have zd01 : ¬ D G r 0 1 := fun u => n39 ⟨u, hd23, hd31⟩
                have zd02 : ¬ D G r 0 2 := fun u => n55 ⟨u, hd23, hd31⟩
                have zd03 : ¬ D G r 0 3 := fun u => n66 ⟨u, hd23, hd31⟩
                have zd12 : ¬ D G r 1 2 := fun u => n7 ⟨u, hd31⟩
                have zd13 : ¬ D G r 1 3 := fun u => n13 ⟨u, hd23⟩
                have zd21 : ¬ D G r 2 1 := fun u => n74 ⟨u, hd23, hd31⟩
                have zb12 : ¬ B G r 1 2 := fun u => n78 ⟨hd23, hd31, u⟩
                have zb13 : ¬ B G r 1 3 := fun u => n17 ⟨hd23, u⟩
                have p6 := cut6_0 hr ⟨zd01, zd02, zd03, zd12, zd13, zd21, zb12, zb13⟩
                have p7 := cut7_3 hr ⟨zd01, zd02, zd03⟩
                have zd30 : ¬ D G r 3 0 := fun u => n18 ⟨u, hd31⟩
                have zb03 : ¬ B G r 0 3 := fun u => n20 ⟨hd31, u⟩
                have p8 := cut8_2 hr ⟨zd01, zd03, n0, zd12, zd30, hd32, n1, zb03, zb12, hb23⟩
                exact Or.inr ⟨p6, Or.inl ⟨p7, p8⟩⟩
              · by_cases hd02 : D G r 0 2
                · have zd03 : ¬ D G r 0 3 := fun u => n51 ⟨hd02, u, hd31⟩
                  have zd12 : ¬ D G r 1 2 := fun u => n7 ⟨u, hd31⟩
                  have zd23 : ¬ D G r 2 3 := fun u => n55 ⟨hd02, u, hd31⟩
                  have zd30 : ¬ D G r 3 0 := fun u => n18 ⟨u, hd31⟩
                  have zd32 : ¬ D G r 3 2 := fun u => n56 ⟨hd02, hd31, u⟩
                  have zb03 : ¬ B G r 0 3 := fun u => n20 ⟨hd31, u⟩
                  have zb23 : ¬ B G r 2 3 := fun u => n57 ⟨hd02, hd31, u⟩
                  have p0 := cut0_3 hr ⟨zd03, n0, zd12, hd13, zd23, zd30, zd32, zb03, zb23⟩
                  have zd21 : ¬ D G r 2 1 := fun u => n4 ⟨hd02, u⟩
                  have zb12 : ¬ B G r 1 2 := fun u => n5 ⟨hd02, u⟩
                  have p4 := cut4_2 hr ⟨n0, zd12, zd21, zd23, zd30, zd32, n1, zb03, zb12, zb23⟩
                  have p5 := cut5_5 hr ⟨n0, zd12, zd21, zd23, zd30, zd32, n1, zb03, zb12, zb23⟩
                  exact Or.inl ⟨Or.inl p0, Or.inr ⟨p4, p5⟩⟩
                · by_cases hb12 : B G r 1 2
                  · have zd02 : ¬ D G r 0 2 := fun u => n5 ⟨u, hb12⟩
                    have zd12 : ¬ D G r 1 2 := fun u => n7 ⟨u, hd31⟩
                    have zd13 : ¬ D G r 1 3 := fun u => n15 ⟨u, hb12⟩
                    have zd23 : ¬ D G r 2 3 := fun u => n78 ⟨u, hd31, hb12⟩
                    have zd32 : ¬ D G r 3 2 := fun u => n21 ⟨u, hb12⟩
                    have zb23 : ¬ B G r 2 3 := fun u => n23 ⟨hb12, u⟩
                    have p0 := cut0_0 hr ⟨zd02, hd03, zd12, zd13, zd23, zd32, zb23⟩
                    have p2 := cut2_0 hr ⟨zd02, zd12, zd32⟩
                    have zd30 : ¬ D G r 3 0 := fun u => n18 ⟨u, hd31⟩
                    have zb02 : ¬ B G r 0 2 := fun u => n22 ⟨u, hb12⟩
                    have zb03 : ¬ B G r 0 3 := fun u => n20 ⟨hd31, u⟩
                    have p3 := cut3_5 hr ⟨n0, zd30, n1, zb02, zb03⟩
                    exact Or.inl ⟨Or.inl p0, Or.inl ⟨p2, p3⟩⟩
                  · have zd12 : ¬ D G r 1 2 := fun u => n7 ⟨u, hd31⟩
                    have p0 := cut0_0 hr ⟨hd02, hd03, zd12, hd13, hd23, hd32, hb23⟩
                    have p2 := cut2_0 hr ⟨hd02, zd12, hd32⟩
                    have zd30 : ¬ D G r 3 0 := fun u => n18 ⟨u, hd31⟩
                    have zb03 : ¬ B G r 0 3 := fun u => n20 ⟨hd31, u⟩
                    have p3 := cut3_2 hr ⟨n0, zd12, zd30, hd32, n1, zb03, hb12, hb23⟩
                    exact Or.inl ⟨Or.inl p0, Or.inl ⟨p2, p3⟩⟩
      · by_cases hb13 : B G r 1 3
        · by_cases hd32 : D G r 3 2
          · have zd01 : ¬ D G r 0 1 := fun u => n47 ⟨u, hd32, hb13⟩
            have zd02 : ¬ D G r 0 2 := fun u => n58 ⟨u, hd32, hb13⟩
            have zd03 : ¬ D G r 0 3 := fun u => n70 ⟨u, hd32, hb13⟩
            have zd12 : ¬ D G r 1 2 := fun u => n10 ⟨u, hb13⟩
            have zd21 : ¬ D G r 2 1 := fun u => n77 ⟨u, hd32, hb13⟩
            have zd23 : ¬ D G r 2 3 := fun u => n17 ⟨u, hb13⟩
            have zb12 : ¬ B G r 1 2 := fun u => n21 ⟨hd32, u⟩
            have zb23 : ¬ B G r 2 3 := fun u => n24 ⟨hb13, u⟩
            have p6 := cut6_1 hr ⟨zd01, zd02, zd03, zd12, zd21, zd23, zb12, zb23⟩
            have p7 := cut7_0 hr ⟨zd01, zd21, hd31⟩
            have zd30 : ¬ D G r 3 0 := fun u => n19 ⟨u, hb13⟩
            have zb02 : ¬ B G r 0 2 := fun u => n81 ⟨hd32, u, hb13⟩
            have zb03 : ¬ B G r 0 3 := fun u => n82 ⟨hd32, u, hb13⟩
            have p8 := cut8_5 hr ⟨zd01, zd02, zd03, n0, zd30, n1, zb02, zb03⟩
            exact Or.inr ⟨p6, Or.inl ⟨p7, p8⟩⟩
          · by_cases hd02 : D G r 0 2
            · have zd03 : ¬ D G r 0 3 := fun u => n52 ⟨hd02, u, hb13⟩
              have zd12 : ¬ D G r 1 2 := fun u => n10 ⟨u, hb13⟩
              have zd23 : ¬ D G r 2 3 := fun u => n17 ⟨u, hb13⟩
              have zd30 : ¬ D G r 3 0 := fun u => n19 ⟨u, hb13⟩
              have zd32 : ¬ D G r 3 2 := fun u => n58 ⟨hd02, u, hb13⟩
              have zb03 : ¬ B G r 0 3 := fun u => n59 ⟨hd02, u, hb13⟩
              have zb23 : ¬ B G r 2 3 := fun u => n24 ⟨hb13, u⟩
              have p0 := cut0_3 hr ⟨zd03, n0, zd12, hd13, zd23, zd30, zd32, zb03, zb23⟩
              have zd21 : ¬ D G r 2 1 := fun u => n4 ⟨hd02, u⟩
              have zb12 : ¬ B G r 1 2 := fun u => n5 ⟨hd02, u⟩
              have p4 := cut4_0 hr ⟨n0, zd12, zd21, zd30, hd31, zd32, n1, zb12⟩
              have p5 := cut5_3 hr ⟨n0, zd12, zd21, zd30, hd31, zd32, n1, zb12⟩
              exact Or.inl ⟨Or.inl p0, Or.inr ⟨p4, p5⟩⟩
            · by_cases hd03 : D G r 0 3
              · have zd02 : ¬ D G r 0 2 := fun u => n52 ⟨u, hd03, hb13⟩
                have zd12 : ¬ D G r 1 2 := fun u => n10 ⟨u, hb13⟩
                have zd20 : ¬ D G r 2 0 := fun u => n64 ⟨hd03, u, hb13⟩
                have zd23 : ¬ D G r 2 3 := fun u => n17 ⟨u, hb13⟩
                have zd32 : ¬ D G r 3 2 := fun u => n70 ⟨hd03, u, hb13⟩
                have zb02 : ¬ B G r 0 2 := fun u => n71 ⟨hd03, u, hb13⟩
                have zb23 : ¬ B G r 2 3 := fun u => n24 ⟨hb13, u⟩
                have p0 := cut0_6 hr ⟨zd02, n0, zd12, hd13, zd20, zd23, zd32, zb02, zb23⟩
                have p2 := cut2_0 hr ⟨zd02, zd12, zd32⟩
                have zd30 : ¬ D G r 3 0 := fun u => n19 ⟨u, hb13⟩
                have p3 := cut3_3 hr ⟨n0, zd30, hd31, zd32, n1, zb02⟩
                exact Or.inl ⟨Or.inl p0, Or.inl ⟨p2, p3⟩⟩
              · by_cases hb12 : B G r 1 2
                · have zd02 : ¬ D G r 0 2 := fun u => n5 ⟨u, hb12⟩
                  have zd12 : ¬ D G r 1 2 := fun u => n10 ⟨u, hb13⟩
                  have zd13 : ¬ D G r 1 3 := fun u => n15 ⟨u, hb12⟩
                  have zd23 : ¬ D G r 2 3 := fun u => n17 ⟨u, hb13⟩
                  have zd32 : ¬ D G r 3 2 := fun u => n21 ⟨u, hb12⟩
                  have zb23 : ¬ B G r 2 3 := fun u => n24 ⟨hb13, u⟩
                  have p0 := cut0_0 hr ⟨zd02, hd03, zd12, zd13, zd23, zd32, zb23⟩
                  have p2 := cut2_0 hr ⟨zd02, zd12, zd32⟩
                  have zd30 : ¬ D G r 3 0 := fun u => n19 ⟨u, hb13⟩
                  have zb02 : ¬ B G r 0 2 := fun u => n22 ⟨u, hb12⟩
                  have p3 := cut3_3 hr ⟨n0, zd30, hd31, zd32, n1, zb02⟩
                  exact Or.inl ⟨Or.inl p0, Or.inl ⟨p2, p3⟩⟩
                · have zd12 : ¬ D G r 1 2 := fun u => n10 ⟨u, hb13⟩
                  have zd23 : ¬ D G r 2 3 := fun u => n17 ⟨u, hb13⟩
                  have zb23 : ¬ B G r 2 3 := fun u => n24 ⟨hb13, u⟩
                  have p0 := cut0_0 hr ⟨hd02, hd03, zd12, hd13, zd23, hd32, zb23⟩
                  have p2 := cut2_0 hr ⟨hd02, zd12, hd32⟩
                  have zd30 : ¬ D G r 3 0 := fun u => n19 ⟨u, hb13⟩
                  have p3 := cut3_0 hr ⟨n0, zd12, zd30, hd31, hd32, n1, hb12⟩
                  exact Or.inl ⟨Or.inl p0, Or.inl ⟨p2, p3⟩⟩
        · by_cases hb12 : B G r 1 2
          · by_cases hd01 : D G r 0 1
            · by_cases hd23 : D G r 2 3
              · have zd03 : ¬ D G r 0 3 := fun u => n32 ⟨hd01, u, hd23⟩
                have zd13 : ¬ D G r 1 3 := fun u => n15 ⟨u, hb12⟩
                have zd30 : ¬ D G r 3 0 := fun u => n38 ⟨hd01, hd23, u⟩
                have zd31 : ¬ D G r 3 1 := fun u => n78 ⟨hd23, u, hb12⟩
                have zd32 : ¬ D G r 3 2 := fun u => n21 ⟨u, hb12⟩
                have zb03 : ¬ B G r 0 3 := fun u => n40 ⟨hd01, hd23, u⟩
                have zb13 : ¬ B G r 1 3 := fun u => n17 ⟨hd23, u⟩
                have zb23 : ¬ B G r 2 3 := fun u => n23 ⟨hb12, u⟩
                have p1 := cut1_5 hr ⟨zd03, zd13, zd30, zd31, zd32, zb03, zb13, zb23⟩
                have zd02 : ¬ D G r 0 2 := fun u => n5 ⟨u, hb12⟩
                have zd12 : ¬ D G r 1 2 := fun u => n2 ⟨hd01, u⟩
                have p2 := cut2_0 hr ⟨zd02, zd12, zd32⟩
                have zb02 : ¬ B G r 0 2 := fun u => n22 ⟨u, hb12⟩
                have p3 := cut3_3 hr ⟨n0, zd30, zd31, zd32, n1, zb02⟩
                exact Or.inl ⟨Or.inr p1, Or.inl ⟨p2, p3⟩⟩
              · by_cases hd03 : D G r 0 3
                · have zd02 : ¬ D G r 0 2 := fun u => n25 ⟨hd01, u, hd03⟩
                  have zd12 : ¬ D G r 1 2 := fun u => n2 ⟨hd01, u⟩
                  have zd13 : ¬ D G r 1 3 := fun u => n15 ⟨u, hb12⟩
                  have zd20 : ¬ D G r 2 0 := fun u => n31 ⟨hd01, hd03, u⟩
                  have zd23 : ¬ D G r 2 3 := fun u => n32 ⟨hd01, hd03, u⟩
                  have zd32 : ¬ D G r 3 2 := fun u => n33 ⟨hd01, hd03, u⟩
                  have zb02 : ¬ B G r 0 2 := fun u => n34 ⟨hd01, hd03, u⟩
                  have zb23 : ¬ B G r 2 3 := fun u => n35 ⟨hd01, hd03, u⟩
                  have p0 := cut0_6 hr ⟨zd02, n0, zd12, zd13, zd20, zd23, zd32, zb02, zb23⟩
                  have p2 := cut2_0 hr ⟨zd02, zd12, zd32⟩
                  have p3 := cut3_4 hr ⟨n0, zd13, hd31, zd32, n1, zb02, hb13, zb23⟩
                  exact Or.inl ⟨Or.inl p0, Or.inl ⟨p2, p3⟩⟩
                · have zd02 : ¬ D G r 0 2 := fun u => n5 ⟨u, hb12⟩
                  have zd12 : ¬ D G r 1 2 := fun u => n2 ⟨hd01, u⟩
                  have zd13 : ¬ D G r 1 3 := fun u => n15 ⟨u, hb12⟩
                  have zd32 : ¬ D G r 3 2 := fun u => n21 ⟨u, hb12⟩
                  have zb23 : ¬ B G r 2 3 := fun u => n23 ⟨hb12, u⟩
                  have p0 := cut0_0 hr ⟨zd02, hd03, zd12, zd13, hd23, zd32, zb23⟩
                  have p2 := cut2_0 hr ⟨zd02, zd12, zd32⟩
                  have zb02 : ¬ B G r 0 2 := fun u => n22 ⟨u, hb12⟩
                  have p3 := cut3_4 hr ⟨n0, zd13, hd31, zd32, n1, zb02, hb13, zb23⟩
                  exact Or.inl ⟨Or.inl p0, Or.inl ⟨p2, p3⟩⟩
            · have zd02 : ¬ D G r 0 2 := fun u => n5 ⟨u, hb12⟩
              have zd13 : ¬ D G r 1 3 := fun u => n15 ⟨u, hb12⟩
              have zd32 : ¬ D G r 3 2 := fun u => n21 ⟨u, hb12⟩
              have zb02 : ¬ B G r 0 2 := fun u => n22 ⟨u, hb12⟩
              have zb23 : ¬ B G r 2 3 := fun u => n23 ⟨hb12, u⟩
              have p1 := cut1_3 hr ⟨hd01, zd02, n0, zd13, hd31, zd32, n1, zb02, hb13, zb23⟩
              have p2 := cut2_0 hr ⟨zd02, hd12, zd32⟩
              have p3 := cut3_4 hr ⟨n0, zd13, hd31, zd32, n1, zb02, hb13, zb23⟩
              exact Or.inl ⟨Or.inr p1, Or.inl ⟨p2, p3⟩⟩
          · by_cases hd01 : D G r 0 1
            · by_cases hd03 : D G r 0 3
              · have zd02 : ¬ D G r 0 2 := fun u => n25 ⟨hd01, u, hd03⟩
                have zd12 : ¬ D G r 1 2 := fun u => n2 ⟨hd01, u⟩
                have zd20 : ¬ D G r 2 0 := fun u => n31 ⟨hd01, hd03, u⟩
                have zd23 : ¬ D G r 2 3 := fun u => n32 ⟨hd01, hd03, u⟩
                have zd32 : ¬ D G r 3 2 := fun u => n33 ⟨hd01, hd03, u⟩
                have zb02 : ¬ B G r 0 2 := fun u => n34 ⟨hd01, hd03, u⟩
                have zb23 : ¬ B G r 2 3 := fun u => n35 ⟨hd01, hd03, u⟩
                have p0 := cut0_6 hr ⟨zd02, n0, zd12, hd13, zd20, zd23, zd32, zb02, zb23⟩
                have p2 := cut2_0 hr ⟨zd02, zd12, zd32⟩
                have p3 := cut3_1 hr ⟨n0, zd12, hd13, hd31, n1, hb12, hb13⟩
                exact Or.inl ⟨Or.inl p0, Or.inl ⟨p2, p3⟩⟩
              · by_cases hd02 : D G r 0 2
                · have zd03 : ¬ D G r 0 3 := fun u => n25 ⟨hd01, hd02, u⟩
                  have zd13 : ¬ D G r 1 3 := fun u => n26 ⟨hd01, hd02, u⟩
                  have zd30 : ¬ D G r 3 0 := fun u => n27 ⟨hd01, hd02, u⟩
                  have zd32 : ¬ D G r 3 2 := fun u => n28 ⟨hd01, hd02, u⟩
                  have zb03 : ¬ B G r 0 3 := fun u => n29 ⟨hd01, hd02, u⟩
                  have zb23 : ¬ B G r 2 3 := fun u => n30 ⟨hd01, hd02, u⟩
                  have p1 := cut1_5 hr ⟨zd03, zd13, zd30, hd31, zd32, zb03, hb13, zb23⟩
                  have zd12 : ¬ D G r 1 2 := fun u => n3 ⟨hd02, u⟩
                  have zd21 : ¬ D G r 2 1 := fun u => n4 ⟨hd02, u⟩
                  have zb12 : ¬ B G r 1 2 := fun u => n5 ⟨hd02, u⟩
                  have p4 := cut4_0 hr ⟨n0, zd12, zd21, zd30, hd31, zd32, n1, zb12⟩
                  have p5 := cut5_3 hr ⟨n0, zd12, zd21, zd30, hd31, zd32, n1, zb12⟩
                  exact Or.inl ⟨Or.inr p1, Or.inr ⟨p4, p5⟩⟩
                · by_cases hd32 : D G r 3 2
                  · have zd02 : ¬ D G r 0 2 := fun u => n28 ⟨hd01, u, hd32⟩
                    have zd03 : ¬ D G r 0 3 := fun u => n33 ⟨hd01, u, hd32⟩
                    have zd12 : ¬ D G r 1 2 := fun u => n8 ⟨u, hd32⟩
                    have zd30 : ¬ D G r 3 0 := fun u => n41 ⟨hd01, u, hd32⟩
                    have zd31 : ¬ D G r 3 1 := fun u => n43 ⟨hd01, u, hd32⟩
                    have zb02 : ¬ B G r 0 2 := fun u => n45 ⟨hd01, hd32, u⟩
                    have zb03 : ¬ B G r 0 3 := fun u => n46 ⟨hd01, hd32, u⟩
                    have zb12 : ¬ B G r 1 2 := fun u => n21 ⟨hd32, u⟩
                    have zb13 : ¬ B G r 1 3 := fun u => n47 ⟨hd01, hd32, u⟩
                    have p1 := cut1_4 hr ⟨zd02, zd03, zd12, hd13, zd30, zd31, zb02, zb03, zb12, zb13⟩
                    have p2 := cut2_1 hr ⟨zd02, zd03, zd12, hd13⟩
                    have p3 := cut3_1 hr ⟨n0, zd12, hd13, zd31, n1, zb12, zb13⟩
                    exact Or.inl ⟨Or.inr p1, Or.inl ⟨p2, p3⟩⟩
                  · by_cases hd30 : D G r 3 0
                    · have zd02 : ¬ D G r 0 2 := fun u => n27 ⟨hd01, u, hd30⟩
                      have zd12 : ¬ D G r 1 2 := fun u => n2 ⟨hd01, u⟩
                      have zd13 : ¬ D G r 1 3 := fun u => n14 ⟨u, hd30⟩
                      have zd23 : ¬ D G r 2 3 := fun u => n38 ⟨hd01, u, hd30⟩
                      have zd32 : ¬ D G r 3 2 := fun u => n41 ⟨hd01, hd30, u⟩
                      have zb23 : ¬ B G r 2 3 := fun u => n42 ⟨hd01, hd30, u⟩
                      have p0 := cut0_0 hr ⟨zd02, hd03, zd12, zd13, zd23, zd32, zb23⟩
                      have p2 := cut2_0 hr ⟨zd02, zd12, zd32⟩
                      have zd31 : ¬ D G r 3 1 := fun u => n18 ⟨hd30, u⟩
                      have zb13 : ¬ B G r 1 3 := fun u => n19 ⟨hd30, u⟩
                      have p3 := cut3_1 hr ⟨n0, zd12, zd13, zd31, n1, hb12, zb13⟩
                      exact Or.inl ⟨Or.inl p0, Or.inl ⟨p2, p3⟩⟩
                    · by_cases hb03 : B G r 0 3
                      · have zd02 : ¬ D G r 0 2 := fun u => n29 ⟨hd01, u, hb03⟩
                        have zd12 : ¬ D G r 1 2 := fun u => n2 ⟨hd01, u⟩
                        have zd23 : ¬ D G r 2 3 := fun u => n40 ⟨hd01, u, hb03⟩
                        have zd32 : ¬ D G r 3 2 := fun u => n46 ⟨hd01, u, hb03⟩
                        have zb23 : ¬ B G r 2 3 := fun u => n49 ⟨hd01, hb03, u⟩
                        have p0 := cut0_0 hr ⟨zd02, hd03, zd12, hd13, zd23, zd32, zb23⟩
                        have p2 := cut2_0 hr ⟨zd02, zd12, zd32⟩
                        have zd31 : ¬ D G r 3 1 := fun u => n20 ⟨u, hb03⟩
                        have p3 := cut3_0 hr ⟨n0, zd12, hd30, zd31, zd32, n1, hb12⟩
                        exact Or.inl ⟨Or.inl p0, Or.inl ⟨p2, p3⟩⟩
                      · by_cases hb02 : B G r 0 2
                        · have zd03 : ¬ D G r 0 3 := fun u => n34 ⟨hd01, u, hb02⟩
                          have zd13 : ¬ D G r 1 3 := fun u => n37 ⟨hd01, u, hb02⟩
                          have zd32 : ¬ D G r 3 2 := fun u => n45 ⟨hd01, u, hb02⟩
                          have zb23 : ¬ B G r 2 3 := fun u => n48 ⟨hd01, hb02, u⟩
                          have p1 := cut1_5 hr ⟨zd03, zd13, hd30, hd31, zd32, hb03, hb13, zb23⟩
                          have zd12 : ¬ D G r 1 2 := fun u => n9 ⟨u, hb02⟩
                          have p2 := cut2_0 hr ⟨hd02, zd12, zd32⟩
                          have zb12 : ¬ B G r 1 2 := fun u => n22 ⟨hb02, u⟩
                          have p3 := cut3_0 hr ⟨n0, zd12, hd30, hd31, zd32, n1, zb12⟩
                          exact Or.inl ⟨Or.inr p1, Or.inl ⟨p2, p3⟩⟩
                        · have zd12 : ¬ D G r 1 2 := fun u => n2 ⟨hd01, u⟩
                          have p1 := cut1_4 hr ⟨hd02, hd03, zd12, hd13, hd30, hd31, hb02, hb03, hb12, hb13⟩
                          have p2 := cut2_0 hr ⟨hd02, zd12, hd32⟩
                          have p3 := cut3_0 hr ⟨n0, zd12, hd30, hd31, hd32, n1, hb12⟩
                          exact Or.inl ⟨Or.inr p1, Or.inl ⟨p2, p3⟩⟩
            · by_cases hd21 : D G r 2 1
              · by_cases hd32 : D G r 3 2
                · have zd02 : ¬ D G r 0 2 := fun u => n4 ⟨u, hd21⟩
                  have zd03 : ¬ D G r 0 3 := fun u => n65 ⟨u, hd21, hd32⟩
                  have zd12 : ¬ D G r 1 2 := fun u => n8 ⟨u, hd32⟩
                  have zd13 : ¬ D G r 1 3 := fun u => n12 ⟨u, hd21⟩
                  have zd31 : ¬ D G r 3 1 := fun u => n75 ⟨hd21, u, hd32⟩
                  have zb12 : ¬ B G r 1 2 := fun u => n21 ⟨hd32, u⟩
                  have zb13 : ¬ B G r 1 3 := fun u => n77 ⟨hd21, hd32, u⟩
                  have p1 := cut1_0 hr ⟨hd01, zd02, zd03, zd12, zd13, zd31, zb12, zb13⟩
                  have p2 := cut2_1 hr ⟨zd02, zd03, zd12, zd13⟩
                  have p3 := cut3_1 hr ⟨n0, zd12, zd13, zd31, n1, zb12, zb13⟩
                  exact Or.inl ⟨Or.inr p1, Or.inl ⟨p2, p3⟩⟩
                · have zd13 : ¬ D G r 1 3 := fun u => n12 ⟨u, hd21⟩
                  have p1 := cut1_2 hr ⟨hd01, n0, hd12, zd13, hd31, n1, hb12, hb13⟩
                  have zd02 : ¬ D G r 0 2 := fun u => n4 ⟨u, hd21⟩
                  have p2 := cut2_0 hr ⟨zd02, hd12, hd32⟩
                  have p3 := cut3_1 hr ⟨n0, hd12, zd13, hd31, n1, hb12, hb13⟩
                  exact Or.inl ⟨Or.inr p1, Or.inl ⟨p2, p3⟩⟩
              · have p1 := cut1_2 hr ⟨hd01, n0, hd12, hd13, hd31, n1, hb12, hb13⟩
                have p4 := cut4_1 hr ⟨n0, hd12, hd13, hd21, hd31, n1, hb12, hb13⟩
                have p5 := cut5_4 hr ⟨n0, hd12, hd13, hd21, hd31, n1, hb12, hb13⟩
                exact Or.inl ⟨Or.inr p1, Or.inr ⟨p4, p5⟩⟩

end

end IdTheory.Discovered.Shape34

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape34.F IdTheory.Discovered.Shape34.C :=
  IdTheory.Discovered.Shape34.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape34.F IdTheory.Discovered.Shape34.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape34.necessary

#print axioms IdTheory.Discovered.Shape34.necessary
