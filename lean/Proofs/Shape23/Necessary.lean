import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape23

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b | t) (sum_{t} P(t) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 ∅) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((({Y} ⊥ {A, B} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[bar T])) ∨ ((({Y} ⊥ {B} | {T, A} in G) ∨ ({B} ⊥ {T, A} | {} in G)) ∧ ({T} ⊥ {Y} | {} in G[bar T,A]) ∧ (({T} ⊥ {A} | {} in G) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A])))) ∨ ((({Y} ⊥ {A} | {T, B} in G) ∨ ({A} ⊥ {T, B} | {} in G)) ∧ ({T} ⊥ {Y} | {} in G[bar T,B]) ∧ (({T} ⊥ {B} | {} in G) ∨ (({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G[under B])))) ∨ (({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[bar T,A,B]) ∧ (({T} ⊥ {A, B} | {} in G[under T]) ∧ ({A, B} ⊥ {Y} | {T} in G[under A,B])))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [2, 3] [0]) (.dsep ⟨[0], []⟩ [0] [1] [])) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.dsep ⟨[], []⟩ [3] [0, 2] [])) (.and (.dsep ⟨[0, 2], []⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], [2]⟩ [2] [1] [0]))))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.dsep ⟨[], []⟩ [2] [0, 3] [])) (.and (.dsep ⟨[0, 3], []⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.dsep ⟨[], [3]⟩ [3] [1] [0]))))) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.and (.dsep ⟨[0, 2, 3], []⟩ [0] [1] []) (.and (.dsep ⟨[], [0]⟩ [0] [2, 3] []) (.dsep ⟨[], [2, 3]⟩ [2, 3] [1] [0])))))))
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

noncomputable section

abbrev R := Fin 4

variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

/-! ## Extending the validity identity to the boundary

Add t to each entry and renormalize its row. Only the margins used as
denominators need to stay positive at t = 0. This permits deterministic
relays at the other vertices. -/

section

/-- Continuity from the right at zero. -/
def Near (f : ℝ → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, 0 < t → t < d → |f t - f 0| < e

namespace Near

variable {f g : ℝ → ℝ}

theorem const (c : ℝ) : Near (fun _ => c) :=
  fun _ h => ⟨1, one_pos, fun _ _ _ => by simpa⟩

theorem arg : Near (fun t => t) :=
  fun e h => ⟨e, h, fun t ht hte => by simpa [abs_of_pos ht]⟩

theorem add (hf : Near f) (hg : Near g) : Near (fun t => f t + g t) := by
  intro e he
  obtain ⟨a, ha, fa⟩ := hf (e/2) (half_pos he)
  obtain ⟨b, hb, gb⟩ := hg (e/2) (half_pos he)
  refine ⟨min a b, lt_min ha hb, fun t ht h => ?_⟩
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans_lt (by
    simpa using add_lt_add (fa t ht (lt_min_iff.mp h).1) (gb t ht (lt_min_iff.mp h).2))

theorem scale {c : ℝ} (hc : 0 < c) {a e : ℝ} (h : |a| < e / c) :
    |a| * c < e := (lt_div_iff₀ hc).mp h

theorem mul (hf : Near f) (hg : Near g) : Near (fun t => f t * g t) := by
  intro e he
  have f1 := add_pos_of_nonneg_of_pos (abs_nonneg (f 0)) one_pos
  have g1 := add_pos_of_nonneg_of_pos (abs_nonneg (g 0)) one_pos
  obtain ⟨a, ha, fa⟩ := hf (min 1 (e/2 / (|g 0|+1))) (lt_min one_pos (div_pos (half_pos he) g1))
  obtain ⟨b, hb, gb⟩ := hg (e/2 / (|f 0|+1)) (div_pos (half_pos he) f1)
  refine ⟨min a b, lt_min ha hb, fun t ht h => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (fa t ht (lt_min_iff.mp h).1)
  have hf' : |f t| ≤ |f 0| + 1 := by linarith [abs_sub_abs_le_abs_sub (f t) (f 0)]
  rw [show f t * g t - f 0 * g 0 = (f t - f 0)*g 0 + (g t - g 0)*f t by ring]
  apply (abs_add_le _ _).trans_lt
  rw [abs_mul, abs_mul, ← add_halves e]
  exact add_lt_add
    ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)).trans_lt
      (scale g1 h₂))
    ((mul_le_mul_of_nonneg_left hf' (abs_nonneg _)).trans_lt
      (scale f1 (gb t ht (lt_min_iff.mp h).2)))

theorem inv (hf : Near f) (h0 : 0 < f 0) : Near (fun t => (f t)⁻¹) := by
  intro e he
  have p := half_pos h0
  obtain ⟨a, ha, fa⟩ := hf (min (f 0/2) (e * (f 0/2 * f 0))) (lt_min p (mul_pos he (mul_pos p h0)))
  refine ⟨a, ha, fun t ht h => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (fa t ht h)
  have ht' : f 0 / 2 < f t := by linarith [(abs_lt.mp h₁).1]
  have pt := p.trans ht'
  rw [inv_sub_inv (ne_of_gt pt) h0.ne', abs_div, abs_of_pos (mul_pos pt h0), abs_sub_comm]
  exact (div_lt_iff₀ (mul_pos pt h0)).mpr (h₂.trans (mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_right ht' h0) he))

theorem div (hf : Near f) (hg : Near g) (h0 : 0 < g 0) : Near (fun t => f t / g t) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv h0)

theorem sum {ι : Type} (s : Finset ι) {u : ℝ → ι → ℝ}
    (h : ∀ i ∈ s, Near (fun t => u t i)) : Near (fun t => ∑ i ∈ s, u t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const _
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem prod {ι : Type} (s : Finset ι) {u : ℝ → ι → ℝ}
    (h : ∀ i ∈ s, Near (fun t => u t i)) : Near (fun t => ∏ i ∈ s, u t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact const _
  | @insert a s ha ih =>
    simp only [prod_insert ha]
    exact (h a (mem_insert_self ..)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

theorem uniq (hf : Near f) (hg : Near g) (h : ∀ t, 0 < t → f t = g t) : f 0 = g 0 := by
  by_contra ne
  have he := half_pos (abs_pos.mpr (sub_ne_zero.mpr ne))
  obtain ⟨a, ha, fa⟩ := hf _ he
  obtain ⟨b, hb, gb⟩ := hg _ he
  let t := min a b / 2
  have pt : 0 < t := half_pos (lt_min ha hb)
  obtain ⟨ta,tb⟩ := lt_min_iff.mp (half_lt_self (lt_min ha hb))
  have h₁ := fa t pt ta
  have h₂ := gb t pt tb
  rw [h t pt, abs_sub_comm] at h₁
  linarith [abs_sub_le (f 0) (g t) (g 0)]

end Near

variable {c : Fin n → ℕ}

abbrev World (c : Fin n → ℕ) := ∀ i, Fin (c i)
abbrev Kernel (c : Fin n → ℕ) := ∀ i, World c → Fin (c i) → ℝ

structure Good (G : Graph (Fin n)) (k : Kernel c) : Prop where
  loc : ∀ i z w, (∀ j ∈ G i, z j = w j) → k i z = k i w
  nn : ∀ i z b, 0 ≤ k i z b
  norm : ∀ i z, ∑ b, k i z b = 1

def law (k : Kernel c) (S : Finset (Fin n)) (z : World c) :=
  ∏ i ∈ S, k i z (z i)

def mix (k : Kernel c) (t : ℝ) : Kernel c :=
  fun i z b => (k i z b + t) / (1 + c i * t)

@[simp] theorem mix_zero (k : Kernel c) : mix k 0 = k := by
  funext i z b
  simp [mix]

def positiveModel {k : Kernel c} (hk : Good G k) (t : ℝ) (ht : 0 < t) :
    Model G (fun i => Fin (c i)) where
  cpt := mix k t
  local_ i z w h := by unfold mix; rw [hk.loc i z w h]
  pos i z b := div_pos (add_pos_of_nonneg_of_pos (hk.nn ..) ht)
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (Nat.cast_nonneg _) ht.le))
  norm i z := by
    simp only [mix, ← sum_div, sum_add_distrib, hk.norm, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact div_self (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (Nat.cast_nonneg _) ht.le)).ne'

theorem nearLaw (k : Kernel c) (S : Finset (Fin n)) (z : World c) :
    Near (fun t => law (mix k t) S z) := by
  apply Near.prod
  intro i _
  exact ((Near.const _).add Near.arg).div
    ((Near.const 1).add ((Near.const (c i : ℝ)).mul Near.arg)) (by simp)

theorem nearMarg (k : Kernel c) (S : Finset (Fin n)) (z : World c) :
    Near (fun t => marg (law (mix k t) univ) S z) := by
  unfold marg
  apply Near.sum
  exact fun w _ => nearLaw _ _ _

theorem closure {k : Kernel c} (hk : Good G k)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hp : ∀ (S : Finset (Fin n)), S ⊆ univ.image r → ∀ z, 0 < marg (law k univ) S z)
    (x : World c) :
    (F.map r).eval (law k univ) x =
      ∑ w ∈ univ.filter (fun w : World c => w (r 0) = x (r 0) ∧ w (r 1) = x (r 1)),
        law k (univ \ {r 0}) w := by
  let f := fun t => (F.map r).eval (law (mix k t) univ) x
  let g := fun t => ∑ w ∈ univ.filter (fun w : World c =>
      w (r 0) = x (r 0) ∧ w (r 1) = x (r 1)), law (mix k t) (univ \ {r 0}) w
  have hf : Near f := by
    have hc (i : R) (D : Finset R) (z : World c) :
        Near (fun t => cond (law (mix k t) univ) {r i} (D.image r) z) :=
      (nearMarg k _ z).div (nearMarg k _ z) (by rw [mix_zero]; exact hp _ (image_mono r (subset_univ _)) _)
    unfold f F
    simp only [Formula.map, Formula.eval_sum, Formula.eval_mul, Formula.eval_prob]
    apply Near.sum
    intro z _
    apply Near.mul (hc _ _ _)
    apply Near.mul (hc _ _ _)
    apply Near.sum
    exact fun w _ => (hc _ _ _).mul (hc _ _ _)
  have hg : Near g := by
    unfold g
    apply Near.sum
    exact fun w _ => nearLaw _ _ _
  have hfg : ∀ t, 0 < t → f t = g t := by
    intro t ht
    change (F.map r).eval (positiveModel hk t ht).joint x = _
    rw [hv c (positiveModel hk t ht) x]
    simp only [Model.effect, marg, Model.doJoint, positiveModel, g, law, sum_filter,
      mem_singleton, forall_eq, ite_and]
    apply sum_congr rfl
    intro w _
    split_ifs <;> rfl
  simpa only [f, g, mix_zero] using hf.uniq hg hfg

end

/-! ## Binary calculations on the four roles

Each row gives the true bit weight 2^k out of 5 when k inputs are true.
The two independent fair bits are averaged out. The denominator of a cell
is 4 * 5^4 observationally and 4 * 5^3 after removing the treatment table. -/

section

/-- Two binary inputs per table, unused slots read zero. -/
inductive Wire
  | off
  | node (l : R)
  | left
  | right

abbrev Plan := R → Wire × Wire
abbrev Bits := R → Bool

def Wire.val (x : Bits) (h k : Bool) : Wire → Bool
  | .off => false
  | .node i => x i
  | .left => h
  | .right => k

def weight (u v b : Bool) : ℕ :=
  let w := if u then (if v then 4 else 2) else (if v then 2 else 1)
  if b then w else 5 - w

def table (u v b : Bool) : ℝ := (weight u v b : ℝ) / 5

theorem table_pos (u v b : Bool) : 0 < table u v b := by
  cases u <;> cases v <;> cases b <;> norm_num [table, weight]

theorem table_sum (u v : Bool) : ∑ b, table u v b = 1 := by
  cases u <;> cases v <;> norm_num [Fintype.sum_bool, table, weight]

def wt (p : Plan) (x : Bits) (h k : Bool) (i : R) : ℕ :=
  weight ((p i).1.val x h k) ((p i).2.val x h k) (x i)

def vec (t y a b : Bool) : Bits := ![t,y,a,b]

def both (f : Bool → ℕ) : ℕ := f true + f false

def cells (p : Plan) (doT : Bool) (t y a b : Bool) : ℕ :=
  both fun h => both fun k =>
    let w := wt p (vec t y a b) h k
    (if doT then 1 else w 0) * w 1 * w 2 * w 3

def mass (p : Plan) (t a b : Bool) := both fun y => cells p false t y a b
def ma (p : Plan) (t a : Bool) := both fun b => mass p t a b
def mb (p : Plan) (t b : Bool) := both fun a => mass p t a b
def pt (p : Plan) (t : Bool) := both fun a => ma p t a

def calcF (p : Plan) : ℚ :=
  let frac := fun n d : ℕ => (n : ℚ) / d
  let two := fun f : Bool → ℚ => f true + f false
  two fun b => two fun a =>
    frac (ma p true a) (pt p true) *
    (frac (mb p true b) (pt p true) *
    two fun t => frac (pt p t) (both (pt p)) *
      frac (cells p false t true a b) (mass p t a b))

def calcD (p : Plan) : ℚ := (↑(both fun b => both fun a => cells p true true true a b) : ℚ) / 500

end

/-! ## Realizing the inputs in an arbitrary DAG

A hidden vertex carries a pair of bits per source. It receives each
reachable source through one chosen parent. A role sends only its observed
bit. The two fair bits originate at u and v, which may coincide. The
assignment encode specifies all relay values for fixed role and source bits. -/

section

def Seen (r : R → Fin n) (i : Fin n) := ∃ l, r l = i

/-- Paths with no role among the interior vertices. -/
inductive Link (G : Graph (Fin n)) (r : R → Fin n) (s : Fin n) : Fin n → Prop
  | edge {i} : s ∈ G i → Link G r s i
  | step {j i} : Link G r s j → ¬Seen r j → j ∈ G i → Link G r s i

def D (G : Graph (Fin n)) (r : R → Fin n) (i j : R) := Link G r (r i) (r j)

def H (G : Graph (Fin n)) (r : R → Fin n) (i j : R) :=
  ∃ s, ¬Seen r s ∧ Link G r s (r i) ∧ Link G r s (r j)

variable {u v : Fin n} {p : Plan}

def Feeds (G : Graph (Fin n)) (r : R → Fin n) (u v : Fin n) (l : R) : Wire → Prop
  | .off => True
  | .node i => D G r i l
  | .left => ¬Seen r u ∧ Link G r u (r l)
  | .right => ¬Seen r v ∧ Link G r v (r l)

def Fits (G : Graph (Fin n)) (r : R → Fin n) (u v : Fin n) (p : Plan) :=
  ∀ l, Feeds G r u v l (p l).1 ∧ Feeds G r u v l (p l).2

open Classical in
def sizeV (r : R → Fin n) (i : Fin n) : ℕ :=
  if Seen r i then 2 else Fintype.card (Fin n → Bool × Bool)

def code {i : Fin n} (hi : Seen r i) : Bool ≃ Fin (sizeV r i) :=
  Fintype.equivFinOfCardEq (by simp [sizeV, hi])

def packet {i : Fin n} (hi : ¬Seen r i) : (Fin n → Bool × Bool) ≃ Fin (sizeV r i) :=
  Fintype.equivFinOfCardEq (by simp [sizeV, hi])

def atRole (r : R → Fin n) (l : R) : Bool ≃ Fin (sizeV r (r l)) :=
  code ⟨l,rfl⟩

def obs (r : R → Fin n) (z : World (sizeV r)) : Bits :=
  fun l => (atRole r l).symm (z (r l))

open Classical in
def signal (r : R → Fin n) (u v : Fin n) (x : Bits) (h k : Bool) (s : Fin n) :
    Bool × Bool :=
  if hs : Seen r s then (x hs.choose, false)
  else (if s = u then h else false, if s = v then k else false)

theorem seen_role (l : R) : Seen r (r l) := ⟨l,rfl⟩

theorem signal_role (hr : Function.Injective r) (x : Bits) (h k : Bool) (l : R) :
    signal r u v x h k (r l) = (x l, false) := by
  rw [signal, dite_eq_left (seen_role l), hr (seen_role (r := r) l).choose_spec]

open Classical in
def encode (G : Graph (Fin n)) (r : R → Fin n) (u v : Fin n)
    (x : Bits) (h k : Bool) : World (sizeV r) :=
  fun i => if hi : Seen r i then code hi (x hi.choose)
    else packet hi fun s =>
      if s = i ∨ Link G r s i then signal r u v x h k s else (false,false)

theorem encode_role (hr : Function.Injective r) (x : Bits) (h k : Bool) (l : R) :
    encode G r u v x h k (r l) = atRole r l (x l) := by
  rw [encode, dite_eq_left (seen_role l), hr (seen_role (r := r) l).choose_spec]
  rfl

theorem obs_encode (hr : Function.Injective r) (x : Bits) (h k : Bool) :
    obs r (encode G r u v x h k) = x := by
  funext l
  simp [obs,encode_role hr]

open Classical in
def readMsg (r : R → Fin n) (z : World (sizeV r)) (j s : Fin n) : Bool × Bool :=
  if hj : Seen r j then ((code hj).symm (z j),false)
  else (packet hj).symm (z j) s

def Par (G : Graph (Fin n)) (r : R → Fin n) (i s j : Fin n) :=
  j ∈ G i ∧ (s = j ∨ (¬Seen r j ∧ Link G r s j))

open Classical in
def fetch (G : Graph (Fin n)) (r : R → Fin n) (z : World (sizeV r)) (i s : Fin n) :=
  if e : ∃ j, Par G r i s j then readMsg r z e.choose s else (false,false)

theorem fetch_loc {i : Fin n} {z w : World (sizeV r)} (a : ∀ j ∈ G i, z j = w j) :
    fetch G r z i = fetch G r w i := by
  funext s
  unfold fetch
  split
  next e =>
    have eq := a e.choose e.choose_spec.1
    unfold readMsg
    rw [eq]
  rfl

open Classical in
theorem fetch_encode (x : Bits) (h k : Bool) (i s : Fin n) :
    fetch G r (encode G r u v x h k) i s =
      if _ : Link G r s i then signal r u v x h k s else (false,false) := by
  classical
  unfold fetch
  split
  next e =>
    obtain ⟨hj,hj'⟩ := e.choose_spec
    have hs : Link G r s i := by
      rcases hj' with eq | ⟨a,b⟩
      · rw [eq]; exact .edge hj
      · exact .step b a hj
    rw [dite_eq_left hs]
    unfold readMsg
    split
    next hjr =>
      have eq := hj'.resolve_right (fun h' => h'.1 hjr)
      rw [congrArg (signal r u v x h k) eq]
      simp [encode,signal,hjr]
    next hjr =>
      have hs' : s = e.choose ∨ Link G r s e.choose := hj'.imp_right And.right
      simp [encode,hjr,hs']
  next e =>
    rw [dite_eq_right]
    intro l
    cases l with
    | edge m => exact e ⟨s,m,.inl rfl⟩
    | step l' hj m => exact e ⟨_,m,.inr ⟨hj,l'⟩⟩

def Wire.get (r : R → Fin n) (u v : Fin n) (f : Fin n → Bool × Bool) : Wire → Bool
  | .off => false
  | .node l => (f (r l)).1
  | .left => (f u).1
  | .right => (f v).2

theorem wire_eq (hr : Function.Injective r) (x : Bits) (h k : Bool) {l : R} {w : Wire}
    (fit : Feeds G r u v l w) :
    w.get r u v (fetch G r (encode G r u v x h k) (r l)) = w.val x h k := by
  classical
  cases w with
  | off => rfl
  | node j =>
    change Link G r (r j) (r l) at fit
    simp [Wire.get, Wire.val, fetch_encode, fit, signal_role hr]
  | left =>
    obtain ⟨nu,hu⟩ := fit
    simp [Wire.get, Wire.val, fetch_encode, hu, signal, nu]
  | right =>
    obtain ⟨nv,hv⟩ := fit
    simp [Wire.get, Wire.val, fetch_encode, hv, signal, nv]

def relay (G : Graph (Fin n)) (r : R → Fin n) (u v : Fin n)
    (h k : Bool) (i : Fin n) (z : World (sizeV r)) (s : Fin n) :=
  if s = i then (if i = u then h else false, if i = v then k else false)
  else fetch G r z i s

open Classical in
def draw (G : Graph (Fin n)) (r : R → Fin n) (u v : Fin n) (p : Plan)
    (h k : Bool) : Kernel (sizeV r) :=
  fun i z b =>
    if hi : Seen r i then
      let f := fetch G r z i
      table ((p hi.choose).1.get r u v f) ((p hi.choose).2.get r u v f) ((code hi).symm b)
    else if b = packet hi (relay G r u v h k i z) then 1 else 0

theorem draw_good (G : Graph (Fin n)) (r : R → Fin n) (u v : Fin n) (p : Plan)
    (h k : Bool) : Good G (draw G r u v p h k) := by
  constructor
  · intro i z w e
    funext b
    have el : relay G r u v h k i z = relay G r u v h k i w := by
      funext s; simp only [relay,fetch_loc e]
    simp only [draw,el, fetch_loc e]
  · intro i z b
    unfold draw
    split
    · exact (table_pos ..).le
    · split <;> norm_num
  · intro i z
    by_cases hi : Seen r i
    · simp only [draw, dite_eq_left hi]
      rw [← Equiv.sum_comp (code hi)]
      simp only [Equiv.symm_apply_apply, table_sum]
    · simp only [draw, dite_eq_right hi]
      simp

theorem draw_role (hr : Function.Injective r) (fit : Fits G r u v p)
    (x : Bits) (h k : Bool) (l : R) :
    draw G r u v p h k (r l) (encode G r u v x h k) (encode G r u v x h k (r l)) =
      (wt p x h k l : ℝ) / 5 := by
  simp only [draw, dite_eq_left (seen_role l), hr (seen_role (r := r) l).choose_spec, encode_role hr,
    wire_eq hr x h k (fit l).1, wire_eq hr x h k (fit l).2, atRole, Equiv.symm_apply_apply]
  rfl

theorem draw_hidden {i : Fin n} (hi : ¬Seen r i)
    (x : Bits) (h k : Bool) (b : Fin (sizeV r i)) :
    draw G r u v p h k i (encode G r u v x h k) b =
      if b = encode G r u v x h k i then 1 else 0 := by
  classical
  rw [draw, dite_eq_right hi]
  have e : packet hi (relay G r u v h k i (encode G r u v x h k)) = encode G r u v x h k i := by
    conv => rhs; rw [encode, dite_eq_right hi]
    congr 1
    funext s
    by_cases hs : s = i
    · subst s; simp [relay,signal,hi]
    · simp [relay,hs,fetch_encode]
  rw [e]

end

/-! ## Marginalizing the relay vertices

Each fair bit affects only one local kernel for a fixed assignment. Thus
the product of averaged tables is the average of products. With both bits
fixed, induction on the DAG ranking forces every nonzero summand to be
the encoded assignment. This argument also applies with T intervened on. -/

section

variable {u v : Fin n} {p : Plan}

def mean (a b : ℝ) := (a+b)/2

theorem mean_prod {ι : Type} [DecidableEq ι] (s : Finset ι) (a b : ι → ℝ)
    (u : ι) (h : ∀ i, i ≠ u → a i = b i) :
    (∏ i ∈ s, mean (a i) (b i)) = mean (∏ i ∈ s, a i) (∏ i ∈ s, b i) := by
  have he (i) (hi : i ≠ u) : mean (a i) (b i) = b i := by rw [h i hi]; unfold mean; ring
  by_cases hu : u ∈ s
  · have e₁ : ∏ i ∈ s.erase u, a i = ∏ i ∈ s.erase u, b i :=
      prod_congr rfl fun i m => h i (mem_erase.mp m).1
    have e₂ : ∏ i ∈ s.erase u, mean (a i) (b i) = ∏ i ∈ s.erase u, b i :=
      prod_congr rfl fun i m => he i (mem_erase.mp m).1
    rw [← prod_erase_mul _ _ hu, ← prod_erase_mul _ a hu, ← prod_erase_mul _ b hu,
      e₁,e₂]
    unfold mean
    ring
  · have e (i) (hi : i ∈ s) : i ≠ u := fun w => hu (w ▸ hi)
    rw [prod_congr (s₂ := s) (g := b) rfl (fun i m => he i (e i m)),
        prod_congr (s₂ := s) (g := b) rfl (fun i m => h i (e i m))]
    unfold mean
    ring

def avg {c : Fin n → ℕ} (a b : Kernel c) : Kernel c :=
  fun i z j => mean (a i z j) (b i z j)

theorem Good.avg {c : Fin n → ℕ} {a b : Kernel c} (ha : Good G a) (hb : Good G b) :
    Good G (avg a b) := by
  constructor
  · intro i z w e
    unfold Shape23.avg
    rw [ha.loc i z w e, hb.loc i z w e]
  · intro i z j
    exact div_nonneg (add_nonneg (ha.nn i z j) (hb.nn i z j)) (by norm_num)
  · intro i z
    simp only [Shape23.avg,mean,← sum_div,sum_add_distrib,ha.norm,hb.norm]
    norm_num

def simK (G : Graph (Fin n)) (r : R → Fin n) (u v : Fin n) (p : Plan) :=
  let d := draw G r u v p
  avg (avg (d true true) (d true false)) (avg (d false true) (d false false))

theorem simGood : Good G (simK G r u v p) :=
  Good.avg (Good.avg (draw_good ..) (draw_good ..)) (Good.avg (draw_good ..) (draw_good ..))

theorem draw_same (i : Fin n) (z : World (sizeV r)) (h k h' k' : Bool)
    (e : i = u → h = h') (e' : i = v → k = k') :
    draw G r u v p h k i z = draw G r u v p h' k' i z := by
  have ee : relay G r u v h k i z = relay G r u v h' k' i z := by
    funext s
    unfold relay
    split_ifs <;> simp_all
  funext b
  simp only [draw,ee]

theorem law_sim (s : Finset (Fin n)) (z : World (sizeV r)) :
    law (simK G r u v p) s z =
    let d := fun h k => law (draw G r u v p h k) s z
    mean (mean (d true true) (d true false)) (mean (d false true) (d false false)) := by
  simp only [simK, avg, law]
  rw [mean_prod _ _ _ u]
  · congr 1 <;> apply mean_prod _ _ _ v <;> intro i hi <;>
      rw [draw_same i z _ true _ false (fun _ => rfl) (fun m => (hi m).elim)]
  · intro i hi
    rw [draw_same i z true true false true (fun m => (hi m).elim) (fun _ => rfl),
        draw_same i z true false false false (fun m => (hi m).elim) (fun _ => rfl)]

def cut {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (d : Bool) : Finset ι :=
  if d then univ \ {i} else univ

theorem cut_mem {i : Fin n} {d : Bool} (hi : ¬Seen r i) : i ∈ cut (r 0) d := by
  have hn : i ≠ r 0 := fun e => hi ⟨0,e.symm⟩
  cases d <;> simp [cut, hn]

theorem support (hg : Acyclic G) (hr : Function.Injective r) (z : World (sizeV r))
    (x : Bits) (e : obs r z = x) (d h k : Bool)
    (hn : law (draw G r u v p h k) (cut (r 0) d) z ≠ 0) :
    z = encode G r u v x h k := by
  obtain ⟨rank,lt⟩ := hg
  funext i
  suffices ∀ m, ∀ j, rank j = m → z j = encode G r u v x h k j from this _ i rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro j hj
    by_cases a : Seen r j
    · obtain ⟨l,rfl⟩ := a
      rw [encode_role hr, ← e]
      exact ((atRole r l).apply_symm_apply _).symm
    by_contra ne
    apply hn
    apply prod_eq_zero (cut_mem a)
    rw [(draw_good G r u v p h k).loc j z (encode G r u v x h k)
        (fun i hi => ih _ (hj ▸ lt j i hi) i rfl), draw_hidden a, ite_eq_right ne]

theorem law_encoded (hr : Function.Injective r) (fit : Fits G r u v p)
    (x : Bits) (d h k : Bool) :
    law (draw G r u v p h k) (cut (r 0) d) (encode G r u v x h k) =
      let w := wt p x h k
      (↑((if d then 1 else w 0) * w 1 * w 2 * w 3) : ℝ) /
        (if d then 125 else 625) := by
  have sub : (cut (0 : R) d).image r ⊆ cut (r 0) d := by
    intro i hi
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hi
    cases d
    · simp [cut]
    · simpa [cut, hr.eq_iff] using hl
  unfold law
  rw [← prod_subset sub, prod_image hr.injOn]
  · simp only [draw_role hr fit]
    cases d
    · simp [cut,Fin.prod_univ_four]; ring
    · have e : cut (0 : R) true = {1,2,3} := by decide
      rw [e]
      norm_num
      ring
  · intro i hi hni
    have a : ¬Seen r i := by
      rintro ⟨l,rfl⟩
      apply hni
      refine mem_image.mpr ⟨l,?_,rfl⟩
      cases d
      · simp [cut]
      · simpa [cut,hr.eq_iff] using hi
    rw [draw_hidden a,ite_eq_left rfl]

theorem marg_draw (hg : Acyclic G) (hr : Function.Injective r) (fit : Fits G r u v p)
    (z : World (sizeV r)) (x : Bits) (e : obs r z = x) (d h k : Bool) :
    marg (law (draw G r u v p h k) (cut (r 0) d)) (univ.image r) z =
      let w := wt p x h k
      (↑((if d then 1 else w 0) * w 1 * w 2 * w 3) : ℝ) /
        (if d then 125 else 625) := by
  unfold marg
  rw [sum_eq_single_of_mem (encode G r u v x h k), law_encoded hr fit]
  swap
  · intro w hw ne
    by_contra nz
    apply ne
    apply support hg hr w x _ d h k nz
    rw [← e]
    funext l
    simp only [mem_filter] at hw
    simp only [obs, hw.2 (r l) (mem_image_of_mem r (mem_univ l))]
  · simp only [mem_filter, mem_univ, true_and]
    intro i hi
    obtain ⟨l,_,rfl⟩ := mem_image.mp hi
    rw [encode_role hr, ← e]
    exact (atRole r l).apply_symm_apply _

theorem sum_mean {ι : Type} (s : Finset ι) (f g : ι → ℝ) :
    ∑ i ∈ s, mean (f i) (g i) = mean (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  simp only [mean,← sum_div,sum_add_distrib]

theorem full (hg : Acyclic G) (hr : Function.Injective r) (fit : Fits G r u v p)
    (z : World (sizeV r)) (d t y a b : Bool) (e : obs r z = vec t y a b) :
    marg (law (simK G r u v p) (cut (r 0) d)) (univ.image r) z =
      (cells p d t y a b : ℝ) / (if d then 500 else 2500) := by
  have eq := marg_draw hg hr fit z _ e d
  let m := fun h k => marg (law (draw G r u v p h k) (cut (r 0) d)) (univ.image r) z
  trans mean (mean (m true true) (m true false)) (mean (m false true) (m false false))
  · unfold m marg
    simp only [law_sim,sum_mean]
  unfold m
  rw [eq,eq,eq,eq]
  cases d <;> simp only [cells,both,Bool.false_eq_true, ↓reduceIte, Nat.cast_add, mean] <;> ring

end

/-! ## Relating the binary calculations to Formula.eval and the intervention

The predicate Census records the margin on all four roles. Marginalizing
one role at a time gives all terms of the two calculations. -/

section

variable {u v : Fin n} {p : Plan}

def put (r : R → Fin n) (z : World (sizeV r)) (l : R) (b : Bool) :=
  Function.update z (r l) (atRole r l b)

theorem obs_put (hr : Function.Injective r) (z : World (sizeV r)) (i : R) (b : Bool) (j : R) :
    obs r (put r z i b) j = if j = i then b else obs r z j := by
  by_cases h : j = i
  · subst j; simp [obs,put]
  simp [obs,put,Function.update_of_ne (hr.ne h),h]

theorem sumOut (f : World (sizeV r) → ℝ) (z : World (sizeV r))
    (l : R) (S : Finset (Fin n)) (h : r l ∉ S) :
    marg f S z = marg f (insert (r l) S) (put r z l true) +
      marg f (insert (r l) S) (put r z l false) := by
  rw [← sum_marg_insert f h, ← Equiv.sum_comp (atRole r l), Fintype.sum_bool]
  rfl

theorem sumIn (z : World (sizeV r)) (l : R) (S : Finset (Fin n)) (h : r l ∉ S)
    (f : World (sizeV r) → ℝ) :
    ∑ w ∈ off (insert (r l) S) z, f w =
    ∑ w ∈ off S z, (f (put r w l true) + f (put r w l false)) := by
  rw [sum_off_insert h]
  refine sum_congr rfl fun w _ => ?_
  rw [← Equiv.sum_comp (atRole r l), Fintype.sum_bool]
  rfl

theorem sumOne (z : World (sizeV r)) (l : R) (f : World (sizeV r) → ℝ) :
    ∑ w ∈ off {r l} z, f w = f (put r z l true) + f (put r z l false) := by
  simpa only [insert_empty_eq,off_empty,sum_singleton] using sumIn z l ∅ (notMem_empty _) f

def Census (r : R → Fin n) (p : Plan) (d : Bool) (f : World (sizeV r) → ℝ) :=
  ∀ z, marg f (univ.image r) z =
    (cells p d (obs r z 0) (obs r z 1) (obs r z 2) (obs r z 3) : ℝ) /
      (if d then 500 else 2500)

theorem census (hg : Acyclic G) (hr : Function.Injective r) (fit : Fits G r u v p) (d : Bool) :
    Census r p d (law (simK G r u v p) (cut (r 0) d)) := by
  intro z
  apply full hg hr fit
  funext l
  have h : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := (by decide : ∀ i : R, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) l
  rcases h with rfl|rfl|rfl|rfl <;> rfl

theorem wt_pos (p : Plan) (x : Bits) (h k : Bool) (l : R) : 0 < wt p x h k l := by
  have a (u v b : Bool) : 0 < weight u v b := by
    cases u <;> cases v <;> cases b <;> decide
  exact a ..

theorem census_pos {f : World (sizeV r) → ℝ} (hf : Census r p false f) (nn : ∀ z, 0 ≤ f z)
    (S : Finset (Fin n)) (hs : S ⊆ univ.image r) (z : World (sizeV r)) :
    0 < marg f S z := by
  have h : 0 < marg f (univ.image r) z := by
    rw [hf z]
    apply div_pos _ (by norm_num)
    apply Nat.cast_pos.mpr
    simp only [cells,both,Bool.false_eq_true,↓reduceIte]
    repeat' first | apply add_pos | apply Nat.mul_pos | exact wt_pos ..
  refine h.trans_le (sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ => nn w))
  intro w hw
  simp only [mem_filter, mem_univ, true_and] at hw ⊢
  exact fun i hi => hw i (hs hi)

theorem roles4 : ({r 1,r 0,r 2,r 3} : Finset (Fin n)) = univ.image r := by
  rw [show (univ : Finset R) = {1,0,2,3} by decide]
  simp

theorem evalD {f : World (sizeV r) → ℝ} (hr : Function.Injective r)
    (hf : Census r p true f) (x : World (sizeV r)) (e : obs r x 0 = true) (e' : obs r x 1 = true) :
    (∑ w ∈ univ.filter (fun w : World (sizeV r) => w (r 0) = x (r 0) ∧ w (r 1) = x (r 1)),
        f w) = (calcD p : ℝ) := by
  have h4 : ({r 2,r 3,r 0,r 1} : Finset (Fin n)) = univ.image r := by
    rw [show (univ : Finset R) = {2,3,0,1} by decide]
    simp
  trans marg f {r 0,r 1} x
  · simp only [marg,mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
  have e₁ := sumOut f x 3 {r 0,r 1} (by simp [hr.eq_iff])
  have e₂ (z) := sumOut f z 2 {r 3,r 0,r 1} (by simp [hr.eq_iff])
  rw [e₁,e₂,e₂,h4]
  simp only [hf _,obs_put hr,e,e',calcD,both,Rat.cast_div,Nat.cast_add]
  norm_num
  ring

theorem evalF {f : World (sizeV r) → ℝ} (hr : Function.Injective r)
    (hf : Census r p false f) (x : World (sizeV r)) (e : obs r x 0 = true) (e' : obs r x 1 = true) :
    (F.map r).eval f x = (calcF p : ℝ) := by
  have h4 (z) : marg f {r 1,r 0,r 2,r 3} z =
      (cells p false (obs r z 0) (obs r z 1) (obs r z 2) (obs r z 3) : ℝ) / 2500 := by
    rw [roles4]; exact hf z
  have hm (z) : marg f {r 0,r 2,r 3} z =
      (mass p (obs r z 0) (obs r z 2) (obs r z 3) : ℝ) / 2500 := by
    rw [sumOut f z 1 _ (by simp [hr.eq_iff]),h4,h4]
    norm_num [mass,both,obs_put hr,add_div]
  have ha (z) : marg f {r 2,r 0} z = (ma p (obs r z 0) (obs r z 2) : ℝ) / 2500 := by
    rw [sumOut f z 3 _ (by simp [hr.eq_iff]),
      show ({r 3,r 2,r 0} : Finset (Fin n)) = {r 0,r 2,r 3} by
        ext; simp only [mem_insert,mem_singleton]; tauto, hm, hm]
    norm_num [ma,both,obs_put hr,add_div]
  have hb (z) : marg f {r 3,r 0} z = (mb p (obs r z 0) (obs r z 3) : ℝ) / 2500 := by
    rw [sumOut f z 2 _ (by simp [hr.eq_iff]),
      show ({r 2,r 3,r 0} : Finset (Fin n)) = {r 0,r 2,r 3} by
        ext; simp only [mem_insert,mem_singleton]; tauto, hm, hm]
    norm_num [mb,both,obs_put hr,add_div]
  have ht (z) : marg f {r 0} z = (pt p (obs r z 0) : ℝ) / 2500 := by
    rw [sumOut f z 2 _ (by simp [hr.eq_iff]),ha,ha]
    norm_num [pt,both,obs_put hr,add_div]
  have hall (z) : marg f ∅ z = (both (pt p) : ℝ) / 2500 := by
    rw [sumOut f z 0 _ (by simp)]
    simp [ht,both,obs_put hr,add_div]
  have inner (z) (g : World (sizeV r) → ℝ) := sumOne z 0 g
  have outer (g : World (sizeV r) → ℝ) := sumIn x 2 {r 3} (by simp [hr.eq_iff]) g
  simp only [F, Formula.map, image_insert,image_singleton,image_empty, Formula.eval_sum,
    Formula.eval_mul,Formula.eval_prob]
  unfold off at inner outer
  erw [outer]
  have out := sumOne x 3
  unfold off at out
  erw [out]
  simp only [inner,cond,← Finset.insert_eq,insert_empty_eq,h4,hm,ha,hb,ht,hall,
    div_div_div_cancel_right₀ (by norm_num : (2500:ℝ) ≠ 0),obs_put hr,
    e,e',calcF,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast]
  norm_num

theorem obstruction (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (u v : Fin n) (p : Plan) (fit : Fits G r u v p) (bad : calcF p ≠ calcD p) : False := by
  let x := encode G r u v (vec true true false false) false false
  have e : obs r x 0 = true := by unfold x; rw [obs_encode hr]; rfl
  have e' : obs r x 1 = true := by unfold x; rw [obs_encode hr]; rfl
  have hf : Census r p false (law (simK G r u v p) univ) := census hg hr fit false
  have hd : Census r p true (law (simK G r u v p) (univ \ {r 0})) := census hg hr fit true
  have cl := closure simGood hv (census_pos hf
    (fun z => prod_nonneg fun i _ => simGood.nn i z (z i))) x
  rw [evalF hr hf x e e', evalD hr hd x e e'] at cl
  exact bad (by exact_mod_cast cl)

end

/-! ## Local obstructions

A lowercase pair denotes a directed link. An uppercase pair denotes a
hidden fork. Each incompatibility follows by installing its input tables
in the general construction and checking the resulting rational inequality. -/

section

theorem casesR {P : R → Prop} (p0 : P 0) (p1 : P 1) (p2 : P 2) (p3 : P 3) : ∀ i, P i := by
  intro i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
  rcases hi with rfl|rfl|rfl|rfl <;> assumption

/-- Forbidden configurations of directed links and hidden forks. -/
structure Clean (G : Graph (Fin n)) (r : R → Fin n) : Prop where
  ban_ty : D G r 0 1 → False
  ban_ta_ya : D G r 0 2 → D G r 1 2 → False
  ban_ta_YA : D G r 0 2 → H G r 1 2 → False
  ban_tb_yb : D G r 0 3 → D G r 1 3 → False
  ban_tb_YB : D G r 0 3 → H G r 1 3 → False
  ban_yt_ya : D G r 1 0 → D G r 1 2 → False
  ban_yt_yb : D G r 1 0 → D G r 1 3 → False
  ban_yt_at : D G r 1 0 → D G r 2 0 → False
  ban_yt_ay : D G r 1 0 → D G r 2 1 → False
  ban_yt_bt : D G r 1 0 → D G r 3 0 → False
  ban_yt_by : D G r 1 0 → D G r 3 1 → False
  ban_yt_TA : D G r 1 0 → H G r 0 2 → False
  ban_yt_TB : D G r 1 0 → H G r 0 3 → False
  ban_yt_YA : D G r 1 0 → H G r 1 2 → False
  ban_yt_YB : D G r 1 0 → H G r 1 3 → False
  ban_ya_yb : D G r 1 2 → D G r 1 3 → False
  ban_ya_at : D G r 1 2 → D G r 2 0 → False
  ban_ya_by : D G r 1 2 → D G r 3 1 → False
  ban_ya_ba : D G r 1 2 → D G r 3 2 → False
  ban_ya_TY : D G r 1 2 → H G r 0 1 → False
  ban_ya_TA : D G r 1 2 → H G r 0 2 → False
  ban_ya_YB : D G r 1 2 → H G r 1 3 → False
  ban_ya_AB : D G r 1 2 → H G r 2 3 → False
  ban_yb_ay : D G r 1 3 → D G r 2 1 → False
  ban_yb_ab : D G r 1 3 → D G r 2 3 → False
  ban_yb_bt : D G r 1 3 → D G r 3 0 → False
  ban_yb_TY : D G r 1 3 → H G r 0 1 → False
  ban_yb_TB : D G r 1 3 → H G r 0 3 → False
  ban_yb_YA : D G r 1 3 → H G r 1 2 → False
  ban_yb_AB : D G r 1 3 → H G r 2 3 → False
  ban_at_ay : D G r 2 0 → D G r 2 1 → False
  ban_at_TY : D G r 2 0 → H G r 0 1 → False
  ban_at_YA : D G r 2 0 → H G r 1 2 → False
  ban_ay_TA : D G r 2 1 → H G r 0 2 → False
  ban_ab_YB : D G r 2 3 → H G r 1 3 → False
  ban_bt_by : D G r 3 0 → D G r 3 1 → False
  ban_bt_TY : D G r 3 0 → H G r 0 1 → False
  ban_bt_YB : D G r 3 0 → H G r 1 3 → False
  ban_by_TB : D G r 3 1 → H G r 0 3 → False
  ban_ba_YA : D G r 3 2 → H G r 1 2 → False
  ban_TY_TA : H G r 0 1 → H G r 0 2 → False
  ban_TY_TB : H G r 0 1 → H G r 0 3 → False
  ban_TA_YA : H G r 0 2 → H G r 1 2 → False
  ban_TB_YB : H G r 0 3 → H G r 1 3 → False
  ban_YA_AB : H G r 1 2 → H G r 2 3 → False
  ban_YB_AB : H G r 1 3 → H G r 2 3 → False
  ban_ya_ab_bt : D G r 1 2 → D G r 2 3 → D G r 3 0 → False
  ban_yb_at_ba : D G r 1 3 → D G r 2 0 → D G r 3 2 → False
  ban_at_ab_by : D G r 2 0 → D G r 2 3 → D G r 3 1 → False
  ban_at_by_ba : D G r 2 0 → D G r 3 1 → D G r 3 2 → False
  ban_at_by_AB : D G r 2 0 → D G r 3 1 → H G r 2 3 → False
  ban_at_ba_YB : D G r 2 0 → D G r 3 2 → H G r 1 3 → False
  ban_ay_ab_bt : D G r 2 1 → D G r 2 3 → D G r 3 0 → False
  ban_ay_ab_by : D G r 2 1 → D G r 2 3 → D G r 3 1 → False
  ban_ay_bt_ba : D G r 2 1 → D G r 3 0 → D G r 3 2 → False
  ban_ay_bt_AB : D G r 2 1 → D G r 3 0 → H G r 2 3 → False
  ban_ay_by_ba : D G r 2 1 → D G r 3 1 → D G r 3 2 → False
  ban_ay_by_AB : D G r 2 1 → D G r 3 1 → H G r 2 3 → False
  ban_ay_ba_TB : D G r 2 1 → D G r 3 2 → H G r 0 3 → False
  ban_ay_ba_YB : D G r 2 1 → D G r 3 2 → H G r 1 3 → False
  ban_ab_bt_YA : D G r 2 3 → D G r 3 0 → H G r 1 2 → False
  ban_ab_by_TA : D G r 2 3 → D G r 3 1 → H G r 0 2 → False
  ban_ab_by_YA : D G r 2 3 → D G r 3 1 → H G r 1 2 → False

theorem clean (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : Clean G r := by
  constructor
  · intro hty
    refine obstruction hg hr hv (r 0) (r 0) ![(.off,.off),(.node 0,.off),(.off,.off),(.off,.off)] ?_ ?_
    · exact casesR ⟨trivial,trivial⟩ ⟨hty,trivial⟩ ⟨trivial,trivial⟩ ⟨trivial,trivial⟩
    · decide +kernel
  · intro hta hya
    refine obstruction hg hr hv (r 0) (r 0) ![(.off,.off),(.off,.off),(.node 0,.node 1),(.off,.off)] ?_ ?_
    · exact casesR ⟨trivial,trivial⟩ ⟨trivial,trivial⟩ ⟨hta,hya⟩ ⟨trivial,trivial⟩
    · decide +kernel
  · intro hta hYA
    obtain ⟨u,nu,u₁,u₂⟩ := hYA
    refine obstruction hg hr hv u (r 0) ![(.off,.off),(.left,.off),(.node 0,.left),(.off,.off)] ?_ ?_
    · exact casesR ⟨trivial,trivial⟩ ⟨⟨nu,u₁⟩,trivial⟩ ⟨hta,⟨nu,u₂⟩⟩ ⟨trivial,trivial⟩
    · decide +kernel
  · intro htb hyb
    refine obstruction hg hr hv (r 0) (r 0) ![(.off,.off),(.off,.off),(.off,.off),(.node 0,.node 1)] ?_ ?_
    · exact casesR ⟨trivial,trivial⟩ ⟨trivial,trivial⟩ ⟨trivial,trivial⟩ ⟨htb,hyb⟩
    · decide +kernel
  · intro htb hYB
    obtain ⟨u,nu,u₁,u₂⟩ := hYB
    refine obstruction hg hr hv u (r 0) ![(.off,.off),(.left,.off),(.off,.off),(.node 0,.left)] ?_ ?_
    · exact casesR ⟨trivial,trivial⟩ ⟨⟨nu,u₁⟩,trivial⟩ ⟨trivial,trivial⟩ ⟨htb,⟨nu,u₂⟩⟩
    · decide +kernel
  · intro hyt hya
    refine obstruction hg hr hv (r 0) (r 0) ![(.node 1,.off),(.off,.off),(.node 1,.off),(.off,.off)] ?_ ?_
    · exact casesR ⟨hyt,trivial⟩ ⟨trivial,trivial⟩ ⟨hya,trivial⟩ ⟨trivial,trivial⟩
    · decide +kernel
  · intro hyt hyb
    refine obstruction hg hr hv (r 0) (r 0) ![(.node 1,.off),(.off,.off),(.off,.off),(.node 1,.off)] ?_ ?_
    · exact casesR ⟨hyt,trivial⟩ ⟨trivial,trivial⟩ ⟨trivial,trivial⟩ ⟨hyb,trivial⟩
    · decide +kernel
  · intro hyt hat
    refine obstruction hg hr hv (r 0) (r 0) ![(.node 1,.node 2),(.off,.off),(.off,.off),(.off,.off)] ?_ ?_
    · exact casesR ⟨hyt,hat⟩ ⟨trivial,trivial⟩ ⟨trivial,trivial⟩ ⟨trivial,trivial⟩
    · decide +kernel
  · intro hyt hay
    refine obstruction hg hr hv (r 0) (r 0) ![(.node 1,.off),(.node 2,.off),(.off,.off),(.off,.off)] ?_ ?_
    · exact casesR ⟨hyt,trivial⟩ ⟨hay,trivial⟩ ⟨trivial,trivial⟩ ⟨trivial,trivial⟩
    · decide +kernel
  · intro hyt hbt
    refine obstruction hg hr hv (r 0) (r 0) ![(.node 1,.node 3),(.off,.off),(.off,.off),(.off,.off)] ?_ ?_
    · exact casesR ⟨hyt,hbt⟩ ⟨trivial,trivial⟩ ⟨trivial,trivial⟩ ⟨trivial,trivial⟩
    · decide +kernel
  · intro hyt hby
    refine obstruction hg hr hv (r 0) (r 0) ![(.node 1,.off),(.node 3,.off),(.off,.off),(.off,.off)] ?_ ?_
    · exact casesR ⟨hyt,trivial⟩ ⟨hby,trivial⟩ ⟨trivial,trivial⟩ ⟨trivial,trivial⟩
    · decide +kernel
  · intro hyt hTA
    obtain ⟨u,nu,u₁,u₂⟩ := hTA
    refine obstruction hg hr hv u (r 0) ![(.node 1,.left),(.off,.off),(.left,.off),(.off,.off)] ?_ ?_
    · exact casesR ⟨hyt,⟨nu,u₁⟩⟩ ⟨trivial,trivial⟩ ⟨⟨nu,u₂⟩,trivial⟩ ⟨trivial,trivial⟩
    · decide +kernel
  · intro hyt hTB
    obtain ⟨u,nu,u₁,u₂⟩ := hTB
    refine obstruction hg hr hv u (r 0) ![(.node 1,.left),(.off,.off),(.off,.off),(.left,.off)] ?_ ?_
    · exact casesR ⟨hyt,⟨nu,u₁⟩⟩ ⟨trivial,trivial⟩ ⟨trivial,trivial⟩ ⟨⟨nu,u₂⟩,trivial⟩
    · decide +kernel
  · intro hyt hYA
    obtain ⟨u,nu,u₁,u₂⟩ := hYA
    refine obstruction hg hr hv u (r 0) ![(.node 1,.off),(.left,.off),(.left,.off),(.off,.off)] ?_ ?_
    · exact casesR ⟨hyt,trivial⟩ ⟨⟨nu,u₁⟩,trivial⟩ ⟨⟨nu,u₂⟩,trivial⟩ ⟨trivial,trivial⟩
    · decide +kernel
  · intro hyt hYB
    obtain ⟨u,nu,u₁,u₂⟩ := hYB
    refine obstruction hg hr hv u (r 0) ![(.node 1,.off),(.left,.off),(.off,.off),(.left,.off)] ?_ ?_
    · exact casesR ⟨hyt,trivial⟩ ⟨⟨nu,u₁⟩,trivial⟩ ⟨trivial,trivial⟩ ⟨⟨nu,u₂⟩,trivial⟩
    · decide +kernel
  · intro hya hyb
    refine obstruction hg hr hv (r 0) (r 0) ![(.off,.off),(.off,.off),(.node 1,.off),(.node 1,.off)] ?_ ?_
    · exact casesR ⟨trivial,trivial⟩ ⟨trivial,trivial⟩ ⟨hya,trivial⟩ ⟨hyb,trivial⟩
    · decide +kernel
  · intro hya hat
    refine obstruction hg hr hv (r 0) (r 0) ![(.node 2,.off),(.off,.off),(.node 1,.off),(.off,.off)] ?_ ?_
    · exact casesR ⟨hat,trivial⟩ ⟨trivial,trivial⟩ ⟨hya,trivial⟩ ⟨trivial,trivial⟩
    · decide +kernel
  · intro hya hby
    refine obstruction hg hr hv (r 0) (r 0) ![(.off,.off),(.node 3,.off),(.node 1,.off),(.off,.off)] ?_ ?_
    · exact casesR ⟨trivial,trivial⟩ ⟨hby,trivial⟩ ⟨hya,trivial⟩ ⟨trivial,trivial⟩
    · decide +kernel
  · intro hya hba
    refine obstruction hg hr hv (r 0) (r 0) ![(.off,.off),(.off,.off),(.node 1,.node 3),(.off,.off)] ?_ ?_
    · exact casesR ⟨trivial,trivial⟩ ⟨trivial,trivial⟩ ⟨hya,hba⟩ ⟨trivial,trivial⟩
    · decide +kernel
  · intro hya hTY
    obtain ⟨u,nu,u₁,u₂⟩ := hTY
    refine obstruction hg hr hv u (r 0) ![(.left,.off),(.left,.off),(.node 1,.off),(.off,.off)] ?_ ?_
    · exact casesR ⟨⟨nu,u₁⟩,trivial⟩ ⟨⟨nu,u₂⟩,trivial⟩ ⟨hya,trivial⟩ ⟨trivial,trivial⟩
    · decide +kernel
  · intro hya hTA
    obtain ⟨u,nu,u₁,u₂⟩ := hTA
    refine obstruction hg hr hv u (r 0) ![(.left,.off),(.off,.off),(.node 1,.left),(.off,.off)] ?_ ?_
    · exact casesR ⟨⟨nu,u₁⟩,trivial⟩ ⟨trivial,trivial⟩ ⟨hya,⟨nu,u₂⟩⟩ ⟨trivial,trivial⟩
    · decide +kernel
  · intro hya hYB
    obtain ⟨u,nu,u₁,u₂⟩ := hYB
    refine obstruction hg hr hv u (r 0) ![(.off,.off),(.left,.off),(.node 1,.off),(.left,.off)] ?_ ?_
    · exact casesR ⟨trivial,trivial⟩ ⟨⟨nu,u₁⟩,trivial⟩ ⟨hya,trivial⟩ ⟨⟨nu,u₂⟩,trivial⟩
    · decide +kernel
  · intro hya hAB
    obtain ⟨u,nu,u₁,u₂⟩ := hAB
    refine obstruction hg hr hv u (r 0) ![(.off,.off),(.off,.off),(.node 1,.left),(.left,.off)] ?_ ?_
    · exact casesR ⟨trivial,trivial⟩ ⟨trivial,trivial⟩ ⟨hya,⟨nu,u₁⟩⟩ ⟨⟨nu,u₂⟩,trivial⟩
    · decide +kernel
  · intro hyb hay
    refine obstruction hg hr hv (r 0) (r 0) ![(.off,.off),(.node 2,.off),(.off,.off),(.node 1,.off)] ?_ ?_
    · exact casesR ⟨trivial,trivial⟩ ⟨hay,trivial⟩ ⟨trivial,trivial⟩ ⟨hyb,trivial⟩
    · decide +kernel
  · intro hyb hab
    refine obstruction hg hr hv (r 0) (r 0) ![(.off,.off),(.off,.off),(.off,.off),(.node 1,.node 2)] ?_ ?_
    · exact casesR ⟨trivial,trivial⟩ ⟨trivial,trivial⟩ ⟨trivial,trivial⟩ ⟨hyb,hab⟩
    · decide +kernel
  · intro hyb hbt
    refine obstruction hg hr hv (r 0) (r 0) ![(.node 3,.off),(.off,.off),(.off,.off),(.node 1,.off)] ?_ ?_
    · exact casesR ⟨hbt,trivial⟩ ⟨trivial,trivial⟩ ⟨trivial,trivial⟩ ⟨hyb,trivial⟩
    · decide +kernel
  · intro hyb hTY
    obtain ⟨u,nu,u₁,u₂⟩ := hTY
    refine obstruction hg hr hv u (r 0) ![(.left,.off),(.left,.off),(.off,.off),(.node 1,.off)] ?_ ?_
    · exact casesR ⟨⟨nu,u₁⟩,trivial⟩ ⟨⟨nu,u₂⟩,trivial⟩ ⟨trivial,trivial⟩ ⟨hyb,trivial⟩
    · decide +kernel
  · intro hyb hTB
    obtain ⟨u,nu,u₁,u₂⟩ := hTB
    refine obstruction hg hr hv u (r 0) ![(.left,.off),(.off,.off),(.off,.off),(.node 1,.left)] ?_ ?_
    · exact casesR ⟨⟨nu,u₁⟩,trivial⟩ ⟨trivial,trivial⟩ ⟨trivial,trivial⟩ ⟨hyb,⟨nu,u₂⟩⟩
    · decide +kernel
  · intro hyb hYA
    obtain ⟨u,nu,u₁,u₂⟩ := hYA
    refine obstruction hg hr hv u (r 0) ![(.off,.off),(.left,.off),(.left,.off),(.node 1,.off)] ?_ ?_
    · exact casesR ⟨trivial,trivial⟩ ⟨⟨nu,u₁⟩,trivial⟩ ⟨⟨nu,u₂⟩,trivial⟩ ⟨hyb,trivial⟩
    · decide +kernel
  · intro hyb hAB
    obtain ⟨u,nu,u₁,u₂⟩ := hAB
    refine obstruction hg hr hv u (r 0) ![(.off,.off),(.off,.off),(.left,.off),(.node 1,.left)] ?_ ?_
    · exact casesR ⟨trivial,trivial⟩ ⟨trivial,trivial⟩ ⟨⟨nu,u₁⟩,trivial⟩ ⟨hyb,⟨nu,u₂⟩⟩
    · decide +kernel
  · intro hat hay
    refine obstruction hg hr hv (r 0) (r 0) ![(.node 2,.off),(.node 2,.off),(.off,.off),(.off,.off)] ?_ ?_
    · exact casesR ⟨hat,trivial⟩ ⟨hay,trivial⟩ ⟨trivial,trivial⟩ ⟨trivial,trivial⟩
    · decide +kernel
  · intro hat hTY
    obtain ⟨u,nu,u₁,u₂⟩ := hTY
    refine obstruction hg hr hv u (r 0) ![(.node 2,.left),(.left,.off),(.off,.off),(.off,.off)] ?_ ?_
    · exact casesR ⟨hat,⟨nu,u₁⟩⟩ ⟨⟨nu,u₂⟩,trivial⟩ ⟨trivial,trivial⟩ ⟨trivial,trivial⟩
    · decide +kernel
  · intro hat hYA
    obtain ⟨u,nu,u₁,u₂⟩ := hYA
    refine obstruction hg hr hv u (r 0) ![(.node 2,.off),(.left,.off),(.left,.off),(.off,.off)] ?_ ?_
    · exact casesR ⟨hat,trivial⟩ ⟨⟨nu,u₁⟩,trivial⟩ ⟨⟨nu,u₂⟩,trivial⟩ ⟨trivial,trivial⟩
    · decide +kernel
  · intro hay hTA
    obtain ⟨u,nu,u₁,u₂⟩ := hTA
    refine obstruction hg hr hv u (r 0) ![(.left,.off),(.node 2,.off),(.left,.off),(.off,.off)] ?_ ?_
    · exact casesR ⟨⟨nu,u₁⟩,trivial⟩ ⟨hay,trivial⟩ ⟨⟨nu,u₂⟩,trivial⟩ ⟨trivial,trivial⟩
    · decide +kernel
  · intro hab hYB
    obtain ⟨u,nu,u₁,u₂⟩ := hYB
    refine obstruction hg hr hv u (r 0) ![(.off,.off),(.left,.off),(.off,.off),(.node 2,.left)] ?_ ?_
    · exact casesR ⟨trivial,trivial⟩ ⟨⟨nu,u₁⟩,trivial⟩ ⟨trivial,trivial⟩ ⟨hab,⟨nu,u₂⟩⟩
    · decide +kernel
  · intro hbt hby
    refine obstruction hg hr hv (r 0) (r 0) ![(.node 3,.off),(.node 3,.off),(.off,.off),(.off,.off)] ?_ ?_
    · exact casesR ⟨hbt,trivial⟩ ⟨hby,trivial⟩ ⟨trivial,trivial⟩ ⟨trivial,trivial⟩
    · decide +kernel
  · intro hbt hTY
    obtain ⟨u,nu,u₁,u₂⟩ := hTY
    refine obstruction hg hr hv u (r 0) ![(.node 3,.left),(.left,.off),(.off,.off),(.off,.off)] ?_ ?_
    · exact casesR ⟨hbt,⟨nu,u₁⟩⟩ ⟨⟨nu,u₂⟩,trivial⟩ ⟨trivial,trivial⟩ ⟨trivial,trivial⟩
    · decide +kernel
  · intro hbt hYB
    obtain ⟨u,nu,u₁,u₂⟩ := hYB
    refine obstruction hg hr hv u (r 0) ![(.node 3,.off),(.left,.off),(.off,.off),(.left,.off)] ?_ ?_
    · exact casesR ⟨hbt,trivial⟩ ⟨⟨nu,u₁⟩,trivial⟩ ⟨trivial,trivial⟩ ⟨⟨nu,u₂⟩,trivial⟩
    · decide +kernel
  · intro hby hTB
    obtain ⟨u,nu,u₁,u₂⟩ := hTB
    refine obstruction hg hr hv u (r 0) ![(.left,.off),(.node 3,.off),(.off,.off),(.left,.off)] ?_ ?_
    · exact casesR ⟨⟨nu,u₁⟩,trivial⟩ ⟨hby,trivial⟩ ⟨trivial,trivial⟩ ⟨⟨nu,u₂⟩,trivial⟩
    · decide +kernel
  · intro hba hYA
    obtain ⟨u,nu,u₁,u₂⟩ := hYA
    refine obstruction hg hr hv u (r 0) ![(.off,.off),(.left,.off),(.node 3,.left),(.off,.off)] ?_ ?_
    · exact casesR ⟨trivial,trivial⟩ ⟨⟨nu,u₁⟩,trivial⟩ ⟨hba,⟨nu,u₂⟩⟩ ⟨trivial,trivial⟩
    · decide +kernel
  · intro hTY hTA
    obtain ⟨u,nu,u₁,u₂⟩ := hTY
    obtain ⟨v,nv,v₁,v₂⟩ := hTA
    refine obstruction hg hr hv u v ![(.left,.right),(.left,.off),(.right,.off),(.off,.off)] ?_ ?_
    · exact casesR ⟨⟨nu,u₁⟩,⟨nv,v₁⟩⟩ ⟨⟨nu,u₂⟩,trivial⟩ ⟨⟨nv,v₂⟩,trivial⟩ ⟨trivial,trivial⟩
    · decide +kernel
  · intro hTY hTB
    obtain ⟨u,nu,u₁,u₂⟩ := hTY
    obtain ⟨v,nv,v₁,v₂⟩ := hTB
    refine obstruction hg hr hv u v ![(.left,.right),(.left,.off),(.off,.off),(.right,.off)] ?_ ?_
    · exact casesR ⟨⟨nu,u₁⟩,⟨nv,v₁⟩⟩ ⟨⟨nu,u₂⟩,trivial⟩ ⟨trivial,trivial⟩ ⟨⟨nv,v₂⟩,trivial⟩
    · decide +kernel
  · intro hTA hYA
    obtain ⟨u,nu,u₁,u₂⟩ := hTA
    obtain ⟨v,nv,v₁,v₂⟩ := hYA
    refine obstruction hg hr hv u v ![(.left,.off),(.right,.off),(.left,.right),(.off,.off)] ?_ ?_
    · exact casesR ⟨⟨nu,u₁⟩,trivial⟩ ⟨⟨nv,v₁⟩,trivial⟩ ⟨⟨nu,u₂⟩,⟨nv,v₂⟩⟩ ⟨trivial,trivial⟩
    · decide +kernel
  · intro hTB hYB
    obtain ⟨u,nu,u₁,u₂⟩ := hTB
    obtain ⟨v,nv,v₁,v₂⟩ := hYB
    refine obstruction hg hr hv u v ![(.left,.off),(.right,.off),(.off,.off),(.left,.right)] ?_ ?_
    · exact casesR ⟨⟨nu,u₁⟩,trivial⟩ ⟨⟨nv,v₁⟩,trivial⟩ ⟨trivial,trivial⟩ ⟨⟨nu,u₂⟩,⟨nv,v₂⟩⟩
    · decide +kernel
  · intro hYA hAB
    obtain ⟨u,nu,u₁,u₂⟩ := hYA
    obtain ⟨v,nv,v₁,v₂⟩ := hAB
    refine obstruction hg hr hv u v ![(.off,.off),(.left,.off),(.left,.right),(.right,.off)] ?_ ?_
    · exact casesR ⟨trivial,trivial⟩ ⟨⟨nu,u₁⟩,trivial⟩ ⟨⟨nu,u₂⟩,⟨nv,v₁⟩⟩ ⟨⟨nv,v₂⟩,trivial⟩
    · decide +kernel
  · intro hYB hAB
    obtain ⟨u,nu,u₁,u₂⟩ := hYB
    obtain ⟨v,nv,v₁,v₂⟩ := hAB
    refine obstruction hg hr hv u v ![(.off,.off),(.left,.off),(.right,.off),(.left,.right)] ?_ ?_
    · exact casesR ⟨trivial,trivial⟩ ⟨⟨nu,u₁⟩,trivial⟩ ⟨⟨nv,v₁⟩,trivial⟩ ⟨⟨nu,u₂⟩,⟨nv,v₂⟩⟩
    · decide +kernel
  · intro hya hab hbt
    refine obstruction hg hr hv (r 0) (r 0) ![(.node 3,.off),(.off,.off),(.node 1,.off),(.node 2,.off)] ?_ ?_
    · exact casesR ⟨hbt,trivial⟩ ⟨trivial,trivial⟩ ⟨hya,trivial⟩ ⟨hab,trivial⟩
    · decide +kernel
  · intro hyb hat hba
    refine obstruction hg hr hv (r 0) (r 0) ![(.node 2,.off),(.off,.off),(.node 3,.off),(.node 1,.off)] ?_ ?_
    · exact casesR ⟨hat,trivial⟩ ⟨trivial,trivial⟩ ⟨hba,trivial⟩ ⟨hyb,trivial⟩
    · decide +kernel
  · intro hat hab hby
    refine obstruction hg hr hv (r 0) (r 0) ![(.node 2,.off),(.node 3,.off),(.off,.off),(.node 2,.off)] ?_ ?_
    · exact casesR ⟨hat,trivial⟩ ⟨hby,trivial⟩ ⟨trivial,trivial⟩ ⟨hab,trivial⟩
    · decide +kernel
  · intro hat hby hba
    refine obstruction hg hr hv (r 0) (r 0) ![(.node 2,.off),(.node 3,.off),(.node 3,.off),(.off,.off)] ?_ ?_
    · exact casesR ⟨hat,trivial⟩ ⟨hby,trivial⟩ ⟨hba,trivial⟩ ⟨trivial,trivial⟩
    · decide +kernel
  · intro hat hby hAB
    obtain ⟨u,nu,u₁,u₂⟩ := hAB
    refine obstruction hg hr hv u (r 0) ![(.node 2,.off),(.node 3,.off),(.left,.off),(.left,.off)] ?_ ?_
    · exact casesR ⟨hat,trivial⟩ ⟨hby,trivial⟩ ⟨⟨nu,u₁⟩,trivial⟩ ⟨⟨nu,u₂⟩,trivial⟩
    · decide +kernel
  · intro hat hba hYB
    obtain ⟨u,nu,u₁,u₂⟩ := hYB
    refine obstruction hg hr hv u (r 0) ![(.node 2,.off),(.left,.off),(.node 3,.off),(.left,.off)] ?_ ?_
    · exact casesR ⟨hat,trivial⟩ ⟨⟨nu,u₁⟩,trivial⟩ ⟨hba,trivial⟩ ⟨⟨nu,u₂⟩,trivial⟩
    · decide +kernel
  · intro hay hab hbt
    refine obstruction hg hr hv (r 0) (r 0) ![(.node 3,.off),(.node 2,.off),(.off,.off),(.node 2,.off)] ?_ ?_
    · exact casesR ⟨hbt,trivial⟩ ⟨hay,trivial⟩ ⟨trivial,trivial⟩ ⟨hab,trivial⟩
    · decide +kernel
  · intro hay hab hby
    refine obstruction hg hr hv (r 0) (r 0) ![(.off,.off),(.node 2,.node 3),(.off,.off),(.node 2,.off)] ?_ ?_
    · exact casesR ⟨trivial,trivial⟩ ⟨hay,hby⟩ ⟨trivial,trivial⟩ ⟨hab,trivial⟩
    · decide +kernel
  · intro hay hbt hba
    refine obstruction hg hr hv (r 0) (r 0) ![(.node 3,.off),(.node 2,.off),(.node 3,.off),(.off,.off)] ?_ ?_
    · exact casesR ⟨hbt,trivial⟩ ⟨hay,trivial⟩ ⟨hba,trivial⟩ ⟨trivial,trivial⟩
    · decide +kernel
  · intro hay hbt hAB
    obtain ⟨u,nu,u₁,u₂⟩ := hAB
    refine obstruction hg hr hv u (r 0) ![(.node 3,.off),(.node 2,.off),(.left,.off),(.left,.off)] ?_ ?_
    · exact casesR ⟨hbt,trivial⟩ ⟨hay,trivial⟩ ⟨⟨nu,u₁⟩,trivial⟩ ⟨⟨nu,u₂⟩,trivial⟩
    · decide +kernel
  · intro hay hby hba
    refine obstruction hg hr hv (r 0) (r 0) ![(.off,.off),(.node 2,.node 3),(.node 3,.off),(.off,.off)] ?_ ?_
    · exact casesR ⟨trivial,trivial⟩ ⟨hay,hby⟩ ⟨hba,trivial⟩ ⟨trivial,trivial⟩
    · decide +kernel
  · intro hay hby hAB
    obtain ⟨u,nu,u₁,u₂⟩ := hAB
    refine obstruction hg hr hv u (r 0) ![(.off,.off),(.node 2,.node 3),(.left,.off),(.left,.off)] ?_ ?_
    · exact casesR ⟨trivial,trivial⟩ ⟨hay,hby⟩ ⟨⟨nu,u₁⟩,trivial⟩ ⟨⟨nu,u₂⟩,trivial⟩
    · decide +kernel
  · intro hay hba hTB
    obtain ⟨u,nu,u₁,u₂⟩ := hTB
    refine obstruction hg hr hv u (r 0) ![(.left,.off),(.node 2,.off),(.node 3,.off),(.left,.off)] ?_ ?_
    · exact casesR ⟨⟨nu,u₁⟩,trivial⟩ ⟨hay,trivial⟩ ⟨hba,trivial⟩ ⟨⟨nu,u₂⟩,trivial⟩
    · decide +kernel
  · intro hay hba hYB
    obtain ⟨u,nu,u₁,u₂⟩ := hYB
    refine obstruction hg hr hv u (r 0) ![(.off,.off),(.node 2,.left),(.node 3,.off),(.left,.off)] ?_ ?_
    · exact casesR ⟨trivial,trivial⟩ ⟨hay,⟨nu,u₁⟩⟩ ⟨hba,trivial⟩ ⟨⟨nu,u₂⟩,trivial⟩
    · decide +kernel
  · intro hab hbt hYA
    obtain ⟨u,nu,u₁,u₂⟩ := hYA
    refine obstruction hg hr hv u (r 0) ![(.node 3,.off),(.left,.off),(.left,.off),(.node 2,.off)] ?_ ?_
    · exact casesR ⟨hbt,trivial⟩ ⟨⟨nu,u₁⟩,trivial⟩ ⟨⟨nu,u₂⟩,trivial⟩ ⟨hab,trivial⟩
    · decide +kernel
  · intro hab hby hTA
    obtain ⟨u,nu,u₁,u₂⟩ := hTA
    refine obstruction hg hr hv u (r 0) ![(.left,.off),(.node 3,.off),(.left,.off),(.node 2,.off)] ?_ ?_
    · exact casesR ⟨⟨nu,u₁⟩,trivial⟩ ⟨hby,trivial⟩ ⟨⟨nu,u₂⟩,trivial⟩ ⟨hab,trivial⟩
    · decide +kernel
  · intro hab hby hYA
    obtain ⟨u,nu,u₁,u₂⟩ := hYA
    refine obstruction hg hr hv u (r 0) ![(.off,.off),(.node 3,.left),(.left,.off),(.node 2,.off)] ?_ ?_
    · exact casesR ⟨trivial,trivial⟩ ⟨hby,⟨nu,u₁⟩⟩ ⟨⟨nu,u₂⟩,trivial⟩ ⟨hab,trivial⟩
    · decide +kernel

end

/-! ## Separation on the full DAG

A triple (false,i,j) excludes a directed link and (true,i,j) excludes a
hidden fork. A coloring of roles extends to ancestors through hidden paths.
Uniqueness follows because two such paths from the same hidden vertex
witness a fork. An unconditioned parent inherits its child's color, which
also accounts for the edges between parents in the moral graph. -/

section

/-- A coloring invariant for the two iterative closures in the definition of d-separation. -/
theorem colorDir {X Y Z : Finset (Fin n)} (mark : Fin n → ℕ → Prop) (a b : ℕ)
    (ne : a ≠ b)
    (mx : ∀ i ∈ X, mark i a) (my : ∀ i ∈ Y, mark i b)
    (mz : ∀ i ∈ Z, ∃ q, mark i q)
    (unique : ∀ i j k, mark i j → mark i k → j = k)
    (step : ∀ i j k, mark i k → j ∈ G i → ∃ q, mark j q ∧ (j ∉ Z → q = k)) :
    DSepDir G X Y Z := by
  let A := ancestors G (X ∪ Y ∪ Z)
  have anc : ∀ i ∈ A, ∃ q, mark i q := by
    suffices ∀ m : ℕ, ∀ i ∈ (addParents G)^[m] (X ∪ Y ∪ Z), ∃ q, mark i q from this _
    intro m
    induction m with
    | zero =>
      intro i hi
      simp only [Function.iterate_zero_apply, mem_union] at hi
      rcases hi with (hx | hy) | hz
      · exact ⟨_,mx _ hx⟩
      · exact ⟨_,my _ hy⟩
      · exact mz _ hz
    | succ m ih =>
      intro j hj
      rw [Function.iterate_succ_apply',addParents] at hj
      rcases mem_union.mp hj with h | h
      · exact ih j h
      simp only [mem_filter] at h
      obtain ⟨i,hi,e⟩ := h.2
      obtain ⟨k,mk⟩ := ih i hi
      obtain ⟨q,mq,_⟩ := step i j k mk e
      exact ⟨q,mq⟩
  have up {i j q} (mi : mark i q) (e : j ∈ G i) (z : j ∉ Z) : mark j q := by
    obtain ⟨p,mp,he⟩ := step i j q mi e
    rwa [← he z]
  have reach : ∀ m : ℕ, ∀ i ∈ (addNeighbours G A Z)^[m] (X \ Z), i ∉ Z ∧ mark i a := by
    intro m
    induction m with
    | zero =>
      intro i hi
      obtain ⟨hx,hz⟩ := mem_sdiff.mp hi
      exact ⟨hz,mx _ hx⟩
    | succ m ih =>
      intro j hj
      rw [Function.iterate_succ_apply',addNeighbours] at hj
      rcases mem_union.mp hj with h | h
      · exact ih j h
      simp only [mem_filter] at h
      obtain ⟨zj,i,hi,_,aj,edge⟩ := h.2
      obtain ⟨zi,mi⟩ := ih i hi
      refine ⟨zj,?_⟩
      rcases edge with ej | ei | ⟨c,hc,ei,ej⟩
      · exact up mi ej zj
      · obtain ⟨q,mq⟩ := anc j aj
        rwa [unique i a q mi (up mq ei zi)]
      · obtain ⟨q,mq⟩ := anc c hc
        rw [unique i a q mi (up mq ei zi)]
        exact up mq ej zj
  apply disjoint_left.mpr
  intro i hx hy
  exact ne (unique i a b (reach _ i hx).2 (my i (mem_sdiff.mp hy).1))

abbrev Exclusions := List (Bool × R × R)

def Absent (G : Graph (Fin n)) (r : R → Fin n) : Exclusions → Prop
  | [] => True
  | (f,i,j)::es => (¬ (if f then H G r i j else D G r i j)) ∧ Absent G r es

theorem excluded {es : Exclusions} (he : Absent G r es) {f : Bool} {i j : R}
    (hm : (f,i,j) ∈ es) : ¬(if f then H G r i j else D G r i j) := by
  induction es with
  | nil => simp at hm
  | cons x xs ih =>
    obtain ⟨g,s,t⟩ := x
    rw [Absent] at he
    rcases List.mem_cons.mp hm with e | e
    · cases e; exact he.1
    · exact ih he.2 e

def AllowD (es : Exclusions) (m : Mut 4) (Z : List R) (c : R → ℕ) (i j : R) :=
  i ∉ m.under → j ∉ m.bar → c j ≠ 0 → (false,i,j) ∉ es →
    c i ≠ 0 ∧ (i ∉ Z → c i = c j)

def AllowH (es : Exclusions) (m : Mut 4) (c : R → ℕ) (i j : R) :=
  (i ∉ m.bar ∧ j ∉ m.bar ∧ c i ≠ 0 ∧ c j ≠ 0) →
    (true,i,j) ∉ es → (true,j,i) ∉ es → c i = c j

instance (es : Exclusions) (m : Mut 4) (Z : List R) (c : R → ℕ) (i j : R) :
    Decidable (AllowD es m Z c i j) := by unfold AllowD; infer_instance

instance (es : Exclusions) (m : Mut 4) (c : R → ℕ) (i j : R) :
    Decidable (AllowH es m c i j) := by
  unfold AllowH
  exact @instDecidableForall _ _ (by infer_instance) (by infer_instance)

/-- Zero omits a role from the ancestral set. A conditioned role has the
    color of its incoming paths, since moralization joins its parents. -/
def CheckColor (es : Exclusions) (m : Mut 4) (X Y Z : List R) (c : R → ℕ) : Prop :=
  (∀ i : R, i ∈ X → c i = 1) ∧ (∀ i : R, i ∈ Y → c i = 2) ∧ (∀ i : R, i ∈ Z → c i ≠ 0) ∧
  (∀ i j, AllowD es m Z c i j) ∧ (∀ i j, AllowH es m c i j)

instance (es : Exclusions) (m : Mut 4) (X Y Z : List R) (c : R → ℕ) :
    Decidable (CheckColor es m X Y Z c) := by unfold CheckColor; infer_instance

variable {m : Mut 4} {X Y Z : List R} {c₀ : R → ℕ} {es : Exclusions}

def Mark (G : Graph (Fin n)) (r : R → Fin n) (m : Mut 4) (c : R → ℕ)
    (i : Fin n) (q : ℕ) :=
  ∃ l, c l ≠ 0 ∧ q = c l ∧ (r l = i ∨ (¬Seen r i ∧ l ∉ m.bar ∧ Link G r i (r l)))

theorem role_mark {l : R} (h : c₀ l ≠ 0) : Mark G r m c₀ (r l) (c₀ l) :=
  ⟨l,h,rfl,.inl rfl⟩

theorem unique_mark (hr : Function.Injective r) (he : Absent G r es)
    (hc : CheckColor es m X Y Z c₀) (i : Fin n) (q s : ℕ)
    (hq : Mark G r m c₀ i q) (hs : Mark G r m c₀ i s) : q = s := by
  obtain ⟨l,hl,rfl,el⟩ := hq
  obtain ⟨j,hj,rfl,ej⟩ := hs
  rcases el with rfl | ⟨nl,bl,pl⟩ <;> rcases ej with e | ⟨nj,bj,pj⟩
  · rw [hr e]
  · exact (nj (seen_role _)).elim
  · exact (nl ⟨j,e⟩).elim
  · exact hc.2.2.2.2 l j ⟨bl,bj,hl,hj⟩
      (fun w => excluded he w (by exact (show H G r l j from ⟨i,nl,pl,pj⟩)))
      (fun w => excluded he w (by exact (show H G r j l from ⟨i,nl,pj,pl⟩)))

theorem mem_role {i : Fin n} {s : List R} : i ∈ roleSet r s ↔ ∃ l ∈ s, r l = i := by
  simp [roleSet]

theorem Link.prepend {i j k : Fin n} (p : Link G r i k) (a : ¬Seen r i) (e : j ∈ G i) :
    Link G r j k := by
  induction p with
  | edge b => exact .step (.edge e) a b
  | step _ h b ih => exact .step ih h b

theorem step_mark (he : Absent G r es) (hc : CheckColor es m X Y Z c₀)
    (i j : Fin n) (q : ℕ) (hi : Mark G r m c₀ i q) (e : j ∈ m.graph G r i) :
    ∃ s, Mark G r m c₀ j s ∧ (j ∉ roleSet r Z → s = q) := by
  obtain ⟨l,hl,rfl,il⟩ := hi
  obtain ⟨b,u⟩ := mem_sdiff.mp e
  have ni : i ∉ roleSet r m.bar := by
    intro w
    simp [bar,w] at b
  have g : j ∈ G i := by simpa [bar,ni] using b
  have lp : l ∉ m.bar ∧ Link G r j (r l) := by
    rcases il with rfl | ⟨a,bl,pl⟩
    · exact ⟨fun w => ni (mem_role.mpr ⟨l,w,rfl⟩),.edge g⟩
    · exact ⟨bl,pl.prepend a g⟩
  by_cases hj : Seen r j
  · obtain ⟨t,rfl⟩ := hj
    have ut : t ∉ m.under := fun w => u (mem_role.mpr ⟨t,w,rfl⟩)
    have a := hc.2.2.2.1 t l ut lp.1 hl
      (fun w => excluded he w (show D G r t l from lp.2))
    exact ⟨_,role_mark a.1,fun hz => a.2 fun w => hz (mem_role.mpr ⟨t,w,rfl⟩)⟩
  · exact ⟨_,⟨l,hl,rfl,.inr ⟨hj,lp⟩⟩,fun _ => rfl⟩

theorem separate (hr : Function.Injective r) (he : Absent G r es) (c : R → ℕ)
    (hc : CheckColor es m X Y Z c) :
    DSep (m.graph G r) (roleSet r X) (roleSet r Y) (roleSet r Z) := by
  have paint (L : List R) (q : ℕ) (nq : q ≠ 0) (h : ∀ l ∈ L, c l = q) :
      ∀ i ∈ roleSet r L, Mark G r m c i q := by
    intro i hi
    obtain ⟨l,hl,rfl⟩ := mem_role.mp hi
    rw [← h l hl]
    exact role_mark (by rwa [h l hl])
  have px := paint X 1 (by decide) hc.1
  have py := paint Y 2 (by decide) hc.2.1
  have pz : ∀ i ∈ roleSet r Z, ∃ q, Mark G r m c i q := by
    intro i hi
    obtain ⟨l,hl,rfl⟩ := mem_role.mp hi
    exact ⟨_,role_mark (hc.2.2.1 _ hl)⟩
  exact ⟨colorDir _ 1 2 (by decide) px py pz (unique_mark hr he hc) (step_mark he hc),
    colorDir _ 2 1 (by decide) py px pz (unique_mark hr he hc) (step_mark he hc)⟩

end

/-! ## Applying the separation certificates

Each lemma below gives sufficient exclusions for one disjunct of C.
The final proof splits on individual link and fork propositions and uses
the local obstructions to supply the required exclusions. -/

section

theorem paint0 (hr : Function.Injective r)
    (he : Absent G r [(false,0,1),(false,1,2),(false,1,3),(false,2,0),(false,2,1),(false,3,0),(false,3,1),(true,0,2),(true,0,3),(true,1,2),(true,1,3)]) :
    C.Holds G r := by
  simp only [C,Crit.Holds]
  exact Or.inr (Or.inr (Or.inl (⟨Or.inl (separate hr he ![1,1,2,2] (by decide +kernel)),
    ⟨separate hr he ![1,2,0,2] (by decide +kernel),
    Or.inr (⟨separate hr he ![1,1,2,2] (by decide +kernel),
    separate hr he ![2,2,1,1] (by decide +kernel)⟩)⟩⟩)))

theorem paint1 (hr : Function.Injective r)
    (he : Absent G r [(false,0,1),(false,1,0),(false,1,2),(false,1,3),(false,2,1),(false,3,1),(true,0,1),(true,1,2),(true,1,3)]) :
    C.Holds G r := by
  simp only [C,Crit.Holds]
  exact Or.inl (⟨separate hr he ![2,1,2,2] (by decide +kernel),
    separate hr he ![1,2,0,0] (by decide +kernel)⟩)

theorem paint2 (hr : Function.Injective r)
    (he : Absent G r [(false,0,1),(false,0,2),(false,1,0),(false,1,2),(false,1,3),(false,2,0),(false,3,0),(false,3,1),(false,3,2),(true,0,2),(true,0,3),(true,1,3),(true,2,3)]) :
    C.Holds G r := by
  simp only [C,Crit.Holds]
  exact Or.inr (Or.inl (⟨Or.inl (separate hr he ![1,1,1,2] (by decide +kernel)),
    ⟨separate hr he ![1,2,2,0] (by decide +kernel),
    Or.inl (separate hr he ![1,0,2,0] (by decide +kernel))⟩⟩))

theorem paint3 (hr : Function.Injective r)
    (he : Absent G r [(false,0,1),(false,1,0),(false,1,2),(false,1,3),(false,2,0),(false,3,0),(false,3,1),(true,0,2),(true,0,3),(true,1,2),(true,1,3)]) :
    C.Holds G r := by
  simp only [C,Crit.Holds]
  exact Or.inr (Or.inl (⟨Or.inl (separate hr he ![1,1,2,2] (by decide +kernel)),
    ⟨separate hr he ![1,2,2,0] (by decide +kernel),
    Or.inr (⟨separate hr he ![1,0,2,2] (by decide +kernel),
    separate hr he ![2,2,1,1] (by decide +kernel)⟩)⟩⟩))

theorem paint4 (hr : Function.Injective r)
    (he : Absent G r [(false,0,1),(false,0,2),(false,1,0),(false,1,3),(false,2,0),(false,3,0),(false,3,1),(false,3,2),(true,0,1),(true,0,2),(true,1,3),(true,2,3)]) :
    C.Holds G r := by
  simp only [C,Crit.Holds]
  exact Or.inr (Or.inl (⟨Or.inl (separate hr he ![2,1,1,2] (by decide +kernel)),
    ⟨separate hr he ![1,2,2,0] (by decide +kernel),
    Or.inl (separate hr he ![1,2,2,0] (by decide +kernel))⟩⟩))

theorem paint5 (hr : Function.Injective r)
    (he : Absent G r [(false,0,1),(false,0,2),(false,1,0),(false,1,3),(false,2,0),(false,2,3),(false,3,1),(false,3,2),(true,0,1),(true,0,2),(true,1,3),(true,2,3)]) :
    C.Holds G r := by
  simp only [C,Crit.Holds]
  exact Or.inr (Or.inl (⟨Or.inl (separate hr he ![2,1,1,2] (by decide +kernel)),
    ⟨separate hr he ![1,2,2,0] (by decide +kernel),
    Or.inl (separate hr he ![1,2,2,1] (by decide +kernel))⟩⟩))

theorem paint6 (hr : Function.Injective r)
    (he : Absent G r [(false,0,1),(false,1,0),(false,1,2),(false,1,3),(false,2,0),(false,2,3),(false,3,1),(false,3,2),(true,0,1),(true,0,2),(true,1,2),(true,1,3),(true,2,3)]) :
    C.Holds G r := by
  simp only [C,Crit.Holds]
  exact Or.inr (Or.inl (⟨Or.inl (separate hr he ![2,1,2,2] (by decide +kernel)),
    ⟨separate hr he ![1,2,2,0] (by decide +kernel),
    Or.inr (⟨separate hr he ![1,0,2,1] (by decide +kernel),
    separate hr he ![2,2,1,2] (by decide +kernel)⟩)⟩⟩))

theorem paint7 (hr : Function.Injective r)
    (he : Absent G r [(false,0,1),(false,1,0),(false,1,2),(false,1,3),(false,2,0),(false,3,0),(false,3,1),(false,3,2),(true,0,1),(true,0,2),(true,1,2),(true,1,3)]) :
    C.Holds G r := by
  simp only [C,Crit.Holds]
  exact Or.inr (Or.inl (⟨Or.inl (separate hr he ![2,1,2,2] (by decide +kernel)),
    ⟨separate hr he ![1,2,2,0] (by decide +kernel),
    Or.inr (⟨separate hr he ![1,0,2,0] (by decide +kernel),
    separate hr he ![2,2,1,0] (by decide +kernel)⟩)⟩⟩))

theorem paint8 (hr : Function.Injective r)
    (he : Absent G r [(false,0,1),(false,0,2),(false,0,3),(false,1,0),(false,1,2),(false,1,3),(false,2,0),(false,2,3),(false,3,0),(false,3,2),(true,0,2),(true,0,3),(true,2,3)]) :
    C.Holds G r := by
  simp only [C,Crit.Holds]
  exact Or.inr (Or.inr (Or.inl (⟨Or.inr (separate hr he ![2,0,1,2] (by decide +kernel)),
    ⟨separate hr he ![1,2,2,2] (by decide +kernel),
    Or.inl (separate hr he ![1,0,2,2] (by decide +kernel))⟩⟩)))

theorem paint9 (hr : Function.Injective r)
    (he : Absent G r [(false,0,1),(false,0,3),(false,1,0),(false,1,2),(false,1,3),(false,2,0),(false,2,3),(false,3,0),(false,3,2),(true,0,2),(true,0,3),(true,1,2),(true,2,3)]) :
    C.Holds G r := by
  simp only [C,Crit.Holds]
  exact Or.inr (Or.inl (⟨Or.inr (separate hr he ![2,0,2,1] (by decide +kernel)),
    ⟨separate hr he ![1,2,2,2] (by decide +kernel),
    Or.inr (⟨separate hr he ![1,0,2,1] (by decide +kernel),
    separate hr he ![2,2,1,2] (by decide +kernel)⟩)⟩⟩))

theorem paint10 (hr : Function.Injective r)
    (he : Absent G r [(false,0,1),(false,0,3),(false,1,0),(false,1,2),(false,1,3),(false,2,0),(false,2,1),(false,2,3),(false,3,0),(true,0,2),(true,0,3),(true,1,2),(true,2,3)]) :
    C.Holds G r := by
  simp only [C,Crit.Holds]
  exact Or.inr (Or.inr (Or.inl (⟨Or.inl (separate hr he ![1,1,2,1] (by decide +kernel)),
    ⟨separate hr he ![1,2,0,2] (by decide +kernel),
    Or.inl (separate hr he ![1,0,0,2] (by decide +kernel))⟩⟩)))

theorem paint11 (hr : Function.Injective r)
    (he : Absent G r [(false,0,1),(false,1,0),(false,1,2),(false,1,3),(false,2,0),(false,2,1),(false,3,0),(true,0,2),(true,0,3),(true,1,2),(true,1,3)]) :
    C.Holds G r := by
  simp only [C,Crit.Holds]
  exact Or.inr (Or.inr (Or.inl (⟨Or.inl (separate hr he ![1,1,2,2] (by decide +kernel)),
    ⟨separate hr he ![1,2,0,2] (by decide +kernel),
    Or.inr (⟨separate hr he ![1,0,2,2] (by decide +kernel),
    separate hr he ![2,2,1,1] (by decide +kernel)⟩)⟩⟩)))

theorem paint12 (hr : Function.Injective r)
    (he : Absent G r [(false,0,1),(false,0,3),(false,1,0),(false,1,2),(false,2,0),(false,2,1),(false,2,3),(false,3,0),(true,0,1),(true,0,3),(true,1,2),(true,2,3)]) :
    C.Holds G r := by
  simp only [C,Crit.Holds]
  exact Or.inr (Or.inr (Or.inl (⟨Or.inl (separate hr he ![2,1,2,1] (by decide +kernel)),
    ⟨separate hr he ![1,2,0,2] (by decide +kernel),
    Or.inl (separate hr he ![1,2,0,2] (by decide +kernel))⟩⟩)))

theorem paint13 (hr : Function.Injective r)
    (he : Absent G r [(false,0,1),(false,0,3),(false,1,0),(false,1,2),(false,2,1),(false,2,3),(false,3,0),(false,3,2),(true,0,1),(true,0,3),(true,1,2),(true,2,3)]) :
    C.Holds G r := by
  simp only [C,Crit.Holds]
  exact Or.inr (Or.inr (Or.inl (⟨Or.inl (separate hr he ![2,1,2,1] (by decide +kernel)),
    ⟨separate hr he ![1,2,0,2] (by decide +kernel),
    Or.inl (separate hr he ![1,2,1,2] (by decide +kernel))⟩⟩)))

theorem paint14 (hr : Function.Injective r)
    (he : Absent G r [(false,0,1),(false,1,0),(false,1,2),(false,1,3),(false,2,1),(false,2,3),(false,3,0),(false,3,2),(true,0,1),(true,0,3),(true,1,2),(true,1,3),(true,2,3)]) :
    C.Holds G r := by
  simp only [C,Crit.Holds]
  exact Or.inr (Or.inr (Or.inl (⟨Or.inl (separate hr he ![2,1,2,2] (by decide +kernel)),
    ⟨separate hr he ![1,2,0,2] (by decide +kernel),
    Or.inr (⟨separate hr he ![1,0,1,2] (by decide +kernel),
    separate hr he ![2,2,2,1] (by decide +kernel)⟩)⟩⟩)))

theorem paint15 (hr : Function.Injective r)
    (he : Absent G r [(false,0,1),(false,1,0),(false,1,2),(false,1,3),(false,2,0),(false,2,1),(false,2,3),(false,3,0),(true,0,1),(true,0,3),(true,1,2),(true,1,3)]) :
    C.Holds G r := by
  simp only [C,Crit.Holds]
  exact Or.inr (Or.inr (Or.inl (⟨Or.inl (separate hr he ![2,1,2,2] (by decide +kernel)),
    ⟨separate hr he ![1,2,0,2] (by decide +kernel),
    Or.inr (⟨separate hr he ![1,0,0,2] (by decide +kernel),
    separate hr he ![2,2,0,1] (by decide +kernel)⟩)⟩⟩)))

theorem paint16 (hr : Function.Injective r)
    (he : Absent G r [(false,0,1),(false,0,2),(false,1,0),(false,1,2),(false,1,3),(false,2,0),(false,2,3),(false,3,0),(false,3,2),(true,0,2),(true,0,3),(true,1,3),(true,2,3)]) :
    C.Holds G r := by
  simp only [C,Crit.Holds]
  exact Or.inr (Or.inr (Or.inl (⟨Or.inr (separate hr he ![2,0,1,2] (by decide +kernel)),
    ⟨separate hr he ![1,2,2,2] (by decide +kernel),
    Or.inr (⟨separate hr he ![1,0,1,2] (by decide +kernel),
    separate hr he ![2,2,2,1] (by decide +kernel)⟩)⟩⟩)))

theorem paint17 (hr : Function.Injective r)
    (he : Absent G r [(false,0,1),(false,1,0),(false,1,2),(false,1,3),(false,2,0),(false,2,3),(false,3,0),(false,3,2),(true,0,2),(true,0,3),(true,1,2),(true,1,3),(true,2,3)]) :
    C.Holds G r := by
  simp only [C,Crit.Holds]
  exact Or.inr (Or.inr (Or.inr (⟨separate hr he ![2,0,1,2] (by decide +kernel),
    ⟨separate hr he ![1,2,2,2] (by decide +kernel),
    ⟨separate hr he ![1,0,2,2] (by decide +kernel),
    separate hr he ![2,2,1,1] (by decide +kernel)⟩⟩⟩)))

theorem necessary : Formula.Necessary F C := by
  intro n G hg r hr hv
  have h := clean hg hr hv
  by_cases hya : D G r 1 2
  · by_cases hab : D G r 2 3
    · exact paint4 hr ⟨(fun q => h.ban_ty q),
        (fun q => h.ban_ta_ya q hya),
        (fun q => h.ban_yt_ya q hya),
        (fun q => h.ban_yb_ab q hab),
        (fun q => h.ban_ya_at hya q),
        (fun q => h.ban_ya_ab_bt hya hab q),
        (fun q => h.ban_ya_by hya q),
        (fun q => h.ban_ya_ba hya q),
        (fun q => h.ban_ya_TY hya q),
        (fun q => h.ban_ya_TA hya q),
        (fun q => h.ban_ab_YB hab q),
        (fun q => h.ban_ya_AB hya q), trivial⟩
    · exact paint5 hr ⟨(fun q => h.ban_ty q),
        (fun q => h.ban_ta_ya q hya),
        (fun q => h.ban_yt_ya q hya),
        (fun q => h.ban_ya_yb hya q),
        (fun q => h.ban_ya_at hya q),
        hab,
        (fun q => h.ban_ya_by hya q),
        (fun q => h.ban_ya_ba hya q),
        (fun q => h.ban_ya_TY hya q),
        (fun q => h.ban_ya_TA hya q),
        (fun q => h.ban_ya_YB hya q),
        (fun q => h.ban_ya_AB hya q), trivial⟩
  · by_cases hyb : D G r 1 3
    · by_cases hat : D G r 2 0
      · exact paint13 hr ⟨(fun q => h.ban_ty q),
          (fun q => h.ban_tb_yb q hyb),
          (fun q => h.ban_yt_at q hat),
          hya,
          (fun q => h.ban_at_ay hat q),
          (fun q => h.ban_yb_ab hyb q),
          (fun q => h.ban_yb_bt hyb q),
          (fun q => h.ban_yb_at_ba hyb hat q),
          (fun q => h.ban_at_TY hat q),
          (fun q => h.ban_yb_TB hyb q),
          (fun q => h.ban_at_YA hat q),
          (fun q => h.ban_yb_AB hyb q), trivial⟩
      · exact paint12 hr ⟨(fun q => h.ban_ty q),
          (fun q => h.ban_tb_yb q hyb),
          (fun q => h.ban_yt_yb q hyb),
          hya,
          hat,
          (fun q => h.ban_yb_ay hyb q),
          (fun q => h.ban_yb_ab hyb q),
          (fun q => h.ban_yb_bt hyb q),
          (fun q => h.ban_yb_TY hyb q),
          (fun q => h.ban_yb_TB hyb q),
          (fun q => h.ban_yb_YA hyb q),
          (fun q => h.ban_yb_AB hyb q), trivial⟩
    · by_cases hyt : D G r 1 0
      · exact paint0 hr ⟨(fun q => h.ban_ty q),
          hya,
          hyb,
          (fun q => h.ban_yt_at hyt q),
          (fun q => h.ban_yt_ay hyt q),
          (fun q => h.ban_yt_bt hyt q),
          (fun q => h.ban_yt_by hyt q),
          (fun q => h.ban_yt_TA hyt q),
          (fun q => h.ban_yt_TB hyt q),
          (fun q => h.ban_yt_YA hyt q),
          (fun q => h.ban_yt_YB hyt q), trivial⟩
      · by_cases hat : D G r 2 0
        · by_cases hYB : H G r 1 3
          · exact paint13 hr ⟨(fun q => h.ban_ty q),
              (fun q => h.ban_tb_YB q hYB),
              hyt,
              hya,
              (fun q => h.ban_at_ay hat q),
              (fun q => h.ban_ab_YB q hYB),
              (fun q => h.ban_bt_YB q hYB),
              (fun q => h.ban_at_ba_YB hat q hYB),
              (fun q => h.ban_at_TY hat q),
              (fun q => h.ban_TB_YB q hYB),
              (fun q => h.ban_at_YA hat q),
              (fun q => h.ban_YB_AB hYB q), trivial⟩
          · by_cases hby : D G r 3 1
            · exact paint14 hr ⟨(fun q => h.ban_ty q),
                hyt,
                hya,
                hyb,
                (fun q => h.ban_at_ay hat q),
                (fun q => h.ban_at_ab_by hat q hby),
                (fun q => h.ban_bt_by q hby),
                (fun q => h.ban_at_by_ba hat hby q),
                (fun q => h.ban_at_TY hat q),
                (fun q => h.ban_by_TB hby q),
                (fun q => h.ban_at_YA hat q),
                hYB,
                (fun q => h.ban_at_by_AB hat hby q), trivial⟩
            · exact paint1 hr ⟨(fun q => h.ban_ty q),
                hyt,
                hya,
                hyb,
                (fun q => h.ban_at_ay hat q),
                hby,
                (fun q => h.ban_at_TY hat q),
                (fun q => h.ban_at_YA hat q),
                hYB, trivial⟩
        · by_cases hbt : D G r 3 0
          · by_cases hYA : H G r 1 2
            · exact paint5 hr ⟨(fun q => h.ban_ty q),
                (fun q => h.ban_ta_YA q hYA),
                hyt,
                hyb,
                hat,
                (fun q => h.ban_ab_bt_YA q hbt hYA),
                (fun q => h.ban_bt_by hbt q),
                (fun q => h.ban_ba_YA q hYA),
                (fun q => h.ban_bt_TY hbt q),
                (fun q => h.ban_TA_YA q hYA),
                (fun q => h.ban_bt_YB hbt q),
                (fun q => h.ban_YA_AB hYA q), trivial⟩
            · by_cases hay : D G r 2 1
              · exact paint6 hr ⟨(fun q => h.ban_ty q),
                  hyt,
                  hya,
                  hyb,
                  hat,
                  (fun q => h.ban_ay_ab_bt hay q hbt),
                  (fun q => h.ban_bt_by hbt q),
                  (fun q => h.ban_ay_bt_ba hay hbt q),
                  (fun q => h.ban_bt_TY hbt q),
                  (fun q => h.ban_ay_TA hay q),
                  hYA,
                  (fun q => h.ban_bt_YB hbt q),
                  (fun q => h.ban_ay_bt_AB hay hbt q), trivial⟩
              · exact paint1 hr ⟨(fun q => h.ban_ty q),
                  hyt,
                  hya,
                  hyb,
                  hay,
                  (fun q => h.ban_bt_by hbt q),
                  (fun q => h.ban_bt_TY hbt q),
                  hYA,
                  (fun q => h.ban_bt_YB hbt q), trivial⟩
          · by_cases hYA : H G r 1 2
            · by_cases hTB : H G r 0 3
              · exact paint4 hr ⟨(fun q => h.ban_ty q),
                  (fun q => h.ban_ta_YA q hYA),
                  hyt,
                  hyb,
                  hat,
                  hbt,
                  (fun q => h.ban_by_TB q hTB),
                  (fun q => h.ban_ba_YA q hYA),
                  (fun q => h.ban_TY_TB q hTB),
                  (fun q => h.ban_TA_YA q hYA),
                  (fun q => h.ban_TB_YB hTB q),
                  (fun q => h.ban_YA_AB hYA q), trivial⟩
              · by_cases hab : D G r 2 3
                · exact paint2 hr ⟨(fun q => h.ban_ty q),
                    (fun q => h.ban_ta_YA q hYA),
                    hyt,
                    hya,
                    hyb,
                    hat,
                    hbt,
                    (fun q => h.ban_ab_by_YA hab q hYA),
                    (fun q => h.ban_ba_YA q hYA),
                    (fun q => h.ban_TA_YA q hYA),
                    hTB,
                    (fun q => h.ban_ab_YB hab q),
                    (fun q => h.ban_YA_AB hYA q), trivial⟩
                · by_cases htb : D G r 0 3
                  · exact paint16 hr ⟨(fun q => h.ban_ty q),
                      (fun q => h.ban_ta_YA q hYA),
                      hyt,
                      hya,
                      hyb,
                      hat,
                      hab,
                      hbt,
                      (fun q => h.ban_ba_YA q hYA),
                      (fun q => h.ban_TA_YA q hYA),
                      hTB,
                      (fun q => h.ban_tb_YB htb q),
                      (fun q => h.ban_YA_AB hYA q), trivial⟩
                  · exact paint8 hr ⟨(fun q => h.ban_ty q),
                      (fun q => h.ban_ta_YA q hYA),
                      htb,
                      hyt,
                      hya,
                      hyb,
                      hat,
                      hab,
                      hbt,
                      (fun q => h.ban_ba_YA q hYA),
                      (fun q => h.ban_TA_YA q hYA),
                      hTB,
                      (fun q => h.ban_YA_AB hYA q), trivial⟩
            · by_cases hay : D G r 2 1
              · by_cases hYB : H G r 1 3
                · exact paint9 hr ⟨(fun q => h.ban_ty q),
                    (fun q => h.ban_tb_YB q hYB),
                    hyt,
                    hya,
                    hyb,
                    hat,
                    (fun q => h.ban_ab_YB q hYB),
                    hbt,
                    (fun q => h.ban_ay_ba_YB hay q hYB),
                    (fun q => h.ban_ay_TA hay q),
                    (fun q => h.ban_TB_YB q hYB),
                    hYA,
                    (fun q => h.ban_YB_AB hYB q), trivial⟩
                · by_cases hby : D G r 3 1
                  · exact paint17 hr ⟨(fun q => h.ban_ty q),
                      hyt,
                      hya,
                      hyb,
                      hat,
                      (fun q => h.ban_ay_ab_by hay q hby),
                      hbt,
                      (fun q => h.ban_ay_by_ba hay hby q),
                      (fun q => h.ban_ay_TA hay q),
                      (fun q => h.ban_by_TB hby q),
                      hYA,
                      hYB,
                      (fun q => h.ban_ay_by_AB hay hby q), trivial⟩
                  · by_cases hTB : H G r 0 3
                    · exact paint7 hr ⟨(fun q => h.ban_ty q),
                        hyt,
                        hya,
                        hyb,
                        hat,
                        hbt,
                        hby,
                        (fun q => h.ban_ay_ba_TB hay q hTB),
                        (fun q => h.ban_TY_TB q hTB),
                        (fun q => h.ban_ay_TA hay q),
                        hYA,
                        hYB, trivial⟩
                    · exact paint3 hr ⟨(fun q => h.ban_ty q),
                        hyt,
                        hya,
                        hyb,
                        hat,
                        hbt,
                        hby,
                        (fun q => h.ban_ay_TA hay q),
                        hTB,
                        hYA,
                        hYB, trivial⟩
              · by_cases hYB : H G r 1 3
                · by_cases hTY : H G r 0 1
                  · exact paint10 hr ⟨(fun q => h.ban_ty q),
                      (fun q => h.ban_tb_YB q hYB),
                      hyt,
                      hya,
                      hyb,
                      hat,
                      hay,
                      (fun q => h.ban_ab_YB q hYB),
                      hbt,
                      (fun q => h.ban_TY_TA hTY q),
                      (fun q => h.ban_TB_YB q hYB),
                      hYA,
                      (fun q => h.ban_YB_AB hYB q), trivial⟩
                  · exact paint12 hr ⟨(fun q => h.ban_ty q),
                      (fun q => h.ban_tb_YB q hYB),
                      hyt,
                      hya,
                      hat,
                      hay,
                      (fun q => h.ban_ab_YB q hYB),
                      hbt,
                      hTY,
                      (fun q => h.ban_TB_YB q hYB),
                      hYA,
                      (fun q => h.ban_YB_AB hYB q), trivial⟩
                · by_cases hby : D G r 3 1
                  · by_cases hTA : H G r 0 2
                    · exact paint15 hr ⟨(fun q => h.ban_ty q),
                        hyt,
                        hya,
                        hyb,
                        hat,
                        hay,
                        (fun q => h.ban_ab_by_TA q hby hTA),
                        hbt,
                        (fun q => h.ban_TY_TA q hTA),
                        (fun q => h.ban_by_TB hby q),
                        hYA,
                        hYB, trivial⟩
                    · exact paint11 hr ⟨(fun q => h.ban_ty q),
                        hyt,
                        hya,
                        hyb,
                        hat,
                        hay,
                        hbt,
                        hTA,
                        (fun q => h.ban_by_TB hby q),
                        hYA,
                        hYB, trivial⟩
                  · by_cases hTY : H G r 0 1
                    · exact paint0 hr ⟨(fun q => h.ban_ty q),
                        hya,
                        hyb,
                        hat,
                        hay,
                        hbt,
                        hby,
                        (fun q => h.ban_TY_TA hTY q),
                        (fun q => h.ban_TY_TB hTY q),
                        hYA,
                        hYB, trivial⟩
                    · exact paint1 hr ⟨(fun q => h.ban_ty q),
                        hyt,
                        hya,
                        hyb,
                        hay,
                        hby,
                        hTY,
                        hYA,
                        hYB, trivial⟩

end

end

end IdTheory.Discovered.Shape23

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape23.F IdTheory.Discovered.Shape23.C :=
  IdTheory.Discovered.Shape23.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape23.F IdTheory.Discovered.Shape23.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape23.necessary

#print axioms IdTheory.Discovered.Shape23.necessary
