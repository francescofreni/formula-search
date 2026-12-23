import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape36

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a) P(y | a, b, t) (sum_{t} P(b | t) P(t | a))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 ∅) (.mul (.prob 1 {0, 2, 3}) (.sum {0} (.mul (.prob 3 {0}) (.prob 0 {2}))))))

/-- The criterion: ((({Y} ⊥ {A, B} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({Y} ⊥ {B} | {T, A} in G) ∧ ({T} ⊥ {Y} | {A} in G[under T]) ∧ ({T} ⊥ {A} | {} in G[bar T])) ∨ (({Y} ⊥ {A} | {T, B} in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({T} ⊥ {B} | {} in G[bar T])) ∨ (({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {A, B} in G[under T]) ∧ ({T} ⊥ {A, B} | {} in G[bar T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [2, 3] [0]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.or (.and (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.and (.dsep ⟨[], [0]⟩ [0] [1] [2]) (.dsep ⟨[0], []⟩ [0] [2] []))) (.or (.and (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.dsep ⟨[0], []⟩ [0] [3] []))) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.and (.dsep ⟨[], [0]⟩ [0] [1] [2, 3]) (.dsep ⟨[0], []⟩ [0] [2, 3] []))))))
/- Proof outline.

* Work with four binary roles and two independent fair bits. The functions
  checkF and checkD evaluate the proposed formula and the effect at t = y = true.
* Prove that equality must hold for any such network whose inputs can be
  transmitted in the DAG. First extend validity by continuity to models with
  deterministic relays. Then construct the relays and compute the resulting
  marginal law by summing over the coins and the assignments of the DAG.
* Use specific networks to exclude simultaneous paths and forks. The
  arithmetic for each network is checked by kernel reduction.
* Give separation certificates for the original DAG and its mutilations.
  Split only on which of A and B have a projected edge with Y. -/
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
abbrev R := Fin 4
abbrev Obs := R → Bool
abbrev Gate := Obs → Bool → Bool → Bool
abbrev Net := R → Gate
def both {K : Type} [Add K] (g : Bool → K) : K := g true + g false
def tab (on val : Bool) : ℚ := if on then 1/2 else if val then 1/4 else 3/4
def wt (w : Net) (d : Bool) (t y a b : Bool) : ℚ :=
  both fun u => both fun v =>
    let f := fun i => tab (w i ![t,y,a,b] u v) (![t,y,a,b] i)
    (1/4) * ((if d then 1 else f 0) * f 1 * f 2 * f 3)
abbrev Mask := Bool → Bool → Bool → Bool → Bool
def mass (w : Net) (d : Bool) (m : Mask) : ℚ :=
  both fun t => both fun y => both fun a => both fun b =>
    if m t y a b then wt w d t y a b else 0

def checkF (w : Net) : ℚ :=
  let p := mass w false
  both fun b => both fun a =>
    (p (fun _ _ i _ => i == a) / p (fun _ _ _ _ => true)) *
    ((p (fun t y i j => t && y && i == a && j == b) /
      p (fun t _ i j => t && i == a && j == b)) *
     both fun u =>
      (p (fun t _ _ j => t == u && j == b) / p (fun t _ _ _ => t == u)) *
      (p (fun t _ i _ => t == u && i == a) / p (fun _ _ i _ => i == a)))
def checkD (w : Net) := mass w true (fun t y _ _ => t && y)

noncomputable section
open Function
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

theorem four (i : R) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide

def Hidden (r : R → Fin n) (p : Fin n) := ¬ ∃ i, r i = p

/-- Nonempty directed paths whose internal vertices are outside the roles. -/
inductive Path (G : Graph (Fin n)) (r : R → Fin n) (p : Fin n) : Fin n → Prop where
  | one {i} (e : p ∈ G i) : Path G r p i
  | step {j i} (a : Path G r p j) (b : Hidden r j) (e : j ∈ G i) : Path G r p i

abbrev D (G : Graph (Fin n)) (r : R → Fin n) (i j : R) := Path G r (r i) (r j)
def Feeds (G : Graph (Fin n)) (r : R → Fin n) (s : Fin n) (i : R) :=
  Hidden r s ∧ Path G r s (r i)
def H (G : Graph (Fin n)) (r : R → Fin n) (i j : R) :=
  ∃ s, Feeds G r s i ∧ Feeds G r s j

def Reads (G : Graph (Fin n)) (r : R → Fin n) (s t : Fin n) (w : Net) :=
  ∀ i x x' u u' v v', (∀ j, D G r j i → x j = x' j) →
    (Feeds G r s i → u = u') → (Feeds G r t i → v = v') →
    w i x u v = w i x' u' v'

/-- A one-sided continuity predicate at zero. -/
def Near (f : ℝ → ℝ) := ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
  ∀ z : ℝ, 0 < z → z < δ → |f z - f 0| < ε

namespace Near
variable {f g : ℝ → ℝ}

theorem const (c : ℝ) : Near (fun _ => c) := by
  intro ε he
  exact ⟨1, one_pos, fun _ _ _ => by simpa⟩

theorem ident : Near (fun z => z) := by
  intro ε he
  exact ⟨ε, he, fun z hz h => by simpa [abs_of_pos hz] using h⟩

theorem add (a : Near f) (b : Near g) : Near (fun z => f z + g z) := by
  intro ε he
  obtain ⟨s,hs,as⟩ := a (ε / 2) (half_pos he)
  obtain ⟨t,ht,bt⟩ := b (ε / 2) (half_pos he)
  refine ⟨_,lt_min hs ht, fun z hz h => ?_⟩
  rw [add_sub_add_comm]
  exact lt_of_le_of_lt (abs_add_le _ _) (by
    rw [← add_halves ε] -- use the two error bounds
    exact add_lt_add (as z hz (lt_min_iff.mp h).1) (bt z hz (lt_min_iff.mp h).2))

theorem mul (a : Near f) (b : Near g) : Near (fun z => f z * g z) := by
  intro ε he
  have e := half_pos he
  have p : 0 < |g 0| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
  have q : 0 < |f 0| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
  obtain ⟨s,hs,as⟩ := a (ε / 2 / (|g 0|+1)) (div_pos e p)
  obtain ⟨t,ht,bt⟩ := b (min 1 (ε / 2 / (|f 0|+1))) (lt_min one_pos (div_pos e q))
  refine ⟨_,lt_min hs ht, fun z hz h => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  obtain ⟨b₁,b₂⟩ := lt_min_iff.mp (bt z hz h₂)
  have bound : |g z| ≤ |g 0| + 1 := by linarith [abs_sub_abs_le_abs_sub (g z) (g 0)]
  rw [show f z*g z - f 0*g 0 = (f z - f 0)*g z + (g z - g 0)*f 0 by ring]
  refine lt_of_le_of_lt (abs_add_le _ _) ?_
  rw [abs_mul, abs_mul, ← add_halves ε]
  exact add_lt_add
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left bound (abs_nonneg _)) ((lt_div_iff₀ p).mp (as z hz h₁)))
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg _))
      ((lt_div_iff₀ q).mp b₂))

theorem inv (a : Near f) (h0 : 0 < f 0) : Near (fun z => (f z)⁻¹) := by
  intro ε he
  have p := half_pos h0
  obtain ⟨s,hs,as⟩ := a (min (f 0 / 2) (ε * (f 0 / 2 * f 0)))
    (lt_min p (mul_pos he (mul_pos p h0)))
  refine ⟨s,hs, fun z hz h => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (as z hz h)
  have l : f 0 / 2 < f z := by linarith [(abs_lt.mp h₁).1]
  have u := p.trans l
  dsimp only
  rw [← one_div, ← one_div, div_sub_div _ _ u.ne' h0.ne', one_mul, mul_one,
    abs_div, abs_of_pos (mul_pos u h0), abs_sub_comm]
  exact (div_lt_iff₀ (mul_pos u h0)).mpr
    (h₂.trans (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right l h0) he))

theorem sum {ι : Type} (s : Finset ι) (f : ℝ → ι → ℝ) (h : ∀ i, Near (fun z => f z i)) :
    Near (fun z => ∑ i ∈ s, f z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih => simp only [sum_insert hi]; exact (h i).add ih

theorem prod {ι : Type} (s : Finset ι) (f : ℝ → ι → ℝ) (h : ∀ i, Near (fun z => f z i)) :
    Near (fun z => ∏ i ∈ s, f z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | @insert i s hi ih => simp only [prod_insert hi]; exact (h i).mul ih

theorem eq (a : Near f) (b : Near g) (e : ∀ z, 0 < z → z < 1 → f z = g z) :
    f 0 = g 0 := by
  by_contra ne
  have p := half_pos (abs_pos.mpr (sub_ne_zero.mpr ne))
  obtain ⟨s,hs,as⟩ := a _ p
  obtain ⟨t,ht,bt⟩ := b _ p
  obtain ⟨z,hz,h⟩ := exists_between (lt_min (lt_min hs ht) one_pos)
  obtain ⟨h,h1⟩ := lt_min_iff.mp h
  have af := as z hz (lt_min_iff.mp h).1
  have bg := bt z hz (lt_min_iff.mp h).2
  rw [e z hz h1, abs_sub_comm] at af
  linarith [abs_sub_le (f 0) (g z) (g 0)]

end Near

abbrev Tables (V : Fin n → Type) := ∀ i, (∀ j, V j) → V i → ℝ

section Limit

variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/- For d = true this is the product with the T factor omitted. Restricting
the marginal to the specified value of T gives the intervention law. -/
def law (r : R → Fin n) (M : Tables V) (d : Bool) (x : ∀ i, V i) :=
  ∏ i, if d = true ∧ i = r 0 then 1 else M i x (x i)

theorem effect_law (M : Model G V) (r : R → Fin n) (x : ∀ i, V i) :
    M.effect (r 0) (r 1) x = marg (law r M.cpt true) {r 0,r 1} x := by
  unfold Model.effect marg Model.doJoint law
  rw [sum_filter, sum_filter]
  refine sum_congr rfl fun z _ => ?_
  simp only [forall_mem_insert, true_and]
  by_cases h : z (r 0) = x (r 0) <;> by_cases h' : z (r 1) = x (r 1) <;>
    simp [h,h']
  have hf : univ \ {r 0} = univ.filter (fun i => i ≠ r 0) := by ext; simp
  rw [hf, prod_filter]
  simp [ite_not]

def smooth (M : Tables V) (z : ℝ) : Tables V :=
  fun i x v => (1 + z * (-1)) * M i x v + z * (Fintype.card (V i) : ℝ)⁻¹

theorem nearLaw (M : Tables V) (d : Bool) (S : Finset (Fin n)) (x : ∀ i, V i) :
    Near (fun z => marg (law r (smooth M z) d) S x) := by
  unfold marg law
  apply Near.sum
  intro y
  apply Near.prod
  intro i
  by_cases h : d = true ∧ i = r 0
  · simp only [ite_eq_left h]; apply Near.const
  simp only [ite_eq_right h, smooth]
  exact (((Near.const _).add (Near.ident.mul (Near.const _))).mul (Near.const _)).add
    (Near.ident.mul (Near.const _))

/- Mix each conditional table with a uniform law of weight z. The role
margins stay positive at zero, so all the divisions in F are continuous there. -/
theorem limit_valid (M : Tables V)
    (loc : ∀ i x y, (∀ j ∈ G i, x j = y j) → M i x = M i y)
    (nn : ∀ i x v, 0 ≤ M i x v)
    (norm : ∀ i x, ∑ v, M i x v = 1)
    (positive : ∀ (S : Finset R) (x : ∀ i, V i), 0 < marg (law r M false) (S.image r) x)
    (hv : Formula.Valid G V (F.map r) (r 0) (r 1))
    (x : ∀ i, V i) :
    (F.map r).eval (law r M false) x = marg (law r M true) {r 0,r 1} x := by
  have zero : smooth M 0 = M := by funext i y v; simp [smooth]
  have cp (i : R) (S : Finset R) (y : ∀ i, V i) :
      Near (fun z => cond (law r (smooth M z) false) {r i} (S.image r) y) := by
    simp only [cond, div_eq_mul_inv]
    exact (nearLaw M _ _ _).mul ((nearLaw M _ _ _).inv (by rw [zero]; exact positive S y))
  have nf : Near (fun z => (F.map r).eval (law r (smooth M z) false) x) := by
    simp only [F, Formula.map, Formula.eval_sum, Formula.eval_mul, Formula.eval_prob]
    apply Near.sum
    intro y
    apply Near.mul (cp _ _ _)
    apply Near.mul (cp _ _ _)
    apply Near.sum
    intro w
    exact (cp _ _ _).mul (cp _ _ _)
  rw [← zero]
  apply nf.eq (nearLaw M true _ _)
  intro z hz h1
  have card (i : Fin n) : 0 < (Fintype.card (V i) : ℝ) := by
    let : Nonempty (V i) := ⟨x i⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  let P : Model G V := {
    cpt := smooth M z
    local_ := by intro i y y' h; funext v; simp only [smooth, loc i y y' h]
    pos := by
      intro i y v
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (nn i y v))
        (mul_pos hz (inv_pos.mpr (card i)))
    norm := by
      intro i y
      simp only [smooth, sum_add_distrib, ← mul_sum, norm, mul_one, sum_const, card_univ,
        nsmul_eq_mul]
      rw [mul_inv_cancel₀ (card i).ne']
      ring
  }
  rw [← show P.effect (r 0) (r 1) x = marg (law r (smooth M z) true) {r 0,r 1} x from
      effect_law P r x, ← hv P x]
  have hj : law r (smooth M z) false = P.joint := by
    funext y
    simp [law,Model.joint,P]
  rw [hj]

end Limit

/- Roles transmit their bits along directed paths. The two remaining
coordinates transmit private coins of s and t, which may be the same vertex.
Every non-role vertex stores one bit per coordinate, so shared path segments
cause no conflict. Each coordinate with a path into a vertex is read from
one parent witnessing the last edge of such a path. -/
abbrev Tag := R ⊕ Bool
abbrev Msg := Tag → Bool
abbrev Coin (n : ℕ) := Fin n → Bool

def src (r : R → Fin n) (s t : Fin n) : Tag → Fin n
  | .inl i => r i
  | .inr true => s
  | .inr false => t

def packet (a : Obs) (u v : Bool) : Msg
  | .inl i => a i
  | .inr true => u
  | .inr false => v

def Active (r : R → Fin n) (s t : Fin n) : Tag → Prop
  | .inl _ => True
  | .inr true => Hidden r s
  | .inr false => Hidden r t

def Via (G : Graph (Fin n)) (r : R → Fin n) (p i j : Fin n) :=
  j ∈ G i ∧ (j = p ∨ Hidden r j ∧ Path G r p j)

theorem via {p i} (a : Path G r p i) : ∃ j, Via G r p i j := by
  cases a with
  | one e => exact ⟨_,e,.inl rfl⟩
  | step a b e => exact ⟨_,e,.inr ⟨b,a⟩⟩

structure Code (r : R → Fin n) (V : Fin n → Type) where
  inj : Injective r
  bit : ∀ i, V (r i) ≃ Bool
  msg : ∀ i, Hidden r i → V i ≃ Msg

namespace Code
open Classical
variable {V : Fin n → Type} (E : Code r V) (G : Graph (Fin n)) (s t : Fin n)

def obs (x : ∀ i, V i) : Obs := fun i => E.bit i (x (r i))

def readAt (x : ∀ i, V i) (i : Fin n) (m : Tag) : Bool :=
  if h : Hidden r i then E.msg i h (x i) m else E.obs x (invFun r i)

theorem read_role (x : ∀ i, V i) (i : R) (m : Tag) :
    E.readAt x (r i) m = E.obs x i := by
  have h : ¬Hidden r (r i) := fun a => a ⟨i,rfl⟩
  simp [readAt,h,leftInverse_invFun E.inj i]

theorem read_local (x y : ∀ i, V i) (i : Fin n) (m : Tag) (h : x i = y i) :
    E.readAt x i m = E.readAt y i m := by
  by_cases a : Hidden r i
  · simp [readAt,a,h]
  obtain ⟨k,rfl⟩ := not_not.mp a
  rw [read_role,read_role]
  simp [obs,h]

def get (x : ∀ i, V i) (i : Fin n) (m : Tag) : Bool :=
  if h : Active r s t m ∧ Path G r (src r s t m) i then E.readAt x (via h.2).choose m else false

theorem get_local (x y : ∀ i, V i) (i : Fin n) (h : ∀ j ∈ G i, x j = y j) :
    E.get G s t x i = E.get G s t y i := by
  funext m
  unfold get
  split
  next a => exact E.read_local _ _ _ _ (h _ (via a.2).choose_spec.1)
  rfl

def send (x : ∀ i, V i) (i : Fin n) (u v : Bool) : Msg :=
  fun m => if src r s t m = i then packet (fun _ => false) u v m else E.get G s t x i m

def gate (w : Net) (i : R) (x : ∀ i, V i) :=
  let g := E.get G s t x (r i)
  w i (fun k => g (.inl k)) (g (.inr true)) (g (.inr false))

/-- Local table with the two private coins fixed. -/
def fixed (w : Net) (i : Fin n) (x : ∀ i, V i) (u v : Bool) (b : V i) : ℝ :=
  if h : Hidden r i then
    if E.msg i h b = E.send G s t x i u v then 1 else 0
  else
    let k := invFun r i
    (tab (E.gate G s t w k x) (E.readAt (update x i b) i (.inl 0)) : ℝ)

theorem fixed_role (w : Net) (i : R) (x : ∀ i, V i) (u v : Bool) (b : V (r i)) :
    E.fixed G s t w (r i) x u v b = (tab (E.gate G s t w i x) (E.bit i b) : ℝ) := by
  have h : ¬Hidden r (r i) := fun a => a ⟨i,rfl⟩
  simp [fixed,h,leftInverse_invFun E.inj i,read_role,obs]

theorem fixed_local (w : Net) (i : Fin n) (x y : ∀ i, V i) (u v : Bool)
    (h : ∀ j ∈ G i, x j = y j) : E.fixed G s t w i x u v = E.fixed G s t w i y u v := by
  funext b
  by_cases a : Hidden r i
  · have e : E.send G s t x i u v = E.send G s t y i u v := by
      funext m; simp only [send, E.get_local G s t x y i h]
    simp only [fixed, dite_eq_left a, e]
  obtain ⟨k,rfl⟩ := not_not.mp a
  rw [fixed_role,fixed_role]
  simp only [gate, E.get_local G s t x y _ h]

theorem tab_pos (a b : Bool) : (0 : ℝ) < tab a b := by
  cases a <;> cases b <;> norm_num [tab]

theorem fixed_nn (w : Net) (i : Fin n) (x : ∀ i, V i) (u v : Bool) (b : V i) :
    0 ≤ E.fixed G s t w i x u v b := by
  unfold fixed
  split
  · split <;> norm_num
  · exact (tab_pos _ _).le

theorem fixed_norm [∀ i, Fintype (V i)] (w : Net) (i : Fin n) (x : ∀ i, V i) (u v : Bool) :
    ∑ b, E.fixed G s t w i x u v b = 1 := by
  by_cases a : Hidden r i
  · simp only [fixed, dite_eq_left a, ← Equiv.eq_symm_apply]
    simp
  obtain ⟨k,rfl⟩ := not_not.mp a
  simp only [fixed_role]
  rw [Equiv.sum_comp (E.bit k) (fun b => (tab (E.gate G s t w k x) b : ℝ))]
  cases E.gate G s t w k x <;> norm_num [Fintype.sum_bool,tab]

def table (w : Net) : Tables V := fun i x b =>
  ∑ u : Bool, ∑ v : Bool, (1/4 : ℝ) * E.fixed G s t w i x u v b

theorem table_norm [∀ i, Fintype (V i)] (w : Net) (i : Fin n) (x : ∀ i, V i) :
    ∑ b, E.table G s t w i x b = 1 := by
  simp only [table,Fintype.sum_bool,sum_add_distrib,← mul_sum,fixed_norm]
  norm_num

/-- The messages on the unobserved nodes for a fixed assignment of the roles. -/
def payload (a : Obs) (u v : Bool) (i : Fin n) : Msg := fun m =>
  if src r s t m = i ∨ Active r s t m ∧ Path G r (src r s t m) i then packet a u v m else false

def Matching (x : ∀ i, V i) (a : Obs) (u v : Coin n) : Prop :=
  E.obs x = a ∧ ∀ i (h : Hidden r i), E.msg i h (x i) = payload (r := r) G s t a (u s) (v t) i

theorem match_exists (a : Obs) (u v : Coin n) : ∃ x, E.Matching G s t x a u v := by
  have existsVal (i : Fin n) : ∃ b : V i,
      (∀ h : Hidden r i, E.msg i h b = payload (r := r) G s t a (u s) (v t) i) ∧
      (∀ x : (∀ i, V i), x i = b → ∀ k, r k = i → E.obs x k = a k) := by
    by_cases hi : Hidden r i
    · exact ⟨(E.msg i hi).symm _, fun _ => Equiv.apply_symm_apply _ _,
        fun _ _ k h => (hi ⟨k,h⟩).elim⟩
    obtain ⟨k,rfl⟩ := not_not.mp hi
    refine ⟨(E.bit k).symm (a k),fun h => (h ⟨k,rfl⟩).elim, ?_⟩
    intro x hx j hj
    obtain rfl := E.inj hj
    simp [obs,hx]
  choose x hx using existsVal
  exact ⟨x,funext fun k => (hx (r k)).2 x rfl k rfl,fun i => (hx i).1⟩

variable {G s t} {a : Obs} {u v : Coin n} {x : ∀ i, V i}

theorem get_ok (h : E.Matching G s t x a u v) (i : Fin n) (m : Tag)
    (ha : Active r s t m) (hp : Path G r (src r s t m) i) :
    E.get G s t x i m = packet a (u s) (v t) m := by
  unfold get
  rw [dite_eq_left (And.intro ha hp)]
  generalize hj : (via hp).choose = j
  have hvia := (via hp).choose_spec.2
  rw [hj] at hvia
  rcases hvia with rfl | ⟨b,c⟩
  · cases m with
    | inl k => rw [src,read_role,h.1]; rfl
    | inr b =>
      cases b
      · change Hidden r t at ha
        rw [src, readAt, dite_eq_left ha, h.2 t ha]; simp [payload,src]
      · change Hidden r s at ha
        rw [src, readAt, dite_eq_left ha, h.2 s ha]; simp [payload,src]
  · rw [readAt, dite_eq_left b, h.2 j b,payload, ite_eq_left (Or.inr ⟨ha,c⟩)]

theorem send_ok (h : E.Matching G s t x a u v) (i : Fin n) (hi : Hidden r i) :
    E.msg i hi (x i) = E.send G s t x i (u i) (v i) := by
  rw [h.2 i hi]
  funext m
  by_cases he : src r s t m = i
  · simp only [payload,send,he, true_or,ite_true]
    cases m with
    | inl k => exact (hi ⟨k,he⟩).elim
    | inr b => cases b <;> simp [packet,src] at he ⊢ <;> simp [he]
  simp only [payload,send,he,false_or,ite_false]
  split
  next a => exact (E.get_ok h i m a.1 a.2).symm
  next a => simp only [get,dite_eq_right a]

/- For fixed roles and private coins the relays have a unique consistent
assignment. In rank order every parent has already been determined. -/
theorem match_unique (hG : Acyclic G) (h : E.Matching G s t x a u v)
    (y : ∀ i, V i) (hy : E.obs y = a)
    (he : ∀ i (hi : Hidden r i), E.msg i hi (y i) = E.send G s t y i (u i) (v i)) :
    y = x := by
  obtain ⟨rank,hr⟩ := hG
  funext i
  induction i using (measure rank).wf.induction with
  | h i ih =>
    by_cases b : Hidden r i
    · apply (E.msg i b).injective
      rw [he i b, E.send_ok h i b]
      have e := E.get_local G s t y x i fun j hj => ih j (hr i j hj)
      funext m
      simp only [send,e]
    obtain ⟨k,rfl⟩ := not_not.mp b
    exact (E.bit k).injective (congrFun (hy.trans h.1.symm) k)

theorem gate_ok {w : Net} (hw : Reads G r s t w) (h : E.Matching G s t x a u v)
    (i : R) : E.gate G s t w i x = w i a (u s) (v t) := by
  apply hw
  · exact fun j hj => E.get_ok h _ (.inl j) trivial hj
  · exact fun hs => E.get_ok h _ (.inr true) hs.1 hs.2
  · exact fun ht => E.get_ok h _ (.inr false) ht.1 ht.2

def score (w : Net) (d : Bool) (a : Obs) (u v : Bool) : ℝ :=
  ∏ i : R, if d = true ∧ i = 0 then 1 else (tab (w i a u v) (a i) : ℝ)

def term (G : Graph (Fin n)) (s t : Fin n) (w : Net) (d : Bool)
    (u v : Coin n) (x : ∀ i, V i) :=
  ∏ i, if d = true ∧ i = r 0 then 1 else E.fixed G s t w i x (u i) (v i) (x i)

theorem term_ok {w : Net} (hw : Reads G r s t w) (h : E.Matching G s t x a u v)
    (d : Bool) : E.term G s t w d u v x = score w d a (u s) (v t) := by
  unfold term score
  let S := univ.image r
  rw [← prod_sdiff (subset_univ S)]
  have aux (i : Fin n) (hi : i ∈ univ \ S) : Hidden r i := by
    simpa [Hidden,S] using (mem_sdiff.mp hi).2
  rw [prod_eq_one (s := univ \ S) (fun i hi => by
    have b := aux i hi
    split
    · rfl
    · simp only [fixed,dite_eq_left b,E.send_ok h i b,ite_true]), one_mul]
  unfold S
  rw [prod_image E.inj.injOn]
  apply prod_congr rfl
  intro i _
  have e : E.bit i (x (r i)) = a i := congrFun h.1 i
  simp only [E.inj.eq_iff,fixed_role,E.gate_ok hw h,e]

theorem term_zero {w : Net} (hG : Acyclic G) (h : E.Matching G s t x a u v)
    (d : Bool) (y : ∀ i, V i) (hy : E.obs y = a) (ne : y ≠ x) :
    E.term G s t w d u v y = 0 := by
  have he : ¬ ∀ i (hi : Hidden r i), E.msg i hi (y i) = E.send G s t y i (u i) (v i) :=
    fun e => ne (E.match_unique hG h y hy e)
  obtain ⟨i,hi⟩ := not_forall.mp he
  obtain ⟨b,hb⟩ := not_forall.mp hi
  apply prod_eq_zero (mem_univ i)
  have hne : i ≠ r 0 := fun e => b ⟨0,e.symm⟩
  simp [hne,fixed,b,hb]

end Code

namespace Code
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (E : Code r V) {s t : Fin n} {w : Net}

/- The weight of a specification of one coin at every node. Averaging
a function of one selected coin gives the ordinary fair-bit average. -/
def fee (n : ℕ) := ∏ _ : Fin n, (1/2 : ℝ)

theorem average (i : Fin n) (f : Bool → ℝ) :
    (∑ u : Coin n, fee n * f (u i)) = ∑ b, 1/2 * f b := by
  let g (j : Fin n) (b : Bool) := (1/2 : ℝ) * (if j = i then f b else 1)
  have l (u : Coin n) : ∏ j, g j (u j) = fee n * f (u i) := by
    simp only [g,fee,prod_mul_distrib]; simp
  have h (j : Fin n) : ∑ b, g j b = if j = i then ∑ b, 1/2 * f b else 1 := by
    by_cases e : j = i <;> norm_num [g,e,Fintype.sum_bool]
  have e := Fintype.prod_sum g
  simp only [h,l] at e
  simpa using e.symm

omit [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem law_expand (d : Bool) (x : ∀ i, V i) :
    law r (E.table G s t w) d x =
    ∑ u : Coin n, fee n * ∑ v : Coin n, fee n * E.term G s t w d u v x := by
  let f (i : Fin n) (a b : Bool) := if d = true ∧ i = r 0 then (1:ℝ)
    else E.fixed G s t w i x a b (x i)
  have e (i : Fin n) :
      (if d = true ∧ i = r 0 then 1 else E.table G s t w i x (x i)) =
        ∑ a, (1/2:ℝ) * ∑ b, (1/2:ℝ) * f i a b := by
    by_cases hi : d = true ∧ i = r 0
    · norm_num [hi,f,Fintype.sum_bool]
    · simp only [f,ite_eq_right hi,table,Fintype.sum_bool]
      ring
  unfold law
  simp only [e]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro u _
  rw [prod_mul_distrib,Fintype.prod_sum,mul_sum (a := fee n)]
  simp only [prod_mul_distrib,fee,term,f,mul_sum]

def cell (w : Net) (d : Bool) (a : Obs) : ℝ :=
  ∑ u : Bool, (1/2:ℝ) * ∑ v : Bool, (1/2:ℝ) * score w d a u v

/- Sum over assignments inducing a fixed row of the role table. Once
the coins are fixed only the matching assignment contributes. The score
depends on just the first coin at s and the second at t. -/
omit [∀ i, DecidableEq (V i)] in
theorem fiber (hG : Acyclic G) (hw : Reads G r s t w) (d : Bool) (a : Obs) :
    ∑ x ∈ univ.filter (fun x => E.obs x = a), law r (E.table G s t w) d x =
      cell w d a := by
  let S := univ.filter (fun x => E.obs x = a)
  have h (u v : Coin n) :
      ∑ x ∈ S, E.term G s t w d u v x = score w d a (u s) (v t) := by
    obtain ⟨x,hx⟩ := E.match_exists G s t a u v
    rw [sum_eq_single x, E.term_ok hw hx]
    · exact fun y hy ne => E.term_zero hG hx d y (mem_filter.mp hy).2 ne
    · exact fun hn => (hn (mem_filter.mpr ⟨mem_univ _,hx.1⟩)).elim
  change ∑ x ∈ S, _ = _
  simp only [law_expand]
  rw [sum_comm]
  rw [← show (∑ b, 1/2 * ∑ v, 1/2 * score w d a b v) = cell w d a from rfl,
    ← average s (fun b => ∑ v, 1/2 * score w d a b v)]
  apply sum_congr rfl
  intro u _
  rw [← mul_sum, ← average t (score w d a (u s))]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [← mul_sum,h]

theorem positive (hG : Acyclic G) (hw : Reads G r s t w) (S : Finset R) (x : ∀ i, V i) :
    0 < marg (law r (E.table G s t w) false) (S.image r) x := by
  have h : 0 < cell w false (E.obs x) := by
    unfold cell score
    apply sum_pos _ univ_nonempty
    intro u _
    apply mul_pos (by norm_num)
    apply sum_pos _ univ_nonempty
    intro v _
    apply mul_pos (by norm_num)
    apply prod_pos
    intro i _
    simp only [Bool.false_eq_true,false_and,ite_false]
    exact tab_pos _ _
  rw [← E.fiber hG hw] at h
  apply h.trans_le
  apply sum_le_sum_of_subset_of_nonneg
  · intro y hy
    simp only [mem_filter,mem_univ,true_and]
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact (E.bit i).injective (congrFun (mem_filter.mp hy).2 i)
  · intro y _ _
    apply prod_nonneg
    intro i _
    simp only [Bool.false_eq_true,false_and,ite_false,table]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (by norm_num) (E.fixed_nn _ _ _ _ _ _ _ _ _)

theorem cell_eq (t y a b : Bool) (d : Bool) :
    cell w d ![t,y,a,b] = (wt w d t y a b : ℝ) := by
  simp only [cell,wt,score,Fin.prod_univ_four,Fintype.sum_bool,both]
  cases d <;> simp [Matrix.cons_val, mul_add]
  <;> ring

def tup : (Bool × Bool × Bool × Bool) ≃ Obs where
  toFun p := ![p.1,p.2.1,p.2.2.1,p.2.2.2]
  invFun a := (a 0, a 1, a 2, a 3)
  left_inv _ := rfl
  right_inv a := by funext i; rcases four i with rfl|rfl|rfl|rfl <;> rfl

theorem margin (hG : Acyclic G) (hw : Reads G r s t w) (d : Bool)
    (S : Finset (Fin n)) (x : ∀ i, V i) (m : Mask)
    (hm : ∀ z, (∀ i ∈ S, z i = x i) ↔
      m (E.obs z 0) (E.obs z 1) (E.obs z 2) (E.obs z 3) = true) :
    marg (law r (E.table G s t w) d) S x = (mass w d m : ℝ) := by
  let p (a : Obs) := m (a 0) (a 1) (a 2) (a 3)
  let f := law r (E.table G s t w) d
  have eq : marg f S x = ∑ a : Obs, if p a then cell w d a else 0 := by
    unfold marg
    rw [sum_filter, ← sum_fiberwise univ E.obs]
    refine sum_congr rfl fun a _ => ?_
    rw [← E.fiber hG hw]
    split
    next ha =>
      refine sum_congr rfl fun z hz => ?_
      rw [ite_eq_left ((hm z).mpr (show p (E.obs z) = true by rw [(mem_filter.mp hz).2]; exact ha))]
    next ha =>
      apply sum_eq_zero
      intro z hz
      rw [ite_eq_right (fun h => ha (by rw [← (mem_filter.mp hz).2]; exact (hm z).mp h))]
  rw [eq, ← tup.sum_comp]
  simp only [Fintype.sum_prod_type]
  change (∑ t : Bool, ∑ y : Bool, ∑ a : Bool, ∑ b : Bool,
    if m t y a b then cell w d ![t,y,a,b] else 0) = _
  simp only [mass,both,cell_eq,Fintype.sum_bool,Rat.cast_add,apply_ite (Rat.cast (K := ℝ)),
    Rat.cast_zero]

end Code

namespace Code
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (E : Code r V) {s t : Fin n} {w : Net}

theorem sum1 (i : R) (x : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ z ∈ off {r i} x, f z =
      ∑ b : Bool, f (update x (r i) ((E.bit i).symm b)) := by
  rw [show ({r i} : Finset _) = insert (r i) ∅ by simp,
    sum_off_insert (notMem_empty _),off_empty,sum_singleton]
  exact ((E.bit i).symm.sum_comp _).symm

theorem sum2 (x : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ z ∈ off {r 2,r 3} x, f z =
      ∑ b : Bool, ∑ a : Bool, f (update (update x (r 3) ((E.bit 3).symm b)) (r 2)
        ((E.bit 2).symm a)) := by
  rw [sum_off_insert (show r 2 ∉ ({r 3} : Finset _) by simp [E.inj.eq_iff]),E.sum1]
  apply sum_congr rfl
  intro b _
  exact ((E.bit 2).symm.sum_comp _).symm

theorem both_eq (f : Bool → ℚ) : ((both f : ℚ) : ℝ) = ∑ b : Bool, (f b : ℝ) := by
  simp [both]

omit [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem same (x y : ∀ i, V i) (j : R) :
    x (r j) = y (r j) ↔ E.obs x j = E.obs y j := (E.bit j).injective.eq_iff.symm

omit [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem obs_up (x : ∀ i, V i) (i j : R) (b : Bool) :
    E.obs (update x (r i) ((E.bit i).symm b)) j = if j = i then b else E.obs x j := by
  by_cases h : j = i
  · subst j; simp [obs]
  simp [obs,h,update_of_ne (E.inj.ne h)]

theorem compute (hG : Acyclic G) (hw : Reads G r s t w)
    (x : ∀ i, V i) (hx : E.obs x = fun _ => true) :
    (F.map r).eval (law r (E.table G s t w) false) x = (checkF w : ℝ) := by
  have eval_sum (S : Finset (Fin n)) (J : Formula (Fin n)) (z : ∀ i, V i)
      (P : (∀ i, V i) → ℝ) :
      (Formula.sum S J).eval P z = ∑ y ∈ off S z, J.eval P y := rfl
  simp only [F, Formula.map,image_insert,image_singleton,image_empty,eval_sum,
    Formula.eval_mul,Formula.eval_prob,E.sum2,E.sum1,checkF,both_eq,Rat.cast_mul,
    Rat.cast_div,cond]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  refine congrArg₂ (· * ·) (congrArg₂ (· / ·) ?_ ?_) (congrArg₂ (· * ·)
    (congrArg₂ (· / ·) ?_ ?_) ?_)
  all_goals try apply E.margin hG hw
  all_goals try intro z; simp [-Function.update_self,E.same,E.obs_up,hx, and_assoc, and_left_comm]
  apply sum_congr rfl
  intro u _
  refine congrArg₂ (· * ·) (congrArg₂ (· / ·) ?_ ?_) (congrArg₂ (· / ·) ?_ ?_)
  all_goals
    apply E.margin hG hw
    intro z
    simp [-Function.update_self,E.same,E.obs_up,and_comm]

include E in
theorem evaluated (hG : Acyclic G) (hw : Reads G r s t w)
    (hv : Formula.Valid G V (F.map r) (r 0) (r 1)) : checkF w = checkD w := by
  obtain ⟨x,hx⟩ := E.match_exists G s t (fun _ => true) (fun _ => true) (fun _ => true)
  have h : (F.map r).eval (law r (E.table G s t w) false) x =
      marg (law r (E.table G s t w) true) {r 0,r 1} x := by
    apply limit_valid _ _ _ (E.table_norm _ _ _ _) (E.positive hG hw) hv
    · intro i y z e
      funext b
      simp only [table,E.fixed_local G s t w i y z _ _ e]
    · exact fun i y b => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        mul_nonneg (by norm_num) (E.fixed_nn _ _ _ _ _ _ _ _ _)
  apply Rat.cast_injective (α := ℝ)
  rw [← E.compute hG hw x hx.1, h]
  apply E.margin hG hw
  intro z
  simp [E.same,hx.1]

end Code

theorem witness (hG : Acyclic G) (hr : Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (s t : Fin n) (w : Net) (hw : Reads G r s t w) : checkF w = checkD w := by
  classical
  let c (i : Fin n) := if Hidden r i then Fintype.card Msg else Fintype.card Bool
  let E : Code r (fun i => Fin (c i)) := {
    inj := hr
    bit := fun i => (Fintype.equivFinOfCardEq (by
      have h : ¬Hidden r (r i) := fun e => e ⟨i,rfl⟩
      simp [c,h])).symm
    msg := fun i h => (Fintype.equivFinOfCardEq (by simp [c,h])).symm }
  exact E.evaluated hG hw (hv c)

/-- Equality on every binary network whose signals the DAG can transmit. -/
def Correct (G : Graph (Fin n)) (r : R → Fin n) :=
  ∀ s t w, Reads G r s t w → checkF w = checkD w

/- Each obstruction uses just the indicated signals, ignoring any other parents.
Lowercase pairs name directed paths and uppercase pairs name common sources. -/

def net_ban_TY : Net :=
  ![fun _ u _ => u,
    fun _ u _ => u,
    fun _ _ _ => true,
    fun _ _ _ => true]
theorem diff_ban_TY : checkF net_ban_TY ≠ checkD net_ban_TY := by decide +kernel
theorem ban_TY (ok : Correct G r)
    (hTY : H G r 0 1) : False := by
  obtain ⟨s,hTu,hYu⟩ := hTY
  apply diff_ban_TY (ok s (r 0) net_ban_TY ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · change (u) = (u')
    rw [hu hTu]
  · change (u) = (u')
    rw [hu hYu]
  · rfl
  · rfl

def net_ban_yt : Net :=
  ![fun x _ _ => x 1,
    fun _ _ _ => true,
    fun _ _ _ => true,
    fun _ _ _ => true]
theorem diff_ban_yt : checkF net_ban_yt ≠ checkD net_ban_yt := by decide +kernel
theorem ban_yt (ok : Correct G r)
    (hyt : D G r 1 0) : False := by
  apply diff_ban_yt (ok (r 0) (r 0) net_ban_yt ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · change (x 1) = (x' 1)
    rw [hx 1 hyt]
  · rfl
  · rfl
  · rfl

def net_ban_AB_AY : Net :=
  ![fun _ _ _ => true,
    fun _ _ v => v,
    fun _ u v => u && v,
    fun _ u _ => u]
theorem diff_ban_AB_AY : checkF net_ban_AB_AY ≠ checkD net_ban_AB_AY := by decide +kernel
theorem ban_AB_AY (ok : Correct G r)
    (hAB : H G r 2 3) (hAY : H G r 2 1) : False := by
  obtain ⟨s,hAu,hBu⟩ := hAB
  obtain ⟨t,hAv,hYv⟩ := hAY
  apply diff_ban_AB_AY (ok s t net_ban_AB_AY ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · rfl
  · change (v) = (v')
    rw [hv hYv]
  · change (u && v) = (u' && v')
    rw [hu hAu, hv hAv]
  · change (u) = (u')
    rw [hu hBu]

def net_ban_AB_BY : Net :=
  ![fun _ _ _ => true,
    fun _ _ v => v,
    fun _ u _ => u,
    fun _ u v => u && v]
theorem diff_ban_AB_BY : checkF net_ban_AB_BY ≠ checkD net_ban_AB_BY := by decide +kernel
theorem ban_AB_BY (ok : Correct G r)
    (hAB : H G r 2 3) (hBY : H G r 3 1) : False := by
  obtain ⟨s,hAu,hBu⟩ := hAB
  obtain ⟨t,hBv,hYv⟩ := hBY
  apply diff_ban_AB_BY (ok s t net_ban_AB_BY ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · rfl
  · change (v) = (v')
    rw [hv hYv]
  · change (u) = (u')
    rw [hu hAu]
  · change (u && v) = (u' && v')
    rw [hu hBu, hv hBv]

def net_ban_AB_ya : Net :=
  ![fun _ _ _ => true,
    fun _ _ _ => true,
    fun x u _ => u && x 1,
    fun _ u _ => u]
theorem diff_ban_AB_ya : checkF net_ban_AB_ya ≠ checkD net_ban_AB_ya := by decide +kernel
theorem ban_AB_ya (ok : Correct G r)
    (hAB : H G r 2 3) (hya : D G r 1 2) : False := by
  obtain ⟨s,hAu,hBu⟩ := hAB
  apply diff_ban_AB_ya (ok s (r 0) net_ban_AB_ya ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · rfl
  · rfl
  · change (u && x 1) = (u' && x' 1)
    rw [hu hAu, hx 1 hya]
  · change (u) = (u')
    rw [hu hBu]

def net_ban_AB_yb : Net :=
  ![fun _ _ _ => true,
    fun _ _ _ => true,
    fun _ u _ => u,
    fun x u _ => u && x 1]
theorem diff_ban_AB_yb : checkF net_ban_AB_yb ≠ checkD net_ban_AB_yb := by decide +kernel
theorem ban_AB_yb (ok : Correct G r)
    (hAB : H G r 2 3) (hyb : D G r 1 3) : False := by
  obtain ⟨s,hAu,hBu⟩ := hAB
  apply diff_ban_AB_yb (ok s (r 0) net_ban_AB_yb ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · rfl
  · rfl
  · change (u) = (u')
    rw [hu hAu]
  · change (u && x 1) = (u' && x' 1)
    rw [hu hBu, hx 1 hyb]

def net_ban_AT_AY : Net :=
  ![fun _ u _ => u,
    fun _ _ v => v,
    fun _ u v => u && v,
    fun _ _ _ => true]
theorem diff_ban_AT_AY : checkF net_ban_AT_AY ≠ checkD net_ban_AT_AY := by decide +kernel
theorem ban_AT_AY (ok : Correct G r)
    (hAT : H G r 2 0) (hAY : H G r 2 1) : False := by
  obtain ⟨s,hAu,hTu⟩ := hAT
  obtain ⟨t,hAv,hYv⟩ := hAY
  apply diff_ban_AT_AY (ok s t net_ban_AT_AY ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · change (u) = (u')
    rw [hu hTu]
  · change (v) = (v')
    rw [hv hYv]
  · change (u && v) = (u' && v')
    rw [hu hAu, hv hAv]
  · rfl

def net_ban_BT_BY : Net :=
  ![fun _ u _ => u,
    fun _ _ v => v,
    fun _ _ _ => true,
    fun _ u v => u && v]
theorem diff_ban_BT_BY : checkF net_ban_BT_BY ≠ checkD net_ban_BT_BY := by decide +kernel
theorem ban_BT_BY (ok : Correct G r)
    (hBT : H G r 3 0) (hBY : H G r 3 1) : False := by
  obtain ⟨s,hBu,hTu⟩ := hBT
  obtain ⟨t,hBv,hYv⟩ := hBY
  apply diff_ban_BT_BY (ok s t net_ban_BT_BY ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · change (u) = (u')
    rw [hu hTu]
  · change (v) = (v')
    rw [hv hYv]
  · rfl
  · change (u && v) = (u' && v')
    rw [hu hBu, hv hBv]

def net_ban_AT_ya : Net :=
  ![fun _ u _ => u,
    fun _ _ _ => true,
    fun x u _ => u && x 1,
    fun _ _ _ => true]
theorem diff_ban_AT_ya : checkF net_ban_AT_ya ≠ checkD net_ban_AT_ya := by decide +kernel
theorem ban_AT_ya (ok : Correct G r)
    (hAT : H G r 2 0) (hya : D G r 1 2) : False := by
  obtain ⟨s,hAu,hTu⟩ := hAT
  apply diff_ban_AT_ya (ok s (r 0) net_ban_AT_ya ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · change (u) = (u')
    rw [hu hTu]
  · rfl
  · change (u && x 1) = (u' && x' 1)
    rw [hu hAu, hx 1 hya]
  · rfl

def net_ban_BT_yb : Net :=
  ![fun _ u _ => u,
    fun _ _ _ => true,
    fun _ _ _ => true,
    fun x u _ => u && x 1]
theorem diff_ban_BT_yb : checkF net_ban_BT_yb ≠ checkD net_ban_BT_yb := by decide +kernel
theorem ban_BT_yb (ok : Correct G r)
    (hBT : H G r 3 0) (hyb : D G r 1 3) : False := by
  obtain ⟨s,hBu,hTu⟩ := hBT
  apply diff_ban_BT_yb (ok s (r 0) net_ban_BT_yb ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · change (u) = (u')
    rw [hu hTu]
  · rfl
  · rfl
  · change (u && x 1) = (u' && x' 1)
    rw [hu hBu, hx 1 hyb]

def net_ban_AY_ba : Net :=
  ![fun _ _ _ => true,
    fun _ u _ => u,
    fun x u _ => u && x 3,
    fun _ _ _ => true]
theorem diff_ban_AY_ba : checkF net_ban_AY_ba ≠ checkD net_ban_AY_ba := by decide +kernel
theorem ban_AY_ba (ok : Correct G r)
    (hAY : H G r 2 1) (hba : D G r 3 2) : False := by
  obtain ⟨s,hAu,hYu⟩ := hAY
  apply diff_ban_AY_ba (ok s (r 0) net_ban_AY_ba ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · rfl
  · change (u) = (u')
    rw [hu hYu]
  · change (u && x 3) = (u' && x' 3)
    rw [hu hAu, hx 3 hba]
  · rfl

def net_ban_BY_ab : Net :=
  ![fun _ _ _ => true,
    fun _ u _ => u,
    fun _ _ _ => true,
    fun x u _ => u && x 2]
theorem diff_ban_BY_ab : checkF net_ban_BY_ab ≠ checkD net_ban_BY_ab := by decide +kernel
theorem ban_BY_ab (ok : Correct G r)
    (hBY : H G r 3 1) (hab : D G r 2 3) : False := by
  obtain ⟨s,hBu,hYu⟩ := hBY
  apply diff_ban_BY_ab (ok s (r 0) net_ban_BY_ab ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · rfl
  · change (u) = (u')
    rw [hu hYu]
  · rfl
  · change (u && x 2) = (u' && x' 2)
    rw [hu hBu, hx 2 hab]

def net_ban_AY_ta : Net :=
  ![fun _ _ _ => true,
    fun _ u _ => u,
    fun x u _ => u && x 0,
    fun _ _ _ => true]
theorem diff_ban_AY_ta : checkF net_ban_AY_ta ≠ checkD net_ban_AY_ta := by decide +kernel
theorem ban_AY_ta (ok : Correct G r)
    (hAY : H G r 2 1) (hta : D G r 0 2) : False := by
  obtain ⟨s,hAu,hYu⟩ := hAY
  apply diff_ban_AY_ta (ok s (r 0) net_ban_AY_ta ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · rfl
  · change (u) = (u')
    rw [hu hYu]
  · change (u && x 0) = (u' && x' 0)
    rw [hu hAu, hx 0 hta]
  · rfl

def net_ban_BY_tb : Net :=
  ![fun _ _ _ => true,
    fun _ u _ => u,
    fun _ _ _ => true,
    fun x u _ => u && x 0]
theorem diff_ban_BY_tb : checkF net_ban_BY_tb ≠ checkD net_ban_BY_tb := by decide +kernel
theorem ban_BY_tb (ok : Correct G r)
    (hBY : H G r 3 1) (htb : D G r 0 3) : False := by
  obtain ⟨s,hBu,hYu⟩ := hBY
  apply diff_ban_BY_tb (ok s (r 0) net_ban_BY_tb ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · rfl
  · change (u) = (u')
    rw [hu hYu]
  · rfl
  · change (u && x 0) = (u' && x' 0)
    rw [hu hBu, hx 0 htb]

def net_ban_AY_yb : Net :=
  ![fun _ _ _ => true,
    fun _ u _ => u,
    fun _ u _ => u,
    fun x _ _ => x 1]
theorem diff_ban_AY_yb : checkF net_ban_AY_yb ≠ checkD net_ban_AY_yb := by decide +kernel
theorem ban_AY_yb (ok : Correct G r)
    (hAY : H G r 2 1) (hyb : D G r 1 3) : False := by
  obtain ⟨s,hAu,hYu⟩ := hAY
  apply diff_ban_AY_yb (ok s (r 0) net_ban_AY_yb ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · rfl
  · change (u) = (u')
    rw [hu hYu]
  · change (u) = (u')
    rw [hu hAu]
  · change (x 1) = (x' 1)
    rw [hx 1 hyb]

def net_ban_BY_ya : Net :=
  ![fun _ _ _ => true,
    fun _ u _ => u,
    fun x _ _ => x 1,
    fun _ u _ => u]
theorem diff_ban_BY_ya : checkF net_ban_BY_ya ≠ checkD net_ban_BY_ya := by decide +kernel
theorem ban_BY_ya (ok : Correct G r)
    (hBY : H G r 3 1) (hya : D G r 1 2) : False := by
  obtain ⟨s,hBu,hYu⟩ := hBY
  apply diff_ban_BY_ya (ok s (r 0) net_ban_BY_ya ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · rfl
  · change (u) = (u')
    rw [hu hYu]
  · change (x 1) = (x' 1)
    rw [hx 1 hya]
  · change (u) = (u')
    rw [hu hBu]

def net_ban_ab_yb : Net :=
  ![fun _ _ _ => true,
    fun _ _ _ => true,
    fun _ _ _ => true,
    fun x _ _ => x 2 && x 1]
theorem diff_ban_ab_yb : checkF net_ban_ab_yb ≠ checkD net_ban_ab_yb := by decide +kernel
theorem ban_ab_yb (ok : Correct G r)
    (hab : D G r 2 3) (hyb : D G r 1 3) : False := by
  apply diff_ban_ab_yb (ok (r 0) (r 0) net_ban_ab_yb ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · rfl
  · rfl
  · rfl
  · change (x 2 && x 1) = (x' 2 && x' 1)
    rw [hx 2 hab, hx 1 hyb]

def net_ban_ba_ya : Net :=
  ![fun _ _ _ => true,
    fun _ _ _ => true,
    fun x _ _ => x 3 && x 1,
    fun _ _ _ => true]
theorem diff_ban_ba_ya : checkF net_ban_ba_ya ≠ checkD net_ban_ba_ya := by decide +kernel
theorem ban_ba_ya (ok : Correct G r)
    (hba : D G r 3 2) (hya : D G r 1 2) : False := by
  apply diff_ban_ba_ya (ok (r 0) (r 0) net_ban_ba_ya ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · rfl
  · rfl
  · change (x 3 && x 1) = (x' 3 && x' 1)
    rw [hx 3 hba, hx 1 hya]
  · rfl

def net_ban_ay_ta : Net :=
  ![fun _ _ _ => true,
    fun x _ _ => x 2,
    fun x _ _ => x 0,
    fun _ _ _ => true]
theorem diff_ban_ay_ta : checkF net_ban_ay_ta ≠ checkD net_ban_ay_ta := by decide +kernel
theorem ban_ay_ta (ok : Correct G r)
    (hay : D G r 2 1) (hta : D G r 0 2) : False := by
  apply diff_ban_ay_ta (ok (r 0) (r 0) net_ban_ay_ta ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · rfl
  · change (x 2) = (x' 2)
    rw [hx 2 hay]
  · change (x 0) = (x' 0)
    rw [hx 0 hta]
  · rfl

def net_ban_by_tb : Net :=
  ![fun _ _ _ => true,
    fun x _ _ => x 3,
    fun _ _ _ => true,
    fun x _ _ => x 0]
theorem diff_ban_by_tb : checkF net_ban_by_tb ≠ checkD net_ban_by_tb := by decide +kernel
theorem ban_by_tb (ok : Correct G r)
    (hby : D G r 3 1) (htb : D G r 0 3) : False := by
  apply diff_ban_by_tb (ok (r 0) (r 0) net_ban_by_tb ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · rfl
  · change (x 3) = (x' 3)
    rw [hx 3 hby]
  · rfl
  · change (x 0) = (x' 0)
    rw [hx 0 htb]

def net_ban_ay_yb : Net :=
  ![fun _ _ _ => true,
    fun x _ _ => x 2,
    fun _ _ _ => true,
    fun x _ _ => x 1]
theorem diff_ban_ay_yb : checkF net_ban_ay_yb ≠ checkD net_ban_ay_yb := by decide +kernel
theorem ban_ay_yb (ok : Correct G r)
    (hay : D G r 2 1) (hyb : D G r 1 3) : False := by
  apply diff_ban_ay_yb (ok (r 0) (r 0) net_ban_ay_yb ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · rfl
  · change (x 2) = (x' 2)
    rw [hx 2 hay]
  · rfl
  · change (x 1) = (x' 1)
    rw [hx 1 hyb]

def net_ban_by_ya : Net :=
  ![fun _ _ _ => true,
    fun x _ _ => x 3,
    fun x _ _ => x 1,
    fun _ _ _ => true]
theorem diff_ban_by_ya : checkF net_ban_by_ya ≠ checkD net_ban_by_ya := by decide +kernel
theorem ban_by_ya (ok : Correct G r)
    (hby : D G r 3 1) (hya : D G r 1 2) : False := by
  apply diff_ban_by_ya (ok (r 0) (r 0) net_ban_by_ya ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · rfl
  · change (x 3) = (x' 3)
    rw [hx 3 hby]
  · change (x 1) = (x' 1)
    rw [hx 1 hya]
  · rfl

def net_ban_ta_ya : Net :=
  ![fun _ _ _ => true,
    fun _ _ _ => true,
    fun x _ _ => x 0 && x 1,
    fun _ _ _ => true]
theorem diff_ban_ta_ya : checkF net_ban_ta_ya ≠ checkD net_ban_ta_ya := by decide +kernel
theorem ban_ta_ya (ok : Correct G r)
    (hta : D G r 0 2) (hya : D G r 1 2) : False := by
  apply diff_ban_ta_ya (ok (r 0) (r 0) net_ban_ta_ya ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · rfl
  · rfl
  · change (x 0 && x 1) = (x' 0 && x' 1)
    rw [hx 0 hta, hx 1 hya]
  · rfl

def net_ban_tb_yb : Net :=
  ![fun _ _ _ => true,
    fun _ _ _ => true,
    fun _ _ _ => true,
    fun x _ _ => x 0 && x 1]
theorem diff_ban_tb_yb : checkF net_ban_tb_yb ≠ checkD net_ban_tb_yb := by decide +kernel
theorem ban_tb_yb (ok : Correct G r)
    (htb : D G r 0 3) (hyb : D G r 1 3) : False := by
  apply diff_ban_tb_yb (ok (r 0) (r 0) net_ban_tb_yb ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · rfl
  · rfl
  · rfl
  · change (x 0 && x 1) = (x' 0 && x' 1)
    rw [hx 0 htb, hx 1 hyb]

def net_ban_ty_ya : Net :=
  ![fun _ _ _ => true,
    fun x _ _ => x 0,
    fun x _ _ => x 1,
    fun _ _ _ => true]
theorem diff_ban_ty_ya : checkF net_ban_ty_ya ≠ checkD net_ban_ty_ya := by decide +kernel
theorem ban_ty_ya (ok : Correct G r)
    (hty : D G r 0 1) (hya : D G r 1 2) : False := by
  apply diff_ban_ty_ya (ok (r 0) (r 0) net_ban_ty_ya ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · rfl
  · change (x 0) = (x' 0)
    rw [hx 0 hty]
  · change (x 1) = (x' 1)
    rw [hx 1 hya]
  · rfl

def net_ban_ty_yb : Net :=
  ![fun _ _ _ => true,
    fun x _ _ => x 0,
    fun _ _ _ => true,
    fun x _ _ => x 1]
theorem diff_ban_ty_yb : checkF net_ban_ty_yb ≠ checkD net_ban_ty_yb := by decide +kernel
theorem ban_ty_yb (ok : Correct G r)
    (hty : D G r 0 1) (hyb : D G r 1 3) : False := by
  apply diff_ban_ty_yb (ok (r 0) (r 0) net_ban_ty_yb ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · rfl
  · change (x 0) = (x' 0)
    rw [hx 0 hty]
  · rfl
  · change (x 1) = (x' 1)
    rw [hx 1 hyb]

def net_ban_ya_yb : Net :=
  ![fun _ _ _ => true,
    fun _ _ _ => true,
    fun x _ _ => x 1,
    fun x _ _ => x 1]
theorem diff_ban_ya_yb : checkF net_ban_ya_yb ≠ checkD net_ban_ya_yb := by decide +kernel
theorem ban_ya_yb (ok : Correct G r)
    (hya : D G r 1 2) (hyb : D G r 1 3) : False := by
  apply diff_ban_ya_yb (ok (r 0) (r 0) net_ban_ya_yb ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · rfl
  · rfl
  · change (x 1) = (x' 1)
    rw [hx 1 hya]
  · change (x 1) = (x' 1)
    rw [hx 1 hyb]

def net_ban_AB_ay_by : Net :=
  ![fun _ _ _ => true,
    fun x _ _ => x 2 && x 3,
    fun _ u _ => u,
    fun _ u _ => u]
theorem diff_ban_AB_ay_by : checkF net_ban_AB_ay_by ≠ checkD net_ban_AB_ay_by := by decide +kernel
theorem ban_AB_ay_by (ok : Correct G r)
    (hAB : H G r 2 3) (hay : D G r 2 1) (hby : D G r 3 1) : False := by
  obtain ⟨s,hAu,hBu⟩ := hAB
  apply diff_ban_AB_ay_by (ok s (r 0) net_ban_AB_ay_by ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · rfl
  · change (x 2 && x 3) = (x' 2 && x' 3)
    rw [hx 2 hay, hx 3 hby]
  · change (u) = (u')
    rw [hu hAu]
  · change (u) = (u')
    rw [hu hBu]

def net_ban_AY_ab_by : Net :=
  ![fun _ _ _ => true,
    fun x u _ => u && x 3,
    fun _ u _ => u,
    fun x _ _ => x 2]
theorem diff_ban_AY_ab_by : checkF net_ban_AY_ab_by ≠ checkD net_ban_AY_ab_by := by decide +kernel
theorem ban_AY_ab_by (ok : Correct G r)
    (hAY : H G r 2 1) (hab : D G r 2 3) (hby : D G r 3 1) : False := by
  obtain ⟨s,hAu,hYu⟩ := hAY
  apply diff_ban_AY_ab_by (ok s (r 0) net_ban_AY_ab_by ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · rfl
  · change (u && x 3) = (u' && x' 3)
    rw [hu hYu, hx 3 hby]
  · change (u) = (u')
    rw [hu hAu]
  · change (x 2) = (x' 2)
    rw [hx 2 hab]

def net_ban_BY_ba_ay : Net :=
  ![fun _ _ _ => true,
    fun x u _ => u && x 2,
    fun x _ _ => x 3,
    fun _ u _ => u]
theorem diff_ban_BY_ba_ay : checkF net_ban_BY_ba_ay ≠ checkD net_ban_BY_ba_ay := by decide +kernel
theorem ban_BY_ba_ay (ok : Correct G r)
    (hBY : H G r 3 1) (hba : D G r 3 2) (hay : D G r 2 1) : False := by
  obtain ⟨s,hBu,hYu⟩ := hBY
  apply diff_ban_BY_ba_ay (ok s (r 0) net_ban_BY_ba_ay ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · rfl
  · change (u && x 2) = (u' && x' 2)
    rw [hu hYu, hx 2 hay]
  · change (x 3) = (x' 3)
    rw [hx 3 hba]
  · change (u) = (u')
    rw [hu hBu]

def net_ban_ab_ay_by : Net :=
  ![fun _ _ _ => true,
    fun x _ _ => x 2 && x 3,
    fun _ _ _ => true,
    fun x _ _ => x 2]
theorem diff_ban_ab_ay_by : checkF net_ban_ab_ay_by ≠ checkD net_ban_ab_ay_by := by decide +kernel
theorem ban_ab_ay_by (ok : Correct G r)
    (hab : D G r 2 3) (hay : D G r 2 1) (hby : D G r 3 1) : False := by
  apply diff_ban_ab_ay_by (ok (r 0) (r 0) net_ban_ab_ay_by ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · rfl
  · change (x 2 && x 3) = (x' 2 && x' 3)
    rw [hx 2 hay, hx 3 hby]
  · rfl
  · change (x 2) = (x' 2)
    rw [hx 2 hab]

def net_ban_ba_by_ay : Net :=
  ![fun _ _ _ => true,
    fun x _ _ => x 3 && x 2,
    fun x _ _ => x 3,
    fun _ _ _ => true]
theorem diff_ban_ba_by_ay : checkF net_ban_ba_by_ay ≠ checkD net_ban_ba_by_ay := by decide +kernel
theorem ban_ba_by_ay (ok : Correct G r)
    (hba : D G r 3 2) (hby : D G r 3 1) (hay : D G r 2 1) : False := by
  apply diff_ban_ba_by_ay (ok (r 0) (r 0) net_ban_ba_by_ay ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · rfl
  · change (x 3 && x 2) = (x' 3 && x' 2)
    rw [hx 3 hby, hx 2 hay]
  · change (x 3) = (x' 3)
    rw [hx 3 hba]
  · rfl

def net_ban_ab_by_ta : Net :=
  ![fun _ _ _ => true,
    fun x _ _ => x 3,
    fun x _ _ => x 0,
    fun x _ _ => x 2]
theorem diff_ban_ab_by_ta : checkF net_ban_ab_by_ta ≠ checkD net_ban_ab_by_ta := by decide +kernel
theorem ban_ab_by_ta (ok : Correct G r)
    (hab : D G r 2 3) (hby : D G r 3 1) (hta : D G r 0 2) : False := by
  apply diff_ban_ab_by_ta (ok (r 0) (r 0) net_ban_ab_by_ta ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · rfl
  · change (x 3) = (x' 3)
    rw [hx 3 hby]
  · change (x 0) = (x' 0)
    rw [hx 0 hta]
  · change (x 2) = (x' 2)
    rw [hx 2 hab]

def net_ban_ba_ay_tb : Net :=
  ![fun _ _ _ => true,
    fun x _ _ => x 2,
    fun x _ _ => x 3,
    fun x _ _ => x 0]
theorem diff_ban_ba_ay_tb : checkF net_ban_ba_ay_tb ≠ checkD net_ban_ba_ay_tb := by decide +kernel
theorem ban_ba_ay_tb (ok : Correct G r)
    (hba : D G r 3 2) (hay : D G r 2 1) (htb : D G r 0 3) : False := by
  apply diff_ban_ba_ay_tb (ok (r 0) (r 0) net_ban_ba_ay_tb ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · rfl
  · change (x 2) = (x' 2)
    rw [hx 2 hay]
  · change (x 3) = (x' 3)
    rw [hx 3 hba]
  · change (x 0) = (x' 0)
    rw [hx 0 htb]

def net_ban_AT_BT_ay_by : Net :=
  ![fun _ u v => u && v,
    fun x _ _ => x 2 && x 3,
    fun _ u _ => u,
    fun _ _ v => v]
theorem diff_ban_AT_BT_ay_by : checkF net_ban_AT_BT_ay_by ≠ checkD net_ban_AT_BT_ay_by := by decide +kernel
theorem ban_AT_BT_ay_by (ok : Correct G r)
    (hAT : H G r 2 0) (hBT : H G r 3 0) (hay : D G r 2 1) (hby : D G r 3 1) : False := by
  obtain ⟨s,hAu,hTu⟩ := hAT
  obtain ⟨t,hBv,hTv⟩ := hBT
  apply diff_ban_AT_BT_ay_by (ok s t net_ban_AT_BT_ay_by ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · change (u && v) = (u' && v')
    rw [hu hTu, hv hTv]
  · change (x 2 && x 3) = (x' 2 && x' 3)
    rw [hx 2 hay, hx 3 hby]
  · change (u) = (u')
    rw [hu hAu]
  · change (v) = (v')
    rw [hv hBv]

def net_ban_AT_BY_ay_bt : Net :=
  ![fun x u _ => u && x 3,
    fun x _ v => v && x 2,
    fun _ u _ => u,
    fun _ _ v => v]
theorem diff_ban_AT_BY_ay_bt : checkF net_ban_AT_BY_ay_bt ≠ checkD net_ban_AT_BY_ay_bt := by decide +kernel
theorem ban_AT_BY_ay_bt (ok : Correct G r)
    (hAT : H G r 2 0) (hBY : H G r 3 1) (hay : D G r 2 1) (hbt : D G r 3 0) : False := by
  obtain ⟨s,hAu,hTu⟩ := hAT
  obtain ⟨t,hBv,hYv⟩ := hBY
  apply diff_ban_AT_BY_ay_bt (ok s t net_ban_AT_BY_ay_bt ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · change (u && x 3) = (u' && x' 3)
    rw [hu hTu, hx 3 hbt]
  · change (v && x 2) = (v' && x' 2)
    rw [hv hYv, hx 2 hay]
  · change (u) = (u')
    rw [hu hAu]
  · change (v) = (v')
    rw [hv hBv]

def net_ban_BT_AY_by_at : Net :=
  ![fun x u _ => u && x 2,
    fun x _ v => v && x 3,
    fun _ _ v => v,
    fun _ u _ => u]
theorem diff_ban_BT_AY_by_at : checkF net_ban_BT_AY_by_at ≠ checkD net_ban_BT_AY_by_at := by decide +kernel
theorem ban_BT_AY_by_at (ok : Correct G r)
    (hBT : H G r 3 0) (hAY : H G r 2 1) (hby : D G r 3 1) (hat : D G r 2 0) : False := by
  obtain ⟨s,hBu,hTu⟩ := hBT
  obtain ⟨t,hAv,hYv⟩ := hAY
  apply diff_ban_BT_AY_by_at (ok s t net_ban_BT_AY_by_at ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · change (u && x 2) = (u' && x' 2)
    rw [hu hTu, hx 2 hat]
  · change (v && x 3) = (v' && x' 3)
    rw [hv hYv, hx 3 hby]
  · change (v) = (v')
    rw [hv hAv]
  · change (u) = (u')
    rw [hu hBu]

def net_ban_AT_ay_bt_by : Net :=
  ![fun x u _ => u && x 3,
    fun x _ _ => x 2 && x 3,
    fun _ u _ => u,
    fun _ _ _ => true]
theorem diff_ban_AT_ay_bt_by : checkF net_ban_AT_ay_bt_by ≠ checkD net_ban_AT_ay_bt_by := by decide +kernel
theorem ban_AT_ay_bt_by (ok : Correct G r)
    (hAT : H G r 2 0) (hay : D G r 2 1) (hbt : D G r 3 0) (hby : D G r 3 1) : False := by
  obtain ⟨s,hAu,hTu⟩ := hAT
  apply diff_ban_AT_ay_bt_by (ok s (r 0) net_ban_AT_ay_bt_by ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · change (u && x 3) = (u' && x' 3)
    rw [hu hTu, hx 3 hbt]
  · change (x 2 && x 3) = (x' 2 && x' 3)
    rw [hx 2 hay, hx 3 hby]
  · change (u) = (u')
    rw [hu hAu]
  · rfl

def net_ban_BT_by_at_ay : Net :=
  ![fun x u _ => u && x 2,
    fun x _ _ => x 3 && x 2,
    fun _ _ _ => true,
    fun _ u _ => u]
theorem diff_ban_BT_by_at_ay : checkF net_ban_BT_by_at_ay ≠ checkD net_ban_BT_by_at_ay := by decide +kernel
theorem ban_BT_by_at_ay (ok : Correct G r)
    (hBT : H G r 3 0) (hby : D G r 3 1) (hat : D G r 2 0) (hay : D G r 2 1) : False := by
  obtain ⟨s,hBu,hTu⟩ := hBT
  apply diff_ban_BT_by_at_ay (ok s (r 0) net_ban_BT_by_at_ay ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · change (u && x 2) = (u' && x' 2)
    rw [hu hTu, hx 2 hat]
  · change (x 3 && x 2) = (x' 3 && x' 2)
    rw [hx 3 hby, hx 2 hay]
  · rfl
  · change (u) = (u')
    rw [hu hBu]

def net_ban_AY_BY_at_bt : Net :=
  ![fun x _ _ => x 2 && x 3,
    fun _ u v => u && v,
    fun _ u _ => u,
    fun _ _ v => v]
theorem diff_ban_AY_BY_at_bt : checkF net_ban_AY_BY_at_bt ≠ checkD net_ban_AY_BY_at_bt := by decide +kernel
theorem ban_AY_BY_at_bt (ok : Correct G r)
    (hAY : H G r 2 1) (hBY : H G r 3 1) (hat : D G r 2 0) (hbt : D G r 3 0) : False := by
  obtain ⟨s,hAu,hYu⟩ := hAY
  obtain ⟨t,hBv,hYv⟩ := hBY
  apply diff_ban_AY_BY_at_bt (ok s t net_ban_AY_BY_at_bt ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · change (x 2 && x 3) = (x' 2 && x' 3)
    rw [hx 2 hat, hx 3 hbt]
  · change (u && v) = (u' && v')
    rw [hu hYu, hv hYv]
  · change (u) = (u')
    rw [hu hAu]
  · change (v) = (v')
    rw [hv hBv]

def net_ban_AY_at_bt_by : Net :=
  ![fun x _ _ => x 2 && x 3,
    fun x u _ => u && x 3,
    fun _ u _ => u,
    fun _ _ _ => true]
theorem diff_ban_AY_at_bt_by : checkF net_ban_AY_at_bt_by ≠ checkD net_ban_AY_at_bt_by := by decide +kernel
theorem ban_AY_at_bt_by (ok : Correct G r)
    (hAY : H G r 2 1) (hat : D G r 2 0) (hbt : D G r 3 0) (hby : D G r 3 1) : False := by
  obtain ⟨s,hAu,hYu⟩ := hAY
  apply diff_ban_AY_at_bt_by (ok s (r 0) net_ban_AY_at_bt_by ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · change (x 2 && x 3) = (x' 2 && x' 3)
    rw [hx 2 hat, hx 3 hbt]
  · change (u && x 3) = (u' && x' 3)
    rw [hu hYu, hx 3 hby]
  · change (u) = (u')
    rw [hu hAu]
  · rfl

def net_ban_BY_bt_at_ay : Net :=
  ![fun x _ _ => x 3 && x 2,
    fun x u _ => u && x 2,
    fun _ _ _ => true,
    fun _ u _ => u]
theorem diff_ban_BY_bt_at_ay : checkF net_ban_BY_bt_at_ay ≠ checkD net_ban_BY_bt_at_ay := by decide +kernel
theorem ban_BY_bt_at_ay (ok : Correct G r)
    (hBY : H G r 3 1) (hbt : D G r 3 0) (hat : D G r 2 0) (hay : D G r 2 1) : False := by
  obtain ⟨s,hBu,hYu⟩ := hBY
  apply diff_ban_BY_bt_at_ay (ok s (r 0) net_ban_BY_bt_at_ay ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · change (x 3 && x 2) = (x' 3 && x' 2)
    rw [hx 3 hbt, hx 2 hat]
  · change (u && x 2) = (u' && x' 2)
    rw [hu hYu, hx 2 hay]
  · rfl
  · change (u) = (u')
    rw [hu hBu]

def net_ban_at_ay_bt_by : Net :=
  ![fun x _ _ => x 2 && x 3,
    fun x _ _ => x 2 && x 3,
    fun _ _ _ => true,
    fun _ _ _ => true]
theorem diff_ban_at_ay_bt_by : checkF net_ban_at_ay_bt_by ≠ checkD net_ban_at_ay_bt_by := by decide +kernel
theorem ban_at_ay_bt_by (ok : Correct G r)
    (hat : D G r 2 0) (hay : D G r 2 1) (hbt : D G r 3 0) (hby : D G r 3 1) : False := by
  apply diff_ban_at_ay_bt_by (ok (r 0) (r 0) net_ban_at_ay_bt_by ?_)
  intro i x x' u u' v v' hx hu hv
  rcases four i with rfl|rfl|rfl|rfl
  · change (x 2 && x 3) = (x' 2 && x' 3)
    rw [hx 2 hat, hx 3 hbt]
  · change (x 2 && x 3) = (x' 2 && x' 3)
    rw [hx 2 hay, hx 3 hby]
  · rfl
  · rfl


/- A certificate for d-separation. A color at a conditioned vertex belongs
to the incoming side. Edges leaving that vertex impose no color constraint. -/

theorem paintDir (P : Fin n → Prop → Prop)
    (uniq : ∀ i c d, P i c → P i d → c = d)
    {X Y Z : Finset (Fin n)} {a b : Prop} (ab : a ≠ b)
    (left : ∀ i ∈ X, P i a) (right : ∀ i ∈ Y, P i b)
    (mid : ∀ i ∈ Z, ∃ c, P i c)
    (up : ∀ i j c, P i c → j ∈ G i → ∃ d, P j d ∧ (j ∉ Z → d = c)) :
    DSepDir G X Y Z := by
  let A := ancestors G (X ∪ Y ∪ Z)
  have cover (k : ℕ) (i) (hi : i ∈ (addParents G)^[k] (X ∪ Y ∪ Z)) : ∃ c, P i c := by
    induction k generalizing i with
    | zero =>
      change i ∈ X ∪ Y ∪ Z at hi
      rcases mem_union.mp hi with h|h
      · rcases mem_union.mp h with h|h
        · exact ⟨_,left _ h⟩
        · exact ⟨_,right _ h⟩
      exact mid _ h
    | succ k ih =>
      rw [Function.iterate_succ_apply'] at hi
      rcases mem_union.mp hi with h|h
      · exact ih i h
      simp only [mem_filter,mem_univ,true_and] at h
      obtain ⟨j,hj,e⟩ := h
      obtain ⟨c,hc⟩ := ih j hj
      obtain ⟨d,hd,_⟩ := up j i c hc e
      exact ⟨d,hd⟩
  have active (i) (hi : i ∈ A) := cover _ i hi
  have step (i j) (pi : P i a) (zi : i ∉ Z) (zj : j ∉ Z)
      (e : moralAdj G A i j) : P j a := by
    have go (k l c) (pk : P k c) (hk : l ∈ G k) (zl : l ∉ Z) : P l c := by
      obtain ⟨d,hd,he⟩ := up k l c pk hk
      exact he zl ▸ hd
    rcases e with ⟨_,aj,e|e|⟨k,ak,hik,hjk⟩⟩
    · exact go i j a pi e zj
    · obtain ⟨d,pj⟩ := active j aj
      exact uniq i d a (go j i d pj e zi) pi ▸ pj
    · obtain ⟨d,pk⟩ := active k ak
      have h := go k j d pk hjk zj
      exact uniq i d a (go k i d pk hik zi) pi ▸ h
  have reach (k : ℕ) (i) (hi : i ∈ (addNeighbours G A Z)^[k] (X \ Z)) :
      i ∉ Z ∧ P i a := by
    induction k generalizing i with
    | zero =>
      exact ⟨(mem_sdiff.mp hi).2,left _ (mem_sdiff.mp hi).1⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply'] at hi
      rcases mem_union.mp hi with h|h
      · exact ih i h
      simp only [mem_filter,mem_univ,true_and] at h
      obtain ⟨zi,j,hj,e⟩ := h
      exact ⟨zi,step j i (ih j hj).2 (ih j hj).1 zi e⟩
  apply disjoint_left.mpr
  intro i hi hj
  exact ab (uniq i a b (reach _ i hi).2 (right _ (mem_sdiff.mp hj).1))

theorem Path.prepend {p i j} (a : Path G r i j) (h : Hidden r i) (e : p ∈ G i) :
    Path G r p j := by
  induction a with
  | one b => exact .step (.one e) h b
  | step _ b c ih => exact .step ih b c

/- A describes the included roles and L gives their colors. Include
hidden vertices that feed those roles. A shared hidden source has a unique
color by the fork condition. The directed condition closes this set under
parents and ensures the color constraint on edges. -/
theorem paint (hr : Injective r) (A L : R → Prop)
    {X Y Z : Finset (Fin n)}
    (hx : ∀ i ∈ X, ∃ j, r j = i ∧ A j ∧ L j)
    (hy : ∀ i ∈ Y, ∃ j, r j = i ∧ A j ∧ ¬ L j)
    (hz : ∀ i ∈ Z, ∃ j, r j = i ∧ A j)
    (dir : ∀ i j, D G r i j → A j → A i ∧ (r i ∉ Z → (L i ↔ L j)))
    (fork : ∀ i j, H G r i j → A i → A j → (L i ↔ L j)) :
    DSep G X Y Z := by
  classical
  let P (i : Fin n) (c : Prop) := ∃ j, A j ∧ c = L j ∧ (r j = i ∨ Feeds G r i j)
  have uniq (i c d) (hc : P i c) (hd : P i d) : c = d := by
    obtain ⟨j,aj,rfl,ej⟩ := hc
    obtain ⟨k,ak,rfl,ek⟩ := hd
    rcases ej with rfl|ej <;> rcases ek with ek|ek
    · rw [hr ek]
    · exact (ek.1 ⟨_,rfl⟩).elim
    · exact (ej.1 ⟨_,ek⟩).elim
    exact propext (fork j k ⟨_,ej,ek⟩ aj ak)
  have up (i j c) (hc : P i c) (e : j ∈ G i) : ∃ d, P j d ∧ (j ∉ Z → d = c) := by
    obtain ⟨k,ak,rfl,ek⟩ := hc
    have p : Path G r j (r k) := by
      rcases ek with eq|h
      · rw [eq]; exact .one e
      exact h.2.prepend h.1 e
    by_cases b : Hidden r j
    · exact ⟨L k,⟨k,ak,rfl,.inr ⟨b,p⟩⟩,fun _ => rfl⟩
    obtain ⟨l,rfl⟩ := not_not.mp b
    have hl := dir l k p ak
    exact ⟨L l,⟨l,hl.1,rfl,.inl rfl⟩,fun z => propext (hl.2 z)⟩
  have left (i) (hi : i ∈ X) : P i True := by
    obtain ⟨j,e,h,l⟩ := hx i hi
    exact ⟨j,h,(eq_true l).symm,.inl e⟩
  have right (i) (hi : i ∈ Y) : P i False := by
    obtain ⟨j,e,h,l⟩ := hy i hi
    exact ⟨j,h,(eq_false l).symm,.inl e⟩
  have mid (i) (hi : i ∈ Z) : ∃ c, P i c := by
    obtain ⟨j,e,h⟩ := hz i hi
    exact ⟨_,j,h,rfl,.inl e⟩
  have ne : True ≠ False := by decide
  exact ⟨paintDir P uniq ne left right mid up,paintDir P uniq ne.symm right left mid up⟩

theorem Hrev {i j} : H G r i j ↔ H G r j i := by
  unfold H
  simp only [and_comm]

theorem Path.sub {Q : Graph (Fin n)} (h : Graph.Sub Q G) {i j} (e : Path Q r i j) :
    Path G r i j := by
  induction e with
  | one a => exact .one (h _ a)
  | step _ b a ih => exact .step ih b (h _ a)

theorem Path.start {i j} (e : Path (under G {r 0}) r i j) : i ≠ r 0 := by
  induction e with
  | one a => exact fun h => (mem_sdiff.mp a).2 (mem_singleton.mpr h)
  | step _ _ _ ih => exact ih

theorem Path.stop {i j} (e : Path (bar G {r 0}) r i j) : j ≠ r 0 := by
  intro h
  obtain ⟨k,hk,_⟩ := via e
  simp [bar,h] at hk

theorem H.sub {Q : Graph (Fin n)} (h : Graph.Sub Q G) {i j} (e : H Q r i j) :
    H G r i j := by
  obtain ⟨k,⟨b,p⟩,⟨c,q⟩⟩ := e
  exact ⟨k,⟨b,p.sub h⟩,⟨c,q.sub h⟩⟩

theorem all4 (p : R → Prop) : (∀ i, p i) ↔ (p 0 ∧ p 1 ∧ p 2 ∧ p 3) := by
  constructor
  · exact fun h => ⟨h _,h _,h _,h _⟩
  rintro ⟨a,b,c,d⟩ i
  rcases four i with rfl|rfl|rfl|rfl <;> assumption

theorem ex4 (p : R → Prop) : (∃ i, p i) ↔ (p 0 ∨ p 1 ∨ p 2 ∨ p 3) := by
  constructor
  · rintro ⟨i,h⟩
    rcases four i with rfl|rfl|rfl|rfl
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  rintro (h|h|h|h) <;> exact ⟨_,h⟩

theorem paintUnder (hr : Injective r) (A L : R → Prop)
    {X Y Z : Finset (Fin n)}
    (hx : ∀ i ∈ X, ∃ j, r j = i ∧ A j ∧ L j)
    (hy : ∀ i ∈ Y, ∃ j, r j = i ∧ A j ∧ ¬ L j)
    (hz : ∀ i ∈ Z, ∃ j, r j = i ∧ A j)
    (dir : ∀ i j, i ≠ 0 → D G r i j → A j → A i ∧ (r i ∉ Z → (L i ↔ L j)))
    (fork : ∀ i j, H G r i j → A i → A j → (L i ↔ L j)) :
    DSep (under G {r 0}) X Y Z := by
  have h : Graph.Sub (under G {r 0}) G := fun _ _ h => (mem_sdiff.mp h).1
  exact paint hr A L hx hy hz
    (fun i j e => dir i j (fun a => e.start (congrArg r a)) (e.sub h))
    (fun i j e => fork i j (e.sub h))

theorem noDesc (hr : Injective r) (A : R → Prop)
    {Y : Finset (Fin n)}
    (ht : A 0)
    (hy : ∀ i ∈ Y, ∃ j, r j = i ∧ A j ∧ j ≠ 0)
    (dir : ∀ i j, j ≠ 0 → D G r i j → A j → A i ∧ i ≠ 0) :
    DSep (bar G {r 0}) {r 0} Y ∅ := by
  have h : Graph.Sub (bar G {r 0}) G := by intro i; simp [bar]; split <;> simp
  apply paint hr A (fun i => i = 0)
  · simp only [mem_singleton,forall_eq]
    exact ⟨0,rfl,ht,rfl⟩
  · exact hy
  · simp
  · intro i j e hj
    have b : j ≠ 0 := fun a => e.stop (congrArg r a)
    have z := dir i j b (e.sub h) hj
    exact ⟨z.1, fun _ => iff_of_false z.2 b⟩
  · rintro i j ⟨p,⟨_,hi⟩,⟨_,hj⟩⟩ _ _
    exact iff_of_false (fun a => hi.stop (congrArg r a)) (fun a => hj.stop (congrArg r a))

/- The role vectors below always use the order T, Y, A, B. After the
path and fork exclusions, the roles linked to Y supply the adjustment set.
The first vector in each paint application specifies the included roles
and the second specifies the side of the separation. -/
def Link (G : Graph (Fin n)) (r : R → Fin n) (i : R) :=
  D G r i 1 ∨ D G r 1 i ∨ H G r i 1

theorem iso (hr : Injective r) (ok : Correct G r)
    (ha : ¬ Link G r 2) (hb : ¬ Link G r 3) :
    DSep G {r 1} {r 2,r 3} {r 0} ∧ DSep (under G {r 0}) {r 0} {r 1} ∅ := by
  unfold Link at *
  have ty := ban_TY ok
  have yt := ban_yt ok
  have s01 := @Hrev n G r 0 1
  have s21 := @Hrev n G r 2 1
  have s31 := @Hrev n G r 3 1
  constructor
  · apply paint hr (fun _ => True) ![False,True,False,False]
    all_goals simp [all4,ex4,hr.eq_iff]
    all_goals grind only
  · apply paintUnder hr (fun _ => True) ![True,False,True,True]
    all_goals simp [all4,ex4,hr.eq_iff]
    all_goals grind only

theorem single2 (hr : Injective r) (ok : Correct G r)
    (ha : Link G r 2) (hb : ¬ Link G r 3) :
    DSep G {r 1} {r 3} {r 0,r 2} ∧
    DSep (under G {r 0}) {r 0} {r 1} {r 2} ∧
    DSep (bar G {r 0}) {r 0} {r 2} ∅ := by
  unfold Link at ha hb
  have h_TY := ban_TY ok
  have h_yt := ban_yt ok
  have h_AB_AY := ban_AB_AY ok
  have h_AB_ya := ban_AB_ya ok
  have h_AT_AY := ban_AT_AY ok
  have h_AT_ya := ban_AT_ya ok
  have h_AY_ba := ban_AY_ba ok
  have h_AY_ta := ban_AY_ta ok
  have h_ba_ya := ban_ba_ya ok
  have h_ay_ta := ban_ay_ta ok
  have h_ta_ya := ban_ta_ya ok
  have h_ty_ya := ban_ty_ya ok
  have h_ba_ay_tb := ban_ba_ay_tb ok
  have s01 := @Hrev n G r 0 1
  have s21 := @Hrev n G r 2 1
  have s31 := @Hrev n G r 3 1
  have s20 := @Hrev n G r 2 0
  have s30 := @Hrev n G r 3 0
  have s23 := @Hrev n G r 2 3
  constructor
  · apply paint hr (fun _ => True) ![False,True,(D G r 1 2 ∨ H G r 2 1),False]
    all_goals simp [all4,ex4,hr.eq_iff]
    all_goals grind only
  constructor
  · apply paintUnder hr (fun _ => True) ![True,False,¬ (D G r 1 2 ∨ H G r 2 1),True]
    all_goals simp [all4,ex4,hr.eq_iff]
    all_goals grind only
  · apply noDesc hr ![True, D G r 1 2, True,D G r 3 2]
    all_goals simp [all4,ex4,hr.eq_iff]
    grind only

theorem single3 (hr : Injective r) (ok : Correct G r)
    (ha : Link G r 3) (hb : ¬ Link G r 2) :
    DSep G {r 1} {r 2} {r 0,r 3} ∧
    DSep (under G {r 0}) {r 0} {r 1} {r 3} ∧
    DSep (bar G {r 0}) {r 0} {r 3} ∅ := by
  unfold Link at ha hb
  have h_TY := ban_TY ok
  have h_yt := ban_yt ok
  have h_AB_BY := ban_AB_BY ok
  have h_AB_yb := ban_AB_yb ok
  have h_BT_BY := ban_BT_BY ok
  have h_BT_yb := ban_BT_yb ok
  have h_BY_ab := ban_BY_ab ok
  have h_BY_tb := ban_BY_tb ok
  have h_ab_yb := ban_ab_yb ok
  have h_by_tb := ban_by_tb ok
  have h_tb_yb := ban_tb_yb ok
  have h_ty_yb := ban_ty_yb ok
  have h_ab_by_ta := ban_ab_by_ta ok
  have s01 := @Hrev n G r 0 1
  have s21 := @Hrev n G r 2 1
  have s31 := @Hrev n G r 3 1
  have s20 := @Hrev n G r 2 0
  have s30 := @Hrev n G r 3 0
  have s23 := @Hrev n G r 2 3
  constructor
  · apply paint hr (fun _ => True) ![False,True,False,(D G r 1 3 ∨ H G r 3 1)]
    all_goals simp [all4,ex4,hr.eq_iff]
    all_goals grind only
  constructor
  · apply paintUnder hr (fun _ => True) ![True,False,True,¬ (D G r 1 3 ∨ H G r 3 1)]
    all_goals simp [all4,ex4,hr.eq_iff]
    all_goals grind only
  · apply noDesc hr ![True, D G r 1 3, D G r 2 3,True]
    all_goals simp [all4,ex4,hr.eq_iff]
    grind only

theorem joint (hr : Injective r) (ok : Correct G r)
    (ha : Link G r 2) (hb : Link G r 3) :
    DSep G {r 2} {r 3} {r 0} ∧
    DSep (under G {r 0}) {r 0} {r 1} {r 2,r 3} ∧
    DSep (bar G {r 0}) {r 0} {r 2,r 3} ∅ := by
  unfold Link at ha hb
  have h_TY := ban_TY ok
  have h_yt := ban_yt ok
  have h_AB_AY := ban_AB_AY ok
  have h_AB_BY := ban_AB_BY ok
  have h_AB_ya := ban_AB_ya ok
  have h_AB_yb := ban_AB_yb ok
  have h_AT_AY := ban_AT_AY ok
  have h_BT_BY := ban_BT_BY ok
  have h_AT_ya := ban_AT_ya ok
  have h_BT_yb := ban_BT_yb ok
  have h_AY_ba := ban_AY_ba ok
  have h_BY_ab := ban_BY_ab ok
  have h_AY_ta := ban_AY_ta ok
  have h_BY_tb := ban_BY_tb ok
  have h_AY_yb := ban_AY_yb ok
  have h_BY_ya := ban_BY_ya ok
  have h_ab_yb := ban_ab_yb ok
  have h_ba_ya := ban_ba_ya ok
  have h_ay_ta := ban_ay_ta ok
  have h_by_tb := ban_by_tb ok
  have h_ay_yb := ban_ay_yb ok
  have h_by_ya := ban_by_ya ok
  have h_ta_ya := ban_ta_ya ok
  have h_tb_yb := ban_tb_yb ok
  have h_ty_ya := ban_ty_ya ok
  have h_ty_yb := ban_ty_yb ok
  have h_ya_yb := ban_ya_yb ok
  have h_AB_ay_by := ban_AB_ay_by ok
  have h_AY_ab_by := ban_AY_ab_by ok
  have h_BY_ba_ay := ban_BY_ba_ay ok
  have h_ab_ay_by := ban_ab_ay_by ok
  have h_ba_by_ay := ban_ba_by_ay ok
  have h_ab_by_ta := ban_ab_by_ta ok
  have h_ba_ay_tb := ban_ba_ay_tb ok
  have h_AT_BT_ay_by := ban_AT_BT_ay_by ok
  have h_AT_BY_ay_bt := ban_AT_BY_ay_bt ok
  have h_BT_AY_by_at := ban_BT_AY_by_at ok
  have h_AT_ay_bt_by := ban_AT_ay_bt_by ok
  have h_BT_by_at_ay := ban_BT_by_at_ay ok
  have h_AY_BY_at_bt := ban_AY_BY_at_bt ok
  have h_AY_at_bt_by := ban_AY_at_bt_by ok
  have h_BY_bt_at_ay := ban_BY_bt_at_ay ok
  have h_at_ay_bt_by := ban_at_ay_bt_by ok
  have s01 := @Hrev n G r 0 1
  have s21 := @Hrev n G r 2 1
  have s31 := @Hrev n G r 3 1
  have s20 := @Hrev n G r 2 0
  have s30 := @Hrev n G r 3 0
  have s23 := @Hrev n G r 2 3
  constructor
  · apply paint hr ![True,False,True,True] ![D G r 2 0 ∨ H G r 2 0,False,True,False]
    all_goals simp [all4,ex4,hr.eq_iff]
    all_goals grind only
  constructor
  · apply paintUnder hr (fun _ => True) ![True,False,H G r 2 0,H G r 3 0]
    all_goals simp [all4,ex4,hr.eq_iff]
    all_goals grind only
  · apply noDesc hr ![True,False,True,True]
    all_goals simp [all4,ex4,hr.eq_iff]
    grind only

theorem necessary : Formula.Necessary F C := by
  intro n G hG r hr hv
  have ok : Correct G r := witness hG hr hv
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty,
    insert_empty_eq]
  by_cases ha : Link G r 2
  · by_cases hb : Link G r 3
    · exact .inr (.inr (.inr (joint hr ok ha hb)))
    exact .inr (.inl (single2 hr ok ha hb))
  by_cases hb : Link G r 3
  · exact .inr (.inr (.inl (single3 hr ok hb ha)))
  exact .inl (iso hr ok ha hb)


end

end IdTheory.Discovered.Shape36

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape36.F IdTheory.Discovered.Shape36.C :=
  IdTheory.Discovered.Shape36.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape36.F IdTheory.Discovered.Shape36.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape36.necessary

#print axioms IdTheory.Discovered.Shape36.necessary
