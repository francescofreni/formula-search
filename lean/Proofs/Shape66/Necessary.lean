import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape66

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b) (P(t | a, b, y) P(y | a)) / ((sum_{y} P(t | a, b, y) P(y | a)))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.div (.mul (.prob 0 {1, 2, 3}) (.prob 1 {2})) (.sum {1} (.mul (.prob 0 {1, 2, 3}) (.prob 1 {2})))))))

/-- The criterion: ((({Y} ⊥ {B} | {A} in G) ∧ ((¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({Y} ⊥ {B} | {T} in G)))) ∨ (({T} ⊥ {B} | {A, Y} in G) ∧ ({T} ⊥ {Y} | {} in G[under T]) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {A} | {T} in G))) ∨ (({Y} ⊥ {T} | {A, B} in G) ∧ ¬(T ∈ An(Y) in G) ∧ (({A} ⊥ {Y} | {} in G) ∨ ({T} ⊥ {A} | {B} in G)))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [3] [2]) (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [1] [3] [0])))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] [2, 1]) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [1] [2] [0])))) (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [2] [1] []) (.dsep ⟨[], []⟩ [0] [2] [3]))))))
/-!
## Necessity for Shape 66

An Arc is a directed path whose interior avoids all four roles. A Fork
consists of two such paths starting at the same unbound node.

* The lemma `exclude` rules out a collection of Arcs and Forks whenever
  its binary experiment gives different values for the formula and effect.
  The experiment is lifted to the given DAG by transmitting separate bits
  through unbound nodes. The lemma `extendValid` justifies using deterministic
  relays by mixing the tables with uniform noise.
* The lemmas `sepCut` and `noAnc` certify separations and ancestry exclusions
  by assigning colors to roles and extending them along the paths.
* The final propositional proof uses 96 incompatible path configurations
  and 26 combinations of cuts. The node set and edge relation of the
  original DAG remain arbitrary throughout.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

abbrev R := Fin 4
abbrev K := Fin 3
abbrev Bits := R → Bool
abbrev Seed := K → Bool
abbrev Spec := R → ℕ

-- Positive fractions for kernel reduction of the small witnesses.
structure Fr where
  n : ℕ
  d : ℕ
  hn : 0 < n
  hd : 0 < d

namespace Fr
def plus (x y : Fr) : Fr :=
  ⟨x.n*y.d + x.d*y.n, x.d*y.d, Nat.add_pos_left (Nat.mul_pos x.hn y.hd) _, Nat.mul_pos x.hd y.hd⟩
def times (x y : Fr) : Fr :=
  ⟨x.n*y.n, x.d*y.d, Nat.mul_pos x.hn y.hn, Nat.mul_pos x.hd y.hd⟩
def ratio (x y : Fr) : Fr :=
  ⟨x.n*y.d, x.d*y.n, Nat.mul_pos x.hn y.hd, Nat.mul_pos x.hd y.hn⟩
noncomputable def val (x : Fr) : ℝ := x.n / (x.d : ℝ)
theorem pos (x : Fr) : 0 < x.val :=
  div_pos (Nat.cast_pos.mpr x.hn) (Nat.cast_pos.mpr x.hd)
@[simp] theorem vplus (x y : Fr) : (x.plus y).val = x.val + y.val := by
  unfold val plus
  rw [div_add_div _ _ (Nat.cast_pos.mpr x.hd).ne' (Nat.cast_pos.mpr y.hd).ne']
  simp
@[simp] theorem vtimes (x y : Fr) : (x.times y).val = x.val * y.val := by
  simp [val, times, div_mul_div_comm]
@[simp] theorem vratio (x y : Fr) : (x.ratio y).val = x.val / y.val := by
  simp [val, ratio, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
theorem check {x y : Fr} (h : x.val = y.val) : x.n*y.d = y.n*x.d := by
  have hh := (div_eq_div_iff (Nat.cast_pos.mpr x.hd : (0:ℝ) < _).ne'
    (Nat.cast_pos.mpr y.hd).ne').mp h
  exact_mod_cast hh
end Fr

def both (f : Bool → Fr) := (f true).plus (f false)
@[simp] theorem vboth (f : Bool → Fr) : (both f).val = ∑ b, (f b).val := by
  rw [Fintype.sum_bool, both, Fr.vplus]

-- A mask selects role inputs in positions 0 through 3 and independent
-- fork bits in positions 4 through 6. The probability of true is one
-- plus the number of selected true inputs, all divided by nine.
def bit (m j : ℕ) (b : Bool) := ((m.testBit j) && b).toNat
def score (m : ℕ) (x : Bits) (z : Seed) :=
  1 + bit m 0 (x 0) + bit m 1 (x 1) + bit m 2 (x 2) + bit m 3 (x 3) +
    bit m 4 (z 0) + bit m 5 (z 1) + bit m 6 (z 2)
theorem score_bd (m : ℕ) (x : Bits) (z : Seed) : 0 < score m x z ∧ score m x z < 9 := by
  have hb (j : ℕ) (b : Bool) : bit m j b ≤ 1 := Bool.toNat_le _
  unfold score
  have := hb 0 (x 0)
  have := hb 1 (x 1)
  have := hb 2 (x 2)
  have := hb 3 (x 3)
  have := hb 4 (z 0)
  have := hb 5 (z 1)
  have := hb 6 (z 2)
  omega
def coin (m : ℕ) (x : Bits) (z : Seed) (b : Bool) : Fr :=
  ⟨if b then score m x z else 9 - score m x z, 9, by
    have := score_bd m x z
    split <;> omega, by decide⟩
theorem coin_sum (m : ℕ) (x : Bits) (z : Seed) :
    ∑ b, (coin m x z b).val = 1 := by
  rw [Fintype.sum_bool]
  simp [coin, Fr.val, Nat.cast_sub (score_bd m x z).2.le]
  ring

-- For intervention the treatment kernel is omitted and t is fixed.
-- Both experiments average over all eight assignments of the fork bits.
def mass (s : Spec) (inter : Bool) (t y a b : Bool) : Fr :=
  let x : Bits := ![t,y,a,b]
  let f := fun z : Seed =>
    let p := fun i : R => coin (s i) x z (x i)
    let q := ((p 1).times (p 2)).times (p 3)
    if inter then q else (p 0).times q
  (both fun i => both fun j => both fun k => f ![i,j,k]).times ⟨1,8,by decide,by decide⟩

def lhs (s : Spec) : Fr :=
  let p := mass s false
  let tab := fun t a b => both fun y => p t y a b
  let tb := fun t b => both fun a => tab t a b
  let pb := fun b => both fun t => tb t b
  let ya := fun y a => both fun t => both fun b => p t y a b
  let q := fun y a b => ((p true y a b).ratio (both fun t => p t y a b)).times
    ((ya y a).ratio (both fun w => ya w a))
  both fun b => both fun a =>
    ((tab true a b).ratio (tb true b)).times (((pb b).ratio (both pb)).times
      ((q true a b).ratio (both fun y => q y a b)))
def rhs (s : Spec) : Fr := both fun a => both fun b => mass s true true true a b
def differs (s : Spec) : Bool := (lhs s).n * (rhs s).d != (rhs s).n * (lhs s).d

noncomputable section

-- Right continuity at zero for the finite sums, products and quotients used below.
def Near (p : ℝ → Prop) : Prop := ∃ d : ℝ, 0 < d ∧ ∀ t, 0 < t → t < d → p t
theorem Near.and {p q : ℝ → Prop} (h : Near p) (k : Near q) : Near (fun t => p t ∧ q t) := by
  obtain ⟨d,hd,H⟩ := h
  obtain ⟨e,he,E⟩ := k
  exact ⟨min d e, lt_min hd he, fun t ht hte =>
    ⟨H t ht (lt_min_iff.mp hte).1, E t ht (lt_min_iff.mp hte).2⟩⟩
theorem Near.mono {p q : ℝ → Prop} (h : Near p) (k : ∀ t, p t → q t) : Near q := by
  obtain ⟨d,hd,H⟩ := h
  exact ⟨d,hd,fun t ht hte => k t (H t ht hte)⟩
def CT (f : ℝ → ℝ) : Prop := ∀ e : ℝ, 0 < e → Near (fun t => |f t - f 0| < e)

namespace CT
variable {f g : ℝ → ℝ}
theorem const (c : ℝ) : CT (fun _ => c) :=
  fun _ he => ⟨1,one_pos,fun _ _ _ => by simpa using he⟩
theorem self : CT (fun x => x) :=
  fun e he => ⟨e,he,fun t ht hte => by simpa [abs_of_pos ht] using hte⟩

theorem add (hf : CT f) (hg : CT g) : CT (fun t => f t + g t) := by
  intro e he
  apply ((hf _ (half_pos he)).and (hg _ (half_pos he))).mono
  intro t h
  rw [show f t + g t - (f 0 + g 0) = (f t - f 0) + (g t - g 0) by ring]
  exact (abs_add_le _ _).trans_lt (by linarith [h.1,h.2])

theorem mul (hf : CT f) (hg : CT g) : CT (fun t => f t * g t) := by
  intro e he
  have a : 0 < |g 0| + 1 := by linarith [abs_nonneg (g 0)]
  have b : 0 < |f 0| + 1 := by linarith [abs_nonneg (f 0)]
  apply (((hf _ (div_pos (half_pos he) a)).and
    (hg _ (div_pos (half_pos he) b))).and (hg 1 one_pos)).mono
  rintro t ⟨⟨h,k⟩,m⟩
  have r : |g t| ≤ |g 0| + 1 := by
    have := abs_add_le (g t - g 0) (g 0)
    rw [sub_add_cancel] at this
    linarith
  rw [show f t * g t - f 0 * g 0 = (f t - f 0)*g t + (g t - g 0)*f 0 by ring]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul, abs_mul]
  have h₁ := (mul_le_mul_of_nonneg_left r (abs_nonneg (f t - f 0))).trans_lt
    ((lt_div_iff₀ a).mp h)
  have h₂ := (mul_le_mul_of_nonneg_left (show |f 0| ≤ |f 0|+1 by linarith)
    (abs_nonneg (g t - g 0))).trans_lt ((lt_div_iff₀ b).mp k)
  linarith

theorem inv (hf : CT f) (p : 0 < f 0) : CT (fun t => (f t)⁻¹) := by
  intro e he
  apply ((hf _ (half_pos p)).and (hf _ (mul_pos he (mul_pos (half_pos p) p)))).mono
  rintro t ⟨h,k⟩
  have ht : f 0 / 2 < f t := by linarith [(abs_lt.mp h).2, (abs_lt.mp h).1]
  have hp := (half_pos p).trans ht
  rw [inv_sub_inv hp.ne' p.ne', abs_div, abs_of_pos (mul_pos hp p), abs_sub_comm]
  exact (div_lt_iff₀ (mul_pos hp p)).mpr (k.trans
    (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right ht p) he))

theorem div (hf : CT f) (hg : CT g) (p : 0 < g 0) : CT (fun t => f t / g t) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv p)

theorem eq (hf : CT f) (hg : CT g) (h : ∀ t, 0 < t → t < 1 → f t = g t) : f 0 = g 0 := by
  by_contra hn
  have p := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨d,hd,H⟩ := (hf _ (half_pos p)).and (hg _ (half_pos p))
  let t := min d 1 / 2
  have a : 0 < t := half_pos (lt_min hd one_pos)
  obtain ⟨b,c⟩ := lt_min_iff.mp (half_lt_self (lt_min hd one_pos))
  obtain ⟨u,v⟩ := H t a b
  rw [h t a c, abs_sub_comm] at u
  linarith [abs_sub_le (f 0) (g t) (g 0)]

theorem sum {α : Type} (s : Finset α) (u : ℝ → α → ℝ) (hu : ∀ i, CT (fun t => u t i)) :
    CT (fun t => ∑ i ∈ s, u t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const _
  | @insert i s h ih => simp only [sum_insert h]; exact (hu i).add ih

theorem prod {α : Type} (s : Finset α) (u : ℝ → α → ℝ) (hu : ∀ i, CT (fun t => u t i)) :
    CT (fun t => ∏ i ∈ s, u t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact const _
  | @insert i s h ih => simp only [prod_insert h]; exact (hu i).mul ih
end CT

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
abbrev St {n : ℕ} (c : Fin n → ℕ) := ∀ i, Fin (c i)
abbrev Table {n : ℕ} (c : Fin n → ℕ) := ∀ i, St c → Fin (c i) → ℝ
def obs (q : Table card) (x : St card) := ∏ i, q i x (x i)
def trunc (q : Table card) (T : Fin n) (w x : St card) :=
  if ∀ i ∈ ({T} : Finset _), x i = w i then
    ∏ i ∈ univ \ {T}, q i x (x i) else 0

def Only (S : Finset (Fin n)) : Formula (Fin n) → Prop
  | .prob v D => {v} ∪ D ⊆ S
  | .mul f g | .div f g => Only S f ∧ Only S g
  | .sum _ f => Only S f

theorem smoothEval {P : ℝ → St card → ℝ} (hc : ∀ z, CT (fun t => P t z))
    {S : Finset (Fin n)} (hp : ∀ D ⊆ S, ∀ z, 0 < marg (P 0) D z)
    (f : Formula (Fin n)) (hf : Only S f) (x : St card) :
    CT (fun t => f.eval (P t) x) ∧ 0 < f.eval (P 0) x := by
  induction f generalizing x with
  | prob v D =>
    have hd : D ⊆ S := (subset_union_right (s₁ := {v})).trans hf
    have m (A : Finset (Fin n)) : CT (fun t => marg (P t) A x) := CT.sum _ P hc
    exact ⟨(m _).div (m D) (hp D hd x), div_pos (hp _ hf x) (hp D hd x)⟩
  | mul f g a b =>
    rw [Only] at hf
    exact ⟨(a hf.1 x).1.mul (b hf.2 x).1, mul_pos (a hf.1 x).2 (b hf.2 x).2⟩
  | div f g a b =>
    rw [Only] at hf
    exact ⟨(a hf.1 x).1.div (b hf.2 x).1 (b hf.2 x).2, div_pos (a hf.1 x).2 (b hf.2 x).2⟩
  | sum A f a =>
    rw [Only] at hf
    simp only [Formula.eval_sum]
    exact ⟨CT.sum _ _ (fun z => (a hf z).1),
      sum_pos (fun z _ => (a hf z).2) ⟨x,by simp⟩⟩

-- Every required marginal is positive at zero noise. This also makes
-- the inner normalizing sum positive, as proved by smoothEval.
theorem extendValid (q : Table card)
    (loc : ∀ i x y, (∀ j ∈ G i, x j = y j) → q i x = q i y)
    (nn : ∀ i x v, 0 ≤ q i x v) (norm : ∀ i x, ∑ v, q i x v = 1)
    {S : Finset (Fin n)} (hp : ∀ D ⊆ S, ∀ z, 0 < marg (obs q) D z)
    (f : Formula (Fin n)) (hf : Only S f) (T Y : Fin n)
    (hv : Formula.ValidAll G f T Y) (w : St card) :
    f.eval (obs q) w = marg (trunc q T w) {Y} w := by
  let u : ℝ → Table card := fun t i x v => (1 + (-1)*t) * q i x v + t / (card i : ℝ)
  have hu : u 0 = q := by funext i x v; simp [u]
  have cp (i : Fin n) : 0 < (card i : ℝ) := Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt (w i).isLt)
  have hc (i) (x : St card) (v) : CT (fun t => u t i x v) :=
    (((CT.const 1).add ((CT.const (-1)).mul CT.self)).mul (CT.const _)).add
      (CT.self.div (CT.const _) (cp i))
  have a := (smoothEval (P := fun t => obs (u t))
    (fun x => CT.prod _ (fun t i => u t i x (x i)) (fun i => hc i x (x i)))
    (by rw [hu]; exact hp) f hf w).1
  have b : CT (fun t => marg (trunc (u t) T w) {Y} w) := by
    apply CT.sum _ (fun t => trunc (u t) T w)
    intro x
    unfold trunc
    split_ifs
    · exact CT.prod _ (fun t i => u t i x (x i)) (fun i => hc i x (x i))
    · exact CT.const 0
  rw [← hu]
  apply a.eq b
  intro t ht ht'
  let M : Model G (fun i => Fin (card i)) := {
    cpt := u t
    local_ := by intro i x y e; simp [u, loc i x y e]
    pos := fun i x v => add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (nn i x v)) (div_pos ht (cp i))
    norm := by
      intro i x
      simp only [u, sum_add_distrib, ← mul_sum, norm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ (cp i).ne']
      ring }
  have h := hv card M w
  have e : M.doJoint {T} w = trunc (u t) T w := by
    funext x
    simp only [Model.doJoint, trunc, M]
  rw [Model.effect, e] at h
  exact h
end
section

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

def av {I : Type} [Fintype I] (f : I → ℝ) := (∑ i, f i) / Fintype.card I

theorem av_sum {I J : Type} [Fintype I] (s : Finset J) (f : J → I → ℝ) :
    ∑ j ∈ s, av (f j) = av (fun i => ∑ j ∈ s, f j i) := by
  unfold av
  rw [← Finset.sum_div, sum_comm]

theorem av_const {I : Type} [Fintype I] [Nonempty I] (c : ℝ) : av (fun _ : I => c) = c := by
  simp only [av, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_comm, mul_div_cancel_right₀ _ (Nat.cast_pos.mpr Fintype.card_pos).ne']

theorem av_prod {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] (f : J → I → ℝ) :
    ∏ j, av (f j) = av (fun z : J → I => ∏ j, f j (z j)) := by
  unfold av
  rw [prod_div_distrib, Fintype.prod_sum, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]

def flipSeed (a b : Seed) : Seed := fun k => a k ^^ b k
theorem flipTwice (a : Seed) : Function.Involutive (flipSeed a) := by
  intro b; funext k; simp [flipSeed]

variable {n : ℕ}
def draw (d : K → Fin n) (z : Fin n → Seed) : Seed := fun k => z (d k) k

-- Each fork takes its own bit, including when several forks start at one vertex.
theorem av_draw (d : K → Fin n) (f : Seed → ℝ) :
    av (fun z => f (draw d z)) = av f := by
  let g := fun (a : Seed) (z : Fin n → Seed) => f (flipSeed a (draw d z))
  have ha (a : Seed) : av (g a) = av (fun z => f (draw d z)) := by
    let p := fun (z : Fin n → Seed) i => flipSeed a (z i)
    have hp : Function.Involutive p := fun z => funext fun i => flipTwice a (z i)
    unfold av
    rw [← Equiv.sum_comp (hp.toPerm p) (fun z => f (draw d z))]
    rfl
  have hz (z : Fin n → Seed) : av (fun a => g a z) = av f := by
    unfold av
    rw [← Equiv.sum_comp ((flipTwice (draw d z)).toPerm _) f]
    congr 1
    apply sum_congr rfl
    intro a _
    change f (flipSeed a _) = f (flipSeed _ a)
    congr 1
    funext k
    exact Bool.xor_comm _ _
  calc
    _ = av (fun a => av (g a)) := by simp_rw [ha]; rw [av_const]
    _ = av (fun z => av (fun a => g a z)) := by
      unfold av
      rw [← sum_div, ← sum_div, sum_comm, div_right_comm]
    _ = _ := by simp_rw [hz]; rw [av_const]

variable {G : Graph (Fin n)} {r : R → Fin n}
def Hidden (r : R → Fin n) (i : Fin n) : Prop := ¬ ∃ j, r j = i

-- Paths of positive length with no internal role.
inductive Link (G : Graph (Fin n)) (r : R → Fin n) (u : Fin n) : Fin n → Prop
  | edge {v} : u ∈ G v → Link G r u v
  | step {i v} : Link G r u i → Hidden r i → i ∈ G v → Link G r u v

def Fork (G : Graph (Fin n)) (r : R → Fin n) (i j : R) : Prop :=
  ∃ u, Hidden r u ∧ Link G r u (r i) ∧ Link G r u (r j)

def Uses (G : Graph (Fin n)) (r : R → Fin n) (s : Spec) (d : K → Fin n) : Prop :=
  (∀ i j : R, (s i).testBit j.val → Link G r (r j) (r i)) ∧
  (∀ (i : R) (k : K), (s i).testBit (4+k.val) → Hidden r (d k) ∧ Link G r (d k) (r i))

abbrev Chan := R ⊕ K
abbrev Packet := Chan → Bool

structure Layout (r : R → Fin n) where
  c : Fin n → ℕ
  role : ∀ j, Bool ≃ Fin (c (r j))
  hid : ∀ i, Hidden r i → Packet ≃ Fin (c i)

def layout (r : R → Fin n) : Layout r := by
  classical
  let c := fun i => if Hidden r i then Fintype.card Packet else Fintype.card Bool
  refine ⟨c, fun j => (Fintype.equivFin Bool).trans (finCongr ?_),
    fun i hi => (Fintype.equivFin Packet).trans (finCongr ?_)⟩
  · simp [c, Hidden]
  · simp [c,hi]

namespace Layout
variable (L : Layout r)
def read (x : St L.c) (j : R) : Bool := (L.role j).symm (x (r j))
def get (x : St L.c) (i : Fin n) : Packet := by
  classical
  exact if h : Hidden r i then (L.hid i h).symm (x i) else
    fun _ => L.read x (Classical.choose (not_not.mp h : ∃ j, r j = i))

theorem get_hid (x : St L.c) {i} (h : Hidden r i) :
    L.get x i = (L.hid i h).symm (x i) := by simp [get,h]

theorem get_role (hr : Function.Injective r) (x : St L.c) (j : R) :
    L.get x (r j) = fun _ => L.read x j := by
  have h : ¬ Hidden r (r j) := fun e => e ⟨j,rfl⟩
  unfold get
  rw [dite_eq_right h, hr (Classical.choose_spec (not_not.mp h : ∃ k, r k = r j))]

theorem get_congr (x y : St L.c) {i} (h : x i = y i) : L.get x i = L.get y i := by
  unfold get
  split
  · rw [h]
  · rename_i a
    unfold read
    have e := Classical.choose_spec (not_not.mp a : ∃ k, r k = i)
    funext _
    exact congrArg _ (show x (r (Classical.choose (not_not.mp a))) = y _ by rw [e,h])

-- Assemble a full assignment from its two kinds of coordinates.
def pack (b : Bits) (p : Fin n → Packet) : St L.c := by
  classical
  intro i
  by_cases h : Hidden r i
  · exact L.hid i h (p i)
  · have e : ∃ j, r j = i := not_not.mp h
    exact e.choose_spec ▸ (L.role e.choose (b e.choose))

theorem pack_hid (b : Bits) (p : Fin n → Packet) {i} (h : Hidden r i) :
    L.pack b p i = L.hid i h (p i) := by simp [pack,h]
theorem pack_read (hr : Function.Injective r) (b : Bits) (p : Fin n → Packet) :
    L.read (L.pack b p) = b := by
  funext j
  have h : ¬ Hidden r (r j) := fun e => e ⟨j,rfl⟩
  have a (k : R) (e : r k = r j) :
      (e ▸ L.role k (b k) : Fin (L.c (r j))) = L.role j (b j) := by
    obtain rfl := hr e
    rfl
  simp [read,pack,h,a]
end Layout

open scoped Classical
variable (G r)
theorem prev {u i : Fin n} (h : Link G r u i) :
    ∃ j ∈ G i, j = u ∨ (Hidden r j ∧ Link G r u j) := by
  cases h with
  | edge e => exact ⟨u,e,Or.inl rfl⟩
  | step a b e => exact ⟨_,e,Or.inr ⟨b,a⟩⟩

def source (d : K → Fin n) : Chan → Fin n := Sum.elim r d
def payload (b : Bits) (z : Seed) : Packet := Sum.elim b z

variable (L : Layout r) (d : K → Fin n)
-- A channel has a fixed source. Choose any final parent on a witnessing
-- path. The packet keeps channels separate even on shared path segments.
def wire (i : Fin n) (x : St L.c) (c : Chan) : Bool :=
  if h : Link G r (source r d c) i then
    L.get x (prev G r h).choose c else false
def emit (i : Fin n) (x : St L.c) (z : Seed) : Packet := fun c =>
  if i = source r d c then payload (fun _ => false) z c else wire G r L d i x c
def actual (b : Bits) (z : Seed) (c : Chan) :=
  if h : Hidden r (source r d c) then payload b z c else
    b (Classical.choose (not_not.mp h : ∃ j, r j = source r d c))
def world (z : Fin n → Seed) (b : Bits) : St L.c :=
  L.pack b (fun i c => if i = source r d c ∨ Link G r (source r d c) i then
    actual r d b (draw d z) c else false)

variable {G r L d}
theorem wire_congr {i : Fin n} {x y : St L.c} (h : ∀ j ∈ G i, x j = y j) :
    wire G r L d i x = wire G r L d i y := by
  funext c
  unfold wire
  split
  · rename_i e
    rw [L.get_congr x y (h _ (prev G r e).choose_spec.1)]
  · rfl

theorem delivered (hr : Function.Injective r) {z : Fin n → Seed} {b : Bits} (c : Chan)
    {i : Fin n} (e : Link G r (source r d c) i)
    :
    wire G r L d i (world G r L d z b) c = actual r d b (draw d z) c := by
  unfold wire
  rw [dite_eq_left e]
  let j := (prev G r e).choose
  have a : j = source r d c ∨ Hidden r j ∧ Link G r (source r d c) j :=
    (prev G r e).choose_spec.2
  change L.get _ j c = _
  by_cases hj : Hidden r j
  · rw [L.get_hid _ hj, world, L.pack_hid _ _ hj, Equiv.symm_apply_apply]
    exact ite_eq_left (a.imp_right And.right)
  · obtain ⟨k,hk⟩ := not_not.mp hj
    have hj' := a.resolve_right (fun f => hj f.1)
    rw [← hk,L.get_role hr,world,L.pack_read hr]
    have hn : ¬ Hidden r (source r d c) := fun e => e ⟨k,hk.trans hj'⟩
    unfold actual
    rw [dite_eq_right hn]
    exact congrArg b (hr ((hk.trans hj').trans (Classical.choose_spec
      (not_not.mp hn : ∃ l, r l = source r d c)).symm))

theorem world_hid (hr : Function.Injective r) (z : Fin n → Seed) (b : Bits) {i} (hi : Hidden r i) :
    world G r L d z b i = L.hid i hi (emit G r L d i (world G r L d z b) (z i)) := by
  rw [world,L.pack_hid _ _ hi]
  congr 1
  funext c
  unfold emit
  by_cases a : i = source r d c
  · rw [ite_eq_left (Or.inl a),ite_eq_left a]
    rw [actual, dite_eq_left (a ▸ hi : Hidden r (source r d c))]
    cases c with
    | inl j => exact (hi ⟨j,a.symm⟩).elim
    | inr k => exact congrArg (fun j => z j k) a.symm
  rw [ite_eq_right a]
  by_cases e : Link G r (source r d c) i
  · rw [ite_eq_left (Or.inr e)]
    symm
    apply delivered hr c e
  · rw [ite_eq_right (not_or.mpr ⟨a,e⟩)]
    simp [wire,e]

variable (G r L d) (s : Spec)
def localCoin (j : R) (x : St L.c) (b : Bool) : ℝ :=
  (coin (s j) (fun k => wire G r L d (r j) x (.inl k))
    (fun k => wire G r L d (r j) x (.inr k)) b).val

def kernel (i : Fin n) (x : St L.c) (v : Fin (L.c i)) (z : Seed) : ℝ :=
  if h : Hidden r i then
    if v = L.hid i h (emit G r L d i x z) then 1 else 0
  else
    let e : ∃ j, r j = i := not_not.mp h
    localCoin G r L d s e.choose x ((L.role e.choose).symm (e.choose_spec.symm ▸ v))
def table : Table L.c := fun i x v => av (kernel G r L d s i x v)

variable {G r L d s}

theorem kernel_role (hr : Function.Injective r) (j : R) (x : St L.c) (v : Fin (L.c (r j))) (z : Seed) :
    kernel G r L d s (r j) x v z = localCoin G r L d s j x ((L.role j).symm v) := by
  have h : ¬ Hidden r (r j) := fun e => e ⟨j,rfl⟩
  rw [kernel,dite_eq_right h]
  have a (k : R) (e : r k = r j) :
      localCoin G r L d s k x ((L.role k).symm (e.symm ▸ v)) =
      localCoin G r L d s j x ((L.role j).symm v) := by
    obtain rfl := hr e
    rfl
  exact a _ (Classical.choose_spec (not_not.mp h : ∃ k, r k = r j))

theorem kernel_congr {i} {x y : St L.c} (e : ∀ j ∈ G i, x j = y j) :
    kernel G r L d s i x = kernel G r L d s i y := by
  funext v z
  unfold kernel
  split
  · unfold emit; rw [wire_congr (L:=L) (d:=d) e]
  · rename_i h
    let a : ∃ j, r j = i := not_not.mp h
    have h' : ∀ j ∈ G (r a.choose), x j = y j := by rw [a.choose_spec]; exact e
    simp only [localCoin,wire_congr (L:=L) (d:=d) h']

theorem table_ok (hr : Function.Injective r) :
    let q := table G r L d s
    (∀ i x y, (∀ j ∈ G i, x j = y j) → q i x = q i y) ∧
    (∀ i x v, 0 ≤ q i x v) ∧ (∀ i x, ∑ v, q i x v = 1) := by
  refine ⟨fun i x y e => ?_,fun i x v => ?_,fun i x => ?_⟩
  · funext v; unfold table; rw [kernel_congr (L:=L) (s:=s) (d:=d) e]
  · apply div_nonneg _ (Nat.cast_nonneg _)
    apply sum_nonneg
    intro z _
    unfold kernel
    split
    · split <;> norm_num
    · exact (Fr.pos _).le
  · unfold table
    rw [av_sum, ← av_const (I := Seed) 1]
    congr 1
    funext z
    by_cases hi : Hidden r i
    · simp [kernel,hi]
    · obtain ⟨j,rfl⟩ := not_not.mp hi
      simp only [kernel_role hr]
      rw [Equiv.sum_comp (L.role j).symm (localCoin G r L d s j x)]
      exact coin_sum _ _ _

theorem score_eq {m : ℕ} {x x' : Bits} {z z' : Seed}
    (hx : ∀ j : R, m.testBit j.val → x j = x' j)
    (hz : ∀ k : K, m.testBit (4+k.val) → z k = z' k) :
    score m x z = score m x' z' := by
  have aux (i : ℕ) (a b : Bool) (h : m.testBit i → a = b) : bit m i a = bit m i b := by
    cases e : m.testBit i <;> simp [bit,e,h]
  unfold score
  rw [aux 0 _ _ (hx 0),aux 1 _ _ (hx 1),aux 2 _ _ (hx 2),aux 3 _ _ (hx 3),
      aux 4 _ _ (hz 0),aux 5 _ _ (hz 1),aux 6 _ _ (hz 2)]

theorem correct_coin (hr : Function.Injective r) (hs : Uses G r s d)
    (z : Fin n → Seed) (b : Bits) (i : R) (v : Bool) :
    localCoin G r L d s i (world G r L d z b) v = (coin (s i) b (draw d z) v).val := by
  have hx (j : R) (h : (s i).testBit j.val) :
      wire G r L d (r i) (world G r L d z b) (.inl j) = b j := by
    rw [delivered hr _ (hs.1 i j h),actual]
    have hn : ¬ Hidden r (source r d (.inl j)) := fun e => e ⟨j,rfl⟩
    rw [dite_eq_right hn]
    exact congrArg b (hr (Classical.choose_spec (not_not.mp hn : ∃ k, r k = _)))
  have hz (k : K) (h : (s i).testBit (4+k.val)) :
      wire G r L d (r i) (world G r L d z b) (.inr k) = draw d z k := by
    obtain ⟨hk,e⟩ := hs.2 i k h
    rw [delivered hr _ e,actual,dite_eq_left (show Hidden r (source r d (.inr k)) from hk)]
    rfl
  simp only [localCoin,coin,Fr.val,score_eq hx hz]
end

section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n} {L : Layout r}
  {d : K → Fin n} {s : Spec}

def singleWeight (s : Spec) (b : Bits) (u : Bool) (z : Seed) :=
  ∏ j : R, if u = true ∧ j = 0 then (1:ℝ) else (coin (s j) b z (b j)).val

def unitKernel (G : Graph (Fin n)) (r : R → Fin n) (L : Layout r) (d : K → Fin n)
    (s : Spec) (u : Bool) (x : St L.c) (i : Fin n) (a : Seed) :=
  if u = true ∧ i = r 0 then (1:ℝ) else kernel G r L d s i x (x i) a

-- Once the local random bits and role values are fixed, acyclicity
-- forces every nonzero product term to use exactly this assignment.
theorem unique_world (hg : Acyclic G) (hr : Function.Injective r) (z : Fin n → Seed)
    (b : Bits) (u : Bool) (x : St L.c) (h : L.read x = b)
    (hn : (∏ i, unitKernel G r L d s u x i (z i)) ≠ 0) : x = world G r L d z b := by
  obtain ⟨rank,hh⟩ := hg
  funext i
  induction i using (measure rank).wf.induction with
  | h i ih =>
    by_cases hi : Hidden r i
    · have a : unitKernel G r L d s u x i (z i) ≠ 0 :=
        fun e => hn (prod_eq_zero (mem_univ i) e)
      have ni : i ≠ r 0 := fun e => hi ⟨0,e.symm⟩
      have ep : ∀ j ∈ G i, x j = world G r L d z b j := fun j hj => ih j (hh i j hj)
      rw [unitKernel,ite_eq_right (fun h => ni h.2),kernel_congr (L:=L) (d:=d) (s:=s) ep,
          kernel,dite_eq_left hi,← world_hid hr z b hi] at a
      split at a
      · assumption
      · contradiction
    · obtain ⟨j,rfl⟩ := not_not.mp hi
      apply (L.role j).symm.injective
      change L.read x j = L.read (L.pack b _) j
      rw [h,L.pack_read hr]

theorem sum_world (hg : Acyclic G) (hr : Function.Injective r) (hs : Uses G r s d)
    (z : Fin n → Seed) (b : Bits) (u : Bool) :
    (∑ x ∈ univ.filter (fun x => L.read x = b),
      ∏ i, unitKernel G r L d s u x i (z i)) = singleWeight s b u (draw d z) := by
  let w := world G r L d z b
  have hw : L.read w = b := L.pack_read hr _ _
  rw [sum_eq_single_of_mem w (by simp [hw])]
  · rw [← prod_subset (subset_univ (univ.image r)), prod_image hr.injOn]
    · apply prod_congr rfl
      intro j _
      have he : r j = r 0 ↔ j = 0 := hr.eq_iff
      simp only [unitKernel,he,kernel_role hr]
      change (if _ then _ else localCoin _ _ _ _ _ j w (L.read w j)) = _
      rw [hw,correct_coin hr hs]
    · intro i _ hi
      have hh : Hidden r i := by simpa [Hidden] using hi
      have ni : i ≠ r 0 := fun e => hh ⟨0,e.symm⟩
      simp only [unitKernel,ni,and_false,↓reduceIte,kernel,dite_eq_left hh]
      exact ite_eq_left (world_hid hr z b hh)
  · intro x hx hn
    exact Classical.byContradiction fun he =>
      hn (unique_world hg hr z b u x (mem_filter.mp hx).2 he)

def jointU (q : Table L.c) (u : Bool) (x : St L.c) :=
  ∏ i, if u = true ∧ i = r 0 then (1:ℝ) else q i x (x i)

-- Sum out the unbound nodes before averaging the local random bits.
-- The result depends only on the three independently sampled fork bits.
theorem project (hg : Acyclic G) (hr : Function.Injective r) (hs : Uses G r s d)
    (b : Bits) (u : Bool) :
    (∑ x ∈ univ.filter (fun x => L.read x = b),
      jointU (L:=L) (table G r L d s) u x) = av (singleWeight s b u) := by
  have aux (x : St L.c) : jointU (L:=L) (table G r L d s) u x =
      av (fun z : Fin n → Seed => ∏ i, unitKernel G r L d s u x i (z i)) := by
    rw [← av_prod (unitKernel G r L d s u x)]
    apply prod_congr rfl
    intro i _
    unfold unitKernel table
    split_ifs <;> simp [av_const]
  simp_rw [aux]
  rw [av_sum, ← av_draw d (singleWeight s b u)]
  exact congrArg av (funext fun z => sum_world hg hr hs z b u)

def seedIso : (Bool × Bool × Bool) ≃ Seed where
  toFun p := ![p.1,p.2.1,p.2.2]
  invFun z := (z 0,z 1,z 2)
  left_inv _ := rfl
  right_inv z := by apply funext; simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨rfl,rfl,rfl,trivial⟩

theorem mass_eq (s : Spec) (u t y a b : Bool) :
    av (singleWeight s ![t,y,a,b] u) = (mass s u t y a b).val := by
  unfold av
  rw [← Equiv.sum_comp seedIso]
  have e : Fintype.card Seed = 8 := by simp [Seed,K]
  rw [e]
  simp only [Fintype.sum_prod_type,mass,Fr.vtimes,vboth,seedIso]
  have aux (z : Seed) (b : Bits) :
      singleWeight s b u z =
        (let p := fun i : R => coin (s i) b z (b i)
         let q := ((p 1).times (p 2)).times (p 3)
         if u then q else (p 0).times q).val := by
    cases u <;> simp [singleWeight,Fin.prod_univ_four,mul_assoc]
  simp only [aux]
  rw [show (Fr.mk 1 8 (by decide) (by decide)).val = 1 / (↑(8:ℕ) : ℝ) by simp [Fr.val], ← div_eq_mul_one_div]
  rfl

def roles (r : R → Fin n) : Finset (Fin n) := {r 0,r 1,r 2,r 3}

theorem full (hg : Acyclic G) (hr : Function.Injective r) (hs : Uses G r s d)
    (u : Bool) (x : St L.c) :
    marg (jointU (L:=L) (table G r L d s) u) (roles r) x =
      (mass s u (L.read x 0) (L.read x 1) (L.read x 2) (L.read x 3)).val := by
  rw [← mass_eq, ← project (L:=L) hg hr hs]
  have e : ![L.read x 0,L.read x 1,L.read x 2,L.read x 3] = L.read x := by
    apply funext
    simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨rfl,rfl,rfl,rfl,trivial⟩
  rw [e,marg]
  congr 1
  ext y
  simp only [mem_filter,mem_univ,true_and]
  rw [funext_iff]
  have he (i : R) : L.read y i = L.read x i ↔ y (r i) = x (r i) :=
    (L.role i).symm.injective.eq_iff
  simp only [he,Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  simp [roles]

def setBit (L : Layout r) (x : St L.c) (i : R) (b : Bool) : St L.c :=
  Function.update x (r i) (L.role i b)

theorem read_set (hr : Function.Injective r) (x : St L.c) (i : R) (b : Bool) (j : R) :
    L.read (setBit L x i b) j = if j = i then b else L.read x j := by
  by_cases hj : j = i
  · subst j; simp [Layout.read,setBit]
  · simp [Layout.read,setBit,Function.update_of_ne (hr.ne hj),hj]

theorem sum_set (L : Layout r) (q : St L.c → ℝ) (x : St L.c)
    (i : R) (S : Finset (Fin n)) (hi : r i ∉ S) :
    marg q S x = ∑ b, marg q (insert (r i) S) (setBit L x i b) := by
  rw [← sum_marg_insert q hi x, ← Equiv.sum_comp (L.role i)
    (fun v => marg q (insert (r i) S) (Function.update x (r i) v))]
  rfl

theorem sum_rebind (L : Layout r) (x : St L.c) (f : St L.c → ℝ) (i : R)
    (S : Finset (Fin n)) (hi : r i ∉ S) :
    (∑ z ∈ off (insert (r i) S) x, f z) =
      ∑ z ∈ off S x, ∑ b, f (setBit L z i b) := by
  rw [sum_off_insert hi x f]
  apply sum_congr rfl
  intro z _
  exact (Equiv.sum_comp (L.role i) (fun v => f (Function.update z (r i) v))).symm

theorem do_marg (L : Layout r) (q : Table L.c) (x : St L.c) :
    marg (trunc q (r 0) x) {r 1} x =
      marg (jointU (L:=L) q true) {r 0,r 1} x := by
  have h (w : St L.c) : trunc q (r 0) x w =
      if w (r 0) = x (r 0) then jointU (L:=L) q true w else 0 := by
    simp only [trunc,jointU,true_and]
    have aux (i : Fin n) : (if i = r 0 then 1 else q i w (w i)) =
        (if i ∈ (univ \ {r 0} : Finset _) then q i w (w i) else 1) := by simp
    simp_rw [aux]
    rw [prod_ite_mem,univ_inter]
    simp
  unfold marg
  simp_rw [h]
  rw [← sum_filter,filter_filter]
  congr 1
  apply filter_congr
  intro w _
  simp [and_comm]

theorem do_value (hg : Acyclic G) (hr : Function.Injective r) (hs : Uses G r s d)
    (x : St L.c) (ht : L.read x 0 = true) (hy : L.read x 1 = true) :
    marg (trunc (table G r L d s) (r 0) x) {r 1} x = (rhs s).val := by
  rw [do_marg L]
  rw [sum_set L _ x 2 _ (by simp [hr.eq_iff])]
  simp only [rhs,vboth]
  apply sum_congr rfl
  intro a _
  rw [sum_set L _ _ 3 _ (by simp [hr.eq_iff])]
  apply sum_congr rfl
  intro b _
  rw [show insert (r 3) (insert (r 2) {r 0,r 1}) = roles r by
    ext; simp [roles,or_comm,or_assoc],full hg hr hs]
  simp [read_set hr,ht,hy]

-- Compute the eight margins used in the four conditionals from the
-- role table, then reindex both formula sums by binary values.
theorem obs_value (hr : Function.Injective r) (q : St L.c → ℝ)
    (all : ∀ x, marg q (roles r) x =
      (mass s false (L.read x 0) (L.read x 1) (L.read x 2) (L.read x 3)).val)
    (x : St L.c) (ht : L.read x 0 = true) (hy : L.read x 1 = true) :
    (F.map r).eval q x = (lhs s).val := by
  have e203 (w : St L.c) : marg q {r 2,r 0,r 3} w = ∑ v1, (mass s false (L.read w 0) v1 (L.read w 2) (L.read w 3)).val := by
    rw [sum_set L _ _ 1 _ (by simp [hr.eq_iff])]
    apply sum_congr rfl; intro v1 _
    rw [show {r 1,r 2,r 0,r 3} = roles r by ext; simp [roles,or_left_comm],all]
    simp [read_set hr]
  have e03 (w : St L.c) : marg q {r 0,r 3} w = ∑ v2, ∑ v1, (mass s false (L.read w 0) v1 v2 (L.read w 3)).val := by
    rw [sum_set L _ _ 2 _ (by simp [hr.eq_iff])]
    apply sum_congr rfl; intro v2 _
    rw [sum_set L _ _ 1 _ (by simp [hr.eq_iff])]
    apply sum_congr rfl; intro v1 _
    rw [show {r 1,r 2,r 0,r 3} = roles r by ext; simp [roles,or_left_comm],all]
    simp [read_set hr]
  have e3 (w : St L.c) : marg q {r 3} w = ∑ v0, ∑ v2, ∑ v1, (mass s false v0 v1 v2 (L.read w 3)).val := by
    rw [sum_set L _ _ 0 _ (by simp [hr.eq_iff])]
    apply sum_congr rfl; intro v0 _
    rw [sum_set L _ _ 2 _ (by simp [hr.eq_iff])]
    apply sum_congr rfl; intro v2 _
    rw [sum_set L _ _ 1 _ (by simp [hr.eq_iff])]
    apply sum_congr rfl; intro v1 _
    rw [show {r 1,r 2,r 0,r 3} = roles r by ext; simp [roles,or_left_comm],all]
    simp [read_set hr]
  have e (w : St L.c) : marg q ∅ w = ∑ v3, ∑ v0, ∑ v2, ∑ v1, (mass s false v0 v1 v2 v3).val := by
    rw [sum_set L _ _ 3 _ (by simp)]
    apply sum_congr rfl; intro v3 _
    rw [sum_set L _ _ 0 _ (by simp [hr.eq_iff])]
    apply sum_congr rfl; intro v0 _
    rw [sum_set L _ _ 2 _ (by simp [hr.eq_iff])]
    apply sum_congr rfl; intro v2 _
    rw [sum_set L _ _ 1 _ (by simp [hr.eq_iff])]
    apply sum_congr rfl; intro v1 _
    rw [show insert (r 3) (∅ : Finset _) = {r 3} by simp]
    rw [show {r 1,r 2,r 0,r 3} = roles r by ext; simp [roles,or_left_comm],all]
    simp [read_set hr]
  have e123 (w : St L.c) : marg q {r 1,r 2,r 3} w = ∑ v0, (mass s false v0 (L.read w 1) (L.read w 2) (L.read w 3)).val := by
    rw [sum_set L _ _ 0 _ (by simp [hr.eq_iff])]
    apply sum_congr rfl; intro v0 _
    rw [show {r 0,r 1,r 2,r 3} = roles r by ext; simp [roles],all]
    simp [read_set hr]
  have e12 (w : St L.c) : marg q {r 1,r 2} w = ∑ v0, ∑ v3, (mass s false v0 (L.read w 1) (L.read w 2) v3).val := by
    rw [sum_set L _ _ 0 _ (by simp [hr.eq_iff])]
    apply sum_congr rfl; intro v0 _
    rw [sum_set L _ _ 3 _ (by simp [hr.eq_iff])]
    apply sum_congr rfl; intro v3 _
    rw [show {r 3,r 0,r 1,r 2} = roles r by ext; simp [roles,or_comm,or_assoc],all]
    simp [read_set hr]
  have e2 (w : St L.c) : marg q {r 2} w = ∑ v1, ∑ v0, ∑ v3, (mass s false v0 v1 (L.read w 2) v3).val := by
    rw [sum_set L _ _ 1 _ (by simp [hr.eq_iff])]
    apply sum_congr rfl; intro v1 _
    rw [sum_set L _ _ 0 _ (by simp [hr.eq_iff])]
    apply sum_congr rfl; intro v0 _
    rw [sum_set L _ _ 3 _ (by simp [hr.eq_iff])]
    apply sum_congr rfl; intro v3 _
    rw [show {r 3,r 0,r 1,r 2} = roles r by ext; simp [roles,or_comm,or_assoc],all]
    simp [read_set hr]
  have one (i : R) (w : St L.c) (f : St L.c → ℝ) :
      (∑ z ∈ off {r i} w, f z) = ∑ b, f (setBit L w i b) := by
    simpa [off_empty] using sum_rebind L w f i ∅ (notMem_empty _)
  simp only [F,Formula.map,image_insert,image_singleton,image_empty,Formula.eval_sum,
    Formula.eval_mul,Formula.eval_prob,Formula.eval_div,← off.eq_def]
  rw [sum_rebind L _ _ 2 _ (by simp [hr.eq_iff]), one 3]
  simp only [one 1,cond,singleton_union,union_empty]
  simp only [show ({r 0,r 1,r 2,r 3} : Finset _) = roles r from rfl,
    all,e203,e03,e3,e,e123,e12,e2,lhs,vboth,Fr.vtimes,Fr.vratio]
  simp [read_set hr,ht,hy]

theorem exclude (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (s : Spec) (d : K → Fin n) (hs : Uses G r s d) (bad : differs s = true) : False := by
  let L := layout r
  let q := table G r L d s
  have all (w : St L.c) : marg (obs q) (roles r) w =
      (mass s false (L.read w 0) (L.read w 1) (L.read w 2) (L.read w 3)).val := by
    have a : obs q = jointU (L:=L) q false := by funext x; simp [obs,jointU]
    rw [a]
    exact full (L:=L) hg hr hs false w
  obtain ⟨hl,hn,hm⟩ := table_ok (G:=G) (L:=L) (s:=s) (d:=d) hr
  have hp (D : Finset (Fin n)) (hd : D ⊆ roles r) (w : St L.c) : 0 < marg (obs q) D w := by
    have p : 0 < marg (obs q) (roles r) w := by rw [all]; exact Fr.pos _
    refine p.trans_le (sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => prod_nonneg fun i _ => hn i y _))
    intro y hy
    simp only [mem_filter,mem_univ,true_and] at hy ⊢
    exact fun i hi => hy i (hd hi)
  have hf : Only (roles r) (F.map r) := by
    simp [Only,F,Formula.map,roles,subset_iff]
  let w := L.pack (fun _ => true) (fun _ _ => false)
  have hw : L.read w = fun _ => true := L.pack_read hr _ _
  have ht : L.read w 0 = true := congrFun hw 0
  have hy : L.read w 1 = true := congrFun hw 1
  have he := extendValid q hl hn hm hp _ hf _ _ hv w
  have he' := (obs_value (L:=L) hr (obs q) all w ht hy).symm.trans
    (he.trans (do_value (L:=L) hg hr hs w ht hy))
  simp [differs,Fr.check he'] at bad
end

section
set_option maxHeartbeats 2000000

variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}
  {u : Bool} {z : List R} {a : R → ℕ}

def cutG (G : Graph (Fin n)) (r : R → Fin n) (u : Bool) :=
  if u then under G {r 0} else G

def Arc (G : Graph (Fin n)) (r : R → Fin n) (i j : R) := Link G r (r i) (r j)

-- Nonzero colors describe an ancestral superset. At conditioned roles
-- the color is the side assigned to their parents.
def Closed (G : Graph (Fin n)) (r : R → Fin n) (u : Bool) (z : List R) (a : R → ℕ) :=
  ∀ i j : R, a j ≠ 0 → ¬ (u = true ∧ i = 0) →
    Arc G r i j → a i ≠ 0 ∧ (i ∈ z ∨ a i = a j)
def Coherent (G : Graph (Fin n)) (r : R → Fin n) (a : R → ℕ) :=
  ∀ i j : R, a i ≠ 0 → a j ≠ 0 → Fork G r i j → a i = a j

def Traces (G : Graph (Fin n)) (r : R → Fin n) (a : R → ℕ) (v : Fin n) (i : R) :=
  a i ≠ 0 ∧ (v = r i ∨ (Hidden r v ∧ Link G r v (r i)))

theorem prepend {x y w : Fin n} (e : x ∈ G y) (hy : Hidden r y)
    (p : Link G r y w) : Link G r x w := by
  induction p with
  | edge h => exact .step (.edge e) hy h
  | step _ h e ih => exact .step ih h e

theorem traceUp (hc : Closed G r u z a) {x y : Fin n} {j : R}
    (hx : x ∈ cutG G r u y) (hy : Traces G r a y j) :
    ∃ i, Traces G r a x i ∧ (x ∉ roleSet r z → a i = a j) := by
  have hm : x ∈ G y ∧ (u = true → x ≠ r 0) := by
    cases u <;> simpa [cutG,under] using hx
  have p : Link G r x (r j) := by
    rcases hy.2 with e|⟨h,p⟩
    · exact .edge (e ▸ hm.1)
    · exact prepend hm.1 h p
  by_cases hh : Hidden r x
  · exact ⟨j,⟨hy.1,Or.inr ⟨hh,p⟩⟩,fun _ => rfl⟩
  obtain ⟨i,rfl⟩ := not_not.mp hh
  have h := hc i j hy.1 (fun e => hm.2 e.1 (congrArg r e.2)) p
  refine ⟨i,⟨h.1,Or.inl rfl⟩,fun he => h.2.resolve_left ?_⟩
  exact fun hi => he (by simp [roleSet]; exact ⟨i,hi,rfl⟩)

theorem iter_closed {α : Type} (f : Finset α → Finset α) (p : α → Prop)
    (hf : ∀ S, (∀ x ∈ S, p x) → ∀ x ∈ f S, p x) {S : Finset α}
    (h : ∀ x ∈ S, p x) (k : ℕ) : ∀ x ∈ f^[k] S, p x := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact hf _ ih

theorem traceAnc (hc : Closed G r u z a) {S : Finset (Fin n)}
    (h : ∀ x ∈ S, ∃ j, Traces G r a x j) :
    ∀ x ∈ ancestors (cutG G r u) S, ∃ j, Traces G r a x j := by
  apply iter_closed _ _ _ h
  intro s hs x hx
  rcases mem_union.mp hx with e|e
  · exact hs x e
  simp only [mem_filter,mem_univ,true_and] at e
  obtain ⟨y,hy,he⟩ := e
  obtain ⟨j,hj⟩ := hs y hy
  obtain ⟨i,hi,_⟩ := traceUp hc he hj
  exact ⟨i,hi⟩

theorem sameColor (hr : Function.Injective r) (hk : Coherent G r a)
    {x : Fin n} {i j : R} (h : Traces G r a x i) (k : Traces G r a x j) :
    a i = a j := by
  rcases h.2 with hi|⟨h1,h2⟩ <;> rcases k.2 with hj|⟨k1,k2⟩
  · exact congrArg a (hr (hi.symm.trans hj))
  · exact (k1 ⟨i,hi.symm⟩).elim
  · exact (h1 ⟨j,hj.symm⟩).elim
  · exact hk i j h.1 k.1 ⟨x,h1,h2,k2⟩

theorem colorEdge (hr : Function.Injective r) (hc : Closed G r u z a)
    (hk : Coherent G r a) {x y : Fin n} {i j : R}
    (hx : Traces G r a x i) (hy : Traces G r a y j) (e : x ∈ cutG G r u y)
    (hn : x ∉ roleSet r z) : a i = a j := by
  obtain ⟨k,hk',he⟩ := traceUp hc e hy
  exact (sameColor hr hk hx hk').trans (he hn)

-- Propagate the color invariant through the two iterations defining
-- DSepDir. For a moral edge between co-parents, use the common child's
-- trace to show that the two parents receive the same color.
theorem dirCut (hr : Function.Injective r) (hc : Closed G r u z a)
    (hk : Coherent G r a) {i j : R} (hi : a i ≠ 0) (hj : a j ≠ 0) (hn : a i ≠ a j)
    (hz : ∀ k ∈ z, a k ≠ 0) :
    DSepDir (cutG G r u) {r i} {r j} (roleSet r z) := by
  let Z := roleSet r z
  let A := ancestors (cutG G r u) ({r i} ∪ {r j} ∪ Z)
  have ha : ∀ x ∈ A, ∃ k, Traces G r a x k := by
    apply traceAnc hc
    intro x h
    simp only [mem_union,mem_singleton,Z,roleSet,List.mem_toFinset,List.mem_map] at h
    rcases h with (rfl|rfl)|⟨k,hk',rfl⟩
    · exact ⟨i,hi,Or.inl rfl⟩
    · exact ⟨j,hj,Or.inl rfl⟩
    · exact ⟨k,hz k hk',Or.inl rfl⟩
  let P := fun x => x ∉ Z ∧ ∃ k, Traces G r a x k ∧ a i = a k
  have start : ∀ x ∈ ({r i} : Finset _) \ Z, P x := by
    intro x h
    obtain ⟨e,hz'⟩ := mem_sdiff.mp h
    obtain rfl := mem_singleton.mp e
    exact ⟨hz',i,⟨hi,Or.inl rfl⟩,rfl⟩
  have step : ∀ S, (∀ x ∈ S, P x) →
      ∀ y ∈ addNeighbours (cutG G r u) A Z S, P y := by
    intro S hS y h
    rcases mem_union.mp h with h|h
    · exact hS y h
    simp only [mem_filter,mem_univ,true_and] at h
    obtain ⟨ny,x,hx,_,hy,e⟩ := h
    obtain ⟨nx,k,tx,ek⟩ := hS x hx
    obtain ⟨l,ty⟩ := ha y hy
    refine ⟨ny,l,ty,ek.trans ?_⟩
    rcases e with e|e|⟨w,hw,ex,ey⟩
    · exact (colorEdge hr hc hk ty tx e ny).symm
    · exact colorEdge hr hc hk tx ty e nx
    · obtain ⟨m,tw⟩ := ha w hw
      exact (colorEdge hr hc hk tx tw ex nx).trans (colorEdge hr hc hk ty tw ey ny).symm
  apply disjoint_left.mpr
  intro x hx hx'
  obtain ⟨_,k,tx,he⟩ := iter_closed _ P step start _ x hx
  have tj : Traces G r a x j := ⟨hj,Or.inl (mem_singleton.mp (mem_sdiff.mp hx').1)⟩
  exact hn (he.trans (sameColor hr hk tx tj))

theorem sepCut (hr : Function.Injective r) (i j : R) (z : List R) (u : Bool) (a : R → ℕ)
    (hi : a i ≠ 0) (hj : a j ≠ 0) (hn : a i ≠ a j) (hz : ∀ k ∈ z, a k ≠ 0)
    (hc : Closed G r u z a) (hk : Coherent G r a) :
    DSep (cutG G r u) {r i} {r j} (roleSet r z) :=
  ⟨dirCut hr hc hk hi hj hn hz,dirCut hr hc hk hj hi (Ne.symm hn) hz⟩

theorem noAnc (hr : Function.Injective r) (j : R) (a : R → ℕ)
    (hi : a 0 = 0) (hj : a j ≠ 0) (hc : Closed G r false [] a) :
    r 0 ∉ ancestors G {r j} := by
  intro h
  have e : r 0 ∈ ancestors (cutG G r false) {r j} := h
  obtain ⟨k,hk,tk⟩ := traceAnc hc (S:={r j})
    (fun x hx => ⟨j,hj,Or.inl (mem_singleton.mp hx)⟩) _ e
  rcases tk with tk|tk
  · exact hk ((congrArg a (hr tk)).symm.trans hi)
  · exact tk.1 ⟨0,rfl⟩
end

section
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

theorem fr {i j : R} (h : ¬ Fork G r i j) : ¬ Fork G r j i := by
  rintro ⟨p,hp,x,y⟩
  exact h ⟨p,hp,y,x⟩

-- Sufficient cuts, with colors listed in treatment, outcome, A, B order.

theorem cut0_0112 (hr : Function.Injective r)
   (hABh : ¬ Fork G r 2 3) (hBA : ¬ Arc G r 3 2) (hBY : ¬ Arc G r 3 1) (hTA : ¬ Arc G r 0 2) (hTB : ¬ Arc G r 0 3)
    (hTY : ¬ Arc G r 0 1) (hYB : ¬ Arc G r 1 3) (hYBh : ¬ Fork G r 1 3) :
    DSep G {r 1} {r 3} (roleSet r [2]) := by
  apply sepCut (G:=G) hr 1 3 [2] false ![0,1,1,2]
    (by decide) (by decide) (by decide) (by decide)
  · simp [Closed,Fin.forall_fin_succ,hBA,hBY,hTA,hTB,hTY,hYB]
  · simp [Coherent,Fin.forall_fin_succ,hABh,hYBh,fr hABh,fr hYBh]

theorem cut0_1112 (hr : Function.Injective r)
   (hABh : ¬ Fork G r 2 3) (hBA : ¬ Arc G r 3 2) (hBT : ¬ Arc G r 3 0) (hBY : ¬ Arc G r 3 1) (hTB : ¬ Arc G r 0 3)
    (hTBh : ¬ Fork G r 0 3) (hYB : ¬ Arc G r 1 3) (hYBh : ¬ Fork G r 1 3) :
    DSep G {r 1} {r 3} (roleSet r [2]) := by
  apply sepCut (G:=G) hr 1 3 [2] false ![1,1,1,2]
    (by decide) (by decide) (by decide) (by decide)
  · simp [Closed,Fin.forall_fin_succ,hBA,hBT,hBY,hTB,hYB]
  · simp [Coherent,Fin.forall_fin_succ,hABh,hTBh,hYBh,fr hABh,fr hTBh,fr hYBh]

theorem cut0_1122 (hr : Function.Injective r)
   (hBT : ¬ Arc G r 3 0) (hBY : ¬ Arc G r 3 1) (hTA : ¬ Arc G r 0 2) (hTAh : ¬ Fork G r 0 2) (hTB : ¬ Arc G r 0 3)
    (hTBh : ¬ Fork G r 0 3) (hYA : ¬ Arc G r 1 2) (hYAh : ¬ Fork G r 1 2) (hYB : ¬ Arc G r 1 3)
    (hYBh : ¬ Fork G r 1 3) :
    DSep G {r 1} {r 3} (roleSet r [2]) := by
  apply sepCut (G:=G) hr 1 3 [2] false ![1,1,2,2]
    (by decide) (by decide) (by decide) (by decide)
  · simp [Closed,Fin.forall_fin_succ,hBT,hBY,hTA,hTB,hYA,hYB]
  · simp [Coherent,Fin.forall_fin_succ,hTAh,hTBh,hYAh,hYBh,fr hTAh,fr hTBh,fr hYAh,fr hYBh]

theorem cut0_2112 (hr : Function.Injective r)
   (hABh : ¬ Fork G r 2 3) (hBA : ¬ Arc G r 3 2) (hBY : ¬ Arc G r 3 1) (hTA : ¬ Arc G r 0 2) (hTAh : ¬ Fork G r 0 2)
    (hTY : ¬ Arc G r 0 1) (hTYh : ¬ Fork G r 0 1) (hYB : ¬ Arc G r 1 3) (hYBh : ¬ Fork G r 1 3)
    (hYT : ¬ Arc G r 1 0) :
    DSep G {r 1} {r 3} (roleSet r [2]) := by
  apply sepCut (G:=G) hr 1 3 [2] false ![2,1,1,2]
    (by decide) (by decide) (by decide) (by decide)
  · simp [Closed,Fin.forall_fin_succ,hBA,hBY,hTA,hTY,hYB,hYT]
  · simp [Coherent,Fin.forall_fin_succ,hABh,hTAh,hTYh,hYBh,fr hABh,fr hTAh,fr hTYh,fr hYBh]

theorem cut0_2122 (hr : Function.Injective r)
   (hBY : ¬ Arc G r 3 1) (hTY : ¬ Arc G r 0 1) (hTYh : ¬ Fork G r 0 1) (hYA : ¬ Arc G r 1 2) (hYAh : ¬ Fork G r 1 2)
    (hYB : ¬ Arc G r 1 3) (hYBh : ¬ Fork G r 1 3) (hYT : ¬ Arc G r 1 0) :
    DSep G {r 1} {r 3} (roleSet r [2]) := by
  apply sepCut (G:=G) hr 1 3 [2] false ![2,1,2,2]
    (by decide) (by decide) (by decide) (by decide)
  · simp [Closed,Fin.forall_fin_succ,hBY,hTY,hYA,hYB,hYT]
  · simp [Coherent,Fin.forall_fin_succ,hTYh,hYAh,hYBh,fr hTYh,fr hYAh,fr hYBh]

theorem cut1_0001 (hr : Function.Injective r)
    (hAB : ¬ Arc G r 2 3) (hTB : ¬ Arc G r 0 3) (hYB : ¬ Arc G r 1 3) :
    r 0 ∉ ancestors G {r 3} := by
  apply noAnc (G:=G) hr 3 ![0,0,0,1] (by decide) (by decide)
  simp [Closed,Fin.forall_fin_succ,hAB,hTB,hYB]

theorem cut1_0011 (hr : Function.Injective r)
    (hTA : ¬ Arc G r 0 2) (hTB : ¬ Arc G r 0 3) (hYA : ¬ Arc G r 1 2) (hYB : ¬ Arc G r 1 3) :
    r 0 ∉ ancestors G {r 3} := by
  apply noAnc (G:=G) hr 3 ![0,0,1,1] (by decide) (by decide)
  simp [Closed,Fin.forall_fin_succ,hTA,hTB,hYA,hYB]

theorem cut2_1201 (hr : Function.Injective r)
   (hAB : ¬ Arc G r 2 3) (hAT : ¬ Arc G r 2 0) (hAY : ¬ Arc G r 2 1) (hTYh : ¬ Fork G r 0 1) (hYB : ¬ Arc G r 1 3)
    (hYBh : ¬ Fork G r 1 3) (hYT : ¬ Arc G r 1 0) :
    DSep (under G {r 0}) {r 0} {r 1} (roleSet r [3]) := by
  apply sepCut (G:=G) hr 0 1 [3] true ![1,2,0,1]
    (by decide) (by decide) (by decide) (by decide)
  · simp [Closed,Fin.forall_fin_succ,hAB,hAT,hAY,hYB,hYT]
  · simp [Coherent,Fin.forall_fin_succ,hTYh,hYBh,fr hTYh,fr hYBh]

theorem cut2_1211 (hr : Function.Injective r)
   (hAY : ¬ Arc G r 2 1) (hTYh : ¬ Fork G r 0 1) (hYA : ¬ Arc G r 1 2) (hYAh : ¬ Fork G r 1 2) (hYB : ¬ Arc G r 1 3)
    (hYBh : ¬ Fork G r 1 3) (hYT : ¬ Arc G r 1 0) :
    DSep (under G {r 0}) {r 0} {r 1} (roleSet r [3]) := by
  apply sepCut (G:=G) hr 0 1 [3] true ![1,2,1,1]
    (by decide) (by decide) (by decide) (by decide)
  · simp [Closed,Fin.forall_fin_succ,hAY,hYA,hYB,hYT]
  · simp [Coherent,Fin.forall_fin_succ,hTYh,hYAh,hYBh,fr hTYh,fr hYAh,fr hYBh]

theorem cut2_1221 (hr : Function.Injective r)
   (hAB : ¬ Arc G r 2 3) (hABh : ¬ Fork G r 2 3) (hAT : ¬ Arc G r 2 0) (hTAh : ¬ Fork G r 0 2)
    (hTYh : ¬ Fork G r 0 1) (hYB : ¬ Arc G r 1 3) (hYBh : ¬ Fork G r 1 3) (hYT : ¬ Arc G r 1 0) :
    DSep (under G {r 0}) {r 0} {r 1} (roleSet r [3]) := by
  apply sepCut (G:=G) hr 0 1 [3] true ![1,2,2,1]
    (by decide) (by decide) (by decide) (by decide)
  · simp [Closed,Fin.forall_fin_succ,hAB,hAT,hYB,hYT]
  · simp [Coherent,Fin.forall_fin_succ,hABh,hTAh,hTYh,hYBh,fr hABh,fr hTAh,fr hTYh,fr hYBh]

theorem cut2_1222 (hr : Function.Injective r)
   (hAT : ¬ Arc G r 2 0) (hTAh : ¬ Fork G r 0 2) (hTBh : ¬ Fork G r 0 3) (hTYh : ¬ Fork G r 0 1)
    (hYT : ¬ Arc G r 1 0) :
    DSep (under G {r 0}) {r 0} {r 1} (roleSet r [3]) := by
  apply sepCut (G:=G) hr 0 1 [3] true ![1,2,2,2]
    (by decide) (by decide) (by decide) (by decide)
  · simp [Closed,Fin.forall_fin_succ,hAT,hYT]
  · simp [Coherent,Fin.forall_fin_succ,hTAh,hTBh,hTYh,fr hTAh,fr hTBh,fr hTYh]

theorem cut3_1200 (hr : Function.Injective r)
   (hAT : ¬ Arc G r 2 0) (hAY : ¬ Arc G r 2 1) (hBT : ¬ Arc G r 3 0) (hBY : ¬ Arc G r 3 1) (hTYh : ¬ Fork G r 0 1)
    (hYT : ¬ Arc G r 1 0) :
    DSep (under G {r 0}) {r 0} {r 1} (roleSet r []) := by
  apply sepCut (G:=G) hr 0 1 [] true ![1,2,0,0]
    (by decide) (by decide) (by decide) (by decide)
  · simp [Closed,Fin.forall_fin_succ,hAT,hAY,hBT,hBY,hYT]
  · simp [Coherent,Fin.forall_fin_succ,hTYh,fr hTYh]

theorem cut3_1202 (hr : Function.Injective r)
   (hAB : ¬ Arc G r 2 3) (hAT : ¬ Arc G r 2 0) (hAY : ¬ Arc G r 2 1) (hBT : ¬ Arc G r 3 0) (hTBh : ¬ Fork G r 0 3)
    (hTYh : ¬ Fork G r 0 1) (hYT : ¬ Arc G r 1 0) :
    DSep (under G {r 0}) {r 0} {r 1} (roleSet r []) := by
  apply sepCut (G:=G) hr 0 1 [] true ![1,2,0,2]
    (by decide) (by decide) (by decide) (by decide)
  · simp [Closed,Fin.forall_fin_succ,hAB,hAT,hAY,hBT,hYT]
  · simp [Coherent,Fin.forall_fin_succ,hTBh,hTYh,fr hTBh,fr hTYh]

theorem cut3_1210 (hr : Function.Injective r)
   (hAY : ¬ Arc G r 2 1) (hBA : ¬ Arc G r 3 2) (hBT : ¬ Arc G r 3 0) (hBY : ¬ Arc G r 3 1) (hTYh : ¬ Fork G r 0 1)
    (hYA : ¬ Arc G r 1 2) (hYAh : ¬ Fork G r 1 2) (hYT : ¬ Arc G r 1 0) :
    DSep (under G {r 0}) {r 0} {r 1} (roleSet r []) := by
  apply sepCut (G:=G) hr 0 1 [] true ![1,2,1,0]
    (by decide) (by decide) (by decide) (by decide)
  · simp [Closed,Fin.forall_fin_succ,hAY,hBA,hBT,hBY,hYA,hYT]
  · simp [Coherent,Fin.forall_fin_succ,hTYh,hYAh,fr hTYh,fr hYAh]

theorem cut3_1211 (hr : Function.Injective r)
   (hAY : ¬ Arc G r 2 1) (hBY : ¬ Arc G r 3 1) (hTYh : ¬ Fork G r 0 1) (hYA : ¬ Arc G r 1 2) (hYAh : ¬ Fork G r 1 2)
    (hYB : ¬ Arc G r 1 3) (hYBh : ¬ Fork G r 1 3) (hYT : ¬ Arc G r 1 0) :
    DSep (under G {r 0}) {r 0} {r 1} (roleSet r []) := by
  apply sepCut (G:=G) hr 0 1 [] true ![1,2,1,1]
    (by decide) (by decide) (by decide) (by decide)
  · simp [Closed,Fin.forall_fin_succ,hAY,hBY,hYA,hYB,hYT]
  · simp [Coherent,Fin.forall_fin_succ,hTYh,hYAh,hYBh,fr hTYh,fr hYAh,fr hYBh]

theorem cut3_1212 (hr : Function.Injective r)
   (hAB : ¬ Arc G r 2 3) (hABh : ¬ Fork G r 2 3) (hAY : ¬ Arc G r 2 1) (hBA : ¬ Arc G r 3 2) (hBT : ¬ Arc G r 3 0)
    (hTBh : ¬ Fork G r 0 3) (hTYh : ¬ Fork G r 0 1) (hYA : ¬ Arc G r 1 2) (hYAh : ¬ Fork G r 1 2)
    (hYT : ¬ Arc G r 1 0) :
    DSep (under G {r 0}) {r 0} {r 1} (roleSet r []) := by
  apply sepCut (G:=G) hr 0 1 [] true ![1,2,1,2]
    (by decide) (by decide) (by decide) (by decide)
  · simp [Closed,Fin.forall_fin_succ,hAB,hAY,hBA,hBT,hYA,hYT]
  · simp [Coherent,Fin.forall_fin_succ,hABh,hTBh,hTYh,hYAh,fr hABh,fr hTBh,fr hTYh,fr hYAh]

theorem cut3_1221 (hr : Function.Injective r)
   (hAB : ¬ Arc G r 2 3) (hABh : ¬ Fork G r 2 3) (hAT : ¬ Arc G r 2 0) (hBA : ¬ Arc G r 3 2) (hBY : ¬ Arc G r 3 1)
    (hTAh : ¬ Fork G r 0 2) (hTYh : ¬ Fork G r 0 1) (hYB : ¬ Arc G r 1 3) (hYBh : ¬ Fork G r 1 3)
    (hYT : ¬ Arc G r 1 0) :
    DSep (under G {r 0}) {r 0} {r 1} (roleSet r []) := by
  apply sepCut (G:=G) hr 0 1 [] true ![1,2,2,1]
    (by decide) (by decide) (by decide) (by decide)
  · simp [Closed,Fin.forall_fin_succ,hAB,hAT,hBA,hBY,hYB,hYT]
  · simp [Coherent,Fin.forall_fin_succ,hABh,hTAh,hTYh,hYBh,fr hABh,fr hTAh,fr hTYh,fr hYBh]

theorem cut3_1222 (hr : Function.Injective r)
   (hAT : ¬ Arc G r 2 0) (hBT : ¬ Arc G r 3 0) (hTAh : ¬ Fork G r 0 2) (hTBh : ¬ Fork G r 0 3)
    (hTYh : ¬ Fork G r 0 1) (hYT : ¬ Arc G r 1 0) :
    DSep (under G {r 0}) {r 0} {r 1} (roleSet r []) := by
  apply sepCut (G:=G) hr 0 1 [] true ![1,2,2,2]
    (by decide) (by decide) (by decide) (by decide)
  · simp [Closed,Fin.forall_fin_succ,hAT,hBT,hYT]
  · simp [Coherent,Fin.forall_fin_succ,hTAh,hTBh,hTYh,fr hTAh,fr hTBh,fr hTYh]

theorem cut4_2112 (hr : Function.Injective r)
   (hAB : ¬ Arc G r 2 3) (hABh : ¬ Fork G r 2 3) (hAT : ¬ Arc G r 2 0) (hBA : ¬ Arc G r 3 2) (hBY : ¬ Arc G r 3 1)
    (hTAh : ¬ Fork G r 0 2) (hTYh : ¬ Fork G r 0 1) (hYB : ¬ Arc G r 1 3) (hYBh : ¬ Fork G r 1 3)
    (hYT : ¬ Arc G r 1 0) :
    DSep G {r 1} {r 3} (roleSet r [0]) := by
  apply sepCut (G:=G) hr 1 3 [0] false ![2,1,1,2]
    (by decide) (by decide) (by decide) (by decide)
  · simp [Closed,Fin.forall_fin_succ,hAB,hAT,hBA,hBY,hYB,hYT]
  · simp [Coherent,Fin.forall_fin_succ,hABh,hTAh,hTYh,hYBh,fr hABh,fr hTAh,fr hTYh,fr hYBh]

theorem cut4_2122 (hr : Function.Injective r)
   (hAY : ¬ Arc G r 2 1) (hBY : ¬ Arc G r 3 1) (hTYh : ¬ Fork G r 0 1) (hYA : ¬ Arc G r 1 2) (hYAh : ¬ Fork G r 1 2)
    (hYB : ¬ Arc G r 1 3) (hYBh : ¬ Fork G r 1 3) (hYT : ¬ Arc G r 1 0) :
    DSep G {r 1} {r 3} (roleSet r [0]) := by
  apply sepCut (G:=G) hr 1 3 [0] false ![2,1,2,2]
    (by decide) (by decide) (by decide) (by decide)
  · simp [Closed,Fin.forall_fin_succ,hAY,hBY,hYA,hYB,hYT]
  · simp [Coherent,Fin.forall_fin_succ,hTYh,hYAh,hYBh,fr hTYh,fr hYAh,fr hYBh]

theorem cut5_1112 (hr : Function.Injective r)
   (hABh : ¬ Fork G r 2 3) (hBA : ¬ Arc G r 3 2) (hBT : ¬ Arc G r 3 0) (hBY : ¬ Arc G r 3 1) (hTB : ¬ Arc G r 0 3)
    (hTBh : ¬ Fork G r 0 3) (hYBh : ¬ Fork G r 1 3) :
    DSep G {r 0} {r 3} (roleSet r [2, 1]) := by
  apply sepCut (G:=G) hr 0 3 [2, 1] false ![1,1,1,2]
    (by decide) (by decide) (by decide) (by decide)
  · simp [Closed,Fin.forall_fin_succ,hBA,hBT,hBY,hTB]
  · simp [Coherent,Fin.forall_fin_succ,hABh,hTBh,hYBh,fr hABh,fr hTBh,fr hYBh]

theorem cut5_1122 (hr : Function.Injective r)
   (hBT : ¬ Arc G r 3 0) (hBY : ¬ Arc G r 3 1) (hTA : ¬ Arc G r 0 2) (hTAh : ¬ Fork G r 0 2) (hTB : ¬ Arc G r 0 3)
    (hTBh : ¬ Fork G r 0 3) (hYAh : ¬ Fork G r 1 2) (hYBh : ¬ Fork G r 1 3) :
    DSep G {r 0} {r 3} (roleSet r [2, 1]) := by
  apply sepCut (G:=G) hr 0 3 [2, 1] false ![1,1,2,2]
    (by decide) (by decide) (by decide) (by decide)
  · simp [Closed,Fin.forall_fin_succ,hBT,hBY,hTA,hTB]
  · simp [Coherent,Fin.forall_fin_succ,hTAh,hTBh,hYAh,hYBh,fr hTAh,fr hTBh,fr hYAh,fr hYBh]

theorem cut5_1212 (hr : Function.Injective r)
   (hABh : ¬ Fork G r 2 3) (hBA : ¬ Arc G r 3 2) (hBT : ¬ Arc G r 3 0) (hTB : ¬ Arc G r 0 3) (hTBh : ¬ Fork G r 0 3)
    (hTY : ¬ Arc G r 0 1) (hTYh : ¬ Fork G r 0 1) (hYAh : ¬ Fork G r 1 2) :
    DSep G {r 0} {r 3} (roleSet r [2, 1]) := by
  apply sepCut (G:=G) hr 0 3 [2, 1] false ![1,2,1,2]
    (by decide) (by decide) (by decide) (by decide)
  · simp [Closed,Fin.forall_fin_succ,hBA,hBT,hTB,hTY]
  · simp [Coherent,Fin.forall_fin_succ,hABh,hTBh,hTYh,hYAh,fr hABh,fr hTBh,fr hTYh,fr hYAh]

theorem cut6_1002 (hr : Function.Injective r)
   (hAB : ¬ Arc G r 2 3) (hAT : ¬ Arc G r 2 0) (hBT : ¬ Arc G r 3 0) (hTB : ¬ Arc G r 0 3) (hTBh : ¬ Fork G r 0 3)
    (hYB : ¬ Arc G r 1 3) (hYT : ¬ Arc G r 1 0) :
    DSep G {r 0} {r 3} (roleSet r []) := by
  apply sepCut (G:=G) hr 0 3 [] false ![1,0,0,2]
    (by decide) (by decide) (by decide) (by decide)
  · simp [Closed,Fin.forall_fin_succ,hAB,hAT,hBT,hTB,hYB,hYT]
  · simp [Coherent,Fin.forall_fin_succ,hTBh,fr hTBh]

theorem cut6_1202 (hr : Function.Injective r)
   (hAB : ¬ Arc G r 2 3) (hAT : ¬ Arc G r 2 0) (hAY : ¬ Arc G r 2 1) (hBT : ¬ Arc G r 3 0) (hTB : ¬ Arc G r 0 3)
    (hTBh : ¬ Fork G r 0 3) (hTY : ¬ Arc G r 0 1) (hTYh : ¬ Fork G r 0 1) (hYT : ¬ Arc G r 1 0) :
    DSep G {r 0} {r 3} (roleSet r []) := by
  apply sepCut (G:=G) hr 0 3 [] false ![1,2,0,2]
    (by decide) (by decide) (by decide) (by decide)
  · simp [Closed,Fin.forall_fin_succ,hAB,hAT,hAY,hBT,hTB,hTY,hYT]
  · simp [Coherent,Fin.forall_fin_succ,hTBh,hTYh,fr hTBh,fr hTYh]

theorem cut6_1212 (hr : Function.Injective r)
   (hAB : ¬ Arc G r 2 3) (hABh : ¬ Fork G r 2 3) (hAY : ¬ Arc G r 2 1) (hBA : ¬ Arc G r 3 2) (hBT : ¬ Arc G r 3 0)
    (hTB : ¬ Arc G r 0 3) (hTBh : ¬ Fork G r 0 3) (hTY : ¬ Arc G r 0 1) (hTYh : ¬ Fork G r 0 1) (hYA : ¬ Arc G r 1 2)
    (hYAh : ¬ Fork G r 1 2) (hYT : ¬ Arc G r 1 0) :
    DSep G {r 0} {r 3} (roleSet r []) := by
  apply sepCut (G:=G) hr 0 3 [] false ![1,2,1,2]
    (by decide) (by decide) (by decide) (by decide)
  · simp [Closed,Fin.forall_fin_succ,hAB,hAY,hBA,hBT,hTB,hTY,hYA,hYT]
  · simp [Coherent,Fin.forall_fin_succ,hABh,hTBh,hTYh,hYAh,fr hABh,fr hTBh,fr hTYh,fr hYAh]

theorem cut7_2120 (hr : Function.Injective r)
   (hAY : ¬ Arc G r 2 1) (hBA : ¬ Arc G r 3 2) (hBT : ¬ Arc G r 3 0) (hBY : ¬ Arc G r 3 1) (hTYh : ¬ Fork G r 0 1)
    (hYA : ¬ Arc G r 1 2) (hYAh : ¬ Fork G r 1 2) (hYT : ¬ Arc G r 1 0) :
    DSep G {r 1} {r 2} (roleSet r [0]) := by
  apply sepCut (G:=G) hr 1 2 [0] false ![2,1,2,0]
    (by decide) (by decide) (by decide) (by decide)
  · simp [Closed,Fin.forall_fin_succ,hAY,hBA,hBT,hBY,hYA,hYT]
  · simp [Coherent,Fin.forall_fin_succ,hTYh,hYAh,fr hTYh,fr hYAh]

theorem cut8_2111 (hr : Function.Injective r)
   (hTA : ¬ Arc G r 0 2) (hTAh : ¬ Fork G r 0 2) (hTB : ¬ Arc G r 0 3) (hTBh : ¬ Fork G r 0 3) (hTY : ¬ Arc G r 0 1)
    (hTYh : ¬ Fork G r 0 1) (hYT : ¬ Arc G r 1 0) :
    DSep G {r 1} {r 0} (roleSet r [2, 3]) := by
  apply sepCut (G:=G) hr 1 0 [2, 3] false ![2,1,1,1]
    (by decide) (by decide) (by decide) (by decide)
  · simp [Closed,Fin.forall_fin_succ,hTA,hTB,hTY,hYT]
  · simp [Coherent,Fin.forall_fin_succ,hTAh,hTBh,hTYh,fr hTAh,fr hTBh,fr hTYh]

theorem cut8_2112 (hr : Function.Injective r)
   (hABh : ¬ Fork G r 2 3) (hTA : ¬ Arc G r 0 2) (hTAh : ¬ Fork G r 0 2) (hTY : ¬ Arc G r 0 1)
    (hTYh : ¬ Fork G r 0 1) (hYB : ¬ Arc G r 1 3) (hYBh : ¬ Fork G r 1 3) (hYT : ¬ Arc G r 1 0) :
    DSep G {r 1} {r 0} (roleSet r [2, 3]) := by
  apply sepCut (G:=G) hr 1 0 [2, 3] false ![2,1,1,2]
    (by decide) (by decide) (by decide) (by decide)
  · simp [Closed,Fin.forall_fin_succ,hTA,hTY,hYB,hYT]
  · simp [Coherent,Fin.forall_fin_succ,hABh,hTAh,hTYh,hYBh,fr hABh,fr hTAh,fr hTYh,fr hYBh]

theorem cut8_2121 (hr : Function.Injective r)
   (hABh : ¬ Fork G r 2 3) (hTB : ¬ Arc G r 0 3) (hTBh : ¬ Fork G r 0 3) (hTY : ¬ Arc G r 0 1)
    (hTYh : ¬ Fork G r 0 1) (hYA : ¬ Arc G r 1 2) (hYAh : ¬ Fork G r 1 2) (hYT : ¬ Arc G r 1 0) :
    DSep G {r 1} {r 0} (roleSet r [2, 3]) := by
  apply sepCut (G:=G) hr 1 0 [2, 3] false ![2,1,2,1]
    (by decide) (by decide) (by decide) (by decide)
  · simp [Closed,Fin.forall_fin_succ,hTB,hTY,hYA,hYT]
  · simp [Coherent,Fin.forall_fin_succ,hABh,hTBh,hTYh,hYAh,fr hABh,fr hTBh,fr hTYh,fr hYAh]

theorem cut8_2122 (hr : Function.Injective r)
   (hTY : ¬ Arc G r 0 1) (hTYh : ¬ Fork G r 0 1) (hYA : ¬ Arc G r 1 2) (hYAh : ¬ Fork G r 1 2) (hYB : ¬ Arc G r 1 3)
    (hYBh : ¬ Fork G r 1 3) (hYT : ¬ Arc G r 1 0) :
    DSep G {r 1} {r 0} (roleSet r [2, 3]) := by
  apply sepCut (G:=G) hr 1 0 [2, 3] false ![2,1,2,2]
    (by decide) (by decide) (by decide) (by decide)
  · simp [Closed,Fin.forall_fin_succ,hTY,hYA,hYB,hYT]
  · simp [Coherent,Fin.forall_fin_succ,hTYh,hYAh,hYBh,fr hTYh,fr hYAh,fr hYBh]

theorem cut9_0100 (hr : Function.Injective r)
    (hAY : ¬ Arc G r 2 1) (hBY : ¬ Arc G r 3 1) (hTY : ¬ Arc G r 0 1) :
    r 0 ∉ ancestors G {r 1} := by
  apply noAnc (G:=G) hr 1 ![0,1,0,0] (by decide) (by decide)
  simp [Closed,Fin.forall_fin_succ,hAY,hBY,hTY]

theorem cut9_0101 (hr : Function.Injective r)
    (hAB : ¬ Arc G r 2 3) (hAY : ¬ Arc G r 2 1) (hTB : ¬ Arc G r 0 3) (hTY : ¬ Arc G r 0 1) :
    r 0 ∉ ancestors G {r 1} := by
  apply noAnc (G:=G) hr 1 ![0,1,0,1] (by decide) (by decide)
  simp [Closed,Fin.forall_fin_succ,hAB,hAY,hTB,hTY]

theorem cut9_0111 (hr : Function.Injective r)
    (hTA : ¬ Arc G r 0 2) (hTB : ¬ Arc G r 0 3) (hTY : ¬ Arc G r 0 1) :
    r 0 ∉ ancestors G {r 1} := by
  apply noAnc (G:=G) hr 1 ![0,1,1,1] (by decide) (by decide)
  simp [Closed,Fin.forall_fin_succ,hTA,hTB,hTY]

theorem cut10_0210 (hr : Function.Injective r)
   (hAY : ¬ Arc G r 2 1) (hBA : ¬ Arc G r 3 2) (hBY : ¬ Arc G r 3 1) (hTA : ¬ Arc G r 0 2) (hTY : ¬ Arc G r 0 1)
    (hYA : ¬ Arc G r 1 2) (hYAh : ¬ Fork G r 1 2) :
    DSep G {r 2} {r 1} (roleSet r []) := by
  apply sepCut (G:=G) hr 2 1 [] false ![0,2,1,0]
    (by decide) (by decide) (by decide) (by decide)
  · simp [Closed,Fin.forall_fin_succ,hAY,hBA,hBY,hTA,hTY,hYA]
  · simp [Coherent,Fin.forall_fin_succ,hYAh,fr hYAh]

theorem cut10_0212 (hr : Function.Injective r)
   (hAB : ¬ Arc G r 2 3) (hABh : ¬ Fork G r 2 3) (hAY : ¬ Arc G r 2 1) (hBA : ¬ Arc G r 3 2) (hTA : ¬ Arc G r 0 2)
    (hTB : ¬ Arc G r 0 3) (hTY : ¬ Arc G r 0 1) (hYA : ¬ Arc G r 1 2) (hYAh : ¬ Fork G r 1 2) :
    DSep G {r 2} {r 1} (roleSet r []) := by
  apply sepCut (G:=G) hr 2 1 [] false ![0,2,1,2]
    (by decide) (by decide) (by decide) (by decide)
  · simp [Closed,Fin.forall_fin_succ,hAB,hAY,hBA,hTA,hTB,hTY,hYA]
  · simp [Coherent,Fin.forall_fin_succ,hABh,hYAh,fr hABh,fr hYAh]

theorem cut11_1221 (hr : Function.Injective r)
   (hAB : ¬ Arc G r 2 3) (hABh : ¬ Fork G r 2 3) (hAT : ¬ Arc G r 2 0) (hTA : ¬ Arc G r 0 2) (hTAh : ¬ Fork G r 0 2)
    (hTY : ¬ Arc G r 0 1) (hTYh : ¬ Fork G r 0 1) (hYB : ¬ Arc G r 1 3) (hYBh : ¬ Fork G r 1 3)
    (hYT : ¬ Arc G r 1 0) :
    DSep G {r 0} {r 2} (roleSet r [3]) := by
  apply sepCut (G:=G) hr 0 2 [3] false ![1,2,2,1]
    (by decide) (by decide) (by decide) (by decide)
  · simp [Closed,Fin.forall_fin_succ,hAB,hAT,hTA,hTY,hYB,hYT]
  · simp [Coherent,Fin.forall_fin_succ,hABh,hTAh,hTYh,hYBh,fr hABh,fr hTAh,fr hTYh,fr hYBh]

theorem cut11_1222 (hr : Function.Injective r)
   (hAT : ¬ Arc G r 2 0) (hTA : ¬ Arc G r 0 2) (hTAh : ¬ Fork G r 0 2) (hTB : ¬ Arc G r 0 3) (hTBh : ¬ Fork G r 0 3)
    (hTY : ¬ Arc G r 0 1) (hTYh : ¬ Fork G r 0 1) (hYT : ¬ Arc G r 1 0) :
    DSep G {r 0} {r 2} (roleSet r [3]) := by
  apply sepCut (G:=G) hr 0 2 [3] false ![1,2,2,2]
    (by decide) (by decide) (by decide) (by decide)
  · simp [Closed,Fin.forall_fin_succ,hAT,hTA,hTB,hTY,hYT]
  · simp [Coherent,Fin.forall_fin_succ,hTAh,hTBh,hTYh,fr hTAh,fr hTBh,fr hTYh]

def GoalC (G : Graph (Fin n)) (r : R → Fin n) : Prop :=
  ((DSep G {r 1} {r 3} (roleSet r [2]) ∧
    ((r 0 ∉ ancestors G {r 3} ∧ DSep (under G {r 0}) {r 0} {r 1} (roleSet r [3])) ∨
     (DSep (under G {r 0}) {r 0} {r 1} (roleSet r []) ∧ DSep G {r 1} {r 3} (roleSet r [0])))) ∨
   ((DSep G {r 0} {r 3} (roleSet r [2, 1]) ∧ DSep (under G {r 0}) {r 0} {r 1} (roleSet r []) ∧
      (DSep G {r 0} {r 3} (roleSet r []) ∨ DSep G {r 1} {r 2} (roleSet r [0]))) ∨
    (DSep G {r 1} {r 0} (roleSet r [2, 3]) ∧ r 0 ∉ ancestors G {r 1} ∧
      (DSep G {r 2} {r 1} (roleSet r []) ∨ DSep G {r 0} {r 2} (roleSet r [3])))))

theorem holds_of_goal (h : GoalC G r) : C.Holds G r := by
  simpa [C,Crit.Holds,Mut.graph,GoalC] using h

theorem good0 (hr : Function.Injective r)
   (hAT : ¬ Arc G r 2 0) (hTA : ¬ Arc G r 0 2) (hTAh : ¬ Fork G r 0 2) (hTB : ¬ Arc G r 0 3) (hTBh : ¬ Fork G r 0 3)
    (hTY : ¬ Arc G r 0 1) (hTYh : ¬ Fork G r 0 1) (hYT : ¬ Arc G r 1 0) : GoalC G r :=
  Or.inr (Or.inr ⟨cut8_2111 hr hTA hTAh hTB hTBh hTY hTYh hYT,
    cut9_0111 hr hTA hTB hTY,
    Or.inr (cut11_1222 hr hAT hTA hTAh hTB hTBh hTY hTYh hYT)⟩)

theorem good1 (hr : Function.Injective r)
   (hAY : ¬ Arc G r 2 1) (hBY : ¬ Arc G r 3 1) (hTY : ¬ Arc G r 0 1) (hTYh : ¬ Fork G r 0 1) (hYA : ¬ Arc G r 1 2)
    (hYAh : ¬ Fork G r 1 2) (hYB : ¬ Arc G r 1 3) (hYBh : ¬ Fork G r 1 3) (hYT : ¬ Arc G r 1 0) : GoalC G r :=
  Or.inl ⟨cut0_2122 hr hBY hTY hTYh hYA hYAh hYB hYBh hYT,
    Or.inr ⟨cut3_1211 hr hAY hBY hTYh hYA hYAh hYB hYBh hYT,
      cut4_2122 hr hAY hBY hTYh hYA hYAh hYB hYBh hYT⟩⟩

theorem good2 (hr : Function.Injective r)
   (hAB : ¬ Arc G r 2 3) (hABh : ¬ Fork G r 2 3) (hAT : ¬ Arc G r 2 0) (hTA : ¬ Arc G r 0 2) (hTAh : ¬ Fork G r 0 2)
    (hTB : ¬ Arc G r 0 3) (hTY : ¬ Arc G r 0 1) (hTYh : ¬ Fork G r 0 1) (hYB : ¬ Arc G r 1 3) (hYBh : ¬ Fork G r 1 3)
    (hYT : ¬ Arc G r 1 0) : GoalC G r :=
  Or.inr (Or.inr ⟨cut8_2112 hr hABh hTA hTAh hTY hTYh hYB hYBh hYT,
    cut9_0111 hr hTA hTB hTY,
    Or.inr (cut11_1221 hr hAB hABh hAT hTA hTAh hTY hTYh hYB hYBh hYT)⟩)

theorem good3 (hr : Function.Injective r)
   (hAB : ¬ Arc G r 2 3) (hABh : ¬ Fork G r 2 3) (hAT : ¬ Arc G r 2 0) (hAY : ¬ Arc G r 2 1) (hBA : ¬ Arc G r 3 2)
    (hBT : ¬ Arc G r 3 0) (hTB : ¬ Arc G r 0 3) (hTBh : ¬ Fork G r 0 3) (hTY : ¬ Arc G r 0 1) (hTYh : ¬ Fork G r 0 1)
    (hYAh : ¬ Fork G r 1 2) (hYT : ¬ Arc G r 1 0) : GoalC G r :=
  Or.inr (Or.inl ⟨cut5_1212 hr hABh hBA hBT hTB hTBh hTY hTYh hYAh,
    cut3_1202 hr hAB hAT hAY hBT hTBh hTYh hYT,
    Or.inl (cut6_1202 hr hAB hAT hAY hBT hTB hTBh hTY hTYh hYT)⟩)

theorem good4 (hr : Function.Injective r)
   (hAB : ¬ Arc G r 2 3) (hABh : ¬ Fork G r 2 3) (hAT : ¬ Arc G r 2 0) (hAY : ¬ Arc G r 2 1) (hBY : ¬ Arc G r 3 1)
    (hTA : ¬ Arc G r 0 2) (hTAh : ¬ Fork G r 0 2) (hTY : ¬ Arc G r 0 1) (hTYh : ¬ Fork G r 0 1) (hYB : ¬ Arc G r 1 3)
    (hYBh : ¬ Fork G r 1 3) (hYT : ¬ Arc G r 1 0) : GoalC G r :=
  Or.inr (Or.inr ⟨cut8_2112 hr hABh hTA hTAh hTY hTYh hYB hYBh hYT,
    cut9_0100 hr hAY hBY hTY,
    Or.inr (cut11_1221 hr hAB hABh hAT hTA hTAh hTY hTYh hYB hYBh hYT)⟩)

theorem good5 (hr : Function.Injective r)
   (hAB : ¬ Arc G r 2 3) (hABh : ¬ Fork G r 2 3) (hAT : ¬ Arc G r 2 0) (hBA : ¬ Arc G r 3 2) (hBY : ¬ Arc G r 3 1)
    (hTA : ¬ Arc G r 0 2) (hTAh : ¬ Fork G r 0 2) (hTY : ¬ Arc G r 0 1) (hTYh : ¬ Fork G r 0 1) (hYB : ¬ Arc G r 1 3)
    (hYBh : ¬ Fork G r 1 3) (hYT : ¬ Arc G r 1 0) : GoalC G r :=
  Or.inl ⟨cut0_2112 hr hABh hBA hBY hTA hTAh hTY hTYh hYB hYBh hYT,
    Or.inr ⟨cut3_1221 hr hAB hABh hAT hBA hBY hTAh hTYh hYB hYBh hYT,
      cut4_2112 hr hAB hABh hAT hBA hBY hTAh hTYh hYB hYBh hYT⟩⟩

theorem good6 (hr : Function.Injective r)
   (hAB : ¬ Arc G r 2 3) (hABh : ¬ Fork G r 2 3) (hAY : ¬ Arc G r 2 1) (hBA : ¬ Arc G r 3 2) (hBT : ¬ Arc G r 3 0)
    (hTB : ¬ Arc G r 0 3) (hTBh : ¬ Fork G r 0 3) (hTY : ¬ Arc G r 0 1) (hTYh : ¬ Fork G r 0 1) (hYA : ¬ Arc G r 1 2)
    (hYAh : ¬ Fork G r 1 2) (hYT : ¬ Arc G r 1 0) : GoalC G r :=
  Or.inr (Or.inl ⟨cut5_1212 hr hABh hBA hBT hTB hTBh hTY hTYh hYAh,
    cut3_1212 hr hAB hABh hAY hBA hBT hTBh hTYh hYA hYAh hYT,
    Or.inl (cut6_1212 hr hAB hABh hAY hBA hBT hTB hTBh hTY hTYh hYA hYAh hYT)⟩)

theorem good7 (hr : Function.Injective r)
   (hAB : ¬ Arc G r 2 3) (hABh : ¬ Fork G r 2 3) (hAY : ¬ Arc G r 2 1) (hBA : ¬ Arc G r 3 2) (hTA : ¬ Arc G r 0 2)
    (hTB : ¬ Arc G r 0 3) (hTBh : ¬ Fork G r 0 3) (hTY : ¬ Arc G r 0 1) (hTYh : ¬ Fork G r 0 1) (hYA : ¬ Arc G r 1 2)
    (hYAh : ¬ Fork G r 1 2) (hYT : ¬ Arc G r 1 0) : GoalC G r :=
  Or.inr (Or.inr ⟨cut8_2121 hr hABh hTB hTBh hTY hTYh hYA hYAh hYT,
    cut9_0101 hr hAB hAY hTB hTY,
    Or.inl (cut10_0212 hr hAB hABh hAY hBA hTA hTB hTY hYA hYAh)⟩)

theorem good8 (hr : Function.Injective r)
   (hABh : ¬ Fork G r 2 3) (hAY : ¬ Arc G r 2 1) (hBA : ¬ Arc G r 3 2) (hBT : ¬ Arc G r 3 0) (hBY : ¬ Arc G r 3 1)
    (hTB : ¬ Arc G r 0 3) (hTBh : ¬ Fork G r 0 3) (hTY : ¬ Arc G r 0 1) (hTYh : ¬ Fork G r 0 1) (hYA : ¬ Arc G r 1 2)
    (hYAh : ¬ Fork G r 1 2) (hYT : ¬ Arc G r 1 0) : GoalC G r :=
  Or.inr (Or.inl ⟨cut5_1212 hr hABh hBA hBT hTB hTBh hTY hTYh hYAh,
    cut3_1210 hr hAY hBA hBT hBY hTYh hYA hYAh hYT,
    Or.inr (cut7_2120 hr hAY hBA hBT hBY hTYh hYA hYAh hYT)⟩)

theorem good9 (hr : Function.Injective r)
   (hABh : ¬ Fork G r 2 3) (hAY : ¬ Arc G r 2 1) (hBA : ¬ Arc G r 3 2) (hBT : ¬ Arc G r 3 0) (hBY : ¬ Arc G r 3 1)
    (hTB : ¬ Arc G r 0 3) (hTBh : ¬ Fork G r 0 3) (hTYh : ¬ Fork G r 0 1) (hYA : ¬ Arc G r 1 2)
    (hYAh : ¬ Fork G r 1 2) (hYBh : ¬ Fork G r 1 3) (hYT : ¬ Arc G r 1 0) : GoalC G r :=
  Or.inr (Or.inl ⟨cut5_1112 hr hABh hBA hBT hBY hTB hTBh hYBh,
    cut3_1210 hr hAY hBA hBT hBY hTYh hYA hYAh hYT,
    Or.inr (cut7_2120 hr hAY hBA hBT hBY hTYh hYA hYAh hYT)⟩)

theorem good10 (hr : Function.Injective r)
   (hABh : ¬ Fork G r 2 3) (hAY : ¬ Arc G r 2 1) (hBA : ¬ Arc G r 3 2) (hBY : ¬ Arc G r 3 1) (hTA : ¬ Arc G r 0 2)
    (hTB : ¬ Arc G r 0 3) (hTBh : ¬ Fork G r 0 3) (hTY : ¬ Arc G r 0 1) (hTYh : ¬ Fork G r 0 1) (hYA : ¬ Arc G r 1 2)
    (hYAh : ¬ Fork G r 1 2) (hYT : ¬ Arc G r 1 0) : GoalC G r :=
  Or.inr (Or.inr ⟨cut8_2121 hr hABh hTB hTBh hTY hTYh hYA hYAh hYT,
    cut9_0100 hr hAY hBY hTY,
    Or.inl (cut10_0210 hr hAY hBA hBY hTA hTY hYA hYAh)⟩)

theorem good11 (hr : Function.Injective r)
   (hAY : ¬ Arc G r 2 1) (hBA : ¬ Arc G r 3 2) (hBY : ¬ Arc G r 3 1) (hTA : ¬ Arc G r 0 2) (hTAh : ¬ Fork G r 0 2)
    (hTB : ¬ Arc G r 0 3) (hTBh : ¬ Fork G r 0 3) (hTY : ¬ Arc G r 0 1) (hTYh : ¬ Fork G r 0 1) (hYA : ¬ Arc G r 1 2)
    (hYAh : ¬ Fork G r 1 2) (hYT : ¬ Arc G r 1 0) : GoalC G r :=
  Or.inr (Or.inr ⟨cut8_2111 hr hTA hTAh hTB hTBh hTY hTYh hYT,
    cut9_0100 hr hAY hBY hTY,
    Or.inl (cut10_0210 hr hAY hBA hBY hTA hTY hYA hYAh)⟩)

theorem good12 (hr : Function.Injective r)
   (hAB : ¬ Arc G r 2 3) (hABh : ¬ Fork G r 2 3) (hAT : ¬ Arc G r 2 0) (hAY : ¬ Arc G r 2 1) (hBA : ¬ Arc G r 3 2)
    (hBT : ¬ Arc G r 3 0) (hBY : ¬ Arc G r 3 1) (hTB : ¬ Arc G r 0 3) (hTBh : ¬ Fork G r 0 3) (hTY : ¬ Arc G r 0 1)
    (hTYh : ¬ Fork G r 0 1) (hYBh : ¬ Fork G r 1 3) (hYT : ¬ Arc G r 1 0) : GoalC G r :=
  Or.inr (Or.inl ⟨cut5_1112 hr hABh hBA hBT hBY hTB hTBh hYBh,
    cut3_1200 hr hAT hAY hBT hBY hTYh hYT,
    Or.inl (cut6_1202 hr hAB hAT hAY hBT hTB hTBh hTY hTYh hYT)⟩)

theorem good13 (hr : Function.Injective r)
   (hAB : ¬ Arc G r 2 3) (hABh : ¬ Fork G r 2 3) (hAT : ¬ Arc G r 2 0) (hAY : ¬ Arc G r 2 1) (hBA : ¬ Arc G r 3 2)
    (hBT : ¬ Arc G r 3 0) (hBY : ¬ Arc G r 3 1) (hTB : ¬ Arc G r 0 3) (hTBh : ¬ Fork G r 0 3) (hTYh : ¬ Fork G r 0 1)
    (hYB : ¬ Arc G r 1 3) (hYBh : ¬ Fork G r 1 3) (hYT : ¬ Arc G r 1 0) : GoalC G r :=
  Or.inl ⟨cut0_1112 hr hABh hBA hBT hBY hTB hTBh hYB hYBh,
    Or.inl ⟨cut1_0001 hr hAB hTB hYB,
      cut2_1201 hr hAB hAT hAY hTYh hYB hYBh hYT⟩⟩

theorem good14 (hr : Function.Injective r)
   (hAB : ¬ Arc G r 2 3) (hABh : ¬ Fork G r 2 3) (hAT : ¬ Arc G r 2 0) (hAY : ¬ Arc G r 2 1) (hBA : ¬ Arc G r 3 2)
    (hBY : ¬ Arc G r 3 1) (hTA : ¬ Arc G r 0 2) (hTB : ¬ Arc G r 0 3) (hTY : ¬ Arc G r 0 1) (hTYh : ¬ Fork G r 0 1)
    (hYB : ¬ Arc G r 1 3) (hYBh : ¬ Fork G r 1 3) (hYT : ¬ Arc G r 1 0) : GoalC G r :=
  Or.inl ⟨cut0_0112 hr hABh hBA hBY hTA hTB hTY hYB hYBh,
    Or.inl ⟨cut1_0001 hr hAB hTB hYB,
      cut2_1201 hr hAB hAT hAY hTYh hYB hYBh hYT⟩⟩

theorem good15 (hr : Function.Injective r)
   (hAB : ¬ Arc G r 2 3) (hABh : ¬ Fork G r 2 3) (hAT : ¬ Arc G r 2 0) (hBA : ¬ Arc G r 3 2) (hBT : ¬ Arc G r 3 0)
    (hBY : ¬ Arc G r 3 1) (hTAh : ¬ Fork G r 0 2) (hTB : ¬ Arc G r 0 3) (hTBh : ¬ Fork G r 0 3)
    (hTYh : ¬ Fork G r 0 1) (hYB : ¬ Arc G r 1 3) (hYBh : ¬ Fork G r 1 3) (hYT : ¬ Arc G r 1 0) : GoalC G r :=
  Or.inl ⟨cut0_1112 hr hABh hBA hBT hBY hTB hTBh hYB hYBh,
    Or.inl ⟨cut1_0001 hr hAB hTB hYB,
      cut2_1221 hr hAB hABh hAT hTAh hTYh hYB hYBh hYT⟩⟩

theorem good16 (hr : Function.Injective r)
   (hAB : ¬ Arc G r 2 3) (hABh : ¬ Fork G r 2 3) (hAT : ¬ Arc G r 2 0) (hBA : ¬ Arc G r 3 2) (hBT : ¬ Arc G r 3 0)
    (hTAh : ¬ Fork G r 0 2) (hTB : ¬ Arc G r 0 3) (hTBh : ¬ Fork G r 0 3) (hTY : ¬ Arc G r 0 1)
    (hTYh : ¬ Fork G r 0 1) (hYAh : ¬ Fork G r 1 2) (hYB : ¬ Arc G r 1 3) (hYT : ¬ Arc G r 1 0) : GoalC G r :=
  Or.inr (Or.inl ⟨cut5_1212 hr hABh hBA hBT hTB hTBh hTY hTYh hYAh,
    cut3_1222 hr hAT hBT hTAh hTBh hTYh hYT,
    Or.inl (cut6_1002 hr hAB hAT hBT hTB hTBh hYB hYT)⟩)

theorem good17 (hr : Function.Injective r)
   (hAB : ¬ Arc G r 2 3) (hABh : ¬ Fork G r 2 3) (hAT : ¬ Arc G r 2 0) (hBA : ¬ Arc G r 3 2) (hBY : ¬ Arc G r 3 1)
    (hTAh : ¬ Fork G r 0 2) (hTY : ¬ Arc G r 0 1) (hTYh : ¬ Fork G r 0 1) (hYA : ¬ Arc G r 1 2)
    (hYAh : ¬ Fork G r 1 2) (hYB : ¬ Arc G r 1 3) (hYBh : ¬ Fork G r 1 3) (hYT : ¬ Arc G r 1 0) : GoalC G r :=
  Or.inl ⟨cut0_2122 hr hBY hTY hTYh hYA hYAh hYB hYBh hYT,
    Or.inr ⟨cut3_1221 hr hAB hABh hAT hBA hBY hTAh hTYh hYB hYBh hYT,
      cut4_2112 hr hAB hABh hAT hBA hBY hTAh hTYh hYB hYBh hYT⟩⟩

theorem good18 (hr : Function.Injective r)
   (hAB : ¬ Arc G r 2 3) (hABh : ¬ Fork G r 2 3) (hAT : ¬ Arc G r 2 0) (hBY : ¬ Arc G r 3 1) (hTAh : ¬ Fork G r 0 2)
    (hTB : ¬ Arc G r 0 3) (hTY : ¬ Arc G r 0 1) (hTYh : ¬ Fork G r 0 1) (hYA : ¬ Arc G r 1 2) (hYAh : ¬ Fork G r 1 2)
    (hYB : ¬ Arc G r 1 3) (hYBh : ¬ Fork G r 1 3) (hYT : ¬ Arc G r 1 0) : GoalC G r :=
  Or.inl ⟨cut0_2122 hr hBY hTY hTYh hYA hYAh hYB hYBh hYT,
    Or.inl ⟨cut1_0001 hr hAB hTB hYB,
      cut2_1221 hr hAB hABh hAT hTAh hTYh hYB hYBh hYT⟩⟩

theorem good19 (hr : Function.Injective r)
   (hAB : ¬ Arc G r 2 3) (hABh : ¬ Fork G r 2 3) (hAY : ¬ Arc G r 2 1) (hBA : ¬ Arc G r 3 2) (hTA : ¬ Arc G r 0 2)
    (hTB : ¬ Arc G r 0 3) (hTY : ¬ Arc G r 0 1) (hTYh : ¬ Fork G r 0 1) (hYA : ¬ Arc G r 1 2) (hYAh : ¬ Fork G r 1 2)
    (hYB : ¬ Arc G r 1 3) (hYBh : ¬ Fork G r 1 3) (hYT : ¬ Arc G r 1 0) : GoalC G r :=
  Or.inr (Or.inr ⟨cut8_2122 hr hTY hTYh hYA hYAh hYB hYBh hYT,
    cut9_0101 hr hAB hAY hTB hTY,
    Or.inl (cut10_0212 hr hAB hABh hAY hBA hTA hTB hTY hYA hYAh)⟩)

theorem good20 (hr : Function.Injective r)
   (hAB : ¬ Arc G r 2 3) (hAT : ¬ Arc G r 2 0) (hBT : ¬ Arc G r 3 0) (hBY : ¬ Arc G r 3 1) (hTA : ¬ Arc G r 0 2)
    (hTAh : ¬ Fork G r 0 2) (hTB : ¬ Arc G r 0 3) (hTBh : ¬ Fork G r 0 3) (hTYh : ¬ Fork G r 0 1)
    (hYAh : ¬ Fork G r 1 2) (hYB : ¬ Arc G r 1 3) (hYBh : ¬ Fork G r 1 3) (hYT : ¬ Arc G r 1 0) : GoalC G r :=
  Or.inr (Or.inl ⟨cut5_1122 hr hBT hBY hTA hTAh hTB hTBh hYAh hYBh,
    cut3_1222 hr hAT hBT hTAh hTBh hTYh hYT,
    Or.inl (cut6_1002 hr hAB hAT hBT hTB hTBh hYB hYT)⟩)

theorem good21 (hr : Function.Injective r)
   (hAB : ¬ Arc G r 2 3) (hAT : ¬ Arc G r 2 0) (hBY : ¬ Arc G r 3 1) (hTAh : ¬ Fork G r 0 2) (hTB : ¬ Arc G r 0 3)
    (hTBh : ¬ Fork G r 0 3) (hTY : ¬ Arc G r 0 1) (hTYh : ¬ Fork G r 0 1) (hYA : ¬ Arc G r 1 2)
    (hYAh : ¬ Fork G r 1 2) (hYB : ¬ Arc G r 1 3) (hYBh : ¬ Fork G r 1 3) (hYT : ¬ Arc G r 1 0) : GoalC G r :=
  Or.inl ⟨cut0_2122 hr hBY hTY hTYh hYA hYAh hYB hYBh hYT,
    Or.inl ⟨cut1_0001 hr hAB hTB hYB,
      cut2_1222 hr hAT hTAh hTBh hTYh hYT⟩⟩

theorem good22 (hr : Function.Injective r)
   (hAT : ¬ Arc G r 2 0) (hBT : ¬ Arc G r 3 0) (hBY : ¬ Arc G r 3 1) (hTA : ¬ Arc G r 0 2) (hTAh : ¬ Fork G r 0 2)
    (hTB : ¬ Arc G r 0 3) (hTBh : ¬ Fork G r 0 3) (hTYh : ¬ Fork G r 0 1) (hYA : ¬ Arc G r 1 2)
    (hYAh : ¬ Fork G r 1 2) (hYB : ¬ Arc G r 1 3) (hYBh : ¬ Fork G r 1 3) (hYT : ¬ Arc G r 1 0) : GoalC G r :=
  Or.inl ⟨cut0_1122 hr hBT hBY hTA hTAh hTB hTBh hYA hYAh hYB hYBh,
    Or.inl ⟨cut1_0011 hr hTA hTB hYA hYB,
      cut2_1222 hr hAT hTAh hTBh hTYh hYT⟩⟩

theorem good23 (hr : Function.Injective r)
   (hAY : ¬ Arc G r 2 1) (hBA : ¬ Arc G r 3 2) (hBT : ¬ Arc G r 3 0) (hBY : ¬ Arc G r 3 1) (hTA : ¬ Arc G r 0 2)
    (hTAh : ¬ Fork G r 0 2) (hTB : ¬ Arc G r 0 3) (hTBh : ¬ Fork G r 0 3) (hTYh : ¬ Fork G r 0 1)
    (hYA : ¬ Arc G r 1 2) (hYAh : ¬ Fork G r 1 2) (hYBh : ¬ Fork G r 1 3) (hYT : ¬ Arc G r 1 0) : GoalC G r :=
  Or.inr (Or.inl ⟨cut5_1122 hr hBT hBY hTA hTAh hTB hTBh hYAh hYBh,
    cut3_1210 hr hAY hBA hBT hBY hTYh hYA hYAh hYT,
    Or.inr (cut7_2120 hr hAY hBA hBT hBY hTYh hYA hYAh hYT)⟩)

theorem good24 (hr : Function.Injective r)
   (hAY : ¬ Arc G r 2 1) (hBT : ¬ Arc G r 3 0) (hBY : ¬ Arc G r 3 1) (hTA : ¬ Arc G r 0 2) (hTAh : ¬ Fork G r 0 2)
    (hTB : ¬ Arc G r 0 3) (hTBh : ¬ Fork G r 0 3) (hTYh : ¬ Fork G r 0 1) (hYA : ¬ Arc G r 1 2)
    (hYAh : ¬ Fork G r 1 2) (hYB : ¬ Arc G r 1 3) (hYBh : ¬ Fork G r 1 3) (hYT : ¬ Arc G r 1 0) : GoalC G r :=
  Or.inl ⟨cut0_1122 hr hBT hBY hTA hTAh hTB hTBh hYA hYAh hYB hYBh,
    Or.inl ⟨cut1_0011 hr hTA hTB hYA hYB,
      cut2_1211 hr hAY hTYh hYA hYAh hYB hYBh hYT⟩⟩

theorem good25 (hr : Function.Injective r)
   (hABh : ¬ Fork G r 2 3) (hAT : ¬ Arc G r 2 0) (hBA : ¬ Arc G r 3 2) (hBT : ¬ Arc G r 3 0) (hBY : ¬ Arc G r 3 1)
    (hTA : ¬ Arc G r 0 2) (hTAh : ¬ Fork G r 0 2) (hTB : ¬ Arc G r 0 3) (hTBh : ¬ Fork G r 0 3)
    (hTYh : ¬ Fork G r 0 1) (hYA : ¬ Arc G r 1 2) (hYB : ¬ Arc G r 1 3) (hYBh : ¬ Fork G r 1 3)
    (hYT : ¬ Arc G r 1 0) : GoalC G r :=
  Or.inl ⟨cut0_1112 hr hABh hBA hBT hBY hTB hTBh hYB hYBh,
    Or.inl ⟨cut1_0011 hr hTA hTB hYA hYB,
      cut2_1222 hr hAT hTAh hTBh hTYh hYT⟩⟩

end

section
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

-- Incompatible path configurations. Each conclusion uses the common lifting theorem.

theorem bad0 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hTYh : Fork G r 0 1) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hTYh
  refine exclude hg hr hv ![16,16,0,0] ![u0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0]

theorem bad1 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hYT : Arc G r 1 0) : False := by
  unfold Arc at hYT
  refine exclude hg hr hv ![2,0,0,0] ![r 0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hYT]

theorem bad2 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAT : Arc G r 2 0) (hAY : Arc G r 2 1) : False := by
  unfold Arc at hAT hAY
  refine exclude hg hr hv ![4,4,0,0] ![r 0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hAT,hAY]

theorem bad3 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAT : Arc G r 2 0) (hYA : Arc G r 1 2) : False := by
  unfold Arc at hAT hYA
  refine exclude hg hr hv ![4,0,2,0] ![r 0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hAT,hYA]

theorem bad4 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAT : Arc G r 2 0) (hYAh : Fork G r 1 2) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hYAh
  unfold Arc at hAT
  refine exclude hg hr hv ![4,16,16,0] ![u0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hAT]

theorem bad5 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAY : Arc G r 2 1) (hTAh : Fork G r 0 2) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hTAh
  unfold Arc at hAY
  refine exclude hg hr hv ![16,4,16,0] ![u0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hAY]

theorem bad6 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBT : Arc G r 3 0) (hTY : Arc G r 0 1) : False := by
  unfold Arc at hBT hTY
  refine exclude hg hr hv ![8,1,0,0] ![r 0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hBT,hTY]

theorem bad7 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBY : Arc G r 3 1) (hTB : Arc G r 0 3) : False := by
  unfold Arc at hBY hTB
  refine exclude hg hr hv ![0,8,0,1] ![r 0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hBY,hTB]

theorem bad8 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBY : Arc G r 3 1) (hTY : Arc G r 0 1) : False := by
  unfold Arc at hBY hTY
  refine exclude hg hr hv ![0,9,0,0] ![r 0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hBY,hTY]

theorem bad9 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hTB : Arc G r 0 3) (hTY : Arc G r 0 1) : False := by
  unfold Arc at hTB hTY
  refine exclude hg hr hv ![0,1,0,1] ![r 0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hTB,hTY]

theorem bad10 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hTB : Arc G r 0 3) (hYB : Arc G r 1 3) : False := by
  unfold Arc at hTB hYB
  refine exclude hg hr hv ![0,0,0,3] ![r 0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hTB,hYB]

theorem bad11 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hTB : Arc G r 0 3) (hYBh : Fork G r 1 3) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hYBh
  unfold Arc at hTB
  refine exclude hg hr hv ![0,16,0,17] ![u0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hTB]

theorem bad12 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hTBh : Fork G r 0 3) (hTY : Arc G r 0 1) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hTBh
  unfold Arc at hTY
  refine exclude hg hr hv ![16,1,0,16] ![u0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hTY]

theorem bad13 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hTBh : Fork G r 0 3) (hYB : Arc G r 1 3) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hTBh
  unfold Arc at hYB
  refine exclude hg hr hv ![16,0,0,18] ![u0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hYB]

theorem bad14 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hTBh : Fork G r 0 3) (hYBh : Fork G r 1 3) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hTBh
  obtain ⟨u1,hu1,hx1,hy1⟩ := hYBh
  refine exclude hg hr hv ![16,32,0,48] ![u0,u1,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hu1,hx1,hy1]

theorem bad15 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hTY : Arc G r 0 1) (hYBh : Fork G r 1 3) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hYBh
  unfold Arc at hTY
  refine exclude hg hr hv ![0,17,0,16] ![u0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hTY]

theorem bad16 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Arc G r 2 3) (hAT : Arc G r 2 0) (hBY : Arc G r 3 1) : False := by
  unfold Arc at hAB hAT hBY
  refine exclude hg hr hv ![4,8,0,4] ![r 0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hAB,hAT,hBY]

theorem bad17 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Arc G r 2 3) (hAY : Arc G r 2 1) (hTA : Arc G r 0 2) : False := by
  unfold Arc at hAB hAY hTA
  refine exclude hg hr hv ![0,4,1,4] ![r 0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hAB,hAY,hTA]

theorem bad18 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Arc G r 2 3) (hAY : Arc G r 2 1) (hTB : Arc G r 0 3) : False := by
  unfold Arc at hAB hAY hTB
  refine exclude hg hr hv ![0,4,0,5] ![r 0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hAB,hAY,hTB]

theorem bad19 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Arc G r 2 3) (hAY : Arc G r 2 1) (hTBh : Fork G r 0 3) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hTBh
  unfold Arc at hAB hAY
  refine exclude hg hr hv ![16,4,0,20] ![u0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hAB,hAY]

theorem bad20 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Arc G r 2 3) (hBY : Arc G r 3 1) (hTA : Arc G r 0 2) : False := by
  unfold Arc at hAB hBY hTA
  refine exclude hg hr hv ![0,8,1,4] ![r 0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hAB,hBY,hTA]

theorem bad21 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Arc G r 2 3) (hBY : Arc G r 3 1) (hTAh : Fork G r 0 2) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hTAh
  unfold Arc at hAB hBY
  refine exclude hg hr hv ![16,8,16,4] ![u0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hAB,hBY]

theorem bad22 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Arc G r 2 3) (hBY : Arc G r 3 1) (hTBh : Fork G r 0 3) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hTBh
  unfold Arc at hAB hBY
  refine exclude hg hr hv ![16,8,0,20] ![u0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hAB,hBY]

theorem bad23 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Arc G r 2 3) (hTA : Arc G r 0 2) (hYA : Arc G r 1 2) : False := by
  unfold Arc at hAB hTA hYA
  refine exclude hg hr hv ![0,0,3,4] ![r 0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hAB,hTA,hYA]

theorem bad24 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Arc G r 2 3) (hTA : Arc G r 0 2) (hYAh : Fork G r 1 2) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hYAh
  unfold Arc at hAB hTA
  refine exclude hg hr hv ![0,16,17,4] ![u0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hAB,hTA]

theorem bad25 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Arc G r 2 3) (hTAh : Fork G r 0 2) (hYA : Arc G r 1 2) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hTAh
  unfold Arc at hAB hYA
  refine exclude hg hr hv ![16,0,18,4] ![u0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hAB,hYA]

theorem bad26 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Arc G r 2 3) (hTAh : Fork G r 0 2) (hYAh : Fork G r 1 2) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hTAh
  obtain ⟨u1,hu1,hx1,hy1⟩ := hYAh
  unfold Arc at hAB
  refine exclude hg hr hv ![16,32,48,4] ![u0,u1,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hu1,hx1,hy1,hAB]

theorem bad27 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Arc G r 2 3) (hTB : Arc G r 0 3) (hYA : Arc G r 1 2) : False := by
  unfold Arc at hAB hTB hYA
  refine exclude hg hr hv ![0,0,2,5] ![r 0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hAB,hTB,hYA]

theorem bad28 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Arc G r 2 3) (hTB : Arc G r 0 3) (hYAh : Fork G r 1 2) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hYAh
  unfold Arc at hAB hTB
  refine exclude hg hr hv ![0,16,16,5] ![u0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hAB,hTB]

theorem bad29 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Arc G r 2 3) (hTBh : Fork G r 0 3) (hYA : Arc G r 1 2) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hTBh
  unfold Arc at hAB hYA
  refine exclude hg hr hv ![16,0,2,20] ![u0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hAB,hYA]

theorem bad30 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Arc G r 2 3) (hTBh : Fork G r 0 3) (hYAh : Fork G r 1 2) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hTBh
  obtain ⟨u1,hu1,hx1,hy1⟩ := hYAh
  unfold Arc at hAB
  refine exclude hg hr hv ![16,32,32,20] ![u0,u1,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hu1,hx1,hy1,hAB]

theorem bad31 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Arc G r 2 3) (hTY : Arc G r 0 1) (hYA : Arc G r 1 2) : False := by
  unfold Arc at hAB hTY hYA
  refine exclude hg hr hv ![0,1,2,4] ![r 0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hAB,hTY,hYA]

theorem bad32 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hABh : Fork G r 2 3) (hAT : Arc G r 2 0) (hBY : Arc G r 3 1) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hABh
  unfold Arc at hAT hBY
  refine exclude hg hr hv ![4,8,16,16] ![u0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hAT,hBY]

theorem bad33 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hABh : Fork G r 2 3) (hAY : Arc G r 2 1) (hTB : Arc G r 0 3) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hABh
  unfold Arc at hAY hTB
  refine exclude hg hr hv ![0,4,16,17] ![u0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hAY,hTB]

theorem bad34 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hABh : Fork G r 2 3) (hAY : Arc G r 2 1) (hTBh : Fork G r 0 3) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hABh
  obtain ⟨u1,hu1,hx1,hy1⟩ := hTBh
  unfold Arc at hAY
  refine exclude hg hr hv ![32,4,16,48] ![u0,u1,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hu1,hx1,hy1,hAY]

theorem bad35 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hABh : Fork G r 2 3) (hBY : Arc G r 3 1) (hTA : Arc G r 0 2) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hABh
  unfold Arc at hBY hTA
  refine exclude hg hr hv ![0,8,17,16] ![u0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hBY,hTA]

theorem bad36 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hABh : Fork G r 2 3) (hBY : Arc G r 3 1) (hTAh : Fork G r 0 2) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hABh
  obtain ⟨u1,hu1,hx1,hy1⟩ := hTAh
  unfold Arc at hBY
  refine exclude hg hr hv ![32,8,48,16] ![u0,u1,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hu1,hx1,hy1,hBY]

theorem bad37 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hABh : Fork G r 2 3) (hBY : Arc G r 3 1) (hTBh : Fork G r 0 3) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hABh
  obtain ⟨u1,hu1,hx1,hy1⟩ := hTBh
  unfold Arc at hBY
  refine exclude hg hr hv ![32,8,16,48] ![u0,u1,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hu1,hx1,hy1,hBY]

theorem bad38 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hABh : Fork G r 2 3) (hTA : Arc G r 0 2) (hTY : Arc G r 0 1) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hABh
  unfold Arc at hTA hTY
  refine exclude hg hr hv ![0,1,17,16] ![u0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hTA,hTY]

theorem bad39 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hABh : Fork G r 2 3) (hTA : Arc G r 0 2) (hYA : Arc G r 1 2) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hABh
  unfold Arc at hTA hYA
  refine exclude hg hr hv ![0,0,19,16] ![u0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hTA,hYA]

theorem bad40 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hABh : Fork G r 2 3) (hTA : Arc G r 0 2) (hYAh : Fork G r 1 2) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hABh
  obtain ⟨u1,hu1,hx1,hy1⟩ := hYAh
  unfold Arc at hTA
  refine exclude hg hr hv ![0,32,49,16] ![u0,u1,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hu1,hx1,hy1,hTA]

theorem bad41 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hABh : Fork G r 2 3) (hTA : Arc G r 0 2) (hYB : Arc G r 1 3) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hABh
  unfold Arc at hTA hYB
  refine exclude hg hr hv ![0,0,17,18] ![u0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hTA,hYB]

theorem bad42 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hABh : Fork G r 2 3) (hTA : Arc G r 0 2) (hYBh : Fork G r 1 3) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hABh
  obtain ⟨u1,hu1,hx1,hy1⟩ := hYBh
  unfold Arc at hTA
  refine exclude hg hr hv ![0,32,17,48] ![u0,u1,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hu1,hx1,hy1,hTA]

theorem bad43 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hABh : Fork G r 2 3) (hTAh : Fork G r 0 2) (hTY : Arc G r 0 1) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hABh
  obtain ⟨u1,hu1,hx1,hy1⟩ := hTAh
  unfold Arc at hTY
  refine exclude hg hr hv ![32,1,48,16] ![u0,u1,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hu1,hx1,hy1,hTY]

theorem bad44 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hABh : Fork G r 2 3) (hTAh : Fork G r 0 2) (hYA : Arc G r 1 2) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hABh
  obtain ⟨u1,hu1,hx1,hy1⟩ := hTAh
  unfold Arc at hYA
  refine exclude hg hr hv ![32,0,50,16] ![u0,u1,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hu1,hx1,hy1,hYA]

theorem bad45 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hABh : Fork G r 2 3) (hTAh : Fork G r 0 2) (hYAh : Fork G r 1 2) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hABh
  obtain ⟨u1,hu1,hx1,hy1⟩ := hTAh
  obtain ⟨u2,hu2,hx2,hy2⟩ := hYAh
  refine exclude hg hr hv ![32,64,112,16] ![u0,u1,u2] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hu1,hx1,hy1,hu2,hx2,hy2]

theorem bad46 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hABh : Fork G r 2 3) (hTAh : Fork G r 0 2) (hYB : Arc G r 1 3) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hABh
  obtain ⟨u1,hu1,hx1,hy1⟩ := hTAh
  unfold Arc at hYB
  refine exclude hg hr hv ![32,0,48,18] ![u0,u1,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hu1,hx1,hy1,hYB]

theorem bad47 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hABh : Fork G r 2 3) (hTAh : Fork G r 0 2) (hYBh : Fork G r 1 3) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hABh
  obtain ⟨u1,hu1,hx1,hy1⟩ := hTAh
  obtain ⟨u2,hu2,hx2,hy2⟩ := hYBh
  refine exclude hg hr hv ![32,64,48,80] ![u0,u1,u2] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hu1,hx1,hy1,hu2,hx2,hy2]

theorem bad48 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hABh : Fork G r 2 3) (hTB : Arc G r 0 3) (hYA : Arc G r 1 2) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hABh
  unfold Arc at hTB hYA
  refine exclude hg hr hv ![0,0,18,17] ![u0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hTB,hYA]

theorem bad49 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hABh : Fork G r 2 3) (hTB : Arc G r 0 3) (hYAh : Fork G r 1 2) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hABh
  obtain ⟨u1,hu1,hx1,hy1⟩ := hYAh
  unfold Arc at hTB
  refine exclude hg hr hv ![0,32,48,17] ![u0,u1,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hu1,hx1,hy1,hTB]

theorem bad50 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hABh : Fork G r 2 3) (hTBh : Fork G r 0 3) (hYA : Arc G r 1 2) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hABh
  obtain ⟨u1,hu1,hx1,hy1⟩ := hTBh
  unfold Arc at hYA
  refine exclude hg hr hv ![32,0,18,48] ![u0,u1,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hu1,hx1,hy1,hYA]

theorem bad51 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hABh : Fork G r 2 3) (hTBh : Fork G r 0 3) (hYAh : Fork G r 1 2) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hABh
  obtain ⟨u1,hu1,hx1,hy1⟩ := hTBh
  obtain ⟨u2,hu2,hx2,hy2⟩ := hYAh
  refine exclude hg hr hv ![32,64,80,48] ![u0,u1,u2] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hu1,hx1,hy1,hu2,hx2,hy2]

theorem bad52 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hABh : Fork G r 2 3) (hTY : Arc G r 0 1) (hYAh : Fork G r 1 2) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hABh
  obtain ⟨u1,hu1,hx1,hy1⟩ := hYAh
  unfold Arc at hTY
  refine exclude hg hr hv ![0,33,48,16] ![u0,u1,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hu1,hx1,hy1,hTY]

theorem bad53 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAT : Arc G r 2 0) (hBA : Arc G r 3 2) (hBY : Arc G r 3 1) : False := by
  unfold Arc at hAT hBA hBY
  refine exclude hg hr hv ![4,8,8,0] ![r 0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hAT,hBA,hBY]

theorem bad54 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAT : Arc G r 2 0) (hBA : Arc G r 3 2) (hYB : Arc G r 1 3) : False := by
  unfold Arc at hAT hBA hYB
  refine exclude hg hr hv ![4,0,8,2] ![r 0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hAT,hBA,hYB]

theorem bad55 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAT : Arc G r 2 0) (hBA : Arc G r 3 2) (hYBh : Fork G r 1 3) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hYBh
  unfold Arc at hAT hBA
  refine exclude hg hr hv ![4,16,8,16] ![u0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hAT,hBA]

theorem bad56 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAY : Arc G r 2 1) (hBA : Arc G r 3 2) (hTB : Arc G r 0 3) : False := by
  unfold Arc at hAY hBA hTB
  refine exclude hg hr hv ![0,4,8,1] ![r 0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hAY,hBA,hTB]

theorem bad57 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAY : Arc G r 2 1) (hTA : Arc G r 0 2) (hYB : Arc G r 1 3) : False := by
  unfold Arc at hAY hTA hYB
  refine exclude hg hr hv ![0,4,1,2] ![r 0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hAY,hTA,hYB]

theorem bad58 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAY : Arc G r 2 1) (hTY : Arc G r 0 1) (hYB : Arc G r 1 3) : False := by
  unfold Arc at hAY hTY hYB
  refine exclude hg hr hv ![0,5,0,2] ![r 0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hAY,hTY,hYB]

theorem bad59 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arc G r 3 2) (hBY : Arc G r 3 1) (hTA : Arc G r 0 2) : False := by
  unfold Arc at hBA hBY hTA
  refine exclude hg hr hv ![0,8,9,0] ![r 0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hBA,hBY,hTA]

theorem bad60 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arc G r 3 2) (hBY : Arc G r 3 1) (hTAh : Fork G r 0 2) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hTAh
  unfold Arc at hBA hBY
  refine exclude hg hr hv ![16,8,24,0] ![u0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hBA,hBY]

theorem bad61 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arc G r 3 2) (hTA : Arc G r 0 2) (hTY : Arc G r 0 1) : False := by
  unfold Arc at hBA hTA hTY
  refine exclude hg hr hv ![0,1,9,0] ![r 0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hBA,hTA,hTY]

theorem bad62 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arc G r 3 2) (hTA : Arc G r 0 2) (hYA : Arc G r 1 2) : False := by
  unfold Arc at hBA hTA hYA
  refine exclude hg hr hv ![0,0,11,0] ![r 0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hBA,hTA,hYA]

theorem bad63 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arc G r 3 2) (hTA : Arc G r 0 2) (hYAh : Fork G r 1 2) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hYAh
  unfold Arc at hBA hTA
  refine exclude hg hr hv ![0,16,25,0] ![u0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hBA,hTA]

theorem bad64 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arc G r 3 2) (hTA : Arc G r 0 2) (hYB : Arc G r 1 3) : False := by
  unfold Arc at hBA hTA hYB
  refine exclude hg hr hv ![0,0,9,2] ![r 0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hBA,hTA,hYB]

theorem bad65 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arc G r 3 2) (hTA : Arc G r 0 2) (hYBh : Fork G r 1 3) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hYBh
  unfold Arc at hBA hTA
  refine exclude hg hr hv ![0,16,9,16] ![u0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hBA,hTA]

theorem bad66 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arc G r 3 2) (hTAh : Fork G r 0 2) (hTY : Arc G r 0 1) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hTAh
  unfold Arc at hBA hTY
  refine exclude hg hr hv ![16,1,24,0] ![u0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hBA,hTY]

theorem bad67 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arc G r 3 2) (hTAh : Fork G r 0 2) (hYA : Arc G r 1 2) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hTAh
  unfold Arc at hBA hYA
  refine exclude hg hr hv ![16,0,26,0] ![u0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hBA,hYA]

theorem bad68 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arc G r 3 2) (hTAh : Fork G r 0 2) (hYAh : Fork G r 1 2) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hTAh
  obtain ⟨u1,hu1,hx1,hy1⟩ := hYAh
  unfold Arc at hBA
  refine exclude hg hr hv ![16,32,56,0] ![u0,u1,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hu1,hx1,hy1,hBA]

theorem bad69 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arc G r 3 2) (hTAh : Fork G r 0 2) (hYB : Arc G r 1 3) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hTAh
  unfold Arc at hBA hYB
  refine exclude hg hr hv ![16,0,24,2] ![u0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hBA,hYB]

theorem bad70 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arc G r 3 2) (hTAh : Fork G r 0 2) (hYBh : Fork G r 1 3) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hTAh
  obtain ⟨u1,hu1,hx1,hy1⟩ := hYBh
  unfold Arc at hBA
  refine exclude hg hr hv ![16,32,24,32] ![u0,u1,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hu1,hx1,hy1,hBA]

theorem bad71 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arc G r 3 2) (hTY : Arc G r 0 1) (hYAh : Fork G r 1 2) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hYAh
  unfold Arc at hBA hTY
  refine exclude hg hr hv ![0,17,24,0] ![u0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hBA,hTY]

theorem bad72 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBA : Arc G r 3 2) (hTY : Arc G r 0 1) (hYB : Arc G r 1 3) : False := by
  unfold Arc at hBA hTY hYB
  refine exclude hg hr hv ![0,1,8,2] ![r 0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hBA,hTY,hYB]

theorem bad73 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBT : Arc G r 3 0) (hBY : Arc G r 3 1) (hTA : Arc G r 0 2) : False := by
  unfold Arc at hBT hBY hTA
  refine exclude hg hr hv ![8,8,1,0] ![r 0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hBT,hBY,hTA]

theorem bad74 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBT : Arc G r 3 0) (hTA : Arc G r 0 2) (hYA : Arc G r 1 2) : False := by
  unfold Arc at hBT hTA hYA
  refine exclude hg hr hv ![8,0,3,0] ![r 0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hBT,hTA,hYA]

theorem bad75 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBT : Arc G r 3 0) (hTA : Arc G r 0 2) (hYAh : Fork G r 1 2) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hYAh
  unfold Arc at hBT hTA
  refine exclude hg hr hv ![8,16,17,0] ![u0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hBT,hTA]

theorem bad76 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBT : Arc G r 3 0) (hTA : Arc G r 0 2) (hYB : Arc G r 1 3) : False := by
  unfold Arc at hBT hTA hYB
  refine exclude hg hr hv ![8,0,1,2] ![r 0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hBT,hTA,hYB]

theorem bad77 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBT : Arc G r 3 0) (hTA : Arc G r 0 2) (hYBh : Fork G r 1 3) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hYBh
  unfold Arc at hBT hTA
  refine exclude hg hr hv ![8,16,1,16] ![u0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hBT,hTA]

theorem bad78 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBY : Arc G r 3 1) (hTA : Arc G r 0 2) (hTBh : Fork G r 0 3) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hTBh
  unfold Arc at hBY hTA
  refine exclude hg hr hv ![16,8,1,16] ![u0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hBY,hTA]

theorem bad79 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBY : Arc G r 3 1) (hTA : Arc G r 0 2) (hYAh : Fork G r 1 2) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hYAh
  unfold Arc at hBY hTA
  refine exclude hg hr hv ![0,24,17,0] ![u0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hBY,hTA]

theorem bad80 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBY : Arc G r 3 1) (hTAh : Fork G r 0 2) (hYAh : Fork G r 1 2) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hTAh
  obtain ⟨u1,hu1,hx1,hy1⟩ := hYAh
  unfold Arc at hBY
  refine exclude hg hr hv ![16,40,48,0] ![u0,u1,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hu1,hx1,hy1,hBY]

theorem bad81 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hTA : Arc G r 0 2) (hTB : Arc G r 0 3) (hYA : Arc G r 1 2) : False := by
  unfold Arc at hTA hTB hYA
  refine exclude hg hr hv ![0,0,3,1] ![r 0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hTA,hTB,hYA]

theorem bad82 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hTA : Arc G r 0 2) (hTB : Arc G r 0 3) (hYAh : Fork G r 1 2) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hYAh
  unfold Arc at hTA hTB
  refine exclude hg hr hv ![0,16,17,1] ![u0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hTA,hTB]

theorem bad83 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hTA : Arc G r 0 2) (hTBh : Fork G r 0 3) (hYA : Arc G r 1 2) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hTBh
  unfold Arc at hTA hYA
  refine exclude hg hr hv ![16,0,3,16] ![u0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hTA,hYA]

theorem bad84 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hTA : Arc G r 0 2) (hTBh : Fork G r 0 3) (hYAh : Fork G r 1 2) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hTBh
  obtain ⟨u1,hu1,hx1,hy1⟩ := hYAh
  unfold Arc at hTA
  refine exclude hg hr hv ![16,32,33,16] ![u0,u1,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hu1,hx1,hy1,hTA]

theorem bad85 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hTA : Arc G r 0 2) (hYAh : Fork G r 1 2) (hYBh : Fork G r 1 3) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hYAh
  obtain ⟨u1,hu1,hx1,hy1⟩ := hYBh
  unfold Arc at hTA
  refine exclude hg hr hv ![0,48,17,32] ![u0,u1,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hu1,hx1,hy1,hTA]

theorem bad86 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hTAh : Fork G r 0 2) (hTB : Arc G r 0 3) (hYA : Arc G r 1 2) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hTAh
  unfold Arc at hTB hYA
  refine exclude hg hr hv ![16,0,18,1] ![u0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hTB,hYA]

theorem bad87 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hTAh : Fork G r 0 2) (hTB : Arc G r 0 3) (hYAh : Fork G r 1 2) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hTAh
  obtain ⟨u1,hu1,hx1,hy1⟩ := hYAh
  unfold Arc at hTB
  refine exclude hg hr hv ![16,32,48,1] ![u0,u1,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hu1,hx1,hy1,hTB]

theorem bad88 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hTAh : Fork G r 0 2) (hYAh : Fork G r 1 2) (hYBh : Fork G r 1 3) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hTAh
  obtain ⟨u1,hu1,hx1,hy1⟩ := hYAh
  obtain ⟨u2,hu2,hx2,hy2⟩ := hYBh
  refine exclude hg hr hv ![16,96,48,64] ![u0,u1,u2] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hu1,hx1,hy1,hu2,hx2,hy2]

theorem bad89 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hTY : Arc G r 0 1) (hYA : Arc G r 1 2) (hYB : Arc G r 1 3) : False := by
  unfold Arc at hTY hYA hYB
  refine exclude hg hr hv ![0,1,2,2] ![r 0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hTY,hYA,hYB]

theorem bad90 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hTY : Arc G r 0 1) (hYAh : Fork G r 1 2) (hYB : Arc G r 1 3) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hYAh
  unfold Arc at hTY hYB
  refine exclude hg hr hv ![0,17,16,2] ![u0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hTY,hYB]

theorem bad91 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBT : Arc G r 3 0) (hBY : Arc G r 3 1) (hTAh : Fork G r 0 2) (hYA : Arc G r 1 2) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hTAh
  unfold Arc at hBT hBY hYA
  refine exclude hg hr hv ![24,8,18,0] ![u0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hBT,hBY,hYA]

theorem bad92 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBT : Arc G r 3 0) (hTAh : Fork G r 0 2) (hYA : Arc G r 1 2) (hYB : Arc G r 1 3) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hTAh
  unfold Arc at hBT hYA hYB
  refine exclude hg hr hv ![24,0,18,2] ![u0,r 0,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hBT,hYA,hYB]

theorem bad93 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBT : Arc G r 3 0) (hTAh : Fork G r 0 2) (hYA : Arc G r 1 2) (hYBh : Fork G r 1 3) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hTAh
  obtain ⟨u1,hu1,hx1,hy1⟩ := hYBh
  unfold Arc at hBT hYA
  refine exclude hg hr hv ![24,32,18,32] ![u0,u1,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hu1,hx1,hy1,hBT,hYA]

theorem bad94 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBT : Arc G r 3 0) (hTAh : Fork G r 0 2) (hYAh : Fork G r 1 2) (hYB : Arc G r 1 3) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hTAh
  obtain ⟨u1,hu1,hx1,hy1⟩ := hYAh
  unfold Arc at hBT hYB
  refine exclude hg hr hv ![24,32,48,2] ![u0,u1,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hu1,hx1,hy1,hBT,hYB]

theorem bad95 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBY : Arc G r 3 1) (hTAh : Fork G r 0 2) (hTBh : Fork G r 0 3) (hYA : Arc G r 1 2) : False := by
  obtain ⟨u0,hu0,hx0,hy0⟩ := hTAh
  obtain ⟨u1,hu1,hx1,hy1⟩ := hTBh
  unfold Arc at hBY hYA
  refine exclude hg hr hv ![48,8,18,32] ![u0,u1,r 0] ?_ (by decide +kernel)
  simp +decide [Uses,Fin.forall_fin_succ,hu0,hx0,hy0,hu1,hx1,hy1,hBY,hYA]

end

-- Resolve the path implications. Every branch either supplies the
-- three cuts for one alternative or invokes a forbidden configuration.
set_option maxHeartbeats 10000000
set_option maxRecDepth 5000

theorem necessary : Formula.Necessary F C := by
  intro n G hg r hr hv
  apply holds_of_goal
  exact Classical.byCases (p := Arc G r 0 1)
    (fun hTY =>
      Classical.byCases (p := Fork G r 1 2)
      (fun hYAh =>
        Classical.byCases (p := Arc G r 2 3)
        (fun hAB =>
          Classical.byCases (p := Arc G r 0 2)
          (fun hTA => False.elim (bad24 hg hr hv hAB hTA hYAh))
          (fun hTA =>
            Classical.byCases (p := Arc G r 0 3)
            (fun hTB => False.elim (bad9 hg hr hv hTB hTY))
            (fun hTB =>
              Classical.byCases (p := Arc G r 1 0)
              (fun hYT => False.elim (bad1 hg hr hv hYT))
              (fun hYT =>
                Classical.byCases (p := Arc G r 1 2)
                (fun hYA => False.elim (bad31 hg hr hv hAB hTY hYA))
                (fun hYA =>
                  Classical.byCases (p := Arc G r 1 3)
                  (fun hYB => False.elim (bad90 hg hr hv hTY hYAh hYB))
                  (fun hYB =>
                    Classical.byCases (p := Arc G r 2 0)
                    (fun hAT => False.elim (bad4 hg hr hv hAT hYAh))
                    (fun hAT =>
                      Classical.byCases (p := Arc G r 3 0)
                      (fun hBT => False.elim (bad6 hg hr hv hBT hTY))
                      (fun hBT =>
                        Classical.byCases (p := Arc G r 3 1)
                        (fun hBY => False.elim (bad8 hg hr hv hBY hTY))
                        (fun hBY =>
                          Classical.byCases (p := Arc G r 3 2)
                          (fun hBA => False.elim (bad71 hg hr hv hBA hTY hYAh))
                          (fun hBA =>
                            Classical.byCases (p := Fork G r 0 1)
                            (fun hTYh => False.elim (bad0 hg hr hv hTYh))
                            (fun hTYh =>
                              Classical.byCases (p := Fork G r 0 2)
                              (fun hTAh => False.elim (bad26 hg hr hv hAB hTAh hYAh))
                              (fun hTAh =>
                                Classical.byCases (p := Fork G r 0 3)
                                (fun hTBh => False.elim (bad12 hg hr hv hTBh hTY))
                                (fun hTBh =>
                                  Classical.byCases (p := Fork G r 1 3)
                                  (fun hYBh => False.elim (bad15 hg hr hv hTY hYBh))
                                  (fun hYBh =>
                                    Classical.byCases (p := Fork G r 2 3)
                                    (fun hABh => False.elim (bad52 hg hr hv hABh hTY hYAh))
                                    (fun hABh => good25 hr hABh hAT hBA hBT hBY hTA hTAh hTB hTBh hTYh hYA hYB hYBh hYT)))))))))))))))
        (fun hAB =>
          Classical.byCases (p := Arc G r 0 3)
          (fun hTB => False.elim (bad9 hg hr hv hTB hTY))
          (fun hTB =>
            Classical.byCases (p := Arc G r 1 0)
            (fun hYT => False.elim (bad1 hg hr hv hYT))
            (fun hYT =>
              Classical.byCases (p := Arc G r 1 3)
              (fun hYB => False.elim (bad90 hg hr hv hTY hYAh hYB))
              (fun hYB =>
                Classical.byCases (p := Arc G r 2 0)
                (fun hAT => False.elim (bad4 hg hr hv hAT hYAh))
                (fun hAT =>
                  Classical.byCases (p := Arc G r 3 0)
                  (fun hBT => False.elim (bad6 hg hr hv hBT hTY))
                  (fun hBT =>
                    Classical.byCases (p := Arc G r 3 1)
                    (fun hBY => False.elim (bad8 hg hr hv hBY hTY))
                    (fun hBY =>
                      Classical.byCases (p := Arc G r 3 2)
                      (fun hBA => False.elim (bad71 hg hr hv hBA hTY hYAh))
                      (fun hBA =>
                        Classical.byCases (p := Fork G r 0 1)
                        (fun hTYh => False.elim (bad0 hg hr hv hTYh))
                        (fun hTYh =>
                          Classical.byCases (p := Fork G r 0 3)
                          (fun hTBh => False.elim (bad12 hg hr hv hTBh hTY))
                          (fun hTBh =>
                            Classical.byCases (p := Fork G r 1 3)
                            (fun hYBh => False.elim (bad15 hg hr hv hTY hYBh))
                            (fun hYBh =>
                              Classical.byCases (p := Fork G r 2 3)
                              (fun hABh => False.elim (bad52 hg hr hv hABh hTY hYAh))
                              (fun hABh =>
                                Classical.byCases (p := Arc G r 2 1)
                                (fun hAY =>
                                  Classical.byCases (p := Fork G r 0 2)
                                  (fun hTAh => False.elim (bad5 hg hr hv hAY hTAh))
                                  (fun hTAh => good15 hr hAB hABh hAT hBA hBT hBY hTAh hTB hTBh hTYh hYB hYBh hYT))
                                (fun hAY => good13 hr hAB hABh hAT hAY hBA hBT hBY hTB hTBh hTYh hYB hYBh hYT))))))))))))))
      (fun hYAh =>
        Classical.byCases (p := Arc G r 2 1)
        (fun hAY =>
          Classical.byCases (p := Arc G r 0 2)
          (fun hTA =>
            Classical.byCases (p := Arc G r 0 3)
            (fun hTB => False.elim (bad9 hg hr hv hTB hTY))
            (fun hTB =>
              Classical.byCases (p := Arc G r 1 0)
              (fun hYT => False.elim (bad1 hg hr hv hYT))
              (fun hYT =>
                Classical.byCases (p := Arc G r 1 3)
                (fun hYB => False.elim (bad57 hg hr hv hAY hTA hYB))
                (fun hYB =>
                  Classical.byCases (p := Arc G r 2 0)
                  (fun hAT => False.elim (bad2 hg hr hv hAT hAY))
                  (fun hAT =>
                    Classical.byCases (p := Arc G r 2 3)
                    (fun hAB => False.elim (bad17 hg hr hv hAB hAY hTA))
                    (fun hAB =>
                      Classical.byCases (p := Arc G r 3 0)
                      (fun hBT => False.elim (bad6 hg hr hv hBT hTY))
                      (fun hBT =>
                        Classical.byCases (p := Arc G r 3 1)
                        (fun hBY => False.elim (bad8 hg hr hv hBY hTY))
                        (fun hBY =>
                          Classical.byCases (p := Arc G r 3 2)
                          (fun hBA => False.elim (bad61 hg hr hv hBA hTA hTY))
                          (fun hBA =>
                            Classical.byCases (p := Fork G r 0 1)
                            (fun hTYh => False.elim (bad0 hg hr hv hTYh))
                            (fun hTYh =>
                              Classical.byCases (p := Fork G r 0 2)
                              (fun hTAh => False.elim (bad5 hg hr hv hAY hTAh))
                              (fun hTAh =>
                                Classical.byCases (p := Fork G r 0 3)
                                (fun hTBh => False.elim (bad12 hg hr hv hTBh hTY))
                                (fun hTBh =>
                                  Classical.byCases (p := Fork G r 1 3)
                                  (fun hYBh => False.elim (bad15 hg hr hv hTY hYBh))
                                  (fun hYBh =>
                                    Classical.byCases (p := Fork G r 2 3)
                                    (fun hABh => False.elim (bad38 hg hr hv hABh hTA hTY))
                                    (fun hABh => good15 hr hAB hABh hAT hBA hBT hBY hTAh hTB hTBh hTYh hYB hYBh hYT))))))))))))))
          (fun hTA =>
            Classical.byCases (p := Arc G r 0 3)
            (fun hTB => False.elim (bad9 hg hr hv hTB hTY))
            (fun hTB =>
              Classical.byCases (p := Arc G r 1 0)
              (fun hYT => False.elim (bad1 hg hr hv hYT))
              (fun hYT =>
                Classical.byCases (p := Arc G r 1 3)
                (fun hYB => False.elim (bad58 hg hr hv hAY hTY hYB))
                (fun hYB =>
                  Classical.byCases (p := Arc G r 2 0)
                  (fun hAT => False.elim (bad2 hg hr hv hAT hAY))
                  (fun hAT =>
                    Classical.byCases (p := Arc G r 3 0)
                    (fun hBT => False.elim (bad6 hg hr hv hBT hTY))
                    (fun hBT =>
                      Classical.byCases (p := Arc G r 3 1)
                      (fun hBY => False.elim (bad8 hg hr hv hBY hTY))
                      (fun hBY =>
                        Classical.byCases (p := Fork G r 0 1)
                        (fun hTYh => False.elim (bad0 hg hr hv hTYh))
                        (fun hTYh =>
                          Classical.byCases (p := Fork G r 0 2)
                          (fun hTAh => False.elim (bad5 hg hr hv hAY hTAh))
                          (fun hTAh =>
                            Classical.byCases (p := Fork G r 0 3)
                            (fun hTBh => False.elim (bad12 hg hr hv hTBh hTY))
                            (fun hTBh =>
                              Classical.byCases (p := Fork G r 1 3)
                              (fun hYBh => False.elim (bad15 hg hr hv hTY hYBh))
                              (fun hYBh =>
                                Classical.byCases (p := Arc G r 1 2)
                                (fun hYA =>
                                  Classical.byCases (p := Arc G r 2 3)
                                  (fun hAB => False.elim (bad31 hg hr hv hAB hTY hYA))
                                  (fun hAB => good20 hr hAB hAT hBT hBY hTA hTAh hTB hTBh hTYh hYAh hYB hYBh hYT))
                                (fun hYA => good22 hr hAT hBT hBY hTA hTAh hTB hTBh hTYh hYA hYAh hYB hYBh hYT)))))))))))))
        (fun hAY =>
          Classical.byCases (p := Arc G r 1 2)
          (fun hYA =>
            Classical.byCases (p := Arc G r 0 3)
            (fun hTB => False.elim (bad9 hg hr hv hTB hTY))
            (fun hTB =>
              Classical.byCases (p := Arc G r 1 0)
              (fun hYT => False.elim (bad1 hg hr hv hYT))
              (fun hYT =>
                Classical.byCases (p := Arc G r 1 3)
                (fun hYB => False.elim (bad89 hg hr hv hTY hYA hYB))
                (fun hYB =>
                  Classical.byCases (p := Arc G r 2 0)
                  (fun hAT => False.elim (bad3 hg hr hv hAT hYA))
                  (fun hAT =>
                    Classical.byCases (p := Arc G r 2 3)
                    (fun hAB => False.elim (bad31 hg hr hv hAB hTY hYA))
                    (fun hAB =>
                      Classical.byCases (p := Arc G r 3 0)
                      (fun hBT => False.elim (bad6 hg hr hv hBT hTY))
                      (fun hBT =>
                        Classical.byCases (p := Arc G r 3 1)
                        (fun hBY => False.elim (bad8 hg hr hv hBY hTY))
                        (fun hBY =>
                          Classical.byCases (p := Fork G r 0 1)
                          (fun hTYh => False.elim (bad0 hg hr hv hTYh))
                          (fun hTYh =>
                            Classical.byCases (p := Fork G r 0 3)
                            (fun hTBh => False.elim (bad12 hg hr hv hTBh hTY))
                            (fun hTBh =>
                              Classical.byCases (p := Fork G r 1 3)
                              (fun hYBh => False.elim (bad15 hg hr hv hTY hYBh))
                              (fun hYBh =>
                                Classical.byCases (p := Arc G r 0 2)
                                (fun hTA =>
                                  Classical.byCases (p := Arc G r 3 2)
                                  (fun hBA => False.elim (bad61 hg hr hv hBA hTA hTY))
                                  (fun hBA =>
                                    Classical.byCases (p := Fork G r 2 3)
                                    (fun hABh => False.elim (bad38 hg hr hv hABh hTA hTY))
                                    (fun hABh => good13 hr hAB hABh hAT hAY hBA hBT hBY hTB hTBh hTYh hYB hYBh hYT)))
                                (fun hTA =>
                                  Classical.byCases (p := Fork G r 0 2)
                                  (fun hTAh =>
                                    Classical.byCases (p := Arc G r 3 2)
                                    (fun hBA => False.elim (bad66 hg hr hv hBA hTAh hTY))
                                    (fun hBA =>
                                      Classical.byCases (p := Fork G r 2 3)
                                      (fun hABh => False.elim (bad43 hg hr hv hABh hTAh hTY))
                                      (fun hABh => good13 hr hAB hABh hAT hAY hBA hBT hBY hTB hTBh hTYh hYB hYBh hYT)))
                                  (fun hTAh => good20 hr hAB hAT hBT hBY hTA hTAh hTB hTBh hTYh hYAh hYB hYBh hYT)))))))))))))
          (fun hYA =>
            Classical.byCases (p := Arc G r 3 2)
            (fun hBA =>
              Classical.byCases (p := Arc G r 0 2)
              (fun hTA => False.elim (bad61 hg hr hv hBA hTA hTY))
              (fun hTA =>
                Classical.byCases (p := Arc G r 0 3)
                (fun hTB => False.elim (bad9 hg hr hv hTB hTY))
                (fun hTB =>
                  Classical.byCases (p := Arc G r 1 0)
                  (fun hYT => False.elim (bad1 hg hr hv hYT))
                  (fun hYT =>
                    Classical.byCases (p := Arc G r 1 3)
                    (fun hYB => False.elim (bad72 hg hr hv hBA hTY hYB))
                    (fun hYB =>
                      Classical.byCases (p := Arc G r 3 0)
                      (fun hBT => False.elim (bad6 hg hr hv hBT hTY))
                      (fun hBT =>
                        Classical.byCases (p := Arc G r 3 1)
                        (fun hBY => False.elim (bad8 hg hr hv hBY hTY))
                        (fun hBY =>
                          Classical.byCases (p := Fork G r 0 1)
                          (fun hTYh => False.elim (bad0 hg hr hv hTYh))
                          (fun hTYh =>
                            Classical.byCases (p := Fork G r 0 2)
                            (fun hTAh => False.elim (bad66 hg hr hv hBA hTAh hTY))
                            (fun hTAh =>
                              Classical.byCases (p := Fork G r 0 3)
                              (fun hTBh => False.elim (bad12 hg hr hv hTBh hTY))
                              (fun hTBh =>
                                Classical.byCases (p := Fork G r 1 3)
                                (fun hYBh => False.elim (bad15 hg hr hv hTY hYBh))
                                (fun hYBh => good24 hr hAY hBT hBY hTA hTAh hTB hTBh hTYh hYA hYAh hYB hYBh hYT)))))))))))
            (fun hBA =>
              Classical.byCases (p := Arc G r 0 3)
              (fun hTB => False.elim (bad9 hg hr hv hTB hTY))
              (fun hTB =>
                Classical.byCases (p := Arc G r 1 0)
                (fun hYT => False.elim (bad1 hg hr hv hYT))
                (fun hYT =>
                  Classical.byCases (p := Arc G r 3 0)
                  (fun hBT => False.elim (bad6 hg hr hv hBT hTY))
                  (fun hBT =>
                    Classical.byCases (p := Arc G r 3 1)
                    (fun hBY => False.elim (bad8 hg hr hv hBY hTY))
                    (fun hBY =>
                      Classical.byCases (p := Fork G r 0 1)
                      (fun hTYh => False.elim (bad0 hg hr hv hTYh))
                      (fun hTYh =>
                        Classical.byCases (p := Fork G r 0 3)
                        (fun hTBh => False.elim (bad12 hg hr hv hTBh hTY))
                        (fun hTBh =>
                          Classical.byCases (p := Fork G r 1 3)
                          (fun hYBh => False.elim (bad15 hg hr hv hTY hYBh))
                          (fun hYBh =>
                            Classical.byCases (p := Fork G r 2 3)
                            (fun hABh =>
                              Classical.byCases (p := Arc G r 0 2)
                              (fun hTA => False.elim (bad38 hg hr hv hABh hTA hTY))
                              (fun hTA =>
                                Classical.byCases (p := Fork G r 0 2)
                                (fun hTAh => False.elim (bad43 hg hr hv hABh hTAh hTY))
                                (fun hTAh => good23 hr hAY hBA hBT hBY hTA hTAh hTB hTBh hTYh hYA hYAh hYBh hYT)))
                            (fun hABh => good9 hr hABh hAY hBA hBT hBY hTB hTBh hTYh hYA hYAh hYBh hYT)))))))))))))
    (fun hTY =>
      Classical.byCases (p := Arc G r 0 2)
      (fun hTA =>
        Classical.byCases (p := Fork G r 1 2)
        (fun hYAh =>
          Classical.byCases (p := Arc G r 0 3)
          (fun hTB => False.elim (bad82 hg hr hv hTA hTB hYAh))
          (fun hTB =>
            Classical.byCases (p := Arc G r 1 0)
            (fun hYT => False.elim (bad1 hg hr hv hYT))
            (fun hYT =>
              Classical.byCases (p := Arc G r 2 0)
              (fun hAT => False.elim (bad4 hg hr hv hAT hYAh))
              (fun hAT =>
                Classical.byCases (p := Arc G r 2 3)
                (fun hAB => False.elim (bad24 hg hr hv hAB hTA hYAh))
                (fun hAB =>
                  Classical.byCases (p := Arc G r 3 0)
                  (fun hBT => False.elim (bad75 hg hr hv hBT hTA hYAh))
                  (fun hBT =>
                    Classical.byCases (p := Arc G r 3 1)
                    (fun hBY => False.elim (bad79 hg hr hv hBY hTA hYAh))
                    (fun hBY =>
                      Classical.byCases (p := Arc G r 3 2)
                      (fun hBA => False.elim (bad63 hg hr hv hBA hTA hYAh))
                      (fun hBA =>
                        Classical.byCases (p := Fork G r 0 1)
                        (fun hTYh => False.elim (bad0 hg hr hv hTYh))
                        (fun hTYh =>
                          Classical.byCases (p := Fork G r 0 3)
                          (fun hTBh => False.elim (bad84 hg hr hv hTA hTBh hYAh))
                          (fun hTBh =>
                            Classical.byCases (p := Fork G r 1 3)
                            (fun hYBh => False.elim (bad85 hg hr hv hTA hYAh hYBh))
                            (fun hYBh =>
                              Classical.byCases (p := Fork G r 2 3)
                              (fun hABh => False.elim (bad40 hg hr hv hABh hTA hYAh))
                              (fun hABh =>
                                Classical.byCases (p := Arc G r 2 1)
                                (fun hAY =>
                                  Classical.byCases (p := Arc G r 1 3)
                                  (fun hYB => False.elim (bad57 hg hr hv hAY hTA hYB))
                                  (fun hYB =>
                                    Classical.byCases (p := Fork G r 0 2)
                                    (fun hTAh => False.elim (bad5 hg hr hv hAY hTAh))
                                    (fun hTAh => good15 hr hAB hABh hAT hBA hBT hBY hTAh hTB hTBh hTYh hYB hYBh hYT)))
                                (fun hAY => good12 hr hAB hABh hAT hAY hBA hBT hBY hTB hTBh hTY hTYh hYBh hYT)))))))))))))
        (fun hYAh =>
          Classical.byCases (p := Arc G r 1 2)
          (fun hYA =>
            Classical.byCases (p := Arc G r 0 3)
            (fun hTB => False.elim (bad81 hg hr hv hTA hTB hYA))
            (fun hTB =>
              Classical.byCases (p := Arc G r 1 0)
              (fun hYT => False.elim (bad1 hg hr hv hYT))
              (fun hYT =>
                Classical.byCases (p := Arc G r 2 0)
                (fun hAT => False.elim (bad3 hg hr hv hAT hYA))
                (fun hAT =>
                  Classical.byCases (p := Arc G r 2 3)
                  (fun hAB => False.elim (bad23 hg hr hv hAB hTA hYA))
                  (fun hAB =>
                    Classical.byCases (p := Arc G r 3 0)
                    (fun hBT => False.elim (bad74 hg hr hv hBT hTA hYA))
                    (fun hBT =>
                      Classical.byCases (p := Arc G r 3 2)
                      (fun hBA => False.elim (bad62 hg hr hv hBA hTA hYA))
                      (fun hBA =>
                        Classical.byCases (p := Fork G r 0 1)
                        (fun hTYh => False.elim (bad0 hg hr hv hTYh))
                        (fun hTYh =>
                          Classical.byCases (p := Fork G r 0 3)
                          (fun hTBh => False.elim (bad83 hg hr hv hTA hTBh hYA))
                          (fun hTBh =>
                            Classical.byCases (p := Fork G r 2 3)
                            (fun hABh => False.elim (bad39 hg hr hv hABh hTA hYA))
                            (fun hABh =>
                              Classical.byCases (p := Arc G r 2 1)
                              (fun hAY =>
                                Classical.byCases (p := Arc G r 1 3)
                                (fun hYB => False.elim (bad57 hg hr hv hAY hTA hYB))
                                (fun hYB =>
                                  Classical.byCases (p := Fork G r 0 2)
                                  (fun hTAh => False.elim (bad5 hg hr hv hAY hTAh))
                                  (fun hTAh => good16 hr hAB hABh hAT hBA hBT hTAh hTB hTBh hTY hTYh hYAh hYB hYT)))
                              (fun hAY => good3 hr hAB hABh hAT hAY hBA hBT hTB hTBh hTY hTYh hYAh hYT)))))))))))
          (fun hYA =>
            Classical.byCases (p := Arc G r 3 1)
            (fun hBY =>
              Classical.byCases (p := Arc G r 2 1)
              (fun hAY =>
                Classical.byCases (p := Arc G r 0 3)
                (fun hTB => False.elim (bad7 hg hr hv hBY hTB))
                (fun hTB =>
                  Classical.byCases (p := Arc G r 1 0)
                  (fun hYT => False.elim (bad1 hg hr hv hYT))
                  (fun hYT =>
                    Classical.byCases (p := Arc G r 1 3)
                    (fun hYB => False.elim (bad57 hg hr hv hAY hTA hYB))
                    (fun hYB =>
                      Classical.byCases (p := Arc G r 2 0)
                      (fun hAT => False.elim (bad2 hg hr hv hAT hAY))
                      (fun hAT =>
                        Classical.byCases (p := Arc G r 2 3)
                        (fun hAB => False.elim (bad17 hg hr hv hAB hAY hTA))
                        (fun hAB =>
                          Classical.byCases (p := Arc G r 3 0)
                          (fun hBT => False.elim (bad73 hg hr hv hBT hBY hTA))
                          (fun hBT =>
                            Classical.byCases (p := Arc G r 3 2)
                            (fun hBA => False.elim (bad59 hg hr hv hBA hBY hTA))
                            (fun hBA =>
                              Classical.byCases (p := Fork G r 0 1)
                              (fun hTYh => False.elim (bad0 hg hr hv hTYh))
                              (fun hTYh =>
                                Classical.byCases (p := Fork G r 0 2)
                                (fun hTAh => False.elim (bad5 hg hr hv hAY hTAh))
                                (fun hTAh =>
                                  Classical.byCases (p := Fork G r 0 3)
                                  (fun hTBh => False.elim (bad78 hg hr hv hBY hTA hTBh))
                                  (fun hTBh =>
                                    Classical.byCases (p := Fork G r 2 3)
                                    (fun hABh => False.elim (bad35 hg hr hv hABh hBY hTA))
                                    (fun hABh => good16 hr hAB hABh hAT hBA hBT hTAh hTB hTBh hTY hTYh hYAh hYB hYT))))))))))))
              (fun hAY =>
                Classical.byCases (p := Arc G r 0 3)
                (fun hTB => False.elim (bad7 hg hr hv hBY hTB))
                (fun hTB =>
                  Classical.byCases (p := Arc G r 1 0)
                  (fun hYT => False.elim (bad1 hg hr hv hYT))
                  (fun hYT =>
                    Classical.byCases (p := Arc G r 2 3)
                    (fun hAB => False.elim (bad20 hg hr hv hAB hBY hTA))
                    (fun hAB =>
                      Classical.byCases (p := Arc G r 3 0)
                      (fun hBT => False.elim (bad73 hg hr hv hBT hBY hTA))
                      (fun hBT =>
                        Classical.byCases (p := Arc G r 3 2)
                        (fun hBA => False.elim (bad59 hg hr hv hBA hBY hTA))
                        (fun hBA =>
                          Classical.byCases (p := Fork G r 0 1)
                          (fun hTYh => False.elim (bad0 hg hr hv hTYh))
                          (fun hTYh =>
                            Classical.byCases (p := Fork G r 0 3)
                            (fun hTBh => False.elim (bad78 hg hr hv hBY hTA hTBh))
                            (fun hTBh =>
                              Classical.byCases (p := Fork G r 2 3)
                              (fun hABh => False.elim (bad35 hg hr hv hABh hBY hTA))
                              (fun hABh => good6 hr hAB hABh hAY hBA hBT hTB hTBh hTY hTYh hYA hYAh hYT))))))))))
            (fun hBY =>
              Classical.byCases (p := Arc G r 1 3)
              (fun hYB =>
                Classical.byCases (p := Arc G r 0 3)
                (fun hTB => False.elim (bad10 hg hr hv hTB hYB))
                (fun hTB =>
                  Classical.byCases (p := Arc G r 1 0)
                  (fun hYT => False.elim (bad1 hg hr hv hYT))
                  (fun hYT =>
                    Classical.byCases (p := Arc G r 2 1)
                    (fun hAY => False.elim (bad57 hg hr hv hAY hTA hYB))
                    (fun hAY =>
                      Classical.byCases (p := Arc G r 3 0)
                      (fun hBT => False.elim (bad76 hg hr hv hBT hTA hYB))
                      (fun hBT =>
                        Classical.byCases (p := Arc G r 3 2)
                        (fun hBA => False.elim (bad64 hg hr hv hBA hTA hYB))
                        (fun hBA =>
                          Classical.byCases (p := Fork G r 0 1)
                          (fun hTYh => False.elim (bad0 hg hr hv hTYh))
                          (fun hTYh =>
                            Classical.byCases (p := Fork G r 0 3)
                            (fun hTBh => False.elim (bad13 hg hr hv hTBh hYB))
                            (fun hTBh =>
                              Classical.byCases (p := Fork G r 2 3)
                              (fun hABh => False.elim (bad41 hg hr hv hABh hTA hYB))
                              (fun hABh => good8 hr hABh hAY hBA hBT hBY hTB hTBh hTY hTYh hYA hYAh hYT)))))))))
              (fun hYB =>
                Classical.byCases (p := Fork G r 1 3)
                (fun hYBh =>
                  Classical.byCases (p := Arc G r 2 1)
                  (fun hAY =>
                    Classical.byCases (p := Arc G r 0 3)
                    (fun hTB => False.elim (bad11 hg hr hv hTB hYBh))
                    (fun hTB =>
                      Classical.byCases (p := Arc G r 1 0)
                      (fun hYT => False.elim (bad1 hg hr hv hYT))
                      (fun hYT =>
                        Classical.byCases (p := Arc G r 2 0)
                        (fun hAT => False.elim (bad2 hg hr hv hAT hAY))
                        (fun hAT =>
                          Classical.byCases (p := Arc G r 2 3)
                          (fun hAB => False.elim (bad17 hg hr hv hAB hAY hTA))
                          (fun hAB =>
                            Classical.byCases (p := Arc G r 3 0)
                            (fun hBT => False.elim (bad77 hg hr hv hBT hTA hYBh))
                            (fun hBT =>
                              Classical.byCases (p := Arc G r 3 2)
                              (fun hBA => False.elim (bad65 hg hr hv hBA hTA hYBh))
                              (fun hBA =>
                                Classical.byCases (p := Fork G r 0 1)
                                (fun hTYh => False.elim (bad0 hg hr hv hTYh))
                                (fun hTYh =>
                                  Classical.byCases (p := Fork G r 0 2)
                                  (fun hTAh => False.elim (bad5 hg hr hv hAY hTAh))
                                  (fun hTAh =>
                                    Classical.byCases (p := Fork G r 0 3)
                                    (fun hTBh => False.elim (bad14 hg hr hv hTBh hYBh))
                                    (fun hTBh =>
                                      Classical.byCases (p := Fork G r 2 3)
                                      (fun hABh => False.elim (bad42 hg hr hv hABh hTA hYBh))
                                      (fun hABh => good16 hr hAB hABh hAT hBA hBT hTAh hTB hTBh hTY hTYh hYAh hYB hYT)))))))))))
                  (fun hAY =>
                    Classical.byCases (p := Arc G r 0 3)
                    (fun hTB => False.elim (bad11 hg hr hv hTB hYBh))
                    (fun hTB =>
                      Classical.byCases (p := Arc G r 1 0)
                      (fun hYT => False.elim (bad1 hg hr hv hYT))
                      (fun hYT =>
                        Classical.byCases (p := Arc G r 3 0)
                        (fun hBT => False.elim (bad77 hg hr hv hBT hTA hYBh))
                        (fun hBT =>
                          Classical.byCases (p := Arc G r 3 2)
                          (fun hBA => False.elim (bad65 hg hr hv hBA hTA hYBh))
                          (fun hBA =>
                            Classical.byCases (p := Fork G r 0 1)
                            (fun hTYh => False.elim (bad0 hg hr hv hTYh))
                            (fun hTYh =>
                              Classical.byCases (p := Fork G r 0 3)
                              (fun hTBh => False.elim (bad14 hg hr hv hTBh hYBh))
                              (fun hTBh =>
                                Classical.byCases (p := Fork G r 2 3)
                                (fun hABh => False.elim (bad42 hg hr hv hABh hTA hYBh))
                                (fun hABh => good8 hr hABh hAY hBA hBT hBY hTB hTBh hTY hTYh hYA hYAh hYT)))))))))
                (fun hYBh =>
                  Classical.byCases (p := Arc G r 2 1)
                  (fun hAY =>
                    Classical.byCases (p := Arc G r 1 0)
                    (fun hYT => False.elim (bad1 hg hr hv hYT))
                    (fun hYT =>
                      Classical.byCases (p := Arc G r 2 0)
                      (fun hAT => False.elim (bad2 hg hr hv hAT hAY))
                      (fun hAT =>
                        Classical.byCases (p := Arc G r 2 3)
                        (fun hAB => False.elim (bad17 hg hr hv hAB hAY hTA))
                        (fun hAB =>
                          Classical.byCases (p := Fork G r 0 1)
                          (fun hTYh => False.elim (bad0 hg hr hv hTYh))
                          (fun hTYh =>
                            Classical.byCases (p := Fork G r 0 2)
                            (fun hTAh => False.elim (bad5 hg hr hv hAY hTAh))
                            (fun hTAh =>
                              Classical.byCases (p := Arc G r 0 3)
                              (fun hTB =>
                                Classical.byCases (p := Arc G r 3 2)
                                (fun hBA => False.elim (bad56 hg hr hv hAY hBA hTB))
                                (fun hBA =>
                                  Classical.byCases (p := Fork G r 2 3)
                                  (fun hABh => False.elim (bad33 hg hr hv hABh hAY hTB))
                                  (fun hABh => good17 hr hAB hABh hAT hBA hBY hTAh hTY hTYh hYA hYAh hYB hYBh hYT)))
                              (fun hTB =>
                                Classical.byCases (p := Fork G r 0 3)
                                (fun hTBh =>
                                  Classical.byCases (p := Fork G r 2 3)
                                  (fun hABh => False.elim (bad34 hg hr hv hABh hAY hTBh))
                                  (fun hABh => good18 hr hAB hABh hAT hBY hTAh hTB hTY hTYh hYA hYAh hYB hYBh hYT))
                                (fun hTBh => good21 hr hAB hAT hBY hTAh hTB hTBh hTY hTYh hYA hYAh hYB hYBh hYT))))))))
                  (fun hAY =>
                    Classical.byCases (p := Arc G r 1 0)
                    (fun hYT => False.elim (bad1 hg hr hv hYT))
                    (fun hYT =>
                      Classical.byCases (p := Fork G r 0 1)
                      (fun hTYh => False.elim (bad0 hg hr hv hTYh))
                      (fun hTYh => good1 hr hAY hBY hTY hTYh hYA hYAh hYB hYBh hYT)))))))))
      (fun hTA =>
        Classical.byCases (p := Fork G r 0 2)
        (fun hTAh =>
          Classical.byCases (p := Fork G r 1 2)
          (fun hYAh =>
            Classical.byCases (p := Arc G r 0 3)
            (fun hTB => False.elim (bad87 hg hr hv hTAh hTB hYAh))
            (fun hTB =>
              Classical.byCases (p := Arc G r 1 0)
              (fun hYT => False.elim (bad1 hg hr hv hYT))
              (fun hYT =>
                Classical.byCases (p := Arc G r 2 0)
                (fun hAT => False.elim (bad4 hg hr hv hAT hYAh))
                (fun hAT =>
                  Classical.byCases (p := Arc G r 2 1)
                  (fun hAY => False.elim (bad5 hg hr hv hAY hTAh))
                  (fun hAY =>
                    Classical.byCases (p := Arc G r 2 3)
                    (fun hAB => False.elim (bad26 hg hr hv hAB hTAh hYAh))
                    (fun hAB =>
                      Classical.byCases (p := Arc G r 3 1)
                      (fun hBY => False.elim (bad80 hg hr hv hBY hTAh hYAh))
                      (fun hBY =>
                        Classical.byCases (p := Arc G r 3 2)
                        (fun hBA => False.elim (bad68 hg hr hv hBA hTAh hYAh))
                        (fun hBA =>
                          Classical.byCases (p := Fork G r 0 1)
                          (fun hTYh => False.elim (bad0 hg hr hv hTYh))
                          (fun hTYh =>
                            Classical.byCases (p := Fork G r 1 3)
                            (fun hYBh => False.elim (bad88 hg hr hv hTAh hYAh hYBh))
                            (fun hYBh =>
                              Classical.byCases (p := Fork G r 2 3)
                              (fun hABh => False.elim (bad45 hg hr hv hABh hTAh hYAh))
                              (fun hABh =>
                                Classical.byCases (p := Arc G r 1 3)
                                (fun hYB =>
                                  Classical.byCases (p := Arc G r 3 0)
                                  (fun hBT => False.elim (bad94 hg hr hv hBT hTAh hYAh hYB))
                                  (fun hBT =>
                                    Classical.byCases (p := Fork G r 0 3)
                                    (fun hTBh => False.elim (bad13 hg hr hv hTBh hYB))
                                    (fun hTBh => good12 hr hAB hABh hAT hAY hBA hBT hBY hTB hTBh hTY hTYh hYBh hYT)))
                                (fun hYB => good14 hr hAB hABh hAT hAY hBA hBY hTA hTB hTY hTYh hYB hYBh hYT))))))))))))
          (fun hYAh =>
            Classical.byCases (p := Arc G r 1 2)
            (fun hYA =>
              Classical.byCases (p := Arc G r 0 3)
              (fun hTB => False.elim (bad86 hg hr hv hTAh hTB hYA))
              (fun hTB =>
                Classical.byCases (p := Arc G r 1 0)
                (fun hYT => False.elim (bad1 hg hr hv hYT))
                (fun hYT =>
                  Classical.byCases (p := Arc G r 2 0)
                  (fun hAT => False.elim (bad3 hg hr hv hAT hYA))
                  (fun hAT =>
                    Classical.byCases (p := Arc G r 2 1)
                    (fun hAY => False.elim (bad5 hg hr hv hAY hTAh))
                    (fun hAY =>
                      Classical.byCases (p := Arc G r 2 3)
                      (fun hAB => False.elim (bad25 hg hr hv hAB hTAh hYA))
                      (fun hAB =>
                        Classical.byCases (p := Arc G r 3 0)
                        (fun hBT =>
                          Classical.byCases (p := Arc G r 1 3)
                          (fun hYB => False.elim (bad92 hg hr hv hBT hTAh hYA hYB))
                          (fun hYB =>
                            Classical.byCases (p := Arc G r 3 1)
                            (fun hBY => False.elim (bad91 hg hr hv hBT hBY hTAh hYA))
                            (fun hBY =>
                              Classical.byCases (p := Arc G r 3 2)
                              (fun hBA => False.elim (bad67 hg hr hv hBA hTAh hYA))
                              (fun hBA =>
                                Classical.byCases (p := Fork G r 0 1)
                                (fun hTYh => False.elim (bad0 hg hr hv hTYh))
                                (fun hTYh =>
                                  Classical.byCases (p := Fork G r 1 3)
                                  (fun hYBh => False.elim (bad93 hg hr hv hBT hTAh hYA hYBh))
                                  (fun hYBh =>
                                    Classical.byCases (p := Fork G r 2 3)
                                    (fun hABh => False.elim (bad44 hg hr hv hABh hTAh hYA))
                                    (fun hABh => good14 hr hAB hABh hAT hAY hBA hBY hTA hTB hTY hTYh hYB hYBh hYT)))))))
                        (fun hBT =>
                          Classical.byCases (p := Fork G r 0 3)
                          (fun hTBh =>
                            Classical.byCases (p := Arc G r 1 3)
                            (fun hYB => False.elim (bad13 hg hr hv hTBh hYB))
                            (fun hYB =>
                              Classical.byCases (p := Arc G r 3 1)
                              (fun hBY => False.elim (bad95 hg hr hv hBY hTAh hTBh hYA))
                              (fun hBY =>
                                Classical.byCases (p := Arc G r 3 2)
                                (fun hBA => False.elim (bad67 hg hr hv hBA hTAh hYA))
                                (fun hBA =>
                                  Classical.byCases (p := Fork G r 0 1)
                                  (fun hTYh => False.elim (bad0 hg hr hv hTYh))
                                  (fun hTYh =>
                                    Classical.byCases (p := Fork G r 1 3)
                                    (fun hYBh => False.elim (bad14 hg hr hv hTBh hYBh))
                                    (fun hYBh =>
                                      Classical.byCases (p := Fork G r 2 3)
                                      (fun hABh => False.elim (bad44 hg hr hv hABh hTAh hYA))
                                      (fun hABh => good14 hr hAB hABh hAT hAY hBA hBY hTA hTB hTY hTYh hYB hYBh hYT)))))))
                          (fun hTBh =>
                            Classical.byCases (p := Arc G r 3 2)
                            (fun hBA => False.elim (bad67 hg hr hv hBA hTAh hYA))
                            (fun hBA =>
                              Classical.byCases (p := Fork G r 0 1)
                              (fun hTYh => False.elim (bad0 hg hr hv hTYh))
                              (fun hTYh =>
                                Classical.byCases (p := Fork G r 2 3)
                                (fun hABh => False.elim (bad44 hg hr hv hABh hTAh hYA))
                                (fun hABh => good3 hr hAB hABh hAT hAY hBA hBT hTB hTBh hTY hTYh hYAh hYT)))))))))))
            (fun hYA =>
              Classical.byCases (p := Arc G r 3 1)
              (fun hBY =>
                Classical.byCases (p := Arc G r 0 3)
                (fun hTB => False.elim (bad7 hg hr hv hBY hTB))
                (fun hTB =>
                  Classical.byCases (p := Arc G r 1 0)
                  (fun hYT => False.elim (bad1 hg hr hv hYT))
                  (fun hYT =>
                    Classical.byCases (p := Arc G r 2 1)
                    (fun hAY => False.elim (bad5 hg hr hv hAY hTAh))
                    (fun hAY =>
                      Classical.byCases (p := Arc G r 2 3)
                      (fun hAB => False.elim (bad21 hg hr hv hAB hBY hTAh))
                      (fun hAB =>
                        Classical.byCases (p := Arc G r 3 2)
                        (fun hBA => False.elim (bad60 hg hr hv hBA hBY hTAh))
                        (fun hBA =>
                          Classical.byCases (p := Fork G r 0 1)
                          (fun hTYh => False.elim (bad0 hg hr hv hTYh))
                          (fun hTYh =>
                            Classical.byCases (p := Fork G r 2 3)
                            (fun hABh => False.elim (bad36 hg hr hv hABh hBY hTAh))
                            (fun hABh =>
                              Classical.byCases (p := Fork G r 0 3)
                              (fun hTBh =>
                                Classical.byCases (p := Arc G r 1 3)
                                (fun hYB => False.elim (bad13 hg hr hv hTBh hYB))
                                (fun hYB =>
                                  Classical.byCases (p := Fork G r 1 3)
                                  (fun hYBh => False.elim (bad14 hg hr hv hTBh hYBh))
                                  (fun hYBh => good19 hr hAB hABh hAY hBA hTA hTB hTY hTYh hYA hYAh hYB hYBh hYT)))
                              (fun hTBh => good7 hr hAB hABh hAY hBA hTA hTB hTBh hTY hTYh hYA hYAh hYT)))))))))
              (fun hBY =>
                Classical.byCases (p := Arc G r 1 3)
                (fun hYB =>
                  Classical.byCases (p := Arc G r 0 3)
                  (fun hTB => False.elim (bad10 hg hr hv hTB hYB))
                  (fun hTB =>
                    Classical.byCases (p := Arc G r 1 0)
                    (fun hYT => False.elim (bad1 hg hr hv hYT))
                    (fun hYT =>
                      Classical.byCases (p := Arc G r 2 1)
                      (fun hAY => False.elim (bad5 hg hr hv hAY hTAh))
                      (fun hAY =>
                        Classical.byCases (p := Arc G r 3 2)
                        (fun hBA => False.elim (bad69 hg hr hv hBA hTAh hYB))
                        (fun hBA =>
                          Classical.byCases (p := Fork G r 0 1)
                          (fun hTYh => False.elim (bad0 hg hr hv hTYh))
                          (fun hTYh =>
                            Classical.byCases (p := Fork G r 0 3)
                            (fun hTBh => False.elim (bad13 hg hr hv hTBh hYB))
                            (fun hTBh =>
                              Classical.byCases (p := Fork G r 2 3)
                              (fun hABh => False.elim (bad46 hg hr hv hABh hTAh hYB))
                              (fun hABh => good10 hr hABh hAY hBA hBY hTA hTB hTBh hTY hTYh hYA hYAh hYT))))))))
                (fun hYB =>
                  Classical.byCases (p := Fork G r 1 3)
                  (fun hYBh =>
                    Classical.byCases (p := Arc G r 0 3)
                    (fun hTB => False.elim (bad11 hg hr hv hTB hYBh))
                    (fun hTB =>
                      Classical.byCases (p := Arc G r 1 0)
                      (fun hYT => False.elim (bad1 hg hr hv hYT))
                      (fun hYT =>
                        Classical.byCases (p := Arc G r 2 1)
                        (fun hAY => False.elim (bad5 hg hr hv hAY hTAh))
                        (fun hAY =>
                          Classical.byCases (p := Arc G r 3 2)
                          (fun hBA => False.elim (bad70 hg hr hv hBA hTAh hYBh))
                          (fun hBA =>
                            Classical.byCases (p := Fork G r 0 1)
                            (fun hTYh => False.elim (bad0 hg hr hv hTYh))
                            (fun hTYh =>
                              Classical.byCases (p := Fork G r 0 3)
                              (fun hTBh => False.elim (bad14 hg hr hv hTBh hYBh))
                              (fun hTBh =>
                                Classical.byCases (p := Fork G r 2 3)
                                (fun hABh => False.elim (bad47 hg hr hv hABh hTAh hYBh))
                                (fun hABh => good10 hr hABh hAY hBA hBY hTA hTB hTBh hTY hTYh hYA hYAh hYT))))))))
                  (fun hYBh =>
                    Classical.byCases (p := Arc G r 1 0)
                    (fun hYT => False.elim (bad1 hg hr hv hYT))
                    (fun hYT =>
                      Classical.byCases (p := Arc G r 2 1)
                      (fun hAY => False.elim (bad5 hg hr hv hAY hTAh))
                      (fun hAY =>
                        Classical.byCases (p := Fork G r 0 1)
                        (fun hTYh => False.elim (bad0 hg hr hv hTYh))
                        (fun hTYh => good1 hr hAY hBY hTY hTYh hYA hYAh hYB hYBh hYT)))))))))
        (fun hTAh =>
          Classical.byCases (p := Arc G r 0 3)
          (fun hTB =>
            Classical.byCases (p := Arc G r 2 1)
            (fun hAY =>
              Classical.byCases (p := Arc G r 1 0)
              (fun hYT => False.elim (bad1 hg hr hv hYT))
              (fun hYT =>
                Classical.byCases (p := Arc G r 1 3)
                (fun hYB => False.elim (bad10 hg hr hv hTB hYB))
                (fun hYB =>
                  Classical.byCases (p := Arc G r 2 0)
                  (fun hAT => False.elim (bad2 hg hr hv hAT hAY))
                  (fun hAT =>
                    Classical.byCases (p := Arc G r 2 3)
                    (fun hAB => False.elim (bad18 hg hr hv hAB hAY hTB))
                    (fun hAB =>
                      Classical.byCases (p := Arc G r 3 1)
                      (fun hBY => False.elim (bad7 hg hr hv hBY hTB))
                      (fun hBY =>
                        Classical.byCases (p := Arc G r 3 2)
                        (fun hBA => False.elim (bad56 hg hr hv hAY hBA hTB))
                        (fun hBA =>
                          Classical.byCases (p := Fork G r 0 1)
                          (fun hTYh => False.elim (bad0 hg hr hv hTYh))
                          (fun hTYh =>
                            Classical.byCases (p := Fork G r 1 3)
                            (fun hYBh => False.elim (bad11 hg hr hv hTB hYBh))
                            (fun hYBh =>
                              Classical.byCases (p := Fork G r 2 3)
                              (fun hABh => False.elim (bad33 hg hr hv hABh hAY hTB))
                              (fun hABh => good5 hr hAB hABh hAT hBA hBY hTA hTAh hTY hTYh hYB hYBh hYT))))))))))
            (fun hAY =>
              Classical.byCases (p := Arc G r 1 0)
              (fun hYT => False.elim (bad1 hg hr hv hYT))
              (fun hYT =>
                Classical.byCases (p := Arc G r 1 2)
                (fun hYA =>
                  Classical.byCases (p := Arc G r 1 3)
                  (fun hYB => False.elim (bad10 hg hr hv hTB hYB))
                  (fun hYB =>
                    Classical.byCases (p := Arc G r 2 0)
                    (fun hAT => False.elim (bad3 hg hr hv hAT hYA))
                    (fun hAT =>
                      Classical.byCases (p := Arc G r 2 3)
                      (fun hAB => False.elim (bad27 hg hr hv hAB hTB hYA))
                      (fun hAB =>
                        Classical.byCases (p := Arc G r 3 1)
                        (fun hBY => False.elim (bad7 hg hr hv hBY hTB))
                        (fun hBY =>
                          Classical.byCases (p := Fork G r 0 1)
                          (fun hTYh => False.elim (bad0 hg hr hv hTYh))
                          (fun hTYh =>
                            Classical.byCases (p := Fork G r 1 3)
                            (fun hYBh => False.elim (bad11 hg hr hv hTB hYBh))
                            (fun hYBh =>
                              Classical.byCases (p := Fork G r 2 3)
                              (fun hABh => False.elim (bad48 hg hr hv hABh hTB hYA))
                              (fun hABh => good4 hr hAB hABh hAT hAY hBY hTA hTAh hTY hTYh hYB hYBh hYT))))))))
                (fun hYA =>
                  Classical.byCases (p := Fork G r 1 2)
                  (fun hYAh =>
                    Classical.byCases (p := Arc G r 1 3)
                    (fun hYB => False.elim (bad10 hg hr hv hTB hYB))
                    (fun hYB =>
                      Classical.byCases (p := Arc G r 2 0)
                      (fun hAT => False.elim (bad4 hg hr hv hAT hYAh))
                      (fun hAT =>
                        Classical.byCases (p := Arc G r 2 3)
                        (fun hAB => False.elim (bad28 hg hr hv hAB hTB hYAh))
                        (fun hAB =>
                          Classical.byCases (p := Arc G r 3 1)
                          (fun hBY => False.elim (bad7 hg hr hv hBY hTB))
                          (fun hBY =>
                            Classical.byCases (p := Fork G r 0 1)
                            (fun hTYh => False.elim (bad0 hg hr hv hTYh))
                            (fun hTYh =>
                              Classical.byCases (p := Fork G r 1 3)
                              (fun hYBh => False.elim (bad11 hg hr hv hTB hYBh))
                              (fun hYBh =>
                                Classical.byCases (p := Fork G r 2 3)
                                (fun hABh => False.elim (bad49 hg hr hv hABh hTB hYAh))
                                (fun hABh => good4 hr hAB hABh hAT hAY hBY hTA hTAh hTY hTYh hYB hYBh hYT))))))))
                  (fun hYAh =>
                    Classical.byCases (p := Arc G r 1 3)
                    (fun hYB => False.elim (bad10 hg hr hv hTB hYB))
                    (fun hYB =>
                      Classical.byCases (p := Arc G r 3 1)
                      (fun hBY => False.elim (bad7 hg hr hv hBY hTB))
                      (fun hBY =>
                        Classical.byCases (p := Fork G r 0 1)
                        (fun hTYh => False.elim (bad0 hg hr hv hTYh))
                        (fun hTYh =>
                          Classical.byCases (p := Fork G r 1 3)
                          (fun hYBh => False.elim (bad11 hg hr hv hTB hYBh))
                          (fun hYBh => good1 hr hAY hBY hTY hTYh hYA hYAh hYB hYBh hYT)))))))))
          (fun hTB =>
            Classical.byCases (p := Fork G r 0 3)
            (fun hTBh =>
              Classical.byCases (p := Arc G r 2 3)
              (fun hAB =>
                Classical.byCases (p := Arc G r 1 0)
                (fun hYT => False.elim (bad1 hg hr hv hYT))
                (fun hYT =>
                  Classical.byCases (p := Arc G r 1 2)
                  (fun hYA => False.elim (bad29 hg hr hv hAB hTBh hYA))
                  (fun hYA =>
                    Classical.byCases (p := Arc G r 1 3)
                    (fun hYB => False.elim (bad13 hg hr hv hTBh hYB))
                    (fun hYB =>
                      Classical.byCases (p := Arc G r 2 1)
                      (fun hAY => False.elim (bad19 hg hr hv hAB hAY hTBh))
                      (fun hAY =>
                        Classical.byCases (p := Arc G r 3 1)
                        (fun hBY => False.elim (bad22 hg hr hv hAB hBY hTBh))
                        (fun hBY =>
                          Classical.byCases (p := Fork G r 0 1)
                          (fun hTYh => False.elim (bad0 hg hr hv hTYh))
                          (fun hTYh =>
                            Classical.byCases (p := Fork G r 1 2)
                            (fun hYAh => False.elim (bad30 hg hr hv hAB hTBh hYAh))
                            (fun hYAh =>
                              Classical.byCases (p := Fork G r 1 3)
                              (fun hYBh => False.elim (bad14 hg hr hv hTBh hYBh))
                              (fun hYBh => good1 hr hAY hBY hTY hTYh hYA hYAh hYB hYBh hYT)))))))))
              (fun hAB =>
                Classical.byCases (p := Fork G r 2 3)
                (fun hABh =>
                  Classical.byCases (p := Arc G r 1 0)
                  (fun hYT => False.elim (bad1 hg hr hv hYT))
                  (fun hYT =>
                    Classical.byCases (p := Arc G r 1 2)
                    (fun hYA => False.elim (bad50 hg hr hv hABh hTBh hYA))
                    (fun hYA =>
                      Classical.byCases (p := Arc G r 1 3)
                      (fun hYB => False.elim (bad13 hg hr hv hTBh hYB))
                      (fun hYB =>
                        Classical.byCases (p := Arc G r 2 1)
                        (fun hAY => False.elim (bad34 hg hr hv hABh hAY hTBh))
                        (fun hAY =>
                          Classical.byCases (p := Arc G r 3 1)
                          (fun hBY => False.elim (bad37 hg hr hv hABh hBY hTBh))
                          (fun hBY =>
                            Classical.byCases (p := Fork G r 0 1)
                            (fun hTYh => False.elim (bad0 hg hr hv hTYh))
                            (fun hTYh =>
                              Classical.byCases (p := Fork G r 1 2)
                              (fun hYAh => False.elim (bad51 hg hr hv hABh hTBh hYAh))
                              (fun hYAh =>
                                Classical.byCases (p := Fork G r 1 3)
                                (fun hYBh => False.elim (bad14 hg hr hv hTBh hYBh))
                                (fun hYBh => good1 hr hAY hBY hTY hTYh hYA hYAh hYB hYBh hYT)))))))))
                (fun hABh =>
                  Classical.byCases (p := Arc G r 2 0)
                  (fun hAT =>
                    Classical.byCases (p := Arc G r 1 0)
                    (fun hYT => False.elim (bad1 hg hr hv hYT))
                    (fun hYT =>
                      Classical.byCases (p := Arc G r 1 2)
                      (fun hYA => False.elim (bad3 hg hr hv hAT hYA))
                      (fun hYA =>
                        Classical.byCases (p := Arc G r 1 3)
                        (fun hYB => False.elim (bad13 hg hr hv hTBh hYB))
                        (fun hYB =>
                          Classical.byCases (p := Arc G r 2 1)
                          (fun hAY => False.elim (bad2 hg hr hv hAT hAY))
                          (fun hAY =>
                            Classical.byCases (p := Fork G r 0 1)
                            (fun hTYh => False.elim (bad0 hg hr hv hTYh))
                            (fun hTYh =>
                              Classical.byCases (p := Fork G r 1 2)
                              (fun hYAh => False.elim (bad4 hg hr hv hAT hYAh))
                              (fun hYAh =>
                                Classical.byCases (p := Fork G r 1 3)
                                (fun hYBh => False.elim (bad14 hg hr hv hTBh hYBh))
                                (fun hYBh =>
                                  Classical.byCases (p := Arc G r 3 1)
                                  (fun hBY =>
                                    Classical.byCases (p := Arc G r 3 2)
                                    (fun hBA => False.elim (bad53 hg hr hv hAT hBA hBY))
                                    (fun hBA => good19 hr hAB hABh hAY hBA hTA hTB hTY hTYh hYA hYAh hYB hYBh hYT))
                                  (fun hBY => good1 hr hAY hBY hTY hTYh hYA hYAh hYB hYBh hYT)))))))))
                  (fun hAT =>
                    Classical.byCases (p := Arc G r 1 0)
                    (fun hYT => False.elim (bad1 hg hr hv hYT))
                    (fun hYT =>
                      Classical.byCases (p := Arc G r 1 3)
                      (fun hYB => False.elim (bad13 hg hr hv hTBh hYB))
                      (fun hYB =>
                        Classical.byCases (p := Fork G r 0 1)
                        (fun hTYh => False.elim (bad0 hg hr hv hTYh))
                        (fun hTYh =>
                          Classical.byCases (p := Fork G r 1 3)
                          (fun hYBh => False.elim (bad14 hg hr hv hTBh hYBh))
                          (fun hYBh => good2 hr hAB hABh hAT hTA hTAh hTB hTY hTYh hYB hYBh hYT))))))))
            (fun hTBh =>
              Classical.byCases (p := Arc G r 2 0)
              (fun hAT =>
                Classical.byCases (p := Arc G r 3 1)
                (fun hBY =>
                  Classical.byCases (p := Arc G r 1 0)
                  (fun hYT => False.elim (bad1 hg hr hv hYT))
                  (fun hYT =>
                    Classical.byCases (p := Arc G r 1 2)
                    (fun hYA => False.elim (bad3 hg hr hv hAT hYA))
                    (fun hYA =>
                      Classical.byCases (p := Arc G r 2 1)
                      (fun hAY => False.elim (bad2 hg hr hv hAT hAY))
                      (fun hAY =>
                        Classical.byCases (p := Arc G r 2 3)
                        (fun hAB => False.elim (bad16 hg hr hv hAB hAT hBY))
                        (fun hAB =>
                          Classical.byCases (p := Arc G r 3 2)
                          (fun hBA => False.elim (bad53 hg hr hv hAT hBA hBY))
                          (fun hBA =>
                            Classical.byCases (p := Fork G r 0 1)
                            (fun hTYh => False.elim (bad0 hg hr hv hTYh))
                            (fun hTYh =>
                              Classical.byCases (p := Fork G r 1 2)
                              (fun hYAh => False.elim (bad4 hg hr hv hAT hYAh))
                              (fun hYAh =>
                                Classical.byCases (p := Fork G r 2 3)
                                (fun hABh => False.elim (bad32 hg hr hv hABh hAT hBY))
                                (fun hABh => good7 hr hAB hABh hAY hBA hTA hTB hTBh hTY hTYh hYA hYAh hYT)))))))))
                (fun hBY =>
                  Classical.byCases (p := Arc G r 1 0)
                  (fun hYT => False.elim (bad1 hg hr hv hYT))
                  (fun hYT =>
                    Classical.byCases (p := Arc G r 1 2)
                    (fun hYA => False.elim (bad3 hg hr hv hAT hYA))
                    (fun hYA =>
                      Classical.byCases (p := Arc G r 2 1)
                      (fun hAY => False.elim (bad2 hg hr hv hAT hAY))
                      (fun hAY =>
                        Classical.byCases (p := Fork G r 0 1)
                        (fun hTYh => False.elim (bad0 hg hr hv hTYh))
                        (fun hTYh =>
                          Classical.byCases (p := Fork G r 1 2)
                          (fun hYAh => False.elim (bad4 hg hr hv hAT hYAh))
                          (fun hYAh =>
                            Classical.byCases (p := Arc G r 3 2)
                            (fun hBA =>
                              Classical.byCases (p := Arc G r 1 3)
                              (fun hYB => False.elim (bad54 hg hr hv hAT hBA hYB))
                              (fun hYB =>
                                Classical.byCases (p := Fork G r 1 3)
                                (fun hYBh => False.elim (bad55 hg hr hv hAT hBA hYBh))
                                (fun hYBh => good1 hr hAY hBY hTY hTYh hYA hYAh hYB hYBh hYT)))
                            (fun hBA => good11 hr hAY hBA hBY hTA hTAh hTB hTBh hTY hTYh hYA hYAh hYT))))))))
              (fun hAT =>
                Classical.byCases (p := Arc G r 1 0)
                (fun hYT => False.elim (bad1 hg hr hv hYT))
                (fun hYT =>
                  Classical.byCases (p := Fork G r 0 1)
                  (fun hTYh => False.elim (bad0 hg hr hv hTYh))
                  (fun hTYh => good0 hr hAT hTA hTAh hTB hTBh hTY hTYh hYT))))))))

end

end IdTheory.Discovered.Shape66

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape66.F IdTheory.Discovered.Shape66.C :=
  IdTheory.Discovered.Shape66.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape66.F IdTheory.Discovered.Shape66.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape66.necessary

#print axioms IdTheory.Discovered.Shape66.necessary
