import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape65

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b) P(b | t) (P(t | a, y) P(y | a, b)) / ((sum_{y} P(t | a, y) P(y | a, b)))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {3}) (.mul (.prob 3 {0}) (.div (.mul (.prob 0 {1, 2}) (.prob 1 {2, 3})) (.sum {1} (.mul (.prob 0 {1, 2}) (.prob 1 {2, 3})))))))

/-- The criterion: ((({T} ⊥ {Y} | {A} in G) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {B} | {} in G)) ∧ ¬(T ∈ An(Y) in G)) ∨ (({T} ⊥ {Y} | {A} in G) ∧ ({T} ⊥ {Y} | {B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({T} ⊥ {B} | {A, Y} in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {T, B} in G)) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({B} ⊥ {Y} | {A} in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({T} ⊥ {Y} | {A} in G[under T]) ∧ ¬(T ∈ An(A) in G))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [1] [2]) (.and (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [1] [3] [])) (.not (.anc ⟨[], []⟩ 0 1)))) (.or (.and (.dsep ⟨[], []⟩ [0] [1] [2]) (.and (.dsep ⟨[], []⟩ [0] [1] [3]) (.dsep ⟨[], [0]⟩ [0] [1] []))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] [2, 1]) (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [0, 3])) (.dsep ⟨[], [0]⟩ [0] [1] []))) (.and (.dsep ⟨[], []⟩ [3] [1] [2]) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [0] [1] [2]) (.not (.anc ⟨[], []⟩ 0 2))))))))

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000


-- The roles T, Y, A, B are numbered 0 through 3. A witness needs at most
-- three channels. A directed channel sends its source role's bit, a latent
-- one sends a fresh fair bit to both endpoints, and a directed channel with
-- equal endpoints is unused. Each role draws its bit with weights one plus
-- the number of incoming bits that match it.
abbrev R := Fin 4
abbrev J := Fin 3
abbrev W := R → Bool
abbrev U := J → Bool

-- A channel is either a directed path, or two paths from a hidden source.
structure Ch where
  a : R
  b : R
  latent : Bool

abbrev Net := J → Ch

def triple {α : Type} (a b c : α) (i : J) : α :=
  if i = 0 then a else if i = 1 then b else c

def reads (c : Ch) (i : R) : Bool :=
  (c.b == i && c.a != c.b) || (c.latent && c.a == i)

def wt (p : Net) (i : R) (u : U) (b : Bool) : ℕ :=
  let f := fun k => if reads (p k) i && u k == b then 1 else 0
  1 + f 0 + f 1 + f 2

def size (p : Net) (i : R) : ℕ :=
  wt p i (fun _ => true) true + wt p i (fun _ => true) false

def srcWt (c : Ch) (w : W) (b : Bool) : ℕ :=
  if c.latent then 1 else if w c.a = b then 1 else 0

def srcDen (c : Ch) : ℕ := if c.latent then 2 else 1

def cube (n : ℕ) (f : (Fin n → Bool) → ℕ) : ℕ :=
  match n with
  | 0 => f (fun _ => false)
  | m+1 => cube m fun v => f (Fin.cons true v) + f (Fin.cons false v)


-- The product of denominators is constant over assignments. Sum numerators
-- first, then form exact rational marginals. In intervention mode we omit
-- the treatment kernel and include the fixed treatment in the marginal.
def count (p : Net) (d : Bool) (w : W) : ℕ :=
  cube 3 fun u =>
    srcWt (p 0) w (u 0) * srcWt (p 1) w (u 1) * srcWt (p 2) w (u 2) *
    ((if d then 1 else wt p 0 u (w 0)) * wt p 1 u (w 1) *
      wt p 2 u (w 2) * wt p 3 u (w 3))

def total (p : Net) (d : Bool) : ℕ :=
  srcDen (p 0) * srcDen (p 1) * srcDen (p 2) *
  ((if d then 1 else size p 0) * size p 1 * size p 2 * size p 3)

def agrees (S : Finset R) (w v : W) : Bool :=
  let f := fun i => if i ∈ S then w i == v i else true
  f 0 && f 1 && f 2 && f 3

def mass (p : Net) (d : Bool) (S : Finset R) (v : W) : ℚ :=
  (cube 4 fun w => if agrees S w v then count p d w else 0 : ℕ) / (total p d : ℚ)

def atW (y a b : Bool) (i : R) : Bool :=
  if i = 0 then true else if i = 1 then y else if i = 2 then a else b

def value {K : Type} [Field K] (m : Finset R → W → K) : K :=
  let c := fun (i : R) (s : Finset R) v => m ({i} ∪ s) v / m s v
  let f := fun a b =>
    let v := atW true a b
    let g := fun y => c 0 {1,2} (atW y a b) * c 1 {2,3} (atW y a b)
    c 2 {3} v * (c 3 {0} v * (g true / (g true + g false)))
  (f true true + f false true) + (f true false + f false false)

def diff (p : Net) : Prop :=
  value (mass p false) ≠ mass p true {0,1} (atW true true true)

instance (p : Net) : Decidable (diff p) := by unfold diff; infer_instance

-- Elementary right continuity at zero, for passing through finite tables.
def RC (f : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, 0 < x → x < δ → |f x - f 0| < ε

namespace RC
variable {f g : ℝ → ℝ}

theorem const (a : ℝ) : RC (fun _ => a) :=
  fun _ h => ⟨1, one_pos, fun _ _ _ => by simpa⟩

theorem self : RC (fun x => x) :=
  fun ε h => ⟨ε, h, fun x hx h' => by simpa [abs_of_pos hx]⟩

theorem add (hf : RC f) (hg : RC g) : RC (fun x => f x + g x) := by
  intro e he
  obtain ⟨a, ha, H⟩ := hf (e/2) (half_pos he)
  obtain ⟨b, hb, I⟩ := hg (e/2) (half_pos he)
  refine ⟨min a b, lt_min ha hb, fun x hx h => ?_⟩
  obtain ⟨h1,h2⟩ := lt_min_iff.mp h
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans_lt (by linarith [H x hx h1, I x hx h2])

theorem neg (hf : RC f) : RC (fun x => -f x) := by
  intro e he
  obtain ⟨a, ha, H⟩ := hf e he
  exact ⟨a, ha, fun x hx h => by rw [← neg_sub_neg, neg_neg, neg_neg, abs_sub_comm]; exact H x hx h⟩

theorem scaleBound (hf : RC f) (c e : ℝ) (hc : 0 ≤ c) (he : 0 < e) :
    ∃ a : ℝ, 0 < a ∧ ∀ x, 0 < x → x < a → |f x - f 0| * c < e := by
  have h : 0 < c + 1 := by linarith
  obtain ⟨a, ha, H⟩ := hf _ (div_pos he h)
  exact ⟨a, ha, fun x hx h' => (mul_le_mul_of_nonneg_left
    (show c ≤ c+1 by linarith) (abs_nonneg _)).trans_lt ((lt_div_iff₀ h).mp (H x hx h'))⟩

theorem mul (hf : RC f) (hg : RC g) : RC (fun x => f x * g x) := by
  intro e he
  obtain ⟨a,ha,H⟩ := hf.scaleBound (|g 0|+1) _ (by linarith [abs_nonneg (g 0)]) (half_pos he)
  obtain ⟨b,hb,I⟩ := hg.scaleBound _ _ (abs_nonneg (f 0)) (half_pos he)
  obtain ⟨c,hc,L⟩ := hg 1 one_pos
  refine ⟨min (min a b) c, lt_min (lt_min ha hb) hc, fun x hx h => ?_⟩
  obtain ⟨h',h3⟩ := lt_min_iff.mp h
  obtain ⟨h1,h2⟩ := lt_min_iff.mp h'
  have h4 : |g x| ≤ |g 0| + 1 := by
    linarith [L x hx h3, abs_add_le (g x - g 0) (g 0), sub_add_cancel (g x) (g 0) ▸
      (show |g x - g 0 + g 0| ≤ |g x - g 0| + |g 0| from abs_add_le _ _)]
  rw [show f x * g x - f 0 * g 0 = (f x - f 0) * g x + (g x - g 0) * f 0 by ring]
  apply (abs_add_le _ _).trans_lt
  rw [abs_mul, abs_mul]
  linarith [H x hx h1, I x hx h2, mul_le_mul_of_nonneg_left h4 (abs_nonneg (f x - f 0))]

theorem inv (hf : RC f) (h0 : 0 < f 0) : RC (fun x => (f x)⁻¹) := by
  intro e he
  obtain ⟨a,ha,H⟩ := hf _ (half_pos h0)
  obtain ⟨b,hb,I⟩ := hf _ (mul_pos he (mul_pos (half_pos h0) h0))
  refine ⟨min a b, lt_min ha hb, fun x hx h => ?_⟩
  obtain ⟨h1,h2⟩ := lt_min_iff.mp h
  have h3 : f 0 / 2 < f x := by linarith [(abs_lt.mp (H x hx h1)).1]
  have h4 := (half_pos h0).trans h3
  apply lt_of_mul_lt_mul_right _ (mul_pos h4 h0).le
  rw [← abs_of_pos (mul_pos h4 h0), ← abs_mul, sub_mul,
    ← mul_assoc, inv_mul_cancel₀ h4.ne', one_mul, mul_left_comm, inv_mul_cancel₀ h0.ne',
    mul_one, abs_sub_comm, abs_of_pos (mul_pos h4 h0)]
  exact (I x hx h2).trans (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h3 h0) he)

theorem div (hf : RC f) (hg : RC g) (h0 : 0 < g 0) : RC (fun x => f x / g x) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv h0)

theorem sum {α : Type} (s : Finset α) {t : ℝ → α → ℝ}
    (h : ∀ i, RC (fun x => t x i)) : RC (fun x => ∑ i ∈ s, t x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const _
  | @insert i s hi ih => simp only [sum_insert hi]; exact (h i).add ih

theorem prod {α : Type} (s : Finset α) {t : ℝ → α → ℝ}
    (h : ∀ i, RC (fun x => t x i)) : RC (fun x => ∏ i ∈ s, t x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact const _
  | @insert i s hi ih => simp only [prod_insert hi]; exact (h i).mul ih

theorem zeroEq (hf : RC f) (hg : RC g) (h : ∀ x, 0 < x → x < 1 → f x = g x) :
    f 0 = g 0 := by
  by_contra hn
  have hp := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨a,ha,H⟩ := (hf.add hg.neg) _ hp
  let x := min a 1 / 2
  have hx : 0 < x := half_pos (lt_min ha one_pos)
  have h' : x < min a 1 := half_lt_self (lt_min ha one_pos)
  have hl := H x hx (h'.trans_le (min_le_left _ _))
  dsimp only at hl
  rw [h x hx (h'.trans_le (min_le_right _ _)), add_neg_cancel, zero_sub, abs_neg,
    ← sub_eq_add_neg] at hl
  exact lt_irrefl _ hl
end RC

noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

abbrev Asn (m : Fin n → ℕ) := ∀ i, Fin (m i)
abbrev Tab (m : Fin n → ℕ) := ∀ i, Asn m → Fin (m i) → ℝ

variable {m : Fin n → ℕ}

def law (q : Tab m) (t : Fin n) (d : Bool) (x : Asn m) :=
  ∏ i, if d = true ∧ i = t then 1 else q i x (x i)

theorem eval_rc (r : R → Fin n) (P : ℝ → Asn m → ℝ)
    (hp : ∀ x, RC (fun e => P e x))
    (h0 : ∀ S : Finset R, ∀ x, 0 < marg (P 0) (S.image r) x)
    (f : Formula R) (x : Asn m) :
    RC (fun e => (f.map r).eval (P e) x) ∧ 0 < (f.map r).eval (P 0) x := by
  induction f generalizing x with
  | prob i s =>
    simp only [Formula.map, Formula.eval_prob, cond, ← image_singleton, ← image_union]
    have h (S : Finset (Fin n)) : RC (fun e => marg (P e) S x) := RC.sum _ hp
    exact ⟨(h _).div (h _) (h0 _ _), div_pos (h0 _ _) (h0 _ _)⟩
  | mul f g hf hg =>
    simp only [Formula.map, Formula.eval_mul]
    exact ⟨(hf x).1.mul (hg x).1, mul_pos (hf x).2 (hg x).2⟩
  | div f g hf hg =>
    simp only [Formula.map, Formula.eval_div]
    exact ⟨(hf x).1.div (hg x).1 (hg x).2, div_pos (hf x).2 (hg x).2⟩
  | sum s f hf =>
    simp only [Formula.map, Formula.eval_sum]
    exact ⟨RC.sum _ (fun i => (hf i).1), sum_pos (fun i _ => (hf i).2) ⟨x, by simp⟩⟩


-- For a table with zeros, mix each row with the uniform distribution.
-- If all role marginals at zero mixing are positive, the formula and effect
-- extend continuously to this boundary point.
theorem extend_valid (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (q : Tab m)
    (hl : ∀ i x x', (∀ j ∈ G i, x j = x' j) → q i x = q i x')
    (hn : ∀ i x b, 0 ≤ q i x b) (hs : ∀ i x, ∑ b, q i x b = 1)
    (h0 : ∀ S : Finset R, ∀ x, 0 < marg (law q (r 0) false) (S.image r) x)
    (x : Asn m) :
    (F.map r).eval (law q (r 0) false) x =
      marg (law q (r 0) true) {r 0,r 1} x := by
  let u := fun i => (m i : ℝ)⁻¹
  have hpos (i) : 0 < (m i : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (x i).isLt)
  let Q : ℝ → Tab m := fun e i z b => (1-e)*q i z b + e*u i
  have hz : Q 0 = q := by funext i z b; simp [Q]
  have hc (d) (z : Asn m) : RC (fun e => law (Q e) (r 0) d z) := by
    unfold law
    apply RC.prod
    intro i
    by_cases h : d = true ∧ i = r 0
    · simp only [ite_eq_left h]; exact RC.const _
    · simp only [ite_eq_right h, Q, sub_eq_add_neg]
      exact (((RC.const _).add RC.self.neg).mul (RC.const _)).add (RC.self.mul (RC.const _))
  have he := (eval_rc r (fun e => law (Q e) (r 0) false) (hc false)
    (by rw [hz]; exact h0) F x).1
  have hi : RC (fun e => marg (law (Q e) (r 0) true) {r 0,r 1} x) :=
    RC.sum _ (hc true)
  rw [← hz]
  apply he.zeroEq hi
  intro e h1 h2
  let M : Model G (fun i => Fin (m i)) := {
    cpt := Q e
    local_ := by intro i z w h; simp only [Q, hl i z w h]
    pos := fun i z b => add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr h2.le) (hn i z b)) (mul_pos h1 (inv_pos.mpr (hpos i)))
    norm := by
      intro i z
      simp only [Q, sum_add_distrib, ← mul_sum, hs, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, u]
      rw [mul_inv_cancel₀ (hpos i).ne']
      ring }
  have eq : law (Q e) (r 0) false = M.joint := by funext z; simp [law, Model.joint,M]
  rw [eq, hv m M x, Model.effect]
  unfold marg
  rw [sum_filter, sum_filter]
  apply sum_congr rfl
  intro z _
  simp only [Model.doJoint, mem_singleton, mem_insert, forall_eq, forall_eq_or_imp]
  by_cases ht : z (r 0) = x (r 0)
  · by_cases hy : z (r 1) = x (r 1)
    · simp only [ht, hy, ite_true, and_self, law, true_and, M]
      rw [sdiff_singleton_eq_erase, ← filter_ne', prod_filter]
      simp [ite_not]
    · simp [hy, ht]
  · simp [ht]

-- Projection through nodes outside the binding.
def Hidden (r : R → Fin n) (i : Fin n) := ¬ ∃ a, r a = i

instance (i : Fin n) : Decidable (Hidden r i) := by unfold Hidden; infer_instance

inductive Link (G : Graph (Fin n)) (r : R → Fin n) (s : Fin n) : Fin n → Prop
  | edge {i} : s ∈ G i → Link G r s i
  | more {i j} : Link G r s j → Hidden r j → j ∈ G i → Link G r s i

theorem Link.lt {s i : Fin n} (h : Link G r s i) {ρ : Fin n → ℕ}
    (hρ : ∀ i, ∀ j ∈ G i, ρ j < ρ i) : ρ s < ρ i := by
  induction h with
  | edge e => exact hρ _ _ e
  | more _ _ e ih => exact ih.trans (hρ _ _ e)

theorem Link.pre {s j i : Fin n} (h : Link G r j i) (hj : Hidden r j)
    (hs : s ∈ G j) : Link G r s i := by
  induction h with
  | edge e => exact .more (.edge hs) hj e
  | more _ h' e ih => exact .more ih h' e

def Dir (G : Graph (Fin n)) (r : R → Fin n) (a b : R) :=
  Link G r (r a) (r b)

def Bi (G : Graph (Fin n)) (r : R → Fin n) (a b : R) :=
  ∃ s, Hidden r s ∧ Link G r s (r a) ∧ Link G r s (r b)

theorem Bi.rev {a b} (h : Bi G r a b) : Bi G r b a := by
  obtain ⟨s,h,i,j⟩ := h
  exact ⟨s,h,j,i⟩

def Has (G : Graph (Fin n)) (r : R → Fin n) (c : Ch) :=
  if c.latent then Bi G r c.a c.b else c.a = c.b ∨ Dir G r c.a c.b

structure Routing (G : Graph (Fin n)) (r : R → Fin n) (p : Net) where
  inj : Function.Injective r
  s : J → Fin n
  hid : ∀ k, (p k).latent = true → Hidden r (s k)
  obs : ∀ k, (p k).latent = false → s k = r (p k).a
  fed : ∀ k a, reads (p k) a = true → Link G r (s k) (r a)

theorem route {p : Net} (hr : Function.Injective r) (hp : ∀ k, Has G r (p k)) :
    Nonempty (Routing G r p) := by
  have ex (k : J) : ∃ s, ((p k).latent = true → Hidden r s) ∧
      ((p k).latent = false → s = r (p k).a) ∧
      ∀ a, reads (p k) a = true → Link G r s (r a) := by
    have h := hp k
    cases e : (p k).latent with
    | true =>
      simp only [Has,e,ite_true] at h
      obtain ⟨s,hs,ha,hb⟩ := h
      refine ⟨s,fun _ => hs,by simp,?_⟩
      intro a h
      simp [reads,e] at h
      rcases h with ⟨rfl,_⟩ | rfl
      · exact hb
      · exact ha
    | false =>
      simp [Has,e] at h
      refine ⟨_,by simp, fun _ => rfl,?_⟩
      intro a h'
      simp [reads,e] at h'
      obtain ⟨rfl,h'⟩ := h'
      exact h.resolve_left h'
  choose s H using ex
  exact ⟨⟨hr,s,fun k => (H k).1,fun k => (H k).2.1, fun k => (H k).2.2⟩⟩


-- At a non-role node we use a vector of three bits. This permits channels
-- to share vertices while keeping their signals separate.
def arity (r : R → Fin n) (i : Fin n) : ℕ :=
  if Hidden r i then Fintype.card U else Fintype.card Bool

abbrev X (r : R → Fin n) := Asn (arity r)

def hiddenEquiv (h : Hidden r i) : Fin (arity r i) ≃ U :=
  (finCongr (by simp [arity,h])).trans (Fintype.equivFin U).symm

def obsEquiv (h : ¬Hidden r i) : Fin (arity r i) ≃ Bool :=
  (finCongr (by simp [arity,h])).trans (Fintype.equivFin Bool).symm

theorem seen (r : R → Fin n) (a : R) : ¬ Hidden r (r a) :=
  fun h => h ⟨a,rfl⟩

def role (r : R → Fin n) (a : R) := obsEquiv (seen r a)

def view (x : X r) (a : R) := role r a (x (r a))

def out (x : X r) (i : Fin n) (k : J) : Bool :=
  if h : Hidden r i then hiddenEquiv h (x i) k else obsEquiv h (x i)

theorem out_role (x : X r) (a : R) (k : J) : out x (r a) k = view x a := by
  simp only [out,dite_eq_right (seen r a),view,role]

variable {p : Net}
namespace Routing
variable (D : Routing G r p)

def signals (x : X r) (k : J) := out x (D.s k) k

theorem prev {s i} (h : Link G r s i) :
    ∃ j ∈ G i, j = s ∨ Hidden r j ∧ Link G r s j := by
  cases h with
  | edge e => exact ⟨_,e,Or.inl rfl⟩
  | more l hj e => exact ⟨_,e,Or.inr ⟨hj,l⟩⟩

open Classical in
def input (x : X r) (i : Fin n) (k : J) : Bool :=
  if h : Link G r (D.s k) i then out x (prev h).choose k else false

theorem local_input (x y : X r) (i : Fin n) (h : ∀ j ∈ G i, x j = y j) :
    D.input x i = D.input y i := by
  classical
  funext k
  unfold input
  split
  next l => simp only [out,h _ (prev l).choose_spec.1]
  · rfl


-- Good assignments forward every nonsource bit. On the support of the
-- table we recover the entire assignment from the role bits and signals.
def Good (x : X r) :=
  ∀ i, Hidden r i → ∀ k, D.s k ≠ i → out x i k = D.input x i k

theorem transmitted {x : X r} (hg : D.Good x) (ac : Acyclic G)
    (i : Fin n) (k : J) (l : Link G r (D.s k) i) :
    D.input x i k = D.signals x k := by
  classical
  obtain ⟨ρ,H⟩ := ac
  induction i using (measure ρ).wf.induction with
  | h i ih =>
    rw [input, dite_eq_left l]
    obtain ⟨e,h⟩ := (prev l).choose_spec
    rcases h with h|⟨hj,lj⟩
    · rw [h]; rfl
    · rw [hg _ hj k (fun eq => (lj.lt H).ne (congrArg ρ eq))]
      exact ih _ (H _ _ e) lj

def Compatible (w : W) (u : U) : Prop :=
  ∀ k, (p k).latent = false → w (p k).a = u k

theorem compat (x : X r) : Compatible (p := p) (view x) (D.signals x) := by
  intro k h
  rw [signals,D.obs k h,out_role]

open Classical in
def build (w : W) (u : U) : X r := fun i =>
  if h : Hidden r i then
    (hiddenEquiv h).symm fun k => if D.s k = i ∨ Link G r (D.s k) i then u k else false
  else (obsEquiv h).symm (w (not_not.mp h).choose)

theorem build_view (w : W) (u : U) : view (D.build w u) = w := by
  funext a
  simp only [view,role,build,dite_eq_right (seen r a),Equiv.apply_symm_apply]
  exact congrArg w (D.inj (not_not.mp (seen r a)).choose_spec)

open Classical in
theorem build_out (w : W) (u : U) (i) (h : Hidden r i) (k) :
    out (D.build w u) i k = if D.s k = i ∨ Link G r (D.s k) i then u k else false := by
  simp only [out,build,dite_eq_left h,Equiv.apply_symm_apply]

theorem build_signals {w : W} {u : U} (hc : Compatible (p := p) w u) :
    D.signals (D.build w u) = u := by
  classical
  funext k
  unfold signals
  cases e : (p k).latent with
  | false => rw [D.obs k e,out_role,build_view,hc k e]
  | true => simp [D.build_out w u _ (D.hid k e)]

theorem build_good {w : W} {u : U} (hc : Compatible (p := p) w u) :
    D.Good (D.build w u) := by
  classical
  intro i hi k hk
  rw [D.build_out w u i hi k,input]
  by_cases l : Link G r (D.s k) i
  · rw [dite_eq_left l,ite_eq_left (Or.inr l)]
    rcases (prev l).choose_spec.2 with h|⟨hj,lj⟩
    · rw [h]; exact (congrFun (D.build_signals hc) k).symm
    · rw [D.build_out w u _ hj k,ite_eq_left (Or.inr lj)]
  · simp [l,hk]

theorem recover (ac : Acyclic G) (x : X r) (hg : D.Good x) :
    D.build (view x) (D.signals x) = x := by
  classical
  funext i
  by_cases h : Hidden r i
  · apply (hiddenEquiv h).injective
    funext k
    have e : ∀ z : X r, hiddenEquiv h (z i) k = out z i k := by
      intro z; simp [out,h]
    rw [e,e,D.build_out _ _ _ h]
    by_cases hs : D.s k = i
    · simp [signals,hs]
    · rw [hg i h k hs]
      by_cases l : Link G r (D.s k) i
      · simp [l,D.transmitted hg ac i k l]
      · simp [input,l,hs]
  · obtain ⟨a,rfl⟩ := not_not.mp h
    exact (role r a).injective (congrFun (D.build_view _ _) a)

def rate (p : Net) (a : R) (u : U) (b : Bool) : ℝ :=
  (wt p a u b : ℝ) / size p a

theorem wt_pos (p : Net) (a : R) (u : U) (b : Bool) : 0 < wt p a u b := by
  unfold wt; dsimp; omega

theorem size_pos (p : Net) (a : R) : 0 < (size p a : ℝ) := by
  exact Nat.cast_pos.mpr (Nat.add_pos_left (wt_pos _ _ _ _) _)

theorem rate_pos (p : Net) (a : R) (u : U) (b : Bool) : 0 < rate p a u b :=
  div_pos (Nat.cast_pos.mpr (wt_pos _ _ _ _)) (size_pos p a)

theorem rate_sum (p : Net) (a : R) (u : U) : ∑ b, rate p a u b = 1 := by
  have e : wt p a u true + wt p a u false = size p a := by
    simp only [size,wt]
    cases u 0 <;> cases u 1 <;> cases u 2 <;> simp <;> omega
  rw [Fintype.sum_bool, rate, rate, ← add_div, ← Nat.cast_add, e,
    div_self (size_pos p a).ne']

def part (i : Fin n) (x : X r) (k : J) (b : Bool) : ℝ :=
  if D.s k = i then 1/2 else if b = D.input x i k then 1 else 0

def table : Tab (arity r) := fun i x v =>
  if h : Hidden r i then ∏ k, D.part i x k (hiddenEquiv h v k)
  else rate p (not_not.mp h).choose (D.input x i) (obsEquiv h v)

theorem table_role (a : R) (x : X r) (v : Fin (arity r (r a))) :
    D.table (r a) x v = rate p a (D.input x (r a)) (role r a v) := by
  simp only [table, dite_eq_right (seen r a),role,D.inj (not_not.mp (seen r a)).choose_spec]

theorem table_local (i) (x y : X r) (h : ∀ j ∈ G i, x j = y j) :
    D.table i x = D.table i y := by
  funext b; simp only [table,part,D.local_input x y i h]

theorem table_nonneg (i) (x : X r) (b) : 0 ≤ D.table i x b := by
  unfold table
  split
  · apply prod_nonneg
    intro k _
    unfold part
    split_ifs <;> norm_num
  · exact (rate_pos _ _ _ _).le

theorem table_norm (i) (x : X r) : ∑ b, D.table i x b = 1 := by
  by_cases h : Hidden r i
  · simp only [table,dite_eq_left h]
    rw [(hiddenEquiv h).sum_comp (fun u => ∏ k, D.part i x k (u k)),
      ← Fintype.prod_sum (κ := fun _ => Bool) (D.part i x)]
    apply prod_eq_one
    intro k _
    unfold part
    by_cases e : D.s k = i
    · norm_num [e,Fintype.sum_bool]
    · simp [e]
  · obtain ⟨a,rfl⟩ := not_not.mp h
    simp only [D.table_role]
    rw [(role r a).sum_comp (rate p a (D.input x (r a))),rate_sum]

theorem good_of_ne (d : Bool) (x : X r)
    (hne : law D.table (r 0) d x ≠ 0) : D.Good x := by
  intro i hi k hk
  by_contra h
  apply hne
  apply prod_eq_zero (mem_univ i)
  have e : i ≠ r 0 := fun h => hi ⟨_,h.symm⟩
  simp only [e,and_false,ite_false,table,dite_eq_left hi]
  apply prod_eq_zero (mem_univ k)
  simp only [out,dite_eq_left hi] at h
  simp [part,hk,h]

theorem rate_eq (ac : Acyclic G) (x : X r) (hg : D.Good x) (a : R) :
    rate p a (D.input x (r a)) (view x a) = rate p a (D.signals x) (view x a) := by
  have h (k) : (reads (p k) a && D.input x (r a) k == view x a) =
      (reads (p k) a && D.signals x k == view x a) := by
    cases he : reads (p k) a with
    | false => rfl
    | true => rw [D.transmitted hg ac _ _ (D.fed k a he)]
  simp only [rate,wt,h]

def rf (p : Net) (d : Bool) (w : W) (u : U) (a : R) : ℝ :=
  if d = true ∧ a = 0 then 1 else rate p a u (w a)

def sf (p : Net) (w : W) (u : U) (k : J) : ℝ :=
  (srcWt (p k) w (u k) : ℝ) / srcDen (p k)

def weight (p : Net) (d : Bool) (w : W) (u : U) : ℝ :=
  (∏ k, sf p w u k) * ∏ a, rf p d w u a

theorem sf_compat {w : W} {u : U} (h : Compatible (p := p) w u) (k : J) :
    sf p w u k = if (p k).latent then 1/2 else 1 := by
  cases e : (p k).latent <;> simp [sf,srcWt,srcDen,e,show (p k).latent = false → w (p k).a = u k from h k]

theorem sf_out (x : X r) (k : J) (i : Fin n) (h : ¬ Hidden r i) :
    (if D.s k = i then sf p (view x) (D.signals x) k else 1) = 1 := by
  rw [sf_compat (D.compat x)]
  split
  next e =>
    cases hl : (p k).latent with
    | true => exact False.elim (h (e ▸ D.hid k hl))
    | false => rfl
  · rfl


-- Collect the factors at their respective sources. For compatible signals,
-- only latent sources contribute a factor of one half.
theorem factor (ac : Acyclic G) (x : X r) (hg : D.Good x) (d : Bool) :
    law D.table (r 0) d x = weight p d (view x) (D.signals x) := by
  let f := sf p (view x) (D.signals x)
  let g := rf p d (view x) (D.signals x)
  have aux (i) :
      (if d = true ∧ i = r 0 then (1 : ℝ) else D.table i x (x i)) =
        (∏ k, if D.s k = i then f k else 1) * ∏ a, if r a = i then g a else 1 := by
    by_cases h : Hidden r i
    · have e (a) : r a ≠ i := fun he => h ⟨a,he⟩
      simp only [(e 0).symm,and_false,ite_false,table,dite_eq_left h,e,prod_const_one,mul_one]
      apply prod_congr rfl
      intro k _
      by_cases hk : D.s k = i
      · have hl : (p k).latent = true := by
          cases he : (p k).latent with
          | true => rfl
          | false => exact False.elim (e _ ((D.obs k he).symm.trans hk))
        simp [part,hk,f,sf_compat (D.compat x),hl]
      · have hv := hg i h k hk
        simp only [out,dite_eq_left h] at hv
        simp [part,hk,hv]
    · obtain ⟨a,rfl⟩ := not_not.mp h
      simp only [f,D.sf_out x _ _ (seen r a),prod_const_one,one_mul,D.inj.eq_iff,
        Fintype.prod_ite_eq',g,rf,table_role]
      change (if _ then _ else rate p a _ (view x a)) = _
      rw [D.rate_eq ac x hg a]
  unfold law
  simp_rw [aux]
  rw [prod_mul_distrib,prod_comm,prod_comm (f := fun i a => if r a = i then g a else 1)]
  simp only [Fintype.prod_ite_eq,weight,f,g]

theorem positive_weight {w : W} {u : U} (hc : Compatible (p := p) w u) (d) :
    0 < weight p d w u := by
  apply mul_pos
  · apply prod_pos
    intro k _
    rw [sf_compat hc]
    split <;> norm_num
  · apply prod_pos
    intro i _
    unfold rf
    split
    · exact one_pos
    · exact rate_pos _ _ _ _

theorem compat_ne {w : W} {u : U} {d} (h : weight p d w u ≠ 0) :
    Compatible (p := p) w u := by
  intro k he
  by_contra hn
  have e : sf p w u k = 0 := by simp [sf,srcWt,he,hn]
  exact h (by rw [weight, prod_eq_zero (mem_univ k) e, zero_mul])

theorem cube_eq (n) (f : (Fin n → Bool) → ℕ) : cube n f = ∑ v, f v := by
  induction n with
  | zero =>
    rw [cube, Fintype.sum_unique]
    exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    rw [cube,ih, ← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f,
      Fintype.sum_prod_type_right]
    simp only [Fintype.sum_bool,Fin.consEquiv_apply]

theorem count_eq (p : Net) (d) (w : W) :
    (count p d w : ℝ) / total p d = ∑ u, weight p d w u := by
  rw [count,cube_eq,Nat.cast_sum,sum_div]
  apply sum_congr rfl
  intro u _
  cases d <;> norm_num [weight, Fin.prod_univ_three, Fin.prod_univ_four, sf, rf, rate,
    total, mul_div_mul_comm]

theorem agrees_iff (S : Finset R) (w v : W) :
    agrees S w v = true ↔ ∀ a ∈ S, w a = v a := by
  have e (a : R) : (if a ∈ S then w a == v a else true) = true ↔ (a ∈ S → w a = v a) := by
    by_cases h : a ∈ S <;> simp [h]
  simp only [agrees,Bool.and_eq_true,e, and_assoc,Fin.forall_fin_succ,Fin.forall_fin_zero,
    and_true]
  rfl

theorem mass_eq (p : Net) (d) (S : Finset R) (v : W) :
    (mass p d S v : ℝ) =
      ∑ z ∈ univ.filter (fun z : W × U => ∀ a ∈ S, z.1 a = v a), weight p d z.1 z.2 := by
  rw [mass,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,cube_eq,Nat.cast_sum,sum_div,
    sum_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro w _
  dsimp only
  by_cases h : agrees S w v = true
  · rw [ite_eq_left h,sum_ite_irrel (∀ a ∈ S, w a = v a), ite_eq_left ((agrees_iff S w v).mp h)]
    exact count_eq p d w
  · have h2 := mt (agrees_iff S w v).mpr h
    simp [h,h2]

theorem mass_pos (p : Net) (S : Finset R) (v : W) : 0 < (mass p false S v : ℝ) := by
  rw [mass_eq]
  apply sum_pos'
  · intro z _
    apply mul_nonneg
    · apply prod_nonneg
      intro k _
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · apply prod_nonneg
      intro i _
      simpa [rf] using (rate_pos p i z.2 (z.1 i)).le
  · exact ⟨(v,fun k => v (p k).a),by simp,positive_weight (fun _ _ => rfl) _⟩

theorem agree_view (S : Finset R) (x y : X r) :
    (∀ i ∈ S.image r, x i = y i) ↔ (∀ a ∈ S, view x a = view y a) := by
  constructor
  · intro h a ha
    exact congrArg (role r a) (h _ (mem_image_of_mem r ha))
  · intro h i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact (role r a).injective (h a ha)


-- Reindex the nonzero terms by the four role bits and three signals.
-- The inverse map fills in all intermediate nodes by forwarding.
theorem marginal (ac : Acyclic G) (d) (S : Finset R) (y : X r) :
    marg (law D.table (r 0) d) (S.image r) y = (mass p d S (view y) : ℝ) := by
  rw [mass_eq,marg]
  refine sum_bij_ne_zero (fun x _ _ => (view x,D.signals x)) ?_ ?_ ?_ ?_
  · intro x hx _
    simp only [mem_filter,mem_univ,true_and] at hx ⊢
    exact (agree_view S x y).mp hx
  · intro x _ hx z _ hz e
    have h1 := D.recover ac x (D.good_of_ne d x hx)
    have h2 := D.recover ac z (D.good_of_ne d z hz)
    exact h1.symm.trans ((congrArg (fun v : W × U => D.build v.1 v.2) e).trans h2)
  · rintro ⟨w,u⟩ hz hn
    have hc : Compatible (p := p) w u := compat_ne hn
    refine ⟨D.build w u,?_,?_,?_⟩
    · simp only [mem_filter,mem_univ,true_and,agree_view,D.build_view]
      exact (mem_filter.mp hz).2
    · rw [D.factor ac _ (D.build_good hc), D.build_view,D.build_signals hc]
      exact hn
    · rw [D.build_view,D.build_signals hc]
  · intro x _ h
    exact D.factor ac x (D.good_of_ne d x h) d

def put (x : X r) (a : R) (b : Bool) : X r :=
  Function.update x (r a) ((role r a).symm b)

theorem view_put (hr : Function.Injective r) (x : X r) (a : R) (b : Bool) (j : R) :
    view (put x a b) j = if j = a then b else view x j := by
  by_cases hj : j = a
  · subst j; simp [view,put]
  · simp [view,put,Function.update_of_ne (hr.ne hj),hj]

theorem eval_sum_cons (hr : Function.Injective r) {a : R} {s : Finset R}
    (ha : a ∉ s) (x : X r) (f : X r → ℝ) :
    ∑ z ∈ off ((insert a s).image r) x, f z =
      ∑ z ∈ off (s.image r) x, (f (put z a true) + f (put z a false)) := by
  rw [image_insert,sum_off_insert (by simpa [mem_image,hr.eq_iff] using ha)]
  apply sum_congr rfl
  intro z _
  rw [← (role r a).symm.sum_comp (fun v => f (Function.update z (r a) v)), Fintype.sum_bool]
  rfl

theorem eval_prob_net (ac : Acyclic G) (a : R) (s : Finset R) (x : X r) :
    ((Formula.prob a s).map r).eval (law D.table (r 0) false) x =
    ((mass p false ({a} ∪ s) (view x) / mass p false s (view x) : ℚ) : ℝ) := by
  simp only [Formula.map,Formula.eval_prob,cond,← image_singleton,← image_union,
    D.marginal ac,Rat.cast_div]

theorem eval_net (ac : Acyclic G) (x : X r) (hx : view x 0 = true)
    (hy : view x 1 = true) :
    (F.map r).eval (law D.table (r 0) false) x =
    ((value (mass p false) : ℚ) : ℝ) := by
  let P := law D.table (r 0) false
  let f : Formula R := Formula.mul (.prob 0 {1,2}) (.prob 1 {2,3})
  let g : Formula R := Formula.mul (.prob 2 {3}) (.mul (.prob 3 {0}) (.div f (.sum {1} f)))
  have inner (z : X r) :
      ((Formula.sum {1} f).map r).eval P z =
        (f.map r).eval P (put z 1 true) + (f.map r).eval P (put z 1 false) := by
    change ∑ v ∈ off ((insert (1 : R) (∅ : Finset R)).image r) z, (f.map r).eval P v = _
    rw [eval_sum_cons D.inj (notMem_empty _), image_empty,off_empty,sum_singleton]
  have h1 (a b : Bool) :
      view (put (put x 3 b) 2 a) = atW true a b := by
    funext j
    revert j
    simp [Fin.forall_fin_succ,view_put D.inj,hx,hy,atW]
  have h2 (a b y : Bool) :
      view (put (put (put x 3 b) 2 a) 1 y) = atW y a b := by
    funext j
    rw [view_put D.inj,h1]
    revert j
    simp [Fin.forall_fin_succ,atW]
  change ∑ z ∈ off ((insert (2 : R) (insert 3 (∅ : Finset R))).image r) x, (g.map r).eval P z = _
  rw [eval_sum_cons D.inj (by decide : (2 : R) ∉ insert 3 (∅ : Finset R)),
    eval_sum_cons D.inj (notMem_empty _),image_empty,off_empty,sum_singleton]
  have prob := D.eval_prob_net ac
  change ∀ a s z, ((Formula.prob a s).map r).eval P z = _ at prob
  have mul (u v : Formula R) (z : X r) :
      ((u.mul v).map r).eval P z = (u.map r).eval P z * (v.map r).eval P z := rfl
  have div (u v : Formula R) (z : X r) :
      ((u.div v).map r).eval P z = (u.map r).eval P z / (v.map r).eval P z := rfl
  unfold g
  simp only [mul,div,inner]
  unfold f
  simp only [mul,prob,h2,h1,value,Rat.cast_add,Rat.cast_mul,Rat.cast_div]

theorem invalid (ac : Acyclic G) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h : diff p) (hp : ∀ k, Has G r (p k)) (hr : Function.Injective r) : False := by
  obtain ⟨D⟩ := route hr hp
  let x := D.build (atW true true true) (fun _ => true)
  have e : view x = atW true true true := D.build_view _ _
  have eq := extend_valid hv D.table D.table_local D.table_nonneg D.table_norm
    (fun S z => by rw [D.marginal ac]; exact mass_pos _ _ _) x
  rw [D.eval_net ac x (by rw [e];rfl) (by rw [e];rfl),
    show ({r 0,r 1} : Finset (Fin n)) = ({0,1} : Finset R).image r by simp,
    D.marginal ac,e] at eq
  exact h (Rat.cast_injective (α := ℝ) eq)
end Routing

-- A cut colors the relevant roles and their incoming paths. Color zero is
-- reserved for roles outside the ancestral set being used.
def Label (G : Graph (Fin n)) (r : R → Fin n) (c : R → ℕ) (i : Fin n) (k : ℕ) :=
  ∃ b, c b ≠ 0 ∧ c b = k ∧ (r b = i ∨ Hidden r i ∧ Link G r i (r b))

def Closed (G : Graph (Fin n)) (r : R → Fin n) (c : R → ℕ) (U Z : Finset R) :=
  ∀ a b, Dir G r a b → a ∉ U → c b ≠ 0 →
    c a ≠ 0 ∧ (a ∉ Z → c a = c b)

def Joined (G : Graph (Fin n)) (r : R → Fin n) (c : R → ℕ) :=
  ∀ a b, Bi G r a b → c a ≠ 0 → c b ≠ 0 → c a = c b

variable {c : R → ℕ} {Z T : Finset R}

theorem from_role {a : R} (ha : c a ≠ 0) : Label G r c (r a) (c a) :=
  ⟨a,ha,rfl,.inl rfl⟩

theorem at_role (hr : Function.Injective r) {a : R} {k}
    (h : Label G r c (r a) k) : c a ≠ 0 ∧ c a = k := by
  obtain ⟨b,hb,rfl,hb'⟩ := h
  have eq := hr (hb'.resolve_right fun h => seen r a h.1)
  exact eq ▸ ⟨hb,rfl⟩

theorem unique_label (hr : Function.Injective r) (hb : Joined G r c)
    {i k l} (hk : Label G r c i k) (hl : Label G r c i l) : k = l := by
  obtain ⟨a,ha,rfl,h⟩ := hk
  rcases h with rfl|⟨hi,h⟩
  · exact (at_role hr hl).2
  obtain ⟨b,hb',rfl,h'⟩ := hl
  exact hb a b ⟨i,hi,h,(h'.resolve_left (fun e => hi ⟨_,e⟩)).2⟩ ha hb'

theorem parent_label (hc : Closed G r c T Z) {i k j}
    (h : Label G r c i k) (e : j ∈ under G (T.image r) i) :
    ∃ l, Label G r c j l ∧ (j ∉ Z.image r → l = k) := by
  obtain ⟨b,hb,rfl,h⟩ := h
  obtain ⟨ej,ht⟩ := mem_sdiff.mp e
  have l : Link G r j (r b) := by
    rcases h with rfl|⟨hi,h⟩
    · exact .edge ej
    · exact h.pre hi ej
  by_cases hj : Hidden r j
  · exact ⟨_,⟨b,hb,rfl,.inr ⟨hj,l⟩⟩,fun _ => rfl⟩
  obtain ⟨a,rfl⟩ := not_not.mp hj
  obtain ⟨ha,hz⟩ := hc a b l (fun h => ht (mem_image_of_mem _ h)) hb
  exact ⟨_,from_role ha,fun h => hz (fun h' => h (mem_image_of_mem _ h'))⟩

theorem anc_label (hc : Closed G r c T Z) (S : Finset (Fin n))
    (h : ∀ i ∈ S, ∃ k, Label G r c i k) :
    ∀ i ∈ ancestors (under G (T.image r)) S, ∃ k, Label G r c i k := by
  unfold ancestors
  generalize Fintype.card (Fin n) = m
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact ih _ hi
    simp only [mem_filter] at hi
    obtain ⟨j,hj,e⟩ := hi.2
    obtain ⟨k,hk⟩ := ih _ hj
    obtain ⟨l,hl,_⟩ := parent_label hc hk e
    exact ⟨l,hl⟩

theorem noAnc (hr : Function.Injective r) (c : R → ℕ) {b : R}
    (h : Closed G r c ∅ ∅) (hb : c b ≠ 0) (ht : c 0 = 0) :
    r 0 ∉ ancestors G {r b} := by
  have H := anc_label h {r b} (by
    intro i hi; rw [mem_singleton.mp hi]; exact ⟨_,from_role hb⟩)
  rw [image_empty,under_empty] at H
  intro h0
  obtain ⟨k,hk⟩ := H _ h0
  exact (at_role hr hk).1 ht


-- Each ancestor has a unique label. A moral edge with both endpoints
-- outside the conditioning set preserves that label, even if the common
-- child that induces the edge is conditioned on.
theorem one_way (hr : Function.Injective r) (hc : Closed G r c T Z)
    (hb : Joined G r c) {a b : R} (ha : c a ≠ 0) (hb' : c b ≠ 0)
    (hne : c a ≠ c b) (hz : ∀ z ∈ Z, c z ≠ 0) :
    DSepDir (under G (T.image r)) {r a} {r b} (Z.image r) := by
  let H := under G (T.image r)
  let A := ancestors H ({r a} ∪ {r b} ∪ Z.image r)
  have cover : ∀ i ∈ A, ∃ k, Label G r c i k := by
    apply anc_label hc
    intro i hi
    rcases mem_union.mp hi with hi|hi
    · rcases mem_union.mp hi with hi|hi
      · rw [mem_singleton.mp hi]; exact ⟨_,from_role ha⟩
      · rw [mem_singleton.mp hi]; exact ⟨_,from_role hb'⟩
    · obtain ⟨z,hz',rfl⟩ := mem_image.mp hi
      exact ⟨_,from_role (hz _ hz')⟩
  have par {i j k} (h : Label G r c i k) (e : j ∈ H i) (hj : j ∉ Z.image r) :
      Label G r c j k := by
    obtain ⟨l,hl,h'⟩ := parent_label hc h e
    exact h' hj ▸ hl
  have inv (m : ℕ) : ∀ i ∈ (addNeighbours H A (Z.image r))^[m] ({r a} \ Z.image r),
      i ∉ Z.image r ∧ Label G r c i (c a) := by
    induction m with
    | zero =>
      intro i hi
      obtain ⟨hi,hz'⟩ := mem_sdiff.mp hi
      rw [mem_singleton.mp hi] at *
      exact ⟨hz',from_role ha⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with hj|hj
      · exact ih _ hj
      simp only [mem_filter] at hj
      obtain ⟨hjz,i,hi,_,hja,e⟩ := hj.2
      obtain ⟨hiz,hil⟩ := ih _ hi
      refine ⟨hjz,?_⟩
      rcases e with e|e|⟨v,hv,e1,e2⟩
      · exact par hil e hjz
      · obtain ⟨k,hk⟩ := cover _ hja
        exact unique_label hr hb (par hk e hiz) hil ▸ hk
      · obtain ⟨k,hk⟩ := cover _ hv
        exact unique_label hr hb (par hk e1 hiz) hil ▸ par hk e2 hjz
  apply disjoint_left.mpr
  intro i hi hi'
  have h := (inv (Fintype.card (Fin n)) i hi).2
  rw [mem_singleton.mp (mem_sdiff.mp hi').1] at h
  exact hne (at_role hr h).2.symm

theorem cut (hr : Function.Injective r) (c : R → ℕ) (T Z : Finset R) (a b : R)
    (hc : Closed G r c T Z) (hb : Joined G r c) (ha : c a ≠ 0) (hb' : c b ≠ 0)
    (hne : c a ≠ c b) (hz : ∀ z ∈ Z, c z ≠ 0) :
    DSep (under G (T.image r)) {r a} {r b} (Z.image r) :=
  ⟨one_way hr hc hb ha hb' hne hz, one_way hr hc hb hb' ha hne.symm hz⟩

theorem no_rev {a b : R} (h : ¬ Bi G r a b) : ¬ Bi G r b a := fun h' => h h'.rev

def quad (a b c d : ℕ) (i : R) := if i = 0 then a else if i = 1 then b else if i = 2 then c else d

-- Cut certificates use only missing projected edges. Each digit of a
-- coloring corresponds to one role, in the order T, Y, A, B.
theorem cut0_0 (hr : Function.Injective r)
    (hd01 : ¬ Dir G r 0 1) (hb01 : ¬ Bi G r 0 1) (hd10 : ¬ Dir G r 1 0) (hd12 : ¬ Dir G r 1 2)
    (hb12 : ¬ Bi G r 1 2) (hd30 : ¬ Dir G r 3 0) (hd31 : ¬ Dir G r 3 1) (hd32 : ¬ Dir G r 3 2) :
    DSep G {r 0} {r 1} {r 2} := by
  have hrb01 := no_rev hb01
  have hrb12 := no_rev hb12
  suffices DSep (under G ((∅ : Finset R).image r)) {r 0} {r 1} (({2} : Finset R).image r) by simpa
  apply cut hr (quad 1 2 1 0) ∅ {2} 0 1
  all_goals simp [Closed,Joined,Fin.forall_fin_succ,quad]
  all_goals simp_all only [not_false_eq_true, and_self]

theorem cut0_1 (hr : Function.Injective r)
    (hd01 : ¬ Dir G r 0 1) (hb01 : ¬ Bi G r 0 1) (hd10 : ¬ Dir G r 1 0) (hd12 : ¬ Dir G r 1 2)
    (hb12 : ¬ Bi G r 1 2) (hd13 : ¬ Dir G r 1 3) (hb13 : ¬ Bi G r 1 3) (hd31 : ¬ Dir G r 3 1) :
    DSep G {r 0} {r 1} {r 2} := by
  have hrb01 := no_rev hb01
  have hrb12 := no_rev hb12
  have hrb13 := no_rev hb13
  suffices DSep (under G ((∅ : Finset R).image r)) {r 0} {r 1} (({2} : Finset R).image r) by simpa
  apply cut hr (quad 1 2 1 1) ∅ {2} 0 1
  all_goals simp [Closed,Joined,Fin.forall_fin_succ,quad]
  all_goals simp_all only [not_false_eq_true, and_self]

theorem cut0_2 (hr : Function.Injective r)
    (hd01 : ¬ Dir G r 0 1) (hb01 : ¬ Bi G r 0 1) (hd03 : ¬ Dir G r 0 3) (hb03 : ¬ Bi G r 0 3)
    (hd10 : ¬ Dir G r 1 0) (hd12 : ¬ Dir G r 1 2) (hb12 : ¬ Bi G r 1 2) (hb23 : ¬ Bi G r 2 3)
    (hd30 : ¬ Dir G r 3 0) (hd32 : ¬ Dir G r 3 2) :
    DSep G {r 0} {r 1} {r 2} := by
  have hrb01 := no_rev hb01
  have hrb03 := no_rev hb03
  have hrb12 := no_rev hb12
  have hrb23 := no_rev hb23
  suffices DSep (under G ((∅ : Finset R).image r)) {r 0} {r 1} (({2} : Finset R).image r) by simpa
  apply cut hr (quad 1 2 1 2) ∅ {2} 0 1
  all_goals simp [Closed,Joined,Fin.forall_fin_succ,quad]
  all_goals simp_all only [not_false_eq_true, and_self]

theorem cut0_3 (hr : Function.Injective r)
    (hd01 : ¬ Dir G r 0 1) (hb01 : ¬ Bi G r 0 1) (hd02 : ¬ Dir G r 0 2) (hb02 : ¬ Bi G r 0 2)
    (hd10 : ¬ Dir G r 1 0) (hd30 : ¬ Dir G r 3 0) (hd31 : ¬ Dir G r 3 1) (hd32 : ¬ Dir G r 3 2) :
    DSep G {r 0} {r 1} {r 2} := by
  have hrb01 := no_rev hb01
  have hrb02 := no_rev hb02
  suffices DSep (under G ((∅ : Finset R).image r)) {r 0} {r 1} (({2} : Finset R).image r) by simpa
  apply cut hr (quad 1 2 2 0) ∅ {2} 0 1
  all_goals simp [Closed,Joined,Fin.forall_fin_succ,quad]
  all_goals simp_all only [not_false_eq_true, and_self]

theorem cut0_4 (hr : Function.Injective r)
    (hd01 : ¬ Dir G r 0 1) (hb01 : ¬ Bi G r 0 1) (hd02 : ¬ Dir G r 0 2) (hb02 : ¬ Bi G r 0 2)
    (hd10 : ¬ Dir G r 1 0) (hd13 : ¬ Dir G r 1 3) (hb13 : ¬ Bi G r 1 3) (hb23 : ¬ Bi G r 2 3)
    (hd31 : ¬ Dir G r 3 1) (hd32 : ¬ Dir G r 3 2) :
    DSep G {r 0} {r 1} {r 2} := by
  have hrb01 := no_rev hb01
  have hrb02 := no_rev hb02
  have hrb13 := no_rev hb13
  have hrb23 := no_rev hb23
  suffices DSep (under G ((∅ : Finset R).image r)) {r 0} {r 1} (({2} : Finset R).image r) by simpa
  apply cut hr (quad 1 2 2 1) ∅ {2} 0 1
  all_goals simp [Closed,Joined,Fin.forall_fin_succ,quad]
  all_goals simp_all only [not_false_eq_true, and_self]

theorem cut0_5 (hr : Function.Injective r)
    (hd01 : ¬ Dir G r 0 1) (hb01 : ¬ Bi G r 0 1) (hd02 : ¬ Dir G r 0 2) (hb02 : ¬ Bi G r 0 2)
    (hd03 : ¬ Dir G r 0 3) (hb03 : ¬ Bi G r 0 3) (hd10 : ¬ Dir G r 1 0) (hd30 : ¬ Dir G r 3 0) :
    DSep G {r 0} {r 1} {r 2} := by
  have hrb01 := no_rev hb01
  have hrb02 := no_rev hb02
  have hrb03 := no_rev hb03
  suffices DSep (under G ((∅ : Finset R).image r)) {r 0} {r 1} (({2} : Finset R).image r) by simpa
  apply cut hr (quad 1 2 2 2) ∅ {2} 0 1
  all_goals simp [Closed,Joined,Fin.forall_fin_succ,quad]
  all_goals simp_all only [not_false_eq_true, and_self]

theorem cut1_0 (hr : Function.Injective r)
    (hd03 : ¬ Dir G r 0 3) (hb03 : ¬ Bi G r 0 3) (hd10 : ¬ Dir G r 1 0) (hd13 : ¬ Dir G r 1 3)
    (hd20 : ¬ Dir G r 2 0) (hd23 : ¬ Dir G r 2 3) (hd30 : ¬ Dir G r 3 0) :
    DSep G {r 0} {r 3} ∅ := by
  have hrb03 := no_rev hb03
  suffices DSep (under G ((∅ : Finset R).image r)) {r 0} {r 3} ((∅ : Finset R).image r) by simpa
  apply cut hr (quad 1 0 0 2) ∅ ∅ 0 3
  all_goals simp [Closed,Joined,Fin.forall_fin_succ,quad]
  all_goals simp_all only [not_false_eq_true, and_self]

theorem cut1_1 (hr : Function.Injective r)
    (hd03 : ¬ Dir G r 0 3) (hb03 : ¬ Bi G r 0 3) (hd10 : ¬ Dir G r 1 0) (hd12 : ¬ Dir G r 1 2)
    (hd13 : ¬ Dir G r 1 3) (hd23 : ¬ Dir G r 2 3) (hb23 : ¬ Bi G r 2 3) (hd30 : ¬ Dir G r 3 0)
    (hd32 : ¬ Dir G r 3 2) :
    DSep G {r 0} {r 3} ∅ := by
  have hrb03 := no_rev hb03
  have hrb23 := no_rev hb23
  suffices DSep (under G ((∅ : Finset R).image r)) {r 0} {r 3} ((∅ : Finset R).image r) by simpa
  apply cut hr (quad 1 0 1 2) ∅ ∅ 0 3
  all_goals simp [Closed,Joined,Fin.forall_fin_succ,quad]
  all_goals simp_all only [not_false_eq_true, and_self]

theorem cut1_6 (hr : Function.Injective r)
    (hd01 : ¬ Dir G r 0 1) (hb01 : ¬ Bi G r 0 1) (hd03 : ¬ Dir G r 0 3) (hb03 : ¬ Bi G r 0 3)
    (hd10 : ¬ Dir G r 1 0) (hd20 : ¬ Dir G r 2 0) (hd21 : ¬ Dir G r 2 1) (hd23 : ¬ Dir G r 2 3)
    (hd30 : ¬ Dir G r 3 0) :
    DSep G {r 0} {r 3} ∅ := by
  have hrb01 := no_rev hb01
  have hrb03 := no_rev hb03
  suffices DSep (under G ((∅ : Finset R).image r)) {r 0} {r 3} ((∅ : Finset R).image r) by simpa
  apply cut hr (quad 1 2 0 2) ∅ ∅ 0 3
  all_goals simp [Closed,Joined,Fin.forall_fin_succ,quad]
  all_goals simp_all only [not_false_eq_true, and_self]

theorem cut1_7 (hr : Function.Injective r)
    (hd01 : ¬ Dir G r 0 1) (hb01 : ¬ Bi G r 0 1) (hd03 : ¬ Dir G r 0 3) (hb03 : ¬ Bi G r 0 3)
    (hd10 : ¬ Dir G r 1 0) (hd12 : ¬ Dir G r 1 2) (hb12 : ¬ Bi G r 1 2) (hd21 : ¬ Dir G r 2 1)
    (hd23 : ¬ Dir G r 2 3) (hb23 : ¬ Bi G r 2 3) (hd30 : ¬ Dir G r 3 0) (hd32 : ¬ Dir G r 3 2) :
    DSep G {r 0} {r 3} ∅ := by
  have hrb01 := no_rev hb01
  have hrb03 := no_rev hb03
  have hrb12 := no_rev hb12
  have hrb23 := no_rev hb23
  suffices DSep (under G ((∅ : Finset R).image r)) {r 0} {r 3} ((∅ : Finset R).image r) by simpa
  apply cut hr (quad 1 2 1 2) ∅ ∅ 0 3
  all_goals simp [Closed,Joined,Fin.forall_fin_succ,quad]
  all_goals simp_all only [not_false_eq_true, and_self]

theorem cut1_8 (hr : Function.Injective r)
    (hd01 : ¬ Dir G r 0 1) (hb01 : ¬ Bi G r 0 1) (hd02 : ¬ Dir G r 0 2) (hb02 : ¬ Bi G r 0 2)
    (hd03 : ¬ Dir G r 0 3) (hb03 : ¬ Bi G r 0 3) (hd10 : ¬ Dir G r 1 0) (hd20 : ¬ Dir G r 2 0)
    (hd30 : ¬ Dir G r 3 0) :
    DSep G {r 0} {r 3} ∅ := by
  have hrb01 := no_rev hb01
  have hrb02 := no_rev hb02
  have hrb03 := no_rev hb03
  suffices DSep (under G ((∅ : Finset R).image r)) {r 0} {r 3} ((∅ : Finset R).image r) by simpa
  apply cut hr (quad 1 2 2 2) ∅ ∅ 0 3
  all_goals simp [Closed,Joined,Fin.forall_fin_succ,quad]
  all_goals simp_all only [not_false_eq_true, and_self]

theorem cut2_0 (hr : Function.Injective r)
    (hd01 : ¬ Dir G r 0 1) (hd03 : ¬ Dir G r 0 3) (hd13 : ¬ Dir G r 1 3) (hb13 : ¬ Bi G r 1 3)
    (hd21 : ¬ Dir G r 2 1) (hd23 : ¬ Dir G r 2 3) (hd31 : ¬ Dir G r 3 1) :
    DSep G {r 1} {r 3} ∅ := by
  have hrb13 := no_rev hb13
  suffices DSep (under G ((∅ : Finset R).image r)) {r 1} {r 3} ((∅ : Finset R).image r) by simpa
  apply cut hr (quad 0 1 0 2) ∅ ∅ 1 3
  all_goals simp [Closed,Joined,Fin.forall_fin_succ,quad]
  all_goals simp_all only [not_false_eq_true, and_self]

theorem cut2_1 (hr : Function.Injective r)
    (hd01 : ¬ Dir G r 0 1) (hd02 : ¬ Dir G r 0 2) (hd03 : ¬ Dir G r 0 3) (hd13 : ¬ Dir G r 1 3)
    (hb13 : ¬ Bi G r 1 3) (hd23 : ¬ Dir G r 2 3) (hb23 : ¬ Bi G r 2 3) (hd31 : ¬ Dir G r 3 1)
    (hd32 : ¬ Dir G r 3 2) :
    DSep G {r 1} {r 3} ∅ := by
  have hrb13 := no_rev hb13
  have hrb23 := no_rev hb23
  suffices DSep (under G ((∅ : Finset R).image r)) {r 1} {r 3} ((∅ : Finset R).image r) by simpa
  apply cut hr (quad 0 1 1 2) ∅ ∅ 1 3
  all_goals simp [Closed,Joined,Fin.forall_fin_succ,quad]
  all_goals simp_all only [not_false_eq_true, and_self]

theorem cut2_6 (hr : Function.Injective r)
    (hd01 : ¬ Dir G r 0 1) (hb01 : ¬ Bi G r 0 1) (hd10 : ¬ Dir G r 1 0) (hd13 : ¬ Dir G r 1 3)
    (hb13 : ¬ Bi G r 1 3) (hd20 : ¬ Dir G r 2 0) (hd21 : ¬ Dir G r 2 1) (hd23 : ¬ Dir G r 2 3)
    (hd31 : ¬ Dir G r 3 1) :
    DSep G {r 1} {r 3} ∅ := by
  have hrb01 := no_rev hb01
  have hrb13 := no_rev hb13
  suffices DSep (under G ((∅ : Finset R).image r)) {r 1} {r 3} ((∅ : Finset R).image r) by simpa
  apply cut hr (quad 2 1 0 2) ∅ ∅ 1 3
  all_goals simp [Closed,Joined,Fin.forall_fin_succ,quad]
  all_goals simp_all only [not_false_eq_true, and_self]

theorem cut2_7 (hr : Function.Injective r)
    (hd01 : ¬ Dir G r 0 1) (hb01 : ¬ Bi G r 0 1) (hd02 : ¬ Dir G r 0 2) (hb02 : ¬ Bi G r 0 2)
    (hd10 : ¬ Dir G r 1 0) (hd13 : ¬ Dir G r 1 3) (hb13 : ¬ Bi G r 1 3) (hd20 : ¬ Dir G r 2 0)
    (hd23 : ¬ Dir G r 2 3) (hb23 : ¬ Bi G r 2 3) (hd31 : ¬ Dir G r 3 1) (hd32 : ¬ Dir G r 3 2) :
    DSep G {r 1} {r 3} ∅ := by
  have hrb01 := no_rev hb01
  have hrb02 := no_rev hb02
  have hrb13 := no_rev hb13
  have hrb23 := no_rev hb23
  suffices DSep (under G ((∅ : Finset R).image r)) {r 1} {r 3} ((∅ : Finset R).image r) by simpa
  apply cut hr (quad 2 1 1 2) ∅ ∅ 1 3
  all_goals simp [Closed,Joined,Fin.forall_fin_succ,quad]
  all_goals simp_all only [not_false_eq_true, and_self]

theorem cut2_8 (hr : Function.Injective r)
    (hd01 : ¬ Dir G r 0 1) (hb01 : ¬ Bi G r 0 1) (hd10 : ¬ Dir G r 1 0) (hd12 : ¬ Dir G r 1 2)
    (hb12 : ¬ Bi G r 1 2) (hd13 : ¬ Dir G r 1 3) (hb13 : ¬ Bi G r 1 3) (hd21 : ¬ Dir G r 2 1)
    (hd31 : ¬ Dir G r 3 1) :
    DSep G {r 1} {r 3} ∅ := by
  have hrb01 := no_rev hb01
  have hrb12 := no_rev hb12
  have hrb13 := no_rev hb13
  suffices DSep (under G ((∅ : Finset R).image r)) {r 1} {r 3} ((∅ : Finset R).image r) by simpa
  apply cut hr (quad 2 1 2 2) ∅ ∅ 1 3
  all_goals simp [Closed,Joined,Fin.forall_fin_succ,quad]
  all_goals simp_all only [not_false_eq_true, and_self]

theorem cut3_0 (hr : Function.Injective r)
    (hd01 : ¬ Dir G r 0 1) (hd21 : ¬ Dir G r 2 1) (hd31 : ¬ Dir G r 3 1) :
    r 0 ∉ ancestors G {r 1} := by
  apply noAnc hr (quad 0 1 0 0)
  all_goals simp [Closed,Fin.forall_fin_succ,quad]
  simp_all only [not_false_eq_true, and_self]

theorem cut3_1 (hr : Function.Injective r)
    (hd01 : ¬ Dir G r 0 1) (hd03 : ¬ Dir G r 0 3) (hd21 : ¬ Dir G r 2 1) (hd23 : ¬ Dir G r 2 3) :
    r 0 ∉ ancestors G {r 1} := by
  apply noAnc hr (quad 0 1 0 1)
  all_goals simp [Closed,Fin.forall_fin_succ,quad]
  simp_all only [not_false_eq_true, and_self]

theorem cut3_2 (hr : Function.Injective r)
    (hd01 : ¬ Dir G r 0 1) (hd02 : ¬ Dir G r 0 2) (hd31 : ¬ Dir G r 3 1) (hd32 : ¬ Dir G r 3 2) :
    r 0 ∉ ancestors G {r 1} := by
  apply noAnc hr (quad 0 1 1 0)
  all_goals simp [Closed,Fin.forall_fin_succ,quad]
  simp_all only [not_false_eq_true, and_self]

theorem cut3_3 (hr : Function.Injective r)
    (hd01 : ¬ Dir G r 0 1) (hd02 : ¬ Dir G r 0 2) (hd03 : ¬ Dir G r 0 3) :
    r 0 ∉ ancestors G {r 1} := by
  apply noAnc hr (quad 0 1 1 1)
  all_goals simp [Closed,Fin.forall_fin_succ,quad]
  simp_all only [not_false_eq_true, and_self]

theorem cut4_2 (hr : Function.Injective r)
    (hd01 : ¬ Dir G r 0 1) (hb01 : ¬ Bi G r 0 1) (hd10 : ¬ Dir G r 1 0) (hd12 : ¬ Dir G r 1 2)
    (hb12 : ¬ Bi G r 1 2) (hd13 : ¬ Dir G r 1 3) (hb13 : ¬ Bi G r 1 3) (hd21 : ¬ Dir G r 2 1) :
    DSep G {r 0} {r 1} {r 3} := by
  have hrb01 := no_rev hb01
  have hrb12 := no_rev hb12
  have hrb13 := no_rev hb13
  suffices DSep (under G ((∅ : Finset R).image r)) {r 0} {r 1} (({3} : Finset R).image r) by simpa
  apply cut hr (quad 1 2 1 1) ∅ {3} 0 1
  all_goals simp [Closed,Joined,Fin.forall_fin_succ,quad]
  all_goals simp_all only [not_false_eq_true, and_self]

theorem cut4_4 (hr : Function.Injective r)
    (hd01 : ¬ Dir G r 0 1) (hb01 : ¬ Bi G r 0 1) (hd02 : ¬ Dir G r 0 2) (hb02 : ¬ Bi G r 0 2)
    (hd10 : ¬ Dir G r 1 0) (hd13 : ¬ Dir G r 1 3) (hb13 : ¬ Bi G r 1 3) (hd20 : ¬ Dir G r 2 0)
    (hd23 : ¬ Dir G r 2 3) (hb23 : ¬ Bi G r 2 3) :
    DSep G {r 0} {r 1} {r 3} := by
  have hrb01 := no_rev hb01
  have hrb02 := no_rev hb02
  have hrb13 := no_rev hb13
  have hrb23 := no_rev hb23
  suffices DSep (under G ((∅ : Finset R).image r)) {r 0} {r 1} (({3} : Finset R).image r) by simpa
  apply cut hr (quad 1 2 2 1) ∅ {3} 0 1
  all_goals simp [Closed,Joined,Fin.forall_fin_succ,quad]
  all_goals simp_all only [not_false_eq_true, and_self]

theorem cut5_0 (hr : Function.Injective r)
    (hb01 : ¬ Bi G r 0 1) (hd10 : ¬ Dir G r 1 0) (hd20 : ¬ Dir G r 2 0) (hd21 : ¬ Dir G r 2 1)
    (hd30 : ¬ Dir G r 3 0) (hd31 : ¬ Dir G r 3 1) :
    DSep (under G {r 0}) {r 0} {r 1} ∅ := by
  have hrb01 := no_rev hb01
  suffices DSep (under G (({0} : Finset R).image r)) {r 0} {r 1} ((∅ : Finset R).image r) by simpa
  apply cut hr (quad 1 2 0 0) {0} ∅ 0 1
  all_goals simp [Closed,Joined,Fin.forall_fin_succ,quad]
  all_goals simp_all only [not_false_eq_true, and_self]

theorem cut5_3 (hr : Function.Injective r)
    (hb01 : ¬ Bi G r 0 1) (hd10 : ¬ Dir G r 1 0) (hd12 : ¬ Dir G r 1 2) (hb12 : ¬ Bi G r 1 2)
    (hd21 : ¬ Dir G r 2 1) (hd30 : ¬ Dir G r 3 0) (hd31 : ¬ Dir G r 3 1) (hd32 : ¬ Dir G r 3 2) :
    DSep (under G {r 0}) {r 0} {r 1} ∅ := by
  have hrb01 := no_rev hb01
  have hrb12 := no_rev hb12
  suffices DSep (under G (({0} : Finset R).image r)) {r 0} {r 1} ((∅ : Finset R).image r) by simpa
  apply cut hr (quad 1 2 1 0) {0} ∅ 0 1
  all_goals simp [Closed,Joined,Fin.forall_fin_succ,quad]
  all_goals simp_all only [not_false_eq_true, and_self]

theorem cut5_4 (hr : Function.Injective r)
    (hb01 : ¬ Bi G r 0 1) (hd10 : ¬ Dir G r 1 0) (hd12 : ¬ Dir G r 1 2) (hb12 : ¬ Bi G r 1 2)
    (hd13 : ¬ Dir G r 1 3) (hb13 : ¬ Bi G r 1 3) (hd21 : ¬ Dir G r 2 1) (hd31 : ¬ Dir G r 3 1) :
    DSep (under G {r 0}) {r 0} {r 1} ∅ := by
  have hrb01 := no_rev hb01
  have hrb12 := no_rev hb12
  have hrb13 := no_rev hb13
  suffices DSep (under G (({0} : Finset R).image r)) {r 0} {r 1} ((∅ : Finset R).image r) by simpa
  apply cut hr (quad 1 2 1 1) {0} ∅ 0 1
  all_goals simp [Closed,Joined,Fin.forall_fin_succ,quad]
  all_goals simp_all only [not_false_eq_true, and_self]

theorem cut5_6 (hr : Function.Injective r)
    (hb01 : ¬ Bi G r 0 1) (hb02 : ¬ Bi G r 0 2) (hd10 : ¬ Dir G r 1 0) (hd20 : ¬ Dir G r 2 0)
    (hd30 : ¬ Dir G r 3 0) (hd31 : ¬ Dir G r 3 1) (hd32 : ¬ Dir G r 3 2) :
    DSep (under G {r 0}) {r 0} {r 1} ∅ := by
  have hrb01 := no_rev hb01
  have hrb02 := no_rev hb02
  suffices DSep (under G (({0} : Finset R).image r)) {r 0} {r 1} ((∅ : Finset R).image r) by simpa
  apply cut hr (quad 1 2 2 0) {0} ∅ 0 1
  all_goals simp [Closed,Joined,Fin.forall_fin_succ,quad]
  all_goals simp_all only [not_false_eq_true, and_self]

theorem cut5_8 (hr : Function.Injective r)
    (hb01 : ¬ Bi G r 0 1) (hb02 : ¬ Bi G r 0 2) (hb03 : ¬ Bi G r 0 3) (hd10 : ¬ Dir G r 1 0)
    (hd20 : ¬ Dir G r 2 0) (hd30 : ¬ Dir G r 3 0) :
    DSep (under G {r 0}) {r 0} {r 1} ∅ := by
  have hrb01 := no_rev hb01
  have hrb02 := no_rev hb02
  have hrb03 := no_rev hb03
  suffices DSep (under G (({0} : Finset R).image r)) {r 0} {r 1} ((∅ : Finset R).image r) by simpa
  apply cut hr (quad 1 2 2 2) {0} ∅ 0 1
  all_goals simp [Closed,Joined,Fin.forall_fin_succ,quad]
  all_goals simp_all only [not_false_eq_true, and_self]

theorem cut6_0 (hr : Function.Injective r)
    (hd03 : ¬ Dir G r 0 3) (hb03 : ¬ Bi G r 0 3) (hb13 : ¬ Bi G r 1 3) (hb23 : ¬ Bi G r 2 3)
    (hd30 : ¬ Dir G r 3 0) (hd31 : ¬ Dir G r 3 1) (hd32 : ¬ Dir G r 3 2) :
    DSep G {r 0} {r 3} {r 2,r 1} := by
  have hrb03 := no_rev hb03
  have hrb13 := no_rev hb13
  have hrb23 := no_rev hb23
  suffices DSep (under G ((∅ : Finset R).image r)) {r 0} {r 3} (({2,1} : Finset R).image r) by simpa
  apply cut hr (quad 1 1 1 2) ∅ {2,1} 0 3
  all_goals simp [Closed,Joined,Fin.forall_fin_succ,quad]
  all_goals simp_all only [not_false_eq_true, and_self]

theorem cut6_1 (hr : Function.Injective r)
    (hd02 : ¬ Dir G r 0 2) (hb02 : ¬ Bi G r 0 2) (hd03 : ¬ Dir G r 0 3) (hb03 : ¬ Bi G r 0 3)
    (hb12 : ¬ Bi G r 1 2) (hb13 : ¬ Bi G r 1 3) (hd30 : ¬ Dir G r 3 0) (hd31 : ¬ Dir G r 3 1) :
    DSep G {r 0} {r 3} {r 2,r 1} := by
  have hrb02 := no_rev hb02
  have hrb03 := no_rev hb03
  have hrb12 := no_rev hb12
  have hrb13 := no_rev hb13
  suffices DSep (under G ((∅ : Finset R).image r)) {r 0} {r 3} (({2,1} : Finset R).image r) by simpa
  apply cut hr (quad 1 1 2 2) ∅ {2,1} 0 3
  all_goals simp [Closed,Joined,Fin.forall_fin_succ,quad]
  all_goals simp_all only [not_false_eq_true, and_self]

theorem cut7_1 (hr : Function.Injective r)
    (hd02 : ¬ Dir G r 0 2) (hb02 : ¬ Bi G r 0 2) (hd03 : ¬ Dir G r 0 3) (hb03 : ¬ Bi G r 0 3)
    (hd10 : ¬ Dir G r 1 0) (hd12 : ¬ Dir G r 1 2) (hd13 : ¬ Dir G r 1 3) (hd20 : ¬ Dir G r 2 0) :
    DSep G {r 0} {r 2} {r 3} := by
  have hrb02 := no_rev hb02
  have hrb03 := no_rev hb03
  suffices DSep (under G ((∅ : Finset R).image r)) {r 0} {r 2} (({3} : Finset R).image r) by simpa
  apply cut hr (quad 1 0 2 2) ∅ {3} 0 2
  all_goals simp [Closed,Joined,Fin.forall_fin_succ,quad]
  all_goals simp_all only [not_false_eq_true, and_self]

theorem cut7_2 (hr : Function.Injective r)
    (hd02 : ¬ Dir G r 0 2) (hb02 : ¬ Bi G r 0 2) (hd12 : ¬ Dir G r 1 2) (hb12 : ¬ Bi G r 1 2)
    (hd20 : ¬ Dir G r 2 0) (hd21 : ¬ Dir G r 2 1) (hd23 : ¬ Dir G r 2 3) (hb23 : ¬ Bi G r 2 3) :
    DSep G {r 0} {r 2} {r 3} := by
  have hrb02 := no_rev hb02
  have hrb12 := no_rev hb12
  have hrb23 := no_rev hb23
  suffices DSep (under G ((∅ : Finset R).image r)) {r 0} {r 2} (({3} : Finset R).image r) by simpa
  apply cut hr (quad 1 1 2 1) ∅ {3} 0 2
  all_goals simp [Closed,Joined,Fin.forall_fin_succ,quad]
  all_goals simp_all only [not_false_eq_true, and_self]

theorem cut8_2 (hr : Function.Injective r)
    (hb01 : ¬ Bi G r 0 1) (hb03 : ¬ Bi G r 0 3) (hd10 : ¬ Dir G r 1 0) (hd12 : ¬ Dir G r 1 2)
    (hb12 : ¬ Bi G r 1 2) (hd21 : ¬ Dir G r 2 1) (hd23 : ¬ Dir G r 2 3) (hb23 : ¬ Bi G r 2 3) :
    DSep G {r 1} {r 2} {r 0,r 3} := by
  have hrb01 := no_rev hb01
  have hrb03 := no_rev hb03
  have hrb12 := no_rev hb12
  have hrb23 := no_rev hb23
  suffices DSep (under G ((∅ : Finset R).image r)) {r 1} {r 2} (({0,3} : Finset R).image r) by simpa
  apply cut hr (quad 2 1 2 1) ∅ {0,3} 1 2
  all_goals simp [Closed,Joined,Fin.forall_fin_succ,quad]
  all_goals simp_all only [not_false_eq_true, and_self]

theorem cut8_3 (hr : Function.Injective r)
    (hb01 : ¬ Bi G r 0 1) (hd10 : ¬ Dir G r 1 0) (hd12 : ¬ Dir G r 1 2) (hb12 : ¬ Bi G r 1 2)
    (hd13 : ¬ Dir G r 1 3) (hb13 : ¬ Bi G r 1 3) (hd21 : ¬ Dir G r 2 1) :
    DSep G {r 1} {r 2} {r 0,r 3} := by
  have hrb01 := no_rev hb01
  have hrb12 := no_rev hb12
  have hrb13 := no_rev hb13
  suffices DSep (under G ((∅ : Finset R).image r)) {r 1} {r 2} (({0,3} : Finset R).image r) by simpa
  apply cut hr (quad 2 1 2 2) ∅ {0,3} 1 2
  all_goals simp [Closed,Joined,Fin.forall_fin_succ,quad]
  all_goals simp_all only [not_false_eq_true, and_self]

theorem cut9_5 (hr : Function.Injective r)
    (hd03 : ¬ Dir G r 0 3) (hb03 : ¬ Bi G r 0 3) (hd13 : ¬ Dir G r 1 3) (hb13 : ¬ Bi G r 1 3)
    (hb23 : ¬ Bi G r 2 3) (hd30 : ¬ Dir G r 3 0) (hd31 : ¬ Dir G r 3 1) (hd32 : ¬ Dir G r 3 2) :
    DSep G {r 3} {r 1} {r 2} := by
  have hrb03 := no_rev hb03
  have hrb13 := no_rev hb13
  have hrb23 := no_rev hb23
  suffices DSep (under G ((∅ : Finset R).image r)) {r 3} {r 1} (({2} : Finset R).image r) by simpa
  apply cut hr (quad 2 2 2 1) ∅ {2} 3 1
  all_goals simp [Closed,Joined,Fin.forall_fin_succ,quad]
  all_goals simp_all only [not_false_eq_true, and_self]

theorem cut10_0 (hr : Function.Injective r)
    (hb01 : ¬ Bi G r 0 1) (hd10 : ¬ Dir G r 1 0) (hd12 : ¬ Dir G r 1 2) (hb12 : ¬ Bi G r 1 2)
    (hd30 : ¬ Dir G r 3 0) (hd31 : ¬ Dir G r 3 1) (hd32 : ¬ Dir G r 3 2) :
    DSep (under G {r 0}) {r 0} {r 1} {r 2} := by
  have hrb01 := no_rev hb01
  have hrb12 := no_rev hb12
  suffices DSep (under G (({0} : Finset R).image r)) {r 0} {r 1} (({2} : Finset R).image r) by simpa
  apply cut hr (quad 1 2 1 0) {0} {2} 0 1
  all_goals simp [Closed,Joined,Fin.forall_fin_succ,quad]
  all_goals simp_all only [not_false_eq_true, and_self]

theorem cut10_3 (hr : Function.Injective r)
    (hb01 : ¬ Bi G r 0 1) (hb02 : ¬ Bi G r 0 2) (hd10 : ¬ Dir G r 1 0) (hd30 : ¬ Dir G r 3 0)
    (hd31 : ¬ Dir G r 3 1) (hd32 : ¬ Dir G r 3 2) :
    DSep (under G {r 0}) {r 0} {r 1} {r 2} := by
  have hrb01 := no_rev hb01
  have hrb02 := no_rev hb02
  suffices DSep (under G (({0} : Finset R).image r)) {r 0} {r 1} (({2} : Finset R).image r) by simpa
  apply cut hr (quad 1 2 2 0) {0} {2} 0 1
  all_goals simp [Closed,Joined,Fin.forall_fin_succ,quad]
  all_goals simp_all only [not_false_eq_true, and_self]

theorem cut11_0 (hr : Function.Injective r)
    (hd02 : ¬ Dir G r 0 2) (hd12 : ¬ Dir G r 1 2) (hd32 : ¬ Dir G r 3 2) :
    r 0 ∉ ancestors G {r 2} := by
  apply noAnc hr (quad 0 0 1 0)
  all_goals simp [Closed,Fin.forall_fin_succ,quad]
  simp_all only [not_false_eq_true, and_self]


-- These collections of cuts imply the indicated disjuncts of C.
theorem good0 (hr : Function.Injective r)
    (hd01 : ¬ Dir G r 0 1) (hb01 : ¬ Bi G r 0 1) (hd02 : ¬ Dir G r 0 2) (hb02 : ¬ Bi G r 0 2)
    (hd03 : ¬ Dir G r 0 3) (hb03 : ¬ Bi G r 0 3) (hd10 : ¬ Dir G r 1 0) (hd20 : ¬ Dir G r 2 0)
    (hd30 : ¬ Dir G r 3 0) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact Or.inl ⟨
    (cut0_5 hr hd01 hb01 hd02 hb02 hd03 hb03 hd10 hd30),
    Or.inl (cut1_8 hr hd01 hb01 hd02 hb02 hd03 hb03 hd10 hd20 hd30),
    (cut3_3 hr hd01 hd02 hd03)⟩

theorem good1 (hr : Function.Injective r)
    (hd01 : ¬ Dir G r 0 1) (hb01 : ¬ Bi G r 0 1) (hd10 : ¬ Dir G r 1 0) (hd12 : ¬ Dir G r 1 2)
    (hb12 : ¬ Bi G r 1 2) (hd13 : ¬ Dir G r 1 3) (hb13 : ¬ Bi G r 1 3) (hd21 : ¬ Dir G r 2 1)
    (hd31 : ¬ Dir G r 3 1) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact Or.inl ⟨
    (cut0_1 hr hd01 hb01 hd10 hd12 hb12 hd13 hb13 hd31),
    Or.inr (cut2_8 hr hd01 hb01 hd10 hd12 hb12 hd13 hb13 hd21 hd31),
    (cut3_0 hr hd01 hd21 hd31)⟩

theorem good2 (hr : Function.Injective r)
    (hd01 : ¬ Dir G r 0 1) (hb01 : ¬ Bi G r 0 1) (hd03 : ¬ Dir G r 0 3) (hb03 : ¬ Bi G r 0 3)
    (hd10 : ¬ Dir G r 1 0) (hd12 : ¬ Dir G r 1 2) (hb12 : ¬ Bi G r 1 2) (hd21 : ¬ Dir G r 2 1)
    (hd23 : ¬ Dir G r 2 3) (hb23 : ¬ Bi G r 2 3) (hd30 : ¬ Dir G r 3 0) (hd32 : ¬ Dir G r 3 2) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact Or.inl ⟨
    (cut0_2 hr hd01 hb01 hd03 hb03 hd10 hd12 hb12 hb23 hd30 hd32),
    Or.inl (cut1_7 hr hd01 hb01 hd03 hb03 hd10 hd12 hb12 hd21 hd23 hb23 hd30 hd32),
    (cut3_1 hr hd01 hd03 hd21 hd23)⟩

theorem good3 (hr : Function.Injective r)
    (hd01 : ¬ Dir G r 0 1) (hb01 : ¬ Bi G r 0 1) (hd02 : ¬ Dir G r 0 2) (hb02 : ¬ Bi G r 0 2)
    (hd03 : ¬ Dir G r 0 3) (hd10 : ¬ Dir G r 1 0) (hd13 : ¬ Dir G r 1 3) (hb13 : ¬ Bi G r 1 3)
    (hd23 : ¬ Dir G r 2 3) (hb23 : ¬ Bi G r 2 3) (hd31 : ¬ Dir G r 3 1) (hd32 : ¬ Dir G r 3 2) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact Or.inl ⟨
    (cut0_4 hr hd01 hb01 hd02 hb02 hd10 hd13 hb13 hb23 hd31 hd32),
    Or.inr (cut2_1 hr hd01 hd02 hd03 hd13 hb13 hd23 hb23 hd31 hd32),
    (cut3_2 hr hd01 hd02 hd31 hd32)⟩

theorem good4 (hr : Function.Injective r)
    (hd01 : ¬ Dir G r 0 1) (hb01 : ¬ Bi G r 0 1) (hd02 : ¬ Dir G r 0 2) (hb02 : ¬ Bi G r 0 2)
    (hd10 : ¬ Dir G r 1 0) (hd13 : ¬ Dir G r 1 3) (hb13 : ¬ Bi G r 1 3) (hd20 : ¬ Dir G r 2 0)
    (hd23 : ¬ Dir G r 2 3) (hb23 : ¬ Bi G r 2 3) (hd31 : ¬ Dir G r 3 1) (hd32 : ¬ Dir G r 3 2) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact Or.inl ⟨
    (cut0_4 hr hd01 hb01 hd02 hb02 hd10 hd13 hb13 hb23 hd31 hd32),
    Or.inr (cut2_7 hr hd01 hb01 hd02 hb02 hd10 hd13 hb13 hd20 hd23 hb23 hd31 hd32),
    (cut3_2 hr hd01 hd02 hd31 hd32)⟩

theorem good5 (hr : Function.Injective r)
    (hd01 : ¬ Dir G r 0 1) (hb01 : ¬ Bi G r 0 1) (hd03 : ¬ Dir G r 0 3) (hb03 : ¬ Bi G r 0 3)
    (hd10 : ¬ Dir G r 1 0) (hd12 : ¬ Dir G r 1 2) (hb12 : ¬ Bi G r 1 2) (hd20 : ¬ Dir G r 2 0)
    (hd21 : ¬ Dir G r 2 1) (hd23 : ¬ Dir G r 2 3) (hd30 : ¬ Dir G r 3 0) (hd31 : ¬ Dir G r 3 1)
    (hd32 : ¬ Dir G r 3 2) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact Or.inl ⟨
    (cut0_0 hr hd01 hb01 hd10 hd12 hb12 hd30 hd31 hd32),
    Or.inl (cut1_6 hr hd01 hb01 hd03 hb03 hd10 hd20 hd21 hd23 hd30),
    (cut3_0 hr hd01 hd21 hd31)⟩

theorem good6 (hr : Function.Injective r)
    (hd01 : ¬ Dir G r 0 1) (hb01 : ¬ Bi G r 0 1) (hd02 : ¬ Dir G r 0 2) (hd03 : ¬ Dir G r 0 3)
    (hb03 : ¬ Bi G r 0 3) (hd10 : ¬ Dir G r 1 0) (hd12 : ¬ Dir G r 1 2) (hb12 : ¬ Bi G r 1 2)
    (hd13 : ¬ Dir G r 1 3) (hd23 : ¬ Dir G r 2 3) (hb23 : ¬ Bi G r 2 3) (hd30 : ¬ Dir G r 3 0)
    (hd32 : ¬ Dir G r 3 2) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact Or.inl ⟨
    (cut0_2 hr hd01 hb01 hd03 hb03 hd10 hd12 hb12 hb23 hd30 hd32),
    Or.inl (cut1_1 hr hd03 hb03 hd10 hd12 hd13 hd23 hb23 hd30 hd32),
    (cut3_3 hr hd01 hd02 hd03)⟩

theorem good7 (hr : Function.Injective r)
    (hd01 : ¬ Dir G r 0 1) (hb01 : ¬ Bi G r 0 1) (hd02 : ¬ Dir G r 0 2) (hb02 : ¬ Bi G r 0 2)
    (hd03 : ¬ Dir G r 0 3) (hb03 : ¬ Bi G r 0 3) (hd10 : ¬ Dir G r 1 0) (hd12 : ¬ Dir G r 1 2)
    (hd13 : ¬ Dir G r 1 3) (hd23 : ¬ Dir G r 2 3) (hb23 : ¬ Bi G r 2 3) (hd30 : ¬ Dir G r 3 0)
    (hd32 : ¬ Dir G r 3 2) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact Or.inl ⟨
    (cut0_5 hr hd01 hb01 hd02 hb02 hd03 hb03 hd10 hd30),
    Or.inl (cut1_1 hr hd03 hb03 hd10 hd12 hd13 hd23 hb23 hd30 hd32),
    (cut3_3 hr hd01 hd02 hd03)⟩

theorem good8 (hr : Function.Injective r)
    (hd01 : ¬ Dir G r 0 1) (hb01 : ¬ Bi G r 0 1) (hd02 : ¬ Dir G r 0 2) (hd03 : ¬ Dir G r 0 3)
    (hd10 : ¬ Dir G r 1 0) (hd12 : ¬ Dir G r 1 2) (hb12 : ¬ Bi G r 1 2) (hd13 : ¬ Dir G r 1 3)
    (hb13 : ¬ Bi G r 1 3) (hd23 : ¬ Dir G r 2 3) (hb23 : ¬ Bi G r 2 3) (hd31 : ¬ Dir G r 3 1)
    (hd32 : ¬ Dir G r 3 2) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact Or.inl ⟨
    (cut0_1 hr hd01 hb01 hd10 hd12 hb12 hd13 hb13 hd31),
    Or.inr (cut2_1 hr hd01 hd02 hd03 hd13 hb13 hd23 hb23 hd31 hd32),
    (cut3_2 hr hd01 hd02 hd31 hd32)⟩

theorem good9 (hr : Function.Injective r)
    (hd01 : ¬ Dir G r 0 1) (hb01 : ¬ Bi G r 0 1) (hd02 : ¬ Dir G r 0 2) (hb02 : ¬ Bi G r 0 2)
    (hd03 : ¬ Dir G r 0 3) (hd10 : ¬ Dir G r 1 0) (hd13 : ¬ Dir G r 1 3) (hb13 : ¬ Bi G r 1 3)
    (hd21 : ¬ Dir G r 2 1) (hd23 : ¬ Dir G r 2 3) (hd30 : ¬ Dir G r 3 0) (hd31 : ¬ Dir G r 3 1)
    (hd32 : ¬ Dir G r 3 2) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact Or.inl ⟨
    (cut0_3 hr hd01 hb01 hd02 hb02 hd10 hd30 hd31 hd32),
    Or.inr (cut2_0 hr hd01 hd03 hd13 hb13 hd21 hd23 hd31),
    (cut3_0 hr hd01 hd21 hd31)⟩

theorem good10 (hr : Function.Injective r)
    (hd01 : ¬ Dir G r 0 1) (hb01 : ¬ Bi G r 0 1) (hd02 : ¬ Dir G r 0 2) (hb02 : ¬ Bi G r 0 2)
    (hd10 : ¬ Dir G r 1 0) (hd13 : ¬ Dir G r 1 3) (hb13 : ¬ Bi G r 1 3) (hd20 : ¬ Dir G r 2 0)
    (hd21 : ¬ Dir G r 2 1) (hd23 : ¬ Dir G r 2 3) (hd30 : ¬ Dir G r 3 0) (hd31 : ¬ Dir G r 3 1)
    (hd32 : ¬ Dir G r 3 2) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact Or.inl ⟨
    (cut0_3 hr hd01 hb01 hd02 hb02 hd10 hd30 hd31 hd32),
    Or.inr (cut2_6 hr hd01 hb01 hd10 hd13 hb13 hd20 hd21 hd23 hd31),
    (cut3_0 hr hd01 hd21 hd31)⟩

theorem good11 (hr : Function.Injective r)
    (hd01 : ¬ Dir G r 0 1) (hb01 : ¬ Bi G r 0 1) (hd02 : ¬ Dir G r 0 2) (hb02 : ¬ Bi G r 0 2)
    (hd03 : ¬ Dir G r 0 3) (hb03 : ¬ Bi G r 0 3) (hd10 : ¬ Dir G r 1 0) (hd13 : ¬ Dir G r 1 3)
    (hb13 : ¬ Bi G r 1 3) (hd21 : ¬ Dir G r 2 1) (hd23 : ¬ Dir G r 2 3) (hd30 : ¬ Dir G r 3 0)
    (hd31 : ¬ Dir G r 3 1) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact Or.inl ⟨
    (cut0_5 hr hd01 hb01 hd02 hb02 hd03 hb03 hd10 hd30),
    Or.inr (cut2_0 hr hd01 hd03 hd13 hb13 hd21 hd23 hd31),
    (cut3_0 hr hd01 hd21 hd31)⟩

theorem good12 (hr : Function.Injective r)
    (hb01 : ¬ Bi G r 0 1) (hd02 : ¬ Dir G r 0 2) (hb02 : ¬ Bi G r 0 2) (hd03 : ¬ Dir G r 0 3)
    (hb03 : ¬ Bi G r 0 3) (hd10 : ¬ Dir G r 1 0) (hd12 : ¬ Dir G r 1 2) (hb12 : ¬ Bi G r 1 2)
    (hd13 : ¬ Dir G r 1 3) (hb13 : ¬ Bi G r 1 3) (hd20 : ¬ Dir G r 2 0) (hd30 : ¬ Dir G r 3 0)
    (hd31 : ¬ Dir G r 3 1) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact Or.inr (Or.inr (Or.inl ⟨
    (cut6_1 hr hd02 hb02 hd03 hb03 hb12 hb13 hd30 hd31),
    Or.inl (cut7_1 hr hd02 hb02 hd03 hb03 hd10 hd12 hd13 hd20),
    (cut5_8 hr hb01 hb02 hb03 hd10 hd20 hd30)⟩))

theorem good13 (hr : Function.Injective r)
    (hb01 : ¬ Bi G r 0 1) (hd03 : ¬ Dir G r 0 3) (hb03 : ¬ Bi G r 0 3) (hd10 : ¬ Dir G r 1 0)
    (hd12 : ¬ Dir G r 1 2) (hb12 : ¬ Bi G r 1 2) (hb13 : ¬ Bi G r 1 3) (hd21 : ¬ Dir G r 2 1)
    (hd23 : ¬ Dir G r 2 3) (hb23 : ¬ Bi G r 2 3) (hd30 : ¬ Dir G r 3 0) (hd31 : ¬ Dir G r 3 1)
    (hd32 : ¬ Dir G r 3 2) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact Or.inr (Or.inr (Or.inl ⟨
    (cut6_0 hr hd03 hb03 hb13 hb23 hd30 hd31 hd32),
    Or.inr (cut8_2 hr hb01 hb03 hd10 hd12 hb12 hd21 hd23 hb23),
    (cut5_3 hr hb01 hd10 hd12 hb12 hd21 hd30 hd31 hd32)⟩))

theorem good14 (hr : Function.Injective r)
    (hb01 : ¬ Bi G r 0 1) (hd03 : ¬ Dir G r 0 3) (hb03 : ¬ Bi G r 0 3) (hd10 : ¬ Dir G r 1 0)
    (hd12 : ¬ Dir G r 1 2) (hb12 : ¬ Bi G r 1 2) (hd13 : ¬ Dir G r 1 3) (hb13 : ¬ Bi G r 1 3)
    (hd21 : ¬ Dir G r 2 1) (hb23 : ¬ Bi G r 2 3) (hd30 : ¬ Dir G r 3 0) (hd31 : ¬ Dir G r 3 1)
    (hd32 : ¬ Dir G r 3 2) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact Or.inr (Or.inr (Or.inl ⟨
    (cut6_0 hr hd03 hb03 hb13 hb23 hd30 hd31 hd32),
    Or.inr (cut8_3 hr hb01 hd10 hd12 hb12 hd13 hb13 hd21),
    (cut5_3 hr hb01 hd10 hd12 hb12 hd21 hd30 hd31 hd32)⟩))

theorem good15 (hr : Function.Injective r)
    (hb01 : ¬ Bi G r 0 1) (hd02 : ¬ Dir G r 0 2) (hb02 : ¬ Bi G r 0 2) (hd03 : ¬ Dir G r 0 3)
    (hb03 : ¬ Bi G r 0 3) (hd10 : ¬ Dir G r 1 0) (hd12 : ¬ Dir G r 1 2) (hb12 : ¬ Bi G r 1 2)
    (hd13 : ¬ Dir G r 1 3) (hb13 : ¬ Bi G r 1 3) (hd21 : ¬ Dir G r 2 1) (hd30 : ¬ Dir G r 3 0)
    (hd31 : ¬ Dir G r 3 1) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact Or.inr (Or.inr (Or.inl ⟨
    (cut6_1 hr hd02 hb02 hd03 hb03 hb12 hb13 hd30 hd31),
    Or.inr (cut8_3 hr hb01 hd10 hd12 hb12 hd13 hb13 hd21),
    (cut5_4 hr hb01 hd10 hd12 hb12 hd13 hb13 hd21 hd31)⟩))

theorem good16 (hr : Function.Injective r)
    (hd01 : ¬ Dir G r 0 1) (hb01 : ¬ Bi G r 0 1) (hd02 : ¬ Dir G r 0 2) (hd03 : ¬ Dir G r 0 3)
    (hb03 : ¬ Bi G r 0 3) (hd10 : ¬ Dir G r 1 0) (hd12 : ¬ Dir G r 1 2) (hb12 : ¬ Bi G r 1 2)
    (hd13 : ¬ Dir G r 1 3) (hd20 : ¬ Dir G r 2 0) (hd23 : ¬ Dir G r 2 3) (hd30 : ¬ Dir G r 3 0)
    (hd31 : ¬ Dir G r 3 1) (hd32 : ¬ Dir G r 3 2) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact Or.inl ⟨
    (cut0_0 hr hd01 hb01 hd10 hd12 hb12 hd30 hd31 hd32),
    Or.inl (cut1_0 hr hd03 hb03 hd10 hd13 hd20 hd23 hd30),
    (cut3_2 hr hd01 hd02 hd31 hd32)⟩

theorem good17 (hr : Function.Injective r)
    (hd01 : ¬ Dir G r 0 1) (hb01 : ¬ Bi G r 0 1) (hd02 : ¬ Dir G r 0 2) (hd03 : ¬ Dir G r 0 3)
    (hb03 : ¬ Bi G r 0 3) (hd10 : ¬ Dir G r 1 0) (hd12 : ¬ Dir G r 1 2) (hb12 : ¬ Bi G r 1 2)
    (hd13 : ¬ Dir G r 1 3) (hb13 : ¬ Bi G r 1 3) (hd20 : ¬ Dir G r 2 0) (hd23 : ¬ Dir G r 2 3)
    (hd30 : ¬ Dir G r 3 0) (hd31 : ¬ Dir G r 3 1) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact Or.inl ⟨
    (cut0_1 hr hd01 hb01 hd10 hd12 hb12 hd13 hb13 hd31),
    Or.inl (cut1_0 hr hd03 hb03 hd10 hd13 hd20 hd23 hd30),
    (cut3_3 hr hd01 hd02 hd03)⟩

theorem good18 (hr : Function.Injective r)
    (hb01 : ¬ Bi G r 0 1) (hd02 : ¬ Dir G r 0 2) (hb02 : ¬ Bi G r 0 2) (hd03 : ¬ Dir G r 0 3)
    (hb03 : ¬ Bi G r 0 3) (hd10 : ¬ Dir G r 1 0) (hd12 : ¬ Dir G r 1 2) (hd13 : ¬ Dir G r 1 3)
    (hb13 : ¬ Bi G r 1 3) (hd20 : ¬ Dir G r 2 0) (hb23 : ¬ Bi G r 2 3) (hd30 : ¬ Dir G r 3 0)
    (hd31 : ¬ Dir G r 3 1) (hd32 : ¬ Dir G r 3 2) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact Or.inr (Or.inr (Or.inl ⟨
    (cut6_0 hr hd03 hb03 hb13 hb23 hd30 hd31 hd32),
    Or.inl (cut7_1 hr hd02 hb02 hd03 hb03 hd10 hd12 hd13 hd20),
    (cut5_6 hr hb01 hb02 hd10 hd20 hd30 hd31 hd32)⟩))

theorem good19 (hr : Function.Injective r)
    (hb01 : ¬ Bi G r 0 1) (hd02 : ¬ Dir G r 0 2) (hd03 : ¬ Dir G r 0 3) (hb03 : ¬ Bi G r 0 3)
    (hd10 : ¬ Dir G r 1 0) (hd12 : ¬ Dir G r 1 2) (hb12 : ¬ Bi G r 1 2) (hd13 : ¬ Dir G r 1 3)
    (hb13 : ¬ Bi G r 1 3) (hd23 : ¬ Dir G r 2 3) (hb23 : ¬ Bi G r 2 3) (hd30 : ¬ Dir G r 3 0)
    (hd31 : ¬ Dir G r 3 1) (hd32 : ¬ Dir G r 3 2) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact Or.inr (Or.inr (Or.inr ⟨
    (cut9_5 hr hd03 hb03 hd13 hb13 hb23 hd30 hd31 hd32),
    (cut1_1 hr hd03 hb03 hd10 hd12 hd13 hd23 hb23 hd30 hd32),
    (cut10_0 hr hb01 hd10 hd12 hb12 hd30 hd31 hd32),
    (cut11_0 hr hd02 hd12 hd32)⟩))

theorem good20 (hr : Function.Injective r)
    (hb01 : ¬ Bi G r 0 1) (hd02 : ¬ Dir G r 0 2) (hb02 : ¬ Bi G r 0 2) (hd03 : ¬ Dir G r 0 3)
    (hb03 : ¬ Bi G r 0 3) (hd10 : ¬ Dir G r 1 0) (hd12 : ¬ Dir G r 1 2) (hd13 : ¬ Dir G r 1 3)
    (hb13 : ¬ Bi G r 1 3) (hd23 : ¬ Dir G r 2 3) (hb23 : ¬ Bi G r 2 3) (hd30 : ¬ Dir G r 3 0)
    (hd31 : ¬ Dir G r 3 1) (hd32 : ¬ Dir G r 3 2) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact Or.inr (Or.inr (Or.inr ⟨
    (cut9_5 hr hd03 hb03 hd13 hb13 hb23 hd30 hd31 hd32),
    (cut1_1 hr hd03 hb03 hd10 hd12 hd13 hd23 hb23 hd30 hd32),
    (cut10_3 hr hb01 hb02 hd10 hd30 hd31 hd32),
    (cut11_0 hr hd02 hd12 hd32)⟩))

theorem good21 (hr : Function.Injective r)
    (hd01 : ¬ Dir G r 0 1) (hb01 : ¬ Bi G r 0 1) (hd02 : ¬ Dir G r 0 2) (hb02 : ¬ Bi G r 0 2)
    (hb03 : ¬ Bi G r 0 3) (hd10 : ¬ Dir G r 1 0) (hd12 : ¬ Dir G r 1 2) (hb12 : ¬ Bi G r 1 2)
    (hd13 : ¬ Dir G r 1 3) (hb13 : ¬ Bi G r 1 3) (hd20 : ¬ Dir G r 2 0) (hd23 : ¬ Dir G r 2 3)
    (hb23 : ¬ Bi G r 2 3) (hd30 : ¬ Dir G r 3 0) (hd31 : ¬ Dir G r 3 1) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact Or.inr (Or.inl ⟨
    (cut0_1 hr hd01 hb01 hd10 hd12 hb12 hd13 hb13 hd31),
    (cut4_4 hr hd01 hb01 hd02 hb02 hd10 hd13 hb13 hd20 hd23 hb23),
    (cut5_8 hr hb01 hb02 hb03 hd10 hd20 hd30)⟩)

theorem good22 (hr : Function.Injective r)
    (hd01 : ¬ Dir G r 0 1) (hb01 : ¬ Bi G r 0 1) (hb02 : ¬ Bi G r 0 2) (hd03 : ¬ Dir G r 0 3)
    (hb03 : ¬ Bi G r 0 3) (hd10 : ¬ Dir G r 1 0) (hd12 : ¬ Dir G r 1 2) (hb12 : ¬ Bi G r 1 2)
    (hd13 : ¬ Dir G r 1 3) (hb13 : ¬ Bi G r 1 3) (hd20 : ¬ Dir G r 2 0) (hd21 : ¬ Dir G r 2 1)
    (hb23 : ¬ Bi G r 2 3) (hd30 : ¬ Dir G r 3 0) (hd32 : ¬ Dir G r 3 2) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact Or.inr (Or.inl ⟨
    (cut0_2 hr hd01 hb01 hd03 hb03 hd10 hd12 hb12 hb23 hd30 hd32),
    (cut4_2 hr hd01 hb01 hd10 hd12 hb12 hd13 hb13 hd21),
    (cut5_8 hr hb01 hb02 hb03 hd10 hd20 hd30)⟩)

theorem good23 (hr : Function.Injective r)
    (hb01 : ¬ Bi G r 0 1) (hd02 : ¬ Dir G r 0 2) (hb02 : ¬ Bi G r 0 2) (hd03 : ¬ Dir G r 0 3)
    (hb03 : ¬ Bi G r 0 3) (hd10 : ¬ Dir G r 1 0) (hd12 : ¬ Dir G r 1 2) (hb12 : ¬ Bi G r 1 2)
    (hb13 : ¬ Bi G r 1 3) (hd20 : ¬ Dir G r 2 0) (hd21 : ¬ Dir G r 2 1) (hd23 : ¬ Dir G r 2 3)
    (hb23 : ¬ Bi G r 2 3) (hd30 : ¬ Dir G r 3 0) (hd31 : ¬ Dir G r 3 1) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact Or.inr (Or.inr (Or.inl ⟨
    (cut6_1 hr hd02 hb02 hd03 hb03 hb12 hb13 hd30 hd31),
    Or.inl (cut7_2 hr hd02 hb02 hd12 hb12 hd20 hd21 hd23 hb23),
    (cut5_0 hr hb01 hd10 hd20 hd21 hd30 hd31)⟩))


-- Propositional resolution on projected edges. Each line uses a forbidden
-- configuration, a rank contradiction, or a collection of cuts.
theorem combineOn {P : Prop} (x : P → False) (y : (¬ P) → False) : False := y x

theorem combine {d01 d02 d03 d10 d12 d13 d20 d21 d23 d30 d31 d32 b01 b02 b03 b12 b13 b23 : Prop}
    (bad0 : d10 → False)
    (bad1 : b01 → False)
    (bad2 : d01 → d03 → False)
    (bad3 : d01 → d12 → False)
    (bad4 : d01 → d30 → False)
    (bad5 : d01 → d31 → False)
    (bad6 : d01 → b03 → False)
    (bad7 : d01 → b13 → False)
    (bad8 : d02 → d12 → False)
    (bad9 : d02 → d21 → False)
    (bad10 : d02 → b12 → False)
    (bad11 : d03 → d13 → False)
    (bad12 : d03 → d31 → False)
    (bad13 : d03 → b13 → False)
    (bad14 : b02 → d12 → False)
    (bad15 : d13 → d30 → False)
    (bad16 : b03 → d13 → False)
    (bad17 : d30 → d31 → False)
    (bad18 : b13 → d30 → False)
    (bad19 : b03 → d31 → False)
    (bad20 : b02 → b12 → False)
    (bad21 : b03 → b13 → False)
    (cyc1 : d02 → d20 → False)
    (cyc2 : d03 → d30 → False)
    (cyc3 : d12 → d21 → False)
    (cyc4 : d13 → d31 → False)
    (cyc5 : d23 → d32 → False)
    (bad22 : d01 → d02 → d32 → False)
    (bad23 : d01 → d02 → b23 → False)
    (bad24 : d01 → d13 → d21 → False)
    (bad25 : d01 → d13 → d23 → False)
    (bad26 : d01 → b12 → d13 → False)
    (bad27 : d01 → d13 → b23 → False)
    (bad28 : d01 → b02 → d32 → False)
    (bad29 : d01 → b12 → d32 → False)
    (bad30 : d01 → b02 → b23 → False)
    (bad31 : d01 → b12 → b23 → False)
    (bad32 : d02 → d13 → d23 → False)
    (bad33 : d02 → d13 → d32 → False)
    (bad34 : d02 → b13 → d23 → False)
    (bad35 : d02 → d31 → d32 → False)
    (bad36 : d02 → b23 → d31 → False)
    (bad37 : d02 → b13 → d32 → False)
    (bad38 : d03 → d12 → d20 → False)
    (bad39 : d03 → d12 → d23 → False)
    (bad40 : d03 → d12 → d32 → False)
    (bad41 : d03 → d20 → d21 → False)
    (bad42 : d03 → b12 → d20 → False)
    (bad43 : d03 → d21 → d23 → False)
    (bad44 : b02 → d03 → d21 → False)
    (bad45 : d03 → d21 → b23 → False)
    (bad46 : d03 → b12 → d23 → False)
    (bad47 : d03 → b12 → d32 → False)
    (bad48 : d12 → d13 → d20 → False)
    (bad49 : d12 → d20 → d23 → False)
    (bad50 : d12 → d20 → d31 → False)
    (bad51 : d12 → b13 → d20 → False)
    (bad52 : d12 → d23 → d30 → False)
    (bad53 : b03 → d12 → d23 → False)
    (bad54 : d12 → d30 → d32 → False)
    (bad55 : d12 → b23 → d30 → False)
    (bad56 : b03 → d12 → d32 → False)
    (bad57 : d13 → d20 → d21 → False)
    (bad58 : d13 → d20 → d23 → False)
    (bad59 : d13 → d20 → d32 → False)
    (bad60 : b12 → d13 → d20 → False)
    (bad61 : d13 → d20 → b23 → False)
    (bad62 : b02 → d13 → d21 → False)
    (bad63 : b02 → d13 → d23 → False)
    (bad64 : b02 → d13 → d32 → False)
    (bad65 : d20 → d21 → d23 → False)
    (bad66 : d20 → d21 → d32 → False)
    (bad67 : d20 → d21 → b23 → False)
    (bad68 : d20 → d23 → d31 → False)
    (bad69 : b12 → d20 → d23 → False)
    (bad70 : b13 → d20 → d23 → False)
    (bad71 : d20 → d31 → d32 → False)
    (bad72 : d20 → b23 → d31 → False)
    (bad73 : b13 → d20 → d32 → False)
    (bad74 : b13 → d20 → b23 → False)
    (bad75 : d21 → d23 → d30 → False)
    (bad76 : b02 → d21 → d23 → False)
    (bad77 : b03 → d21 → d23 → False)
    (bad78 : d21 → d30 → d32 → False)
    (bad79 : d21 → b23 → d30 → False)
    (bad80 : b03 → d21 → d32 → False)
    (bad81 : b03 → d21 → b23 → False)
    (bad82 : b12 → d23 → d30 → False)
    (bad83 : b02 → d23 → d31 → False)
    (bad84 : b02 → b13 → d23 → False)
    (bad85 : b03 → b12 → d23 → False)
    (bad86 : b12 → d30 → d32 → False)
    (bad87 : b12 → b23 → d30 → False)
    (bad88 : b02 → d31 → d32 → False)
    (bad89 : b02 → b23 → d31 → False)
    (bad90 : b02 → b13 → d32 → False)
    (bad91 : b03 → b12 → d32 → False)
    (g0 : ¬ d01 → ¬ b01 → ¬ d02 → ¬ b02 → ¬ d03 → ¬ b03 → ¬ d10 → ¬ d20 → ¬ d30 → False)
    (g1 : ¬ d01 → ¬ b01 → ¬ d10 → ¬ d12 → ¬ b12 → ¬ d13 → ¬ b13 → ¬ d21 → ¬ d31 → False)
    (g2 : ¬ d01 → ¬ b01 → ¬ d03 → ¬ b03 → ¬ d10 → ¬ d12 → ¬ b12 → ¬ d21 →
      ¬ d23 → ¬ b23 → ¬ d30 → ¬ d32 → False)
    (g3 : ¬ d01 → ¬ b01 → ¬ d02 → ¬ b02 → ¬ d03 → ¬ d10 → ¬ d13 → ¬ b13 →
      ¬ d23 → ¬ b23 → ¬ d31 → ¬ d32 → False)
    (g4 : ¬ d01 → ¬ b01 → ¬ d02 → ¬ b02 → ¬ d10 → ¬ d13 → ¬ b13 → ¬ d20 →
      ¬ d23 → ¬ b23 → ¬ d31 → ¬ d32 → False)
    (g5 : ¬ d01 → ¬ b01 → ¬ d03 → ¬ b03 → ¬ d10 → ¬ d12 → ¬ b12 → ¬ d20 →
      ¬ d21 → ¬ d23 → ¬ d30 → ¬ d31 → ¬ d32 → False)
    (g6 : ¬ d01 → ¬ b01 → ¬ d02 → ¬ d03 → ¬ b03 → ¬ d10 → ¬ d12 → ¬ b12 →
      ¬ d13 → ¬ d23 → ¬ b23 → ¬ d30 → ¬ d32 → False)
    (g7 : ¬ d01 → ¬ b01 → ¬ d02 → ¬ b02 → ¬ d03 → ¬ b03 → ¬ d10 → ¬ d12 →
      ¬ d13 → ¬ d23 → ¬ b23 → ¬ d30 → ¬ d32 → False)
    (g8 : ¬ d01 → ¬ b01 → ¬ d02 → ¬ d03 → ¬ d10 → ¬ d12 → ¬ b12 → ¬ d13 →
      ¬ b13 → ¬ d23 → ¬ b23 → ¬ d31 → ¬ d32 → False)
    (g9 : ¬ d01 → ¬ b01 → ¬ d02 → ¬ b02 → ¬ d03 → ¬ d10 → ¬ d13 → ¬ b13 →
      ¬ d21 → ¬ d23 → ¬ d30 → ¬ d31 → ¬ d32 → False)
    (g10 : ¬ d01 → ¬ b01 → ¬ d02 → ¬ b02 → ¬ d10 → ¬ d13 → ¬ b13 → ¬ d20 →
      ¬ d21 → ¬ d23 → ¬ d30 → ¬ d31 → ¬ d32 → False)
    (g11 : ¬ d01 → ¬ b01 → ¬ d02 → ¬ b02 → ¬ d03 → ¬ b03 → ¬ d10 → ¬ d13 →
      ¬ b13 → ¬ d21 → ¬ d23 → ¬ d30 → ¬ d31 → False)
    (g12 : ¬ b01 → ¬ d02 → ¬ b02 → ¬ d03 → ¬ b03 → ¬ d10 → ¬ d12 → ¬ b12 →
      ¬ d13 → ¬ b13 → ¬ d20 → ¬ d30 → ¬ d31 → False)
    (g13 : ¬ b01 → ¬ d03 → ¬ b03 → ¬ d10 → ¬ d12 → ¬ b12 → ¬ b13 → ¬ d21 →
      ¬ d23 → ¬ b23 → ¬ d30 → ¬ d31 → ¬ d32 → False)
    (g14 : ¬ b01 → ¬ d03 → ¬ b03 → ¬ d10 → ¬ d12 → ¬ b12 → ¬ d13 → ¬ b13 →
      ¬ d21 → ¬ b23 → ¬ d30 → ¬ d31 → ¬ d32 → False)
    (g15 : ¬ b01 → ¬ d02 → ¬ b02 → ¬ d03 → ¬ b03 → ¬ d10 → ¬ d12 → ¬ b12 →
      ¬ d13 → ¬ b13 → ¬ d21 → ¬ d30 → ¬ d31 → False)
    (g16 : ¬ d01 → ¬ b01 → ¬ d02 → ¬ d03 → ¬ b03 → ¬ d10 → ¬ d12 → ¬ b12 →
      ¬ d13 → ¬ d20 → ¬ d23 → ¬ d30 → ¬ d31 → ¬ d32 → False)
    (g17 : ¬ d01 → ¬ b01 → ¬ d02 → ¬ d03 → ¬ b03 → ¬ d10 → ¬ d12 → ¬ b12 →
      ¬ d13 → ¬ b13 → ¬ d20 → ¬ d23 → ¬ d30 → ¬ d31 → False)
    (g18 : ¬ b01 → ¬ d02 → ¬ b02 → ¬ d03 → ¬ b03 → ¬ d10 → ¬ d12 → ¬ d13 →
      ¬ b13 → ¬ d20 → ¬ b23 → ¬ d30 → ¬ d31 → ¬ d32 → False)
    (g19 : ¬ b01 → ¬ d02 → ¬ d03 → ¬ b03 → ¬ d10 → ¬ d12 → ¬ b12 → ¬ d13 →
      ¬ b13 → ¬ d23 → ¬ b23 → ¬ d30 → ¬ d31 → ¬ d32 → False)
    (g20 : ¬ b01 → ¬ d02 → ¬ b02 → ¬ d03 → ¬ b03 → ¬ d10 → ¬ d12 → ¬ d13 →
      ¬ b13 → ¬ d23 → ¬ b23 → ¬ d30 → ¬ d31 → ¬ d32 → False)
    (g21 : ¬ d01 → ¬ b01 → ¬ d02 → ¬ b02 → ¬ b03 → ¬ d10 → ¬ d12 → ¬ b12 →
      ¬ d13 → ¬ b13 → ¬ d20 → ¬ d23 → ¬ b23 → ¬ d30 → ¬ d31 → False)
    (g22 : ¬ d01 → ¬ b01 → ¬ b02 → ¬ d03 → ¬ b03 → ¬ d10 → ¬ d12 → ¬ b12 →
      ¬ d13 → ¬ b13 → ¬ d20 → ¬ d21 → ¬ b23 → ¬ d30 → ¬ d32 → False)
    (g23 : ¬ b01 → ¬ d02 → ¬ b02 → ¬ d03 → ¬ b03 → ¬ d10 → ¬ d12 → ¬ b12 →
      ¬ b13 → ¬ d20 → ¬ d21 → ¬ d23 → ¬ b23 → ¬ d30 → ¬ d31 → False)
    : False :=
  combineOn (P := d10)
    (fun hd10 => bad0 hd10)
    (fun hd10 => combineOn (P := b01)
      (fun hb01 => bad1 hb01)
      (fun hb01 => combineOn (P := d01)
        (fun hd01 => combineOn (P := d03)
          (fun hd03 => bad2 hd01 hd03)
          (fun hd03 => combineOn (P := d12)
            (fun hd12 => bad3 hd01 hd12)
            (fun hd12 => combineOn (P := d30)
              (fun hd30 => bad4 hd01 hd30)
              (fun hd30 => combineOn (P := d31)
                (fun hd31 => bad5 hd01 hd31)
                (fun hd31 => combineOn (P := b03)
                  (fun hb03 => bad6 hd01 hb03)
                  (fun hb03 => combineOn (P := b13)
                    (fun hb13 => bad7 hd01 hb13)
                    (fun hb13 => combineOn (P := b12)
                      (fun hb12 => combineOn (P := d02)
                        (fun hd02 => bad10 hd02 hb12)
                        (fun hd02 => combineOn (P := b02)
                          (fun hb02 => bad20 hb02 hb12)
                          (fun hb02 => combineOn (P := d13)
                            (fun hd13 => bad26 hd01 hb12 hd13)
                            (fun hd13 => combineOn (P := d32)
                              (fun hd32 => bad29 hd01 hb12 hd32)
                              (fun hd32 => combineOn (P := b23)
                                (fun hb23 => bad31 hd01 hb12 hb23)
                                (fun hb23 => combineOn (P := d20)
                                  (fun hd20 => combineOn (P := d23)
                                    (fun hd23 => bad69 hb12 hd20 hd23)
                                    (fun hd23 => g20 hb01 hd02 hb02 hd03 hb03 hd10 hd12 hd13 hb13 hd23 hb23 hd30 hd31 hd32))
                                  (fun hd20 => g18 hb01 hd02 hb02 hd03 hb03 hd10 hd12 hd13 hb13 hd20 hb23 hd30 hd31 hd32)))))))
                      (fun hb12 => combineOn (P := d21)
                        (fun hd21 => combineOn (P := d02)
                          (fun hd02 => bad9 hd02 hd21)
                          (fun hd02 => combineOn (P := d13)
                            (fun hd13 => bad24 hd01 hd13 hd21)
                            (fun hd13 => combineOn (P := d20)
                              (fun hd20 => combineOn (P := d23)
                                (fun hd23 => bad65 hd20 hd21 hd23)
                                (fun hd23 => combineOn (P := d32)
                                  (fun hd32 => bad66 hd20 hd21 hd32)
                                  (fun hd32 => combineOn (P := b23)
                                    (fun hb23 => bad67 hd20 hd21 hb23)
                                    (fun hb23 => g19 hb01 hd02 hd03 hb03 hd10 hd12 hb12 hd13 hb13 hd23 hb23 hd30 hd31 hd32))))
                              (fun hd20 => combineOn (P := b02)
                                (fun hb02 => combineOn (P := d32)
                                  (fun hd32 => bad28 hd01 hb02 hd32)
                                  (fun hd32 => combineOn (P := b23)
                                    (fun hb23 => bad30 hd01 hb02 hb23)
                                    (fun hb23 => combineOn (P := d23)
                                      (fun hd23 => bad76 hb02 hd21 hd23)
                                      (fun hd23 => g19 hb01 hd02 hd03 hb03 hd10 hd12 hb12 hd13 hb13 hd23 hb23 hd30 hd31 hd32))))
                                (fun hb02 => g12 hb01 hd02 hb02 hd03 hb03 hd10 hd12 hb12 hd13 hb13 hd20 hd30 hd31)))))
                        (fun hd21 => combineOn (P := d32)
                          (fun hd32 => combineOn (P := d23)
                            (fun hd23 => cyc5 hd23 hd32)
                            (fun hd23 => combineOn (P := d02)
                              (fun hd02 => bad22 hd01 hd02 hd32)
                              (fun hd02 => combineOn (P := b02)
                                (fun hb02 => bad28 hd01 hb02 hd32)
                                (fun hb02 => combineOn (P := d13)
                                  (fun hd13 => combineOn (P := b23)
                                    (fun hb23 => bad27 hd01 hd13 hb23)
                                    (fun hb23 => combineOn (P := d20)
                                      (fun hd20 => bad59 hd13 hd20 hd32)
                                      (fun hd20 => g23 hb01 hd02 hb02 hd03 hb03 hd10 hd12 hb12 hb13 hd20 hd21 hd23 hb23 hd30 hd31)))
                                  (fun hd13 => g15 hb01 hd02 hb02 hd03 hb03 hd10 hd12 hb12 hd13 hb13 hd21 hd30 hd31)))))
                          (fun hd32 => combineOn (P := b23)
                            (fun hb23 => combineOn (P := d02)
                              (fun hd02 => bad23 hd01 hd02 hb23)
                              (fun hd02 => combineOn (P := d13)
                                (fun hd13 => bad27 hd01 hd13 hb23)
                                (fun hd13 => combineOn (P := b02)
                                  (fun hb02 => bad30 hd01 hb02 hb23)
                                  (fun hb02 => g15 hb01 hd02 hb02 hd03 hb03 hd10 hd12 hb12 hd13 hb13 hd21 hd30 hd31))))
                            (fun hb23 => combineOn (P := d23)
                              (fun hd23 => combineOn (P := d13)
                                (fun hd13 => bad25 hd01 hd13 hd23)
                                (fun hd13 => g14 hb01 hd03 hb03 hd10 hd12 hb12 hd13 hb13 hd21 hb23 hd30 hd31 hd32))
                              (fun hd23 => g13 hb01 hd03 hb03 hd10 hd12 hb12 hb13 hd21 hd23 hb23 hd30 hd31 hd32))))))))))))
        (fun hd01 => combineOn (P := d13)
          (fun hd13 => combineOn (P := d03)
            (fun hd03 => bad11 hd03 hd13)
            (fun hd03 => combineOn (P := d30)
              (fun hd30 => bad15 hd13 hd30)
              (fun hd30 => combineOn (P := b03)
                (fun hb03 => bad16 hb03 hd13)
                (fun hb03 => combineOn (P := d31)
                  (fun hd31 => cyc4 hd13 hd31)
                  (fun hd31 => combineOn (P := d20)
                    (fun hd20 => combineOn (P := d12)
                        (fun hd12 => bad48 hd12 hd13 hd20)
                        (fun hd12 => combineOn (P := d21)
                          (fun hd21 => bad57 hd13 hd20 hd21)
                          (fun hd21 => combineOn (P := d23)
                            (fun hd23 => bad58 hd13 hd20 hd23)
                            (fun hd23 => combineOn (P := d32)
                              (fun hd32 => bad59 hd13 hd20 hd32)
                              (fun hd32 => combineOn (P := b12)
                                (fun hb12 => bad60 hb12 hd13 hd20)
                                (fun hb12 => combineOn (P := b23)
                                  (fun hb23 => bad61 hd13 hd20 hb23)
                                  (fun hb23 => g2 hd01 hb01 hd03 hb03 hd10 hd12 hb12 hd21 hd23 hb23 hd30 hd32)))))))
                    (fun hd20 => combineOn (P := d02)
                      (fun hd02 => combineOn (P := d12)
                        (fun hd12 => bad8 hd02 hd12)
                        (fun hd12 => combineOn (P := d21)
                          (fun hd21 => bad9 hd02 hd21)
                          (fun hd21 => combineOn (P := b12)
                            (fun hb12 => bad10 hd02 hb12)
                            (fun hb12 => combineOn (P := d23)
                              (fun hd23 => bad32 hd02 hd13 hd23)
                              (fun hd23 => combineOn (P := d32)
                                (fun hd32 => bad33 hd02 hd13 hd32)
                                (fun hd32 => g5 hd01 hb01 hd03 hb03 hd10 hd12 hb12 hd20 hd21 hd23 hd30 hd31 hd32))))))
                      (fun hd02 => combineOn (P := b02)
                        (fun hb02 => combineOn (P := d12)
                          (fun hd12 => bad14 hb02 hd12)
                          (fun hd12 => combineOn (P := b12)
                            (fun hb12 => bad20 hb02 hb12)
                            (fun hb12 => combineOn (P := d21)
                              (fun hd21 => bad62 hb02 hd13 hd21)
                              (fun hd21 => combineOn (P := d23)
                                (fun hd23 => bad63 hb02 hd13 hd23)
                                (fun hd23 => combineOn (P := d32)
                                  (fun hd32 => bad64 hb02 hd13 hd32)
                                  (fun hd32 => g5 hd01 hb01 hd03 hb03 hd10 hd12 hb12 hd20 hd21 hd23 hd30 hd31 hd32))))))
                        (fun hb02 => g0 hd01 hb01 hd02 hb02 hd03 hb03 hd10 hd20 hd30))))))))
          (fun hd13 => combineOn (P := d31)
            (fun hd31 => combineOn (P := d03)
              (fun hd03 => bad12 hd03 hd31)
              (fun hd03 => combineOn (P := d30)
                (fun hd30 => bad17 hd30 hd31)
                (fun hd30 => combineOn (P := b03)
                  (fun hb03 => bad19 hb03 hd31)
                  (fun hb03 => combineOn (P := d02)
                    (fun hd02 => combineOn (P := d12)
                      (fun hd12 => bad8 hd02 hd12)
                      (fun hd12 => combineOn (P := d21)
                        (fun hd21 => bad9 hd02 hd21)
                        (fun hd21 => combineOn (P := b12)
                          (fun hb12 => bad10 hd02 hb12)
                          (fun hb12 => combineOn (P := d20)
                            (fun hd20 => cyc1 hd02 hd20)
                            (fun hd20 => combineOn (P := d32)
                              (fun hd32 => bad35 hd02 hd31 hd32)
                              (fun hd32 => combineOn (P := b23)
                                (fun hb23 => bad36 hd02 hb23 hd31)
                                (fun hb23 => combineOn (P := d23)
                                  (fun hd23 => combineOn (P := b02)
                                    (fun hb02 => bad83 hb02 hd23 hd31)
                                    (fun hb02 => combineOn (P := b13)
                                      (fun hb13 => bad34 hd02 hb13 hd23)
                                      (fun hb13 => g22 hd01 hb01 hb02 hd03 hb03 hd10 hd12 hb12 hd13 hb13 hd20 hd21 hb23 hd30 hd32)))
                                  (fun hd23 => g2 hd01 hb01 hd03 hb03 hd10 hd12 hb12 hd21 hd23 hb23 hd30 hd32))))))))
                    (fun hd02 => combineOn (P := b02)
                      (fun hb02 => combineOn (P := d12)
                        (fun hd12 => bad14 hb02 hd12)
                        (fun hd12 => combineOn (P := b12)
                          (fun hb12 => bad20 hb02 hb12)
                          (fun hb12 => combineOn (P := d23)
                            (fun hd23 => bad83 hb02 hd23 hd31)
                            (fun hd23 => combineOn (P := d32)
                              (fun hd32 => bad88 hb02 hd31 hd32)
                              (fun hd32 => combineOn (P := b23)
                                (fun hb23 => bad89 hb02 hb23 hd31)
                                (fun hb23 => g6 hd01 hb01 hd02 hd03 hb03 hd10 hd12 hb12 hd13 hd23 hb23 hd30 hd32))))))
                      (fun hb02 => combineOn (P := d20)
                        (fun hd20 => combineOn (P := d12)
                          (fun hd12 => bad50 hd12 hd20 hd31)
                          (fun hd12 => combineOn (P := d23)
                            (fun hd23 => bad68 hd20 hd23 hd31)
                            (fun hd23 => combineOn (P := d32)
                              (fun hd32 => bad71 hd20 hd31 hd32)
                              (fun hd32 => combineOn (P := b23)
                                (fun hb23 => bad72 hd20 hb23 hd31)
                                (fun hb23 => g7 hd01 hb01 hd02 hb02 hd03 hb03 hd10 hd12 hd13 hd23 hb23 hd30 hd32)))))
                        (fun hd20 => g0 hd01 hb01 hd02 hb02 hd03 hb03 hd10 hd20 hd30)))))))
            (fun hd31 => combineOn (P := d21)
              (fun hd21 => combineOn (P := d02)
                (fun hd02 => bad9 hd02 hd21)
                (fun hd02 => combineOn (P := d12)
                  (fun hd12 => cyc3 hd12 hd21)
                  (fun hd12 => combineOn (P := d03)
                    (fun hd03 => combineOn (P := b13)
                      (fun hb13 => bad13 hd03 hb13)
                      (fun hb13 => combineOn (P := d30)
                        (fun hd30 => cyc2 hd03 hd30)
                        (fun hd30 => combineOn (P := d20)
                          (fun hd20 => bad41 hd03 hd20 hd21)
                          (fun hd20 => combineOn (P := d23)
                            (fun hd23 => bad43 hd03 hd21 hd23)
                            (fun hd23 => combineOn (P := b02)
                              (fun hb02 => bad44 hb02 hd03 hd21)
                              (fun hb02 => combineOn (P := b23)
                                (fun hb23 => bad45 hd03 hd21 hb23)
                                (fun hb23 => combineOn (P := d32)
                                  (fun hd32 => combineOn (P := b03)
                                    (fun hb03 => bad80 hb03 hd21 hd32)
                                    (fun hb03 => combineOn (P := b12)
                                      (fun hb12 => bad47 hd03 hb12 hd32)
                                      (fun hb12 => g21 hd01 hb01 hd02 hb02 hb03 hd10 hd12 hb12 hd13 hb13 hd20 hd23 hb23 hd30 hd31)))
                                  (fun hd32 => g4 hd01 hb01 hd02 hb02 hd10 hd13 hb13 hd20 hd23 hb23 hd31 hd32))))))))
                    (fun hd03 => combineOn (P := d23)
                      (fun hd23 => combineOn (P := d20)
                          (fun hd20 => bad65 hd20 hd21 hd23)
                          (fun hd20 => combineOn (P := d30)
                            (fun hd30 => bad75 hd21 hd23 hd30)
                            (fun hd30 => combineOn (P := b02)
                              (fun hb02 => bad76 hb02 hd21 hd23)
                              (fun hb02 => combineOn (P := b03)
                                (fun hb03 => bad77 hb03 hd21 hd23)
                                (fun hb03 => g0 hd01 hb01 hd02 hb02 hd03 hb03 hd10 hd20 hd30)))))
                      (fun hd23 => combineOn (P := d32)
                        (fun hd32 => combineOn (P := d20)
                          (fun hd20 => bad66 hd20 hd21 hd32)
                          (fun hd20 => combineOn (P := d30)
                            (fun hd30 => bad78 hd21 hd30 hd32)
                            (fun hd30 => combineOn (P := b03)
                              (fun hb03 => bad80 hb03 hd21 hd32)
                              (fun hb03 => combineOn (P := b02)
                                (fun hb02 => combineOn (P := b12)
                                  (fun hb12 => bad20 hb02 hb12)
                                  (fun hb12 => combineOn (P := b13)
                                    (fun hb13 => bad90 hb02 hb13 hd32)
                                    (fun hb13 => g17 hd01 hb01 hd02 hd03 hb03 hd10 hd12 hb12 hd13 hb13 hd20 hd23 hd30 hd31)))
                                (fun hb02 => g0 hd01 hb01 hd02 hb02 hd03 hb03 hd10 hd20 hd30)))))
                        (fun hd32 => combineOn (P := b23)
                          (fun hb23 => combineOn (P := d20)
                            (fun hd20 => bad67 hd20 hd21 hb23)
                            (fun hd20 => combineOn (P := d30)
                              (fun hd30 => bad79 hd21 hb23 hd30)
                              (fun hd30 => combineOn (P := b03)
                                (fun hb03 => bad81 hb03 hd21 hb23)
                                (fun hb03 => combineOn (P := b02)
                                  (fun hb02 => combineOn (P := b12)
                                    (fun hb12 => bad20 hb02 hb12)
                                    (fun hb12 => g16 hd01 hb01 hd02 hd03 hb03 hd10 hd12 hb12 hd13 hd20 hd23 hd30 hd31 hd32))
                                  (fun hb02 => g0 hd01 hb01 hd02 hb02 hd03 hb03 hd10 hd20 hd30)))))
                          (fun hb23 => combineOn (P := b13)
                            (fun hb13 => combineOn (P := d30)
                              (fun hd30 => bad18 hb13 hd30)
                              (fun hd30 => combineOn (P := b03)
                                (fun hb03 => bad21 hb03 hb13)
                                (fun hb03 => combineOn (P := b12)
                                  (fun hb12 => combineOn (P := b02)
                                    (fun hb02 => bad20 hb02 hb12)
                                    (fun hb02 => g7 hd01 hb01 hd02 hb02 hd03 hb03 hd10 hd12 hd13 hd23 hb23 hd30 hd32))
                                  (fun hb12 => g6 hd01 hb01 hd02 hd03 hb03 hd10 hd12 hb12 hd13 hd23 hb23 hd30 hd32))))
                            (fun hb13 => combineOn (P := b02)
                              (fun hb02 => combineOn (P := b12)
                                (fun hb12 => bad20 hb02 hb12)
                                (fun hb12 => g8 hd01 hb01 hd02 hd03 hd10 hd12 hb12 hd13 hb13 hd23 hb23 hd31 hd32))
                              (fun hb02 => g3 hd01 hb01 hd02 hb02 hd03 hd10 hd13 hb13 hd23 hb23 hd31 hd32)))))))))
              (fun hd21 => combineOn (P := b13)
                (fun hb13 => combineOn (P := d03)
                  (fun hd03 => bad13 hd03 hb13)
                  (fun hd03 => combineOn (P := d30)
                    (fun hd30 => bad18 hb13 hd30)
                    (fun hd30 => combineOn (P := b03)
                      (fun hb03 => bad21 hb03 hb13)
                      (fun hb03 => combineOn (P := d20)
                        (fun hd20 => combineOn (P := d02)
                          (fun hd02 => cyc1 hd02 hd20)
                          (fun hd02 => combineOn (P := d12)
                            (fun hd12 => bad51 hd12 hb13 hd20)
                            (fun hd12 => combineOn (P := d23)
                              (fun hd23 => bad70 hb13 hd20 hd23)
                              (fun hd23 => combineOn (P := d32)
                                (fun hd32 => bad73 hb13 hd20 hd32)
                                (fun hd32 => combineOn (P := b23)
                                  (fun hb23 => bad74 hb13 hd20 hb23)
                                  (fun hb23 => combineOn (P := b12)
                                    (fun hb12 => combineOn (P := b02)
                                      (fun hb02 => bad20 hb02 hb12)
                                      (fun hb02 => g7 hd01 hb01 hd02 hb02 hd03 hb03 hd10 hd12 hd13 hd23 hb23 hd30 hd32))
                                    (fun hb12 => g2 hd01 hb01 hd03 hb03 hd10 hd12 hb12 hd21 hd23 hb23 hd30 hd32)))))))
                        (fun hd20 => combineOn (P := d02)
                          (fun hd02 => combineOn (P := d12)
                            (fun hd12 => bad8 hd02 hd12)
                            (fun hd12 => combineOn (P := b12)
                              (fun hb12 => bad10 hd02 hb12)
                              (fun hb12 => combineOn (P := d23)
                                (fun hd23 => bad34 hd02 hb13 hd23)
                                (fun hd23 => combineOn (P := d32)
                                  (fun hd32 => bad37 hd02 hb13 hd32)
                                  (fun hd32 => g5 hd01 hb01 hd03 hb03 hd10 hd12 hb12 hd20 hd21 hd23 hd30 hd31 hd32)))))
                          (fun hd02 => combineOn (P := b02)
                            (fun hb02 => combineOn (P := d12)
                              (fun hd12 => bad14 hb02 hd12)
                              (fun hd12 => combineOn (P := b12)
                                (fun hb12 => bad20 hb02 hb12)
                                (fun hb12 => combineOn (P := d23)
                                  (fun hd23 => bad84 hb02 hb13 hd23)
                                  (fun hd23 => combineOn (P := d32)
                                    (fun hd32 => bad90 hb02 hb13 hd32)
                                    (fun hd32 => g5 hd01 hb01 hd03 hb03 hd10 hd12 hb12 hd20 hd21 hd23 hd30 hd31 hd32)))))
                            (fun hb02 => g0 hd01 hb01 hd02 hb02 hd03 hb03 hd10 hd20 hd30)))))))
                (fun hb13 => combineOn (P := d12)
                  (fun hd12 => combineOn (P := d02)
                    (fun hd02 => bad8 hd02 hd12)
                    (fun hd02 => combineOn (P := b02)
                      (fun hb02 => bad14 hb02 hd12)
                      (fun hb02 => combineOn (P := d23)
                        (fun hd23 => combineOn (P := d03)
                            (fun hd03 => bad39 hd03 hd12 hd23)
                            (fun hd03 => combineOn (P := d20)
                              (fun hd20 => bad49 hd12 hd20 hd23)
                              (fun hd20 => combineOn (P := d30)
                                (fun hd30 => bad52 hd12 hd23 hd30)
                                (fun hd30 => combineOn (P := b03)
                                  (fun hb03 => bad53 hb03 hd12 hd23)
                                  (fun hb03 => g0 hd01 hb01 hd02 hb02 hd03 hb03 hd10 hd20 hd30)))))
                        (fun hd23 => combineOn (P := d32)
                          (fun hd32 => combineOn (P := d03)
                            (fun hd03 => bad40 hd03 hd12 hd32)
                            (fun hd03 => combineOn (P := d30)
                              (fun hd30 => bad54 hd12 hd30 hd32)
                              (fun hd30 => combineOn (P := b03)
                                (fun hb03 => bad56 hb03 hd12 hd32)
                                (fun hb03 => g11 hd01 hb01 hd02 hb02 hd03 hb03 hd10 hd13 hb13 hd21 hd23 hd30 hd31))))
                          (fun hd32 => combineOn (P := d03)
                            (fun hd03 => combineOn (P := d30)
                              (fun hd30 => cyc2 hd03 hd30)
                              (fun hd30 => combineOn (P := d20)
                                (fun hd20 => bad38 hd03 hd12 hd20)
                                (fun hd20 => g10 hd01 hb01 hd02 hb02 hd10 hd13 hb13 hd20 hd21 hd23 hd30 hd31 hd32)))
                            (fun hd03 => combineOn (P := b23)
                              (fun hb23 => combineOn (P := d30)
                                (fun hd30 => bad55 hd12 hb23 hd30)
                                (fun hd30 => g9 hd01 hb01 hd02 hb02 hd03 hd10 hd13 hb13 hd21 hd23 hd30 hd31 hd32))
                              (fun hb23 => g3 hd01 hb01 hd02 hb02 hd03 hd10 hd13 hb13 hd23 hb23 hd31 hd32)))))))
                  (fun hd12 => combineOn (P := b12)
                    (fun hb12 => combineOn (P := d02)
                      (fun hd02 => bad10 hd02 hb12)
                      (fun hd02 => combineOn (P := b02)
                        (fun hb02 => bad20 hb02 hb12)
                        (fun hb02 => combineOn (P := d23)
                          (fun hd23 => combineOn (P := d03)
                              (fun hd03 => bad46 hd03 hb12 hd23)
                              (fun hd03 => combineOn (P := d20)
                                (fun hd20 => bad69 hb12 hd20 hd23)
                                (fun hd20 => combineOn (P := d30)
                                  (fun hd30 => bad82 hb12 hd23 hd30)
                                  (fun hd30 => combineOn (P := b03)
                                    (fun hb03 => bad85 hb03 hb12 hd23)
                                    (fun hb03 => g0 hd01 hb01 hd02 hb02 hd03 hb03 hd10 hd20 hd30)))))
                          (fun hd23 => combineOn (P := d32)
                            (fun hd32 => combineOn (P := d03)
                              (fun hd03 => bad47 hd03 hb12 hd32)
                              (fun hd03 => combineOn (P := d30)
                                (fun hd30 => bad86 hb12 hd30 hd32)
                                (fun hd30 => combineOn (P := b03)
                                  (fun hb03 => bad91 hb03 hb12 hd32)
                                  (fun hb03 => g11 hd01 hb01 hd02 hb02 hd03 hb03 hd10 hd13 hb13 hd21 hd23 hd30 hd31))))
                            (fun hd32 => combineOn (P := d03)
                              (fun hd03 => combineOn (P := d30)
                                (fun hd30 => cyc2 hd03 hd30)
                                (fun hd30 => combineOn (P := d20)
                                  (fun hd20 => bad42 hd03 hb12 hd20)
                                  (fun hd20 => g10 hd01 hb01 hd02 hb02 hd10 hd13 hb13 hd20 hd21 hd23 hd30 hd31 hd32)))
                              (fun hd03 => combineOn (P := b23)
                                (fun hb23 => combineOn (P := d30)
                                  (fun hd30 => bad87 hb12 hb23 hd30)
                                  (fun hd30 => g9 hd01 hb01 hd02 hb02 hd03 hd10 hd13 hb13 hd21 hd23 hd30 hd31 hd32))
                                (fun hb23 => g3 hd01 hb01 hd02 hb02 hd03 hd10 hd13 hb13 hd23 hb23 hd31 hd32)))))))
                    (fun hb12 => g1 hd01 hb01 hd10 hd12 hb12 hd13 hb13 hd21 hd31)))))))))

-- Exact witnesses for the two one-edge, 20 two-edge and 70
-- three-edge obstructions. Each calculation is checked by the kernel.
theorem check0 : diff (triple ⟨1,0,false⟩ ⟨0,0,false⟩ ⟨0,0,false⟩) := by decide +kernel
theorem check1 : diff (triple ⟨0,1,true⟩ ⟨0,0,false⟩ ⟨0,0,false⟩) := by decide +kernel
theorem check2 : diff (triple ⟨0,1,false⟩ ⟨0,3,false⟩ ⟨0,0,false⟩) := by decide +kernel
theorem check3 : diff (triple ⟨0,1,false⟩ ⟨1,2,false⟩ ⟨0,0,false⟩) := by decide +kernel
theorem check4 : diff (triple ⟨0,1,false⟩ ⟨3,0,false⟩ ⟨0,0,false⟩) := by decide +kernel
theorem check5 : diff (triple ⟨0,1,false⟩ ⟨3,1,false⟩ ⟨0,0,false⟩) := by decide +kernel
theorem check6 : diff (triple ⟨0,1,false⟩ ⟨0,3,true⟩ ⟨0,0,false⟩) := by decide +kernel
theorem check7 : diff (triple ⟨0,1,false⟩ ⟨1,3,true⟩ ⟨0,0,false⟩) := by decide +kernel
theorem check8 : diff (triple ⟨0,2,false⟩ ⟨1,2,false⟩ ⟨0,0,false⟩) := by decide +kernel
theorem check9 : diff (triple ⟨0,2,false⟩ ⟨2,1,false⟩ ⟨0,0,false⟩) := by decide +kernel
theorem check10 : diff (triple ⟨0,2,false⟩ ⟨1,2,true⟩ ⟨0,0,false⟩) := by decide +kernel
theorem check11 : diff (triple ⟨0,3,false⟩ ⟨1,3,false⟩ ⟨0,0,false⟩) := by decide +kernel
theorem check12 : diff (triple ⟨0,3,false⟩ ⟨3,1,false⟩ ⟨0,0,false⟩) := by decide +kernel
theorem check13 : diff (triple ⟨0,3,false⟩ ⟨1,3,true⟩ ⟨0,0,false⟩) := by decide +kernel
theorem check14 : diff (triple ⟨1,2,false⟩ ⟨0,2,true⟩ ⟨0,0,false⟩) := by decide +kernel
theorem check15 : diff (triple ⟨1,3,false⟩ ⟨3,0,false⟩ ⟨0,0,false⟩) := by decide +kernel
theorem check16 : diff (triple ⟨1,3,false⟩ ⟨0,3,true⟩ ⟨0,0,false⟩) := by decide +kernel
theorem check17 : diff (triple ⟨3,0,false⟩ ⟨3,1,false⟩ ⟨0,0,false⟩) := by decide +kernel
theorem check18 : diff (triple ⟨3,0,false⟩ ⟨1,3,true⟩ ⟨0,0,false⟩) := by decide +kernel
theorem check19 : diff (triple ⟨3,1,false⟩ ⟨0,3,true⟩ ⟨0,0,false⟩) := by decide +kernel
theorem check20 : diff (triple ⟨0,2,true⟩ ⟨1,2,true⟩ ⟨0,0,false⟩) := by decide +kernel
theorem check21 : diff (triple ⟨0,3,true⟩ ⟨1,3,true⟩ ⟨0,0,false⟩) := by decide +kernel
theorem check22 : diff (triple ⟨0,1,false⟩ ⟨0,2,false⟩ ⟨3,2,false⟩) := by decide +kernel
theorem check23 : diff (triple ⟨0,1,false⟩ ⟨0,2,false⟩ ⟨2,3,true⟩) := by decide +kernel
theorem check24 : diff (triple ⟨0,1,false⟩ ⟨1,3,false⟩ ⟨2,1,false⟩) := by decide +kernel
theorem check25 : diff (triple ⟨0,1,false⟩ ⟨1,3,false⟩ ⟨2,3,false⟩) := by decide +kernel
theorem check26 : diff (triple ⟨0,1,false⟩ ⟨1,3,false⟩ ⟨1,2,true⟩) := by decide +kernel
theorem check27 : diff (triple ⟨0,1,false⟩ ⟨1,3,false⟩ ⟨2,3,true⟩) := by decide +kernel
theorem check28 : diff (triple ⟨0,1,false⟩ ⟨3,2,false⟩ ⟨0,2,true⟩) := by decide +kernel
theorem check29 : diff (triple ⟨0,1,false⟩ ⟨3,2,false⟩ ⟨1,2,true⟩) := by decide +kernel
theorem check30 : diff (triple ⟨0,1,false⟩ ⟨0,2,true⟩ ⟨2,3,true⟩) := by decide +kernel
theorem check31 : diff (triple ⟨0,1,false⟩ ⟨1,2,true⟩ ⟨2,3,true⟩) := by decide +kernel
theorem check32 : diff (triple ⟨0,2,false⟩ ⟨1,3,false⟩ ⟨2,3,false⟩) := by decide +kernel
theorem check33 : diff (triple ⟨0,2,false⟩ ⟨1,3,false⟩ ⟨3,2,false⟩) := by decide +kernel
theorem check34 : diff (triple ⟨0,2,false⟩ ⟨2,3,false⟩ ⟨1,3,true⟩) := by decide +kernel
theorem check35 : diff (triple ⟨0,2,false⟩ ⟨3,1,false⟩ ⟨3,2,false⟩) := by decide +kernel
theorem check36 : diff (triple ⟨0,2,false⟩ ⟨3,1,false⟩ ⟨2,3,true⟩) := by decide +kernel
theorem check37 : diff (triple ⟨0,2,false⟩ ⟨3,2,false⟩ ⟨1,3,true⟩) := by decide +kernel
theorem check38 : diff (triple ⟨0,3,false⟩ ⟨1,2,false⟩ ⟨2,0,false⟩) := by decide +kernel
theorem check39 : diff (triple ⟨0,3,false⟩ ⟨1,2,false⟩ ⟨2,3,false⟩) := by decide +kernel
theorem check40 : diff (triple ⟨0,3,false⟩ ⟨1,2,false⟩ ⟨3,2,false⟩) := by decide +kernel
theorem check41 : diff (triple ⟨0,3,false⟩ ⟨2,0,false⟩ ⟨2,1,false⟩) := by decide +kernel
theorem check42 : diff (triple ⟨0,3,false⟩ ⟨2,0,false⟩ ⟨1,2,true⟩) := by decide +kernel
theorem check43 : diff (triple ⟨0,3,false⟩ ⟨2,1,false⟩ ⟨2,3,false⟩) := by decide +kernel
theorem check44 : diff (triple ⟨0,3,false⟩ ⟨2,1,false⟩ ⟨0,2,true⟩) := by decide +kernel
theorem check45 : diff (triple ⟨0,3,false⟩ ⟨2,1,false⟩ ⟨2,3,true⟩) := by decide +kernel
theorem check46 : diff (triple ⟨0,3,false⟩ ⟨2,3,false⟩ ⟨1,2,true⟩) := by decide +kernel
theorem check47 : diff (triple ⟨0,3,false⟩ ⟨3,2,false⟩ ⟨1,2,true⟩) := by decide +kernel
theorem check48 : diff (triple ⟨1,2,false⟩ ⟨1,3,false⟩ ⟨2,0,false⟩) := by decide +kernel
theorem check49 : diff (triple ⟨1,2,false⟩ ⟨2,0,false⟩ ⟨2,3,false⟩) := by decide +kernel
theorem check50 : diff (triple ⟨1,2,false⟩ ⟨2,0,false⟩ ⟨3,1,false⟩) := by decide +kernel
theorem check51 : diff (triple ⟨1,2,false⟩ ⟨2,0,false⟩ ⟨1,3,true⟩) := by decide +kernel
theorem check52 : diff (triple ⟨1,2,false⟩ ⟨2,3,false⟩ ⟨3,0,false⟩) := by decide +kernel
theorem check53 : diff (triple ⟨1,2,false⟩ ⟨2,3,false⟩ ⟨0,3,true⟩) := by decide +kernel
theorem check54 : diff (triple ⟨1,2,false⟩ ⟨3,0,false⟩ ⟨3,2,false⟩) := by decide +kernel
theorem check55 : diff (triple ⟨1,2,false⟩ ⟨3,0,false⟩ ⟨2,3,true⟩) := by decide +kernel
theorem check56 : diff (triple ⟨1,2,false⟩ ⟨3,2,false⟩ ⟨0,3,true⟩) := by decide +kernel
theorem check57 : diff (triple ⟨1,3,false⟩ ⟨2,0,false⟩ ⟨2,1,false⟩) := by decide +kernel
theorem check58 : diff (triple ⟨1,3,false⟩ ⟨2,0,false⟩ ⟨2,3,false⟩) := by decide +kernel
theorem check59 : diff (triple ⟨1,3,false⟩ ⟨2,0,false⟩ ⟨3,2,false⟩) := by decide +kernel
theorem check60 : diff (triple ⟨1,3,false⟩ ⟨2,0,false⟩ ⟨1,2,true⟩) := by decide +kernel
theorem check61 : diff (triple ⟨1,3,false⟩ ⟨2,0,false⟩ ⟨2,3,true⟩) := by decide +kernel
theorem check62 : diff (triple ⟨1,3,false⟩ ⟨2,1,false⟩ ⟨0,2,true⟩) := by decide +kernel
theorem check63 : diff (triple ⟨1,3,false⟩ ⟨2,3,false⟩ ⟨0,2,true⟩) := by decide +kernel
theorem check64 : diff (triple ⟨1,3,false⟩ ⟨3,2,false⟩ ⟨0,2,true⟩) := by decide +kernel
theorem check65 : diff (triple ⟨2,0,false⟩ ⟨2,1,false⟩ ⟨2,3,false⟩) := by decide +kernel
theorem check66 : diff (triple ⟨2,0,false⟩ ⟨2,1,false⟩ ⟨3,2,false⟩) := by decide +kernel
theorem check67 : diff (triple ⟨2,0,false⟩ ⟨2,1,false⟩ ⟨2,3,true⟩) := by decide +kernel
theorem check68 : diff (triple ⟨2,0,false⟩ ⟨2,3,false⟩ ⟨3,1,false⟩) := by decide +kernel
theorem check69 : diff (triple ⟨2,0,false⟩ ⟨2,3,false⟩ ⟨1,2,true⟩) := by decide +kernel
theorem check70 : diff (triple ⟨2,0,false⟩ ⟨2,3,false⟩ ⟨1,3,true⟩) := by decide +kernel
theorem check71 : diff (triple ⟨2,0,false⟩ ⟨3,1,false⟩ ⟨3,2,false⟩) := by decide +kernel
theorem check72 : diff (triple ⟨2,0,false⟩ ⟨3,1,false⟩ ⟨2,3,true⟩) := by decide +kernel
theorem check73 : diff (triple ⟨2,0,false⟩ ⟨3,2,false⟩ ⟨1,3,true⟩) := by decide +kernel
theorem check74 : diff (triple ⟨2,0,false⟩ ⟨1,3,true⟩ ⟨2,3,true⟩) := by decide +kernel
theorem check75 : diff (triple ⟨2,1,false⟩ ⟨2,3,false⟩ ⟨3,0,false⟩) := by decide +kernel
theorem check76 : diff (triple ⟨2,1,false⟩ ⟨2,3,false⟩ ⟨0,2,true⟩) := by decide +kernel
theorem check77 : diff (triple ⟨2,1,false⟩ ⟨2,3,false⟩ ⟨0,3,true⟩) := by decide +kernel
theorem check78 : diff (triple ⟨2,1,false⟩ ⟨3,0,false⟩ ⟨3,2,false⟩) := by decide +kernel
theorem check79 : diff (triple ⟨2,1,false⟩ ⟨3,0,false⟩ ⟨2,3,true⟩) := by decide +kernel
theorem check80 : diff (triple ⟨2,1,false⟩ ⟨3,2,false⟩ ⟨0,3,true⟩) := by decide +kernel
theorem check81 : diff (triple ⟨2,1,false⟩ ⟨0,3,true⟩ ⟨2,3,true⟩) := by decide +kernel
theorem check82 : diff (triple ⟨2,3,false⟩ ⟨3,0,false⟩ ⟨1,2,true⟩) := by decide +kernel
theorem check83 : diff (triple ⟨2,3,false⟩ ⟨3,1,false⟩ ⟨0,2,true⟩) := by decide +kernel
theorem check84 : diff (triple ⟨2,3,false⟩ ⟨0,2,true⟩ ⟨1,3,true⟩) := by decide +kernel
theorem check85 : diff (triple ⟨2,3,false⟩ ⟨0,3,true⟩ ⟨1,2,true⟩) := by decide +kernel
theorem check86 : diff (triple ⟨3,0,false⟩ ⟨3,2,false⟩ ⟨1,2,true⟩) := by decide +kernel
theorem check87 : diff (triple ⟨3,0,false⟩ ⟨1,2,true⟩ ⟨2,3,true⟩) := by decide +kernel
theorem check88 : diff (triple ⟨3,1,false⟩ ⟨3,2,false⟩ ⟨0,2,true⟩) := by decide +kernel
theorem check89 : diff (triple ⟨3,1,false⟩ ⟨0,2,true⟩ ⟨2,3,true⟩) := by decide +kernel
theorem check90 : diff (triple ⟨3,2,false⟩ ⟨0,2,true⟩ ⟨1,3,true⟩) := by decide +kernel
theorem check91 : diff (triple ⟨3,2,false⟩ ⟨0,3,true⟩ ⟨1,2,true⟩) := by decide +kernel

theorem necessary : Formula.Necessary F C := by
  intro n G ac r hr hv
  by_contra h
  have ban {a b c : Ch} (hn : diff (triple a b c))
      (ha : Has G r a) (hb : Has G r b) (hc : Has G r c) : False := by
    apply Routing.invalid ac hv hn _ hr
    intro k
    unfold triple
    split_ifs <;> assumption
  obtain ⟨ρ,hρ⟩ := ac
  have rank {a b} (e : Dir G r a b) : ρ (r a) < ρ (r b) := Link.lt e hρ
  exact combine
    (d01 := Dir G r 0 1) (d02 := Dir G r 0 2) (d03 := Dir G r 0 3)
    (d10 := Dir G r 1 0) (d12 := Dir G r 1 2) (d13 := Dir G r 1 3)
    (d20 := Dir G r 2 0) (d21 := Dir G r 2 1) (d23 := Dir G r 2 3)
    (d30 := Dir G r 3 0) (d31 := Dir G r 3 1) (d32 := Dir G r 3 2)
    (b01 := Bi G r 0 1) (b02 := Bi G r 0 2) (b03 := Bi G r 0 3)
    (b12 := Bi G r 1 2) (b13 := Bi G r 1 3) (b23 := Bi G r 2 3)
    (fun hd10 => ban check0 (Or.inr hd10) (Or.inl rfl) (Or.inl rfl))
    (fun hb01 => ban check1 hb01 (Or.inl rfl) (Or.inl rfl))
    (fun hd01 hd03 => ban check2 (Or.inr hd01) (Or.inr hd03) (Or.inl rfl))
    (fun hd01 hd12 => ban check3 (Or.inr hd01) (Or.inr hd12) (Or.inl rfl))
    (fun hd01 hd30 => ban check4 (Or.inr hd01) (Or.inr hd30) (Or.inl rfl))
    (fun hd01 hd31 => ban check5 (Or.inr hd01) (Or.inr hd31) (Or.inl rfl))
    (fun hd01 hb03 => ban check6 (Or.inr hd01) hb03 (Or.inl rfl))
    (fun hd01 hb13 => ban check7 (Or.inr hd01) hb13 (Or.inl rfl))
    (fun hd02 hd12 => ban check8 (Or.inr hd02) (Or.inr hd12) (Or.inl rfl))
    (fun hd02 hd21 => ban check9 (Or.inr hd02) (Or.inr hd21) (Or.inl rfl))
    (fun hd02 hb12 => ban check10 (Or.inr hd02) hb12 (Or.inl rfl))
    (fun hd03 hd13 => ban check11 (Or.inr hd03) (Or.inr hd13) (Or.inl rfl))
    (fun hd03 hd31 => ban check12 (Or.inr hd03) (Or.inr hd31) (Or.inl rfl))
    (fun hd03 hb13 => ban check13 (Or.inr hd03) hb13 (Or.inl rfl))
    (fun hb02 hd12 => ban check14 (Or.inr hd12) hb02 (Or.inl rfl))
    (fun hd13 hd30 => ban check15 (Or.inr hd13) (Or.inr hd30) (Or.inl rfl))
    (fun hb03 hd13 => ban check16 (Or.inr hd13) hb03 (Or.inl rfl))
    (fun hd30 hd31 => ban check17 (Or.inr hd30) (Or.inr hd31) (Or.inl rfl))
    (fun hb13 hd30 => ban check18 (Or.inr hd30) hb13 (Or.inl rfl))
    (fun hb03 hd31 => ban check19 (Or.inr hd31) hb03 (Or.inl rfl))
    (fun hb02 hb12 => ban check20 hb02 hb12 (Or.inl rfl))
    (fun hb03 hb13 => ban check21 hb03 hb13 (Or.inl rfl))
    (fun hd02 hd20 => lt_asymm (rank hd02) (rank hd20))
    (fun hd03 hd30 => lt_asymm (rank hd03) (rank hd30))
    (fun hd12 hd21 => lt_asymm (rank hd12) (rank hd21))
    (fun hd13 hd31 => lt_asymm (rank hd13) (rank hd31))
    (fun hd23 hd32 => lt_asymm (rank hd23) (rank hd32))
    (fun hd01 hd02 hd32 => ban check22 (Or.inr hd01) (Or.inr hd02) (Or.inr hd32))
    (fun hd01 hd02 hb23 => ban check23 (Or.inr hd01) (Or.inr hd02) hb23)
    (fun hd01 hd13 hd21 => ban check24 (Or.inr hd01) (Or.inr hd13) (Or.inr hd21))
    (fun hd01 hd13 hd23 => ban check25 (Or.inr hd01) (Or.inr hd13) (Or.inr hd23))
    (fun hd01 hb12 hd13 => ban check26 (Or.inr hd01) (Or.inr hd13) hb12)
    (fun hd01 hd13 hb23 => ban check27 (Or.inr hd01) (Or.inr hd13) hb23)
    (fun hd01 hb02 hd32 => ban check28 (Or.inr hd01) (Or.inr hd32) hb02)
    (fun hd01 hb12 hd32 => ban check29 (Or.inr hd01) (Or.inr hd32) hb12)
    (fun hd01 hb02 hb23 => ban check30 (Or.inr hd01) hb02 hb23)
    (fun hd01 hb12 hb23 => ban check31 (Or.inr hd01) hb12 hb23)
    (fun hd02 hd13 hd23 => ban check32 (Or.inr hd02) (Or.inr hd13) (Or.inr hd23))
    (fun hd02 hd13 hd32 => ban check33 (Or.inr hd02) (Or.inr hd13) (Or.inr hd32))
    (fun hd02 hb13 hd23 => ban check34 (Or.inr hd02) (Or.inr hd23) hb13)
    (fun hd02 hd31 hd32 => ban check35 (Or.inr hd02) (Or.inr hd31) (Or.inr hd32))
    (fun hd02 hb23 hd31 => ban check36 (Or.inr hd02) (Or.inr hd31) hb23)
    (fun hd02 hb13 hd32 => ban check37 (Or.inr hd02) (Or.inr hd32) hb13)
    (fun hd03 hd12 hd20 => ban check38 (Or.inr hd03) (Or.inr hd12) (Or.inr hd20))
    (fun hd03 hd12 hd23 => ban check39 (Or.inr hd03) (Or.inr hd12) (Or.inr hd23))
    (fun hd03 hd12 hd32 => ban check40 (Or.inr hd03) (Or.inr hd12) (Or.inr hd32))
    (fun hd03 hd20 hd21 => ban check41 (Or.inr hd03) (Or.inr hd20) (Or.inr hd21))
    (fun hd03 hb12 hd20 => ban check42 (Or.inr hd03) (Or.inr hd20) hb12)
    (fun hd03 hd21 hd23 => ban check43 (Or.inr hd03) (Or.inr hd21) (Or.inr hd23))
    (fun hb02 hd03 hd21 => ban check44 (Or.inr hd03) (Or.inr hd21) hb02)
    (fun hd03 hd21 hb23 => ban check45 (Or.inr hd03) (Or.inr hd21) hb23)
    (fun hd03 hb12 hd23 => ban check46 (Or.inr hd03) (Or.inr hd23) hb12)
    (fun hd03 hb12 hd32 => ban check47 (Or.inr hd03) (Or.inr hd32) hb12)
    (fun hd12 hd13 hd20 => ban check48 (Or.inr hd12) (Or.inr hd13) (Or.inr hd20))
    (fun hd12 hd20 hd23 => ban check49 (Or.inr hd12) (Or.inr hd20) (Or.inr hd23))
    (fun hd12 hd20 hd31 => ban check50 (Or.inr hd12) (Or.inr hd20) (Or.inr hd31))
    (fun hd12 hb13 hd20 => ban check51 (Or.inr hd12) (Or.inr hd20) hb13)
    (fun hd12 hd23 hd30 => ban check52 (Or.inr hd12) (Or.inr hd23) (Or.inr hd30))
    (fun hb03 hd12 hd23 => ban check53 (Or.inr hd12) (Or.inr hd23) hb03)
    (fun hd12 hd30 hd32 => ban check54 (Or.inr hd12) (Or.inr hd30) (Or.inr hd32))
    (fun hd12 hb23 hd30 => ban check55 (Or.inr hd12) (Or.inr hd30) hb23)
    (fun hb03 hd12 hd32 => ban check56 (Or.inr hd12) (Or.inr hd32) hb03)
    (fun hd13 hd20 hd21 => ban check57 (Or.inr hd13) (Or.inr hd20) (Or.inr hd21))
    (fun hd13 hd20 hd23 => ban check58 (Or.inr hd13) (Or.inr hd20) (Or.inr hd23))
    (fun hd13 hd20 hd32 => ban check59 (Or.inr hd13) (Or.inr hd20) (Or.inr hd32))
    (fun hb12 hd13 hd20 => ban check60 (Or.inr hd13) (Or.inr hd20) hb12)
    (fun hd13 hd20 hb23 => ban check61 (Or.inr hd13) (Or.inr hd20) hb23)
    (fun hb02 hd13 hd21 => ban check62 (Or.inr hd13) (Or.inr hd21) hb02)
    (fun hb02 hd13 hd23 => ban check63 (Or.inr hd13) (Or.inr hd23) hb02)
    (fun hb02 hd13 hd32 => ban check64 (Or.inr hd13) (Or.inr hd32) hb02)
    (fun hd20 hd21 hd23 => ban check65 (Or.inr hd20) (Or.inr hd21) (Or.inr hd23))
    (fun hd20 hd21 hd32 => ban check66 (Or.inr hd20) (Or.inr hd21) (Or.inr hd32))
    (fun hd20 hd21 hb23 => ban check67 (Or.inr hd20) (Or.inr hd21) hb23)
    (fun hd20 hd23 hd31 => ban check68 (Or.inr hd20) (Or.inr hd23) (Or.inr hd31))
    (fun hb12 hd20 hd23 => ban check69 (Or.inr hd20) (Or.inr hd23) hb12)
    (fun hb13 hd20 hd23 => ban check70 (Or.inr hd20) (Or.inr hd23) hb13)
    (fun hd20 hd31 hd32 => ban check71 (Or.inr hd20) (Or.inr hd31) (Or.inr hd32))
    (fun hd20 hb23 hd31 => ban check72 (Or.inr hd20) (Or.inr hd31) hb23)
    (fun hb13 hd20 hd32 => ban check73 (Or.inr hd20) (Or.inr hd32) hb13)
    (fun hb13 hd20 hb23 => ban check74 (Or.inr hd20) hb13 hb23)
    (fun hd21 hd23 hd30 => ban check75 (Or.inr hd21) (Or.inr hd23) (Or.inr hd30))
    (fun hb02 hd21 hd23 => ban check76 (Or.inr hd21) (Or.inr hd23) hb02)
    (fun hb03 hd21 hd23 => ban check77 (Or.inr hd21) (Or.inr hd23) hb03)
    (fun hd21 hd30 hd32 => ban check78 (Or.inr hd21) (Or.inr hd30) (Or.inr hd32))
    (fun hd21 hb23 hd30 => ban check79 (Or.inr hd21) (Or.inr hd30) hb23)
    (fun hb03 hd21 hd32 => ban check80 (Or.inr hd21) (Or.inr hd32) hb03)
    (fun hb03 hd21 hb23 => ban check81 (Or.inr hd21) hb03 hb23)
    (fun hb12 hd23 hd30 => ban check82 (Or.inr hd23) (Or.inr hd30) hb12)
    (fun hb02 hd23 hd31 => ban check83 (Or.inr hd23) (Or.inr hd31) hb02)
    (fun hb02 hb13 hd23 => ban check84 (Or.inr hd23) hb02 hb13)
    (fun hb03 hb12 hd23 => ban check85 (Or.inr hd23) hb03 hb12)
    (fun hb12 hd30 hd32 => ban check86 (Or.inr hd30) (Or.inr hd32) hb12)
    (fun hb12 hb23 hd30 => ban check87 (Or.inr hd30) hb12 hb23)
    (fun hb02 hd31 hd32 => ban check88 (Or.inr hd31) (Or.inr hd32) hb02)
    (fun hb02 hb23 hd31 => ban check89 (Or.inr hd31) hb02 hb23)
    (fun hb02 hb13 hd32 => ban check90 (Or.inr hd32) hb02 hb13)
    (fun hb03 hb12 hd32 => ban check91 (Or.inr hd32) hb03 hb12)
    (fun hd01 hb01 hd02 hb02 hd03 hb03 hd10 hd20 hd30 =>
      h (good0 hr hd01 hb01 hd02 hb02 hd03 hb03 hd10 hd20 hd30))
    (fun hd01 hb01 hd10 hd12 hb12 hd13 hb13 hd21 hd31 =>
      h (good1 hr hd01 hb01 hd10 hd12 hb12 hd13 hb13 hd21 hd31))
    (fun hd01 hb01 hd03 hb03 hd10 hd12 hb12 hd21 hd23 hb23 hd30 hd32 =>
      h (good2 hr hd01 hb01 hd03 hb03 hd10 hd12 hb12 hd21 hd23 hb23 hd30 hd32))
    (fun hd01 hb01 hd02 hb02 hd03 hd10 hd13 hb13 hd23 hb23 hd31 hd32 =>
      h (good3 hr hd01 hb01 hd02 hb02 hd03 hd10 hd13 hb13 hd23 hb23 hd31 hd32))
    (fun hd01 hb01 hd02 hb02 hd10 hd13 hb13 hd20 hd23 hb23 hd31 hd32 =>
      h (good4 hr hd01 hb01 hd02 hb02 hd10 hd13 hb13 hd20 hd23 hb23 hd31 hd32))
    (fun hd01 hb01 hd03 hb03 hd10 hd12 hb12 hd20 hd21 hd23 hd30 hd31 hd32 =>
      h (good5 hr hd01 hb01 hd03 hb03 hd10 hd12 hb12 hd20 hd21 hd23 hd30 hd31 hd32))
    (fun hd01 hb01 hd02 hd03 hb03 hd10 hd12 hb12 hd13 hd23 hb23 hd30 hd32 =>
      h (good6 hr hd01 hb01 hd02 hd03 hb03 hd10 hd12 hb12 hd13 hd23 hb23 hd30 hd32))
    (fun hd01 hb01 hd02 hb02 hd03 hb03 hd10 hd12 hd13 hd23 hb23 hd30 hd32 =>
      h (good7 hr hd01 hb01 hd02 hb02 hd03 hb03 hd10 hd12 hd13 hd23 hb23 hd30 hd32))
    (fun hd01 hb01 hd02 hd03 hd10 hd12 hb12 hd13 hb13 hd23 hb23 hd31 hd32 =>
      h (good8 hr hd01 hb01 hd02 hd03 hd10 hd12 hb12 hd13 hb13 hd23 hb23 hd31 hd32))
    (fun hd01 hb01 hd02 hb02 hd03 hd10 hd13 hb13 hd21 hd23 hd30 hd31 hd32 =>
      h (good9 hr hd01 hb01 hd02 hb02 hd03 hd10 hd13 hb13 hd21 hd23 hd30 hd31 hd32))
    (fun hd01 hb01 hd02 hb02 hd10 hd13 hb13 hd20 hd21 hd23 hd30 hd31 hd32 =>
      h (good10 hr hd01 hb01 hd02 hb02 hd10 hd13 hb13 hd20 hd21 hd23 hd30 hd31 hd32))
    (fun hd01 hb01 hd02 hb02 hd03 hb03 hd10 hd13 hb13 hd21 hd23 hd30 hd31 =>
      h (good11 hr hd01 hb01 hd02 hb02 hd03 hb03 hd10 hd13 hb13 hd21 hd23 hd30 hd31))
    (fun hb01 hd02 hb02 hd03 hb03 hd10 hd12 hb12 hd13 hb13 hd20 hd30 hd31 =>
      h (good12 hr hb01 hd02 hb02 hd03 hb03 hd10 hd12 hb12 hd13 hb13 hd20 hd30 hd31))
    (fun hb01 hd03 hb03 hd10 hd12 hb12 hb13 hd21 hd23 hb23 hd30 hd31 hd32 =>
      h (good13 hr hb01 hd03 hb03 hd10 hd12 hb12 hb13 hd21 hd23 hb23 hd30 hd31 hd32))
    (fun hb01 hd03 hb03 hd10 hd12 hb12 hd13 hb13 hd21 hb23 hd30 hd31 hd32 =>
      h (good14 hr hb01 hd03 hb03 hd10 hd12 hb12 hd13 hb13 hd21 hb23 hd30 hd31 hd32))
    (fun hb01 hd02 hb02 hd03 hb03 hd10 hd12 hb12 hd13 hb13 hd21 hd30 hd31 =>
      h (good15 hr hb01 hd02 hb02 hd03 hb03 hd10 hd12 hb12 hd13 hb13 hd21 hd30 hd31))
    (fun hd01 hb01 hd02 hd03 hb03 hd10 hd12 hb12 hd13 hd20 hd23 hd30 hd31 hd32 =>
      h (good16 hr hd01 hb01 hd02 hd03 hb03 hd10 hd12 hb12 hd13 hd20 hd23 hd30 hd31 hd32))
    (fun hd01 hb01 hd02 hd03 hb03 hd10 hd12 hb12 hd13 hb13 hd20 hd23 hd30 hd31 =>
      h (good17 hr hd01 hb01 hd02 hd03 hb03 hd10 hd12 hb12 hd13 hb13 hd20 hd23 hd30 hd31))
    (fun hb01 hd02 hb02 hd03 hb03 hd10 hd12 hd13 hb13 hd20 hb23 hd30 hd31 hd32 =>
      h (good18 hr hb01 hd02 hb02 hd03 hb03 hd10 hd12 hd13 hb13 hd20 hb23 hd30 hd31 hd32))
    (fun hb01 hd02 hd03 hb03 hd10 hd12 hb12 hd13 hb13 hd23 hb23 hd30 hd31 hd32 =>
      h (good19 hr hb01 hd02 hd03 hb03 hd10 hd12 hb12 hd13 hb13 hd23 hb23 hd30 hd31 hd32))
    (fun hb01 hd02 hb02 hd03 hb03 hd10 hd12 hd13 hb13 hd23 hb23 hd30 hd31 hd32 =>
      h (good20 hr hb01 hd02 hb02 hd03 hb03 hd10 hd12 hd13 hb13 hd23 hb23 hd30 hd31 hd32))
    (fun hd01 hb01 hd02 hb02 hb03 hd10 hd12 hb12 hd13 hb13 hd20 hd23 hb23 hd30 hd31 =>
      h (good21 hr hd01 hb01 hd02 hb02 hb03 hd10 hd12 hb12 hd13 hb13 hd20 hd23 hb23 hd30 hd31))
    (fun hd01 hb01 hb02 hd03 hb03 hd10 hd12 hb12 hd13 hb13 hd20 hd21 hb23 hd30 hd32 =>
      h (good22 hr hd01 hb01 hb02 hd03 hb03 hd10 hd12 hb12 hd13 hb13 hd20 hd21 hb23 hd30 hd32))
    (fun hb01 hd02 hb02 hd03 hb03 hd10 hd12 hb12 hb13 hd20 hd21 hd23 hb23 hd30 hd31 =>
      h (good23 hr hb01 hd02 hb02 hd03 hb03 hd10 hd12 hb12 hb13 hd20 hd21 hd23 hb23 hd30 hd31))

end


end IdTheory.Discovered.Shape65

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape65.F IdTheory.Discovered.Shape65.C :=
  IdTheory.Discovered.Shape65.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape65.F IdTheory.Discovered.Shape65.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape65.necessary

#print axioms IdTheory.Discovered.Shape65.necessary
