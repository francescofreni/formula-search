import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape26

open IdTheory Finset

/-- The shape: ((sum_{a, b} P(a) P(b) P(t | a, b) P(y | a, b, t))) / ((sum_{a, b, y} P(a) P(b) P(t | a, b) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.div (.sum {2, 3} (.mul (.prob 2 ∅) (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2, 3}))))) (.sum {1, 2, 3} (.mul (.prob 2 ∅) (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ (({A} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {A, B} | {T} in G) ∨ ({A} ⊥ {T, Y} | {B} in G) ∨ ({B} ⊥ {T, Y} | {A} in G))) ∨ (({T} ⊥ {A} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {A} in G[under T]) ∧ ({T} ⊥ {A} | {B} in G) ∧ ({Y} ⊥ {B} | {T, A} in G)) ∨ (({T} ⊥ {B} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({T} ⊥ {B} | {A} in G) ∧ ({Y} ⊥ {A} | {T, B} in G)) ∨ (({B} ⊥ {Y} | {T} in G[bar T,B]) ∧ ({T} ⊥ {Y} | {B} in G[bar B; under T]) ∧ ({B} ⊥ {A} | {} in G[bar B]) ∧ ({B} ⊥ {T, Y} | {A} in G[under B])) ∨ (({A} ⊥ {Y} | {T} in G[bar T,A]) ∧ ({T} ⊥ {Y} | {A} in G[bar A; under T]) ∧ ({A} ⊥ {B} | {} in G[bar A]) ∧ ({A} ⊥ {T, Y} | {B} in G[under A]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [2] [3] []) (.or (.dsep ⟨[], []⟩ [1] [2, 3] [0]) (.or (.dsep ⟨[], []⟩ [2] [0, 1] [3]) (.dsep ⟨[], []⟩ [3] [0, 1] [2]))))) (.or (.and (.dsep ⟨[0], []⟩ [0] [2] []) (.and (.dsep ⟨[], [0]⟩ [0] [1] [2]) (.and (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [3] [0, 2])))) (.or (.and (.dsep ⟨[0], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.and (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [2] [0, 3])))) (.or (.and (.dsep ⟨[0, 3], []⟩ [3] [1] [0]) (.and (.dsep ⟨[3], [0]⟩ [0] [1] [3]) (.and (.dsep ⟨[3], []⟩ [3] [2] []) (.dsep ⟨[], [3]⟩ [3] [0, 1] [2])))) (.and (.dsep ⟨[0, 2], []⟩ [2] [1] [0]) (.and (.dsep ⟨[2], [0]⟩ [0] [1] [2]) (.and (.dsep ⟨[2], []⟩ [2] [3] []) (.dsep ⟨[], [2]⟩ [2] [0, 1] [3]))))))))
/-!
The role indices in this proof are T = 0, Y = 1, A = 2 and B = 3.
A wire is a nonempty directed path whose internal vertices are outside
the roles. D records a wire between roles. H records a common non-role
source with wires to both roles.

* idRaw extends the identity forced by validity to models with deterministic
  relays. After the chain rule and cross multiplication the only division
  left in the summand is by the marginal on A and B.
* forbid constructs a contradiction from selected wires and a rational
  inequality. The assignment spaces at non-role vertices carry six bits,
  so different signals can travel through the same vertex.
* safe proves a separation by partitioning the relevant roles and lifting
  the two sides to the DAG. The last theorem splits on path hypotheses,
  using the inequalities to exclude paths and the cuts to establish C.
-/

noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

abbrev R := Fin 4
abbrev B := Fin 2
abbrev Bits := R → B

variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}
def Named (r : R → Fin n) (i : Fin n) := ∃ a, r a = i

inductive Wire (G : Graph (Fin n)) (r : R → Fin n) (s : Fin n) : Fin n → Prop
  | edge {i} : s ∈ G i → Wire G r s i
  | step {j i} : Wire G r s j → ¬ Named r j → j ∈ G i → Wire G r s i

def D (G : Graph (Fin n)) (r : R → Fin n) (a b : R) := Wire G r (r a) (r b)
def H (G : Graph (Fin n)) (r : R → Fin n) (a b : R) :=
  ∃ i, ¬ Named r i ∧ Wire G r i (r a) ∧ Wire G r i (r b)

theorem ranked {k : Fin n → ℕ} (hk : ∀ i, ∀ j ∈ G i, k j < k i)
    {s i} (h : Wire G r s i) : k s < k i := by
  induction h with
  | edge e => exact hk _ _ e
  | step _ _ e ih => exact lt_trans ih (hk _ _ e)

-- Right continuity at zero, used to pass to deterministic relays.
def RC (f : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, 0 < t → t < d → |f t - f 0| < ε

namespace RC
variable {f g : ℝ → ℝ}

theorem const (c : ℝ) : RC (fun _ => c) :=
  fun _ he => ⟨1, one_pos, fun _ _ _ => by simpa⟩

theorem arg : RC (fun t => t) :=
  fun e he => ⟨e, he, fun t ht h => by simpa [abs_of_pos ht]⟩

theorem add (hf : RC f) (hg : RC g) : RC (fun t => f t + g t) := by
  intro e he
  obtain ⟨d, hd, h⟩ := hf (e/2) (half_pos he)
  obtain ⟨c, hc, k⟩ := hg (e/2) (half_pos he)
  refine ⟨min d c, lt_min hd hc, fun t ht hh => ?_⟩
  have u := abs_lt.mp (h t ht (lt_min_iff.mp hh).1)
  have v := abs_lt.mp (k t ht (lt_min_iff.mp hh).2)
  apply abs_lt.mpr
  constructor <;> linarith

theorem mul (hf : RC f) (hg : RC g) : RC (fun t => f t * g t) := by
  intro e he
  have p : 0 < |f 0| + 1 := by linarith [abs_nonneg (f 0)]
  have q : 0 < |g 0| + 1 := by linarith [abs_nonneg (g 0)]
  obtain ⟨d, hd, h⟩ := hf _ (lt_min one_pos (div_pos (half_pos he) q))
  obtain ⟨c, hc, k⟩ := hg _ (div_pos (half_pos he) p)
  refine ⟨min d c, lt_min hd hc, fun t ht hh => ?_⟩
  obtain ⟨u,v⟩ := lt_min_iff.mp (h t ht (lt_min_iff.mp hh).1)
  have w := k t ht (lt_min_iff.mp hh).2
  have m : |f t| ≤ |f 0| + 1 := by
    have := abs_add_le (f 0) (f t - f 0)
    rw [add_sub_cancel] at this
    linarith
  rw [show f t * g t - f 0 * g 0 = (f t - f 0) * g 0 + (g t - g 0) * f t by ring]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul, abs_mul]
  have i := mul_le_mul_of_nonneg_left m (abs_nonneg (g t - g 0))
  linarith [(lt_div_iff₀ q).mp v, (lt_div_iff₀ p).mp w, abs_nonneg (f t - f 0)]

theorem inv (hf : RC f) (p : 0 < f 0) : RC (fun t => (f t)⁻¹) := by
  intro e he
  obtain ⟨d,hd,h⟩ := hf _ (lt_min (half_pos p) (mul_pos he (mul_pos p (half_pos p))))
  refine ⟨d,hd,fun t ht hh => ?_⟩
  obtain ⟨u,v⟩ := lt_min_iff.mp (h t ht hh)
  have m : f 0 / 2 < f t := by linarith [(abs_lt.mp u).1]
  have a := lt_trans (half_pos p) m
  dsimp only
  rw [← one_div, ← one_div (f 0), div_sub_div _ _ a.ne' p.ne', one_mul, mul_one,
    abs_div, abs_sub_comm, abs_of_pos (mul_pos a p), div_lt_iff₀ (mul_pos a p)]
  exact lt_trans v (mul_lt_mul_of_pos_left (by rw [mul_comm]; exact mul_lt_mul_of_pos_right m p) he)

theorem div (hf : RC f) (hg : RC g) (p : 0 < g 0) : RC (fun t => f t / g t) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv p)

theorem sum {α : Type} (s : Finset α) {a : ℝ → α → ℝ}
    (h : ∀ i, RC (fun t => a t i)) : RC (fun t => ∑ i ∈ s, a t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih => simp only [sum_insert hi]; exact (h i).add ih

theorem prod {α : Type} (s : Finset α) {a : ℝ → α → ℝ}
    (h : ∀ i, RC (fun t => a t i)) : RC (fun t => ∏ i ∈ s, a t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | @insert i s hi ih => simp only [prod_insert hi]; exact (h i).mul ih

theorem eq (hf : RC f) (hg : RC g) (h : ∀ t, 0 < t → t < 1 → f t = g t) :
    f 0 = g 0 := by
  by_contra ne
  have hp := half_pos (abs_pos.mpr (sub_ne_zero.mpr ne))
  obtain ⟨d,hd,a⟩ := hf _ hp
  obtain ⟨c,hc,b⟩ := hg _ hp
  obtain ⟨t,ht,hh⟩ := exists_between (lt_min one_pos (lt_min hd hc))
  obtain ⟨t1,tc⟩ := lt_min_iff.mp hh
  have m := a t ht (lt_min_iff.mp tc).1
  rw [h t ht t1, abs_sub_comm] at m
  linarith [b t ht (lt_min_iff.mp tc).2, abs_sub_le (f 0) (g t) (g 0)]
end RC

section
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
abbrev Lab (V : Fin n → Type) := ∀ i, V i
structure Raw (G : Graph (Fin n)) (V : Fin n → Type) [∀ i, Fintype (V i)] where
  table : ∀ i, Lab V → V i → ℝ
  loc : ∀ i x z, (∀ j ∈ G i, x j = z j) → table i x = table i z
  nn : ∀ i x v, 0 ≤ table i x v
  norm : ∀ i x, ∑ v, table i x v = 1

def score (r : R → Fin n) (p : Lab V → ℝ) (x : Lab V) :=
  marg p {r 2} x * (marg p {r 3} x *
    (marg p {r 1,r 0,r 2,r 3} x / marg p {r 2,r 3} x))

def obs (K : Raw G V) (x : Lab V) := ∏ i, K.table i x (x i)
def act (K : Raw G V) (T : Fin n) (x z : Lab V) :=
  if z T = x T then ∏ i ∈ univ \ {T}, K.table i z (z i) else 0

def Identity26 (K : Raw G V) (r : R → Fin n) (x : Lab V) :=
  (∑ z ∈ off {r 2,r 3} x, score r (obs K) z) =
    marg (act K (r 0) x) {r 1} x *
      ∑ z ∈ off {r 1,r 2,r 3} x, score r (obs K) z

def rawOfModel (M : Model G V) : Raw G V :=
  ⟨M.cpt, M.local_, fun i x v => (M.pos i x v).le, M.norm⟩

theorem idPos (hg : Acyclic G)
    (hv : Formula.Valid G V (F.map r) (r 0) (r 1))
    (M : Model G V) (x : Lab V) : Identity26 (rawOfModel M) r x := by
  have pos : ∀ s z, 0 < marg M.joint s z := by
    intro s z
    rw [← M.doJoint_empty z]
    exact M.marg_doJoint_pos _ _ _
  have em : ∀ z, marg M.joint ∅ z = 1 := fun z => by
    rw [marg_empty, ← M.doJoint_empty z, M.sum_doJoint hg]
  have e : ∀ z, cond M.joint {r 2} ∅ z * (cond M.joint {r 3} ∅ z *
      (cond M.joint {r 0} {r 2,r 3} z * cond M.joint {r 1} {r 0,r 2,r 3} z)) =
      score r M.joint z := by
    intro z
    rw [cond_mul_cond _ _ _ _ _ (pos _ _).ne']
    simp [cond, em, score]
  have v := hv M x
  simp only [F, Formula.map, image_insert, image_singleton, image_empty, Formula.eval_div,
    Formula.eval_sum, Formula.eval_mul, Formula.eval_prob, e] at v
  have den : 0 < ∑ z ∈ off {r 1,r 2,r 3} x, score r M.joint z := by
    have sp : ∀ z, 0 < score r M.joint z := fun z =>
      mul_pos (pos _ _) (mul_pos (pos _ _) (div_pos (pos _ _) (pos _ _)))
    exact Finset.sum_pos' (fun z _ => (sp z).le) ⟨x,by simp [off], sp x⟩
  have ac : act (rawOfModel M) (r 0) x = M.doJoint {r 0} x := by
    funext z
    simp [act, rawOfModel, Model.doJoint]
  unfold Identity26
  rw [ac]
  exact (div_eq_iff den.ne').mp v

variable [∀ i, Nonempty (V i)]

def smear (K : Raw G V) (t : ℝ) (i : Fin n) (z : Lab V) (v : V i) :=
  (1 + (-1) * t) * K.table i z v + t * (Fintype.card (V i) : ℝ)⁻¹

def smooth (K : Raw G V) (t : ℝ) (ht : 0 < t) (h : t < 1) : Model G V where
  cpt := smear K t
  local_ i z w e := by funext v; unfold smear; rw [K.loc i z w e]
  pos i z v := by
    have hc : 0 < (Fintype.card (V i) : ℝ) := by exact_mod_cast Fintype.card_pos
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (K.nn i z v))
      (mul_pos ht (inv_pos.mpr hc))
  norm i z := by
    have hc : 0 < (Fintype.card (V i) : ℝ) := by exact_mod_cast Fintype.card_pos
    simp only [smear, sum_add_distrib, ← mul_sum, K.norm, sum_const, card_univ, nsmul_eq_mul]
    rw [mul_inv_cancel₀ hc.ne']
    ring

theorem idRaw (hg : Acyclic G)
    (hv : Formula.Valid G V (F.map r) (r 0) (r 1))
    (K : Raw G V) (x : Lab V)
    (hp : ∀ z, 0 < marg (obs K) {r 2,r 3} z) : Identity26 K r x := by
  let p := fun t (z : Lab V) => ∏ i, smear K t i z (z i)
  let q := fun t (z : Lab V) => if z (r 0) = x (r 0) then
    ∏ i ∈ univ \ {r 0}, smear K t i z (z i) else 0
  have p0 : p 0 = obs K := by funext z; simp [p, smear, obs]
  have q0 : q 0 = act K (r 0) x := by funext z; simp [q, smear, act]
  have rc : ∀ i z, RC (fun t => smear K t i z (z i)) := fun i z =>
    (((RC.const 1).add ((RC.const (-1)).mul RC.arg)).mul (RC.const _)).add
      (RC.arg.mul (RC.const _))
  have mp : ∀ s z, RC (fun t => marg (p t) s z) := by
    intro s z
    unfold marg p
    apply RC.sum
    intro w
    apply RC.prod
    exact fun i => rc i w
  have mq : RC (fun t => marg (q t) {r 1} x) := by
    unfold marg q
    apply RC.sum
    intro w
    split_ifs
    · apply RC.prod
      exact fun i => rc i w
    · exact RC.const _
  have rs : ∀ s : Finset (Fin n), RC (fun t => ∑ z ∈ off s x, score r (p t) z) := by
    intro s
    apply RC.sum
    intro z
    exact (mp _ _).mul ((mp _ _).mul ((mp _ _).div (mp _ _) (by rw [p0]; exact hp z)))
  unfold Identity26
  rw [← p0, ← q0]
  exact RC.eq (rs _) (mq.mul (rs _)) fun t ht h => idPos hg hv (smooth K t ht h) x

end

-- A binary mechanism with two independent latent inputs.
structure Pattern where
  dr : List (R × R)
  left : List R
  right : List R

-- dr lists directed inputs. left and right list the recipients of each
-- latent bit. Count the inputs equal to one and assign the role value one
-- probability (floor (7 / (count + 1)) + 1) / 16.
def countIn (p : Pattern) (i : R) (w : Bits) (u v : B) : ℕ :=
  (p.dr.map (fun e => if e.2 = i then (w e.1).val else 0)).sum +
    (if i ∈ p.left then u.val else 0) + (if i ∈ p.right then v.val else 0)

def tab (p : Pattern) (i : R) (w : Bits) (u v b : B) : ℕ :=
  let a := 7 / (countIn p i w u v + 1) + 1
  if b = 0 then 16 - a else a

theorem tab_pos (p : Pattern) (i : R) (w : Bits) (u v b : B) : 0 < tab p i w u v b := by
  have := Nat.div_le_self 7 (countIn p i w u v + 1)
  unfold tab
  dsimp
  split
  · exact Nat.sub_pos_of_lt (Nat.lt_succ_of_le (Nat.le_trans (Nat.succ_le_succ this) (by decide)))
  · exact Nat.succ_pos _

theorem tab_sum (p : Pattern) (i : R) (w : Bits) (u v : B) :
    ∑ b, (tab p i w u v b : ℝ) / 16 = 1 := by
  have := Nat.div_le_self 7 (countIn p i w u v + 1)
  rw [Fin.sum_univ_two, ← add_div, ← Nat.cast_add,
    show tab p i w u v 0 + tab p i w u v 1 = 16 from by simp [tab]; omega]
  norm_num

structure Fits (G : Graph (Fin n)) (r : R → Fin n) (p : Pattern) (l m : Fin n) : Prop where
  dr : ∀ e ∈ p.dr, D G r e.1 e.2
  left : ∀ i ∈ p.left, ¬ Named r l ∧ Wire G r l (r i)
  right : ∀ i ∈ p.right, ¬ Named r m ∧ Wire G r m (r i)

open Classical in
def sizeAt (r : R → Fin n) (i : Fin n) :=
  if Named r i then 2 else Fintype.card ((R ⊕ Bool) → B)
abbrev Val (r : R → Fin n) (i : Fin n) := Fin (sizeAt r i)
abbrev World (r : R → Fin n) := Lab (Val r)
abbrev Tag := R ⊕ Bool
abbrev Pack := Tag → B

instance nonemptyVal (r : R → Fin n) (i : Fin n) : Nonempty (Val r i) := by
  unfold Val sizeAt
  split
  · infer_instance
  · exact Fin.pos_iff_nonempty.mp Fintype.card_pos

def bitEq {i} (h : Named r i) : B ≃ Val r i :=
  finCongr (by simp [sizeAt, h])
def packEq {i} (h : ¬ Named r i) : Pack ≃ Val r i :=
  Fintype.equivFinOfCardEq (by simp [sizeAt, h, Pack, Tag])

theorem namedAt (r : R → Fin n) (a : R) : Named r (r a) := ⟨a,rfl⟩
def view (z : World r) (a : R) := (bitEq (namedAt r a)).symm (z (r a))

theorem wire_end {s i} (h : Wire G r s i) :
    ∃ j, j ∈ G i ∧ (j = s ∨ (¬ Named r j ∧ Wire G r s j)) := by
  cases h with
  | edge e => exact ⟨_,e,.inl rfl⟩
  | step w a e => exact ⟨_,e,.inr ⟨a,w⟩⟩

def site (r : R → Fin n) (l m : Fin n) : Tag → Fin n
  | .inl a => r a
  | .inr false => l
  | .inr true => m

def seed (u v : B) : Tag → B
  | .inl _ => 0
  | .inr false => u
  | .inr true => v

open Classical in
def msg (r : R → Fin n) (l m : Fin n) (w : Bits) (u v : B) : Tag → B
  | .inl a => w a
  | .inr b => if Named r (site r l m (.inr b)) then 0 else seed u v (.inr b)

open Classical in
def readAt (z : World r) (j : Fin n) (q : Tag) : B :=
  if h : Named r j then
    match q with
    | .inl _ => (bitEq h).symm (z j)
    | .inr _ => 0
  else (packEq h).symm (z j) q

-- A receiving node reads one parent for each available signal. The last
-- edge of a wire supplies such a parent. fill gives the unique extension
-- of the role assignment with nonzero relay weight for fixed seeds.
open Classical in
def listen (G : Graph (Fin n)) (l m i : Fin n) (z : World r) (q : Tag) : B :=
  if h : Wire G r (site r l m q) i then readAt z (wire_end h).choose q else 0

open Classical in
def relay (G : Graph (Fin n)) (l m i : Fin n) (z : World r) (u v : B) : Pack :=
  fun q => if site r l m q = i then seed u v q else listen G l m i z q

open Classical in
def fill (G : Graph (Fin n)) (r : R → Fin n) (l m : Fin n) (w : Bits) (u v : B) :
    World r := fun i =>
  if h : Named r i then bitEq h (w h.choose)
  else packEq h (fun q => if site r l m q = i ∨ Wire G r (site r l m q) i then
    msg r l m w u v q else 0)

variable {l m : Fin n} {p : Pattern}

theorem fill_role (hr : Function.Injective r) (w : Bits) (u v : B) (a : R) :
    fill G r l m w u v (r a) = bitEq (namedAt r a) (w a) := by
  unfold fill
  rw [dite_eq_left (namedAt r a), hr (namedAt r a).choose_spec]

theorem view_fill (hr : Function.Injective r) (w : Bits) (u v : B) :
    view (fill G r l m w u v) = w := by
  funext a
  simp [view, fill_role hr]

theorem listen_fill (hr : Function.Injective r) (w : Bits) (u v : B)
    (i : Fin n) (q : Tag) (h : Wire G r (site r l m q) i) :
    listen G l m i (fill G r l m w u v) q = msg r l m w u v q := by
  classical
  unfold listen
  rw [dite_eq_left h]
  let j := (wire_end h).choose
  change readAt _ j _ = _
  have hj : j = site r l m q ∨ (¬ Named r j ∧ Wire G r (site r l m q) j) :=
    (wire_end h).choose_spec.2
  by_cases a : Named r j
  · have b := hj.resolve_right (fun z => z.1 a)
    rw [b] at a ⊢
    cases q with
    | inl k => simp [site, readAt, namedAt r k, fill_role hr, msg]; exact (bitEq (namedAt r k)).symm_apply_apply _
    | inr k => simp only [readAt, dite_eq_left a, msg, ite_eq_left a]
  · have b : site r l m q = j ∨ Wire G r (site r l m q) j :=
      hj.imp Eq.symm And.right
    simp [readAt, a, fill, b]

theorem relay_fill (hr : Function.Injective r) (w : Bits) (u v : B) {i : Fin n}
    (hi : ¬ Named r i) :
    packEq hi (relay G l m i (fill G r l m w u v) u v) = fill G r l m w u v i := by
  classical
  conv => rhs; unfold fill; rw [dite_eq_right hi]
  apply congrArg (packEq hi)
  funext q
  unfold relay
  by_cases a : site r l m q = i
  · rw [ite_eq_left a, ite_eq_left (Or.inl a)]
    cases q with
    | inl k => exact (hi ⟨k,a⟩).elim
    | inr b => simp only [msg, a, ite_eq_right hi]
  · rw [ite_eq_right a]
    by_cases b : Wire G r (site r l m q) i
    · rw [ite_eq_left (Or.inr b), listen_fill hr _ _ _ _ _ b]
    · simp [listen, a, b]

theorem listen_eq {i : Fin n} {z z' : World r} (e : ∀ j ∈ G i, z j = z' j) :
    listen G l m i z = listen G l m i z' := by
  classical
  funext q
  unfold listen
  split
  next h => unfold readAt; simp only [e _ (wire_end h).choose_spec.1]
  next => rfl

open Classical in
def node (G : Graph (Fin n)) (p : Pattern) (l m : Fin n) (u v : B)
    (i : Fin n) (z : World r) (b : Val r i) : ℝ :=
  if h : Named r i then
    let L := listen G l m i z
    (tab p h.choose (fun a => L (.inl a)) (L (.inr false)) (L (.inr true))
      ((bitEq h).symm b) : ℝ) / 16
  else if packEq h (relay G l m i z u v) = b then 1 else 0

theorem node_loc (p : Pattern) (l m : Fin n) (u v : B)
    {i : Fin n} {z z' : World r} (e : ∀ j ∈ G i, z j = z' j) :
    node G p l m u v i z = node G p l m u v i z' := by
  funext b
  unfold node relay
  simp only [listen_eq (l := l) (m := m) e]

def avg (f : B → ℝ) : ℝ := (∑ b, f b) / 2

theorem avg_const (x : ℝ) : avg (fun _ => x) = x := by rw [avg, Fin.sum_univ_two]; ring

def network (G : Graph (Fin n)) (r : R → Fin n) (p : Pattern) (l m : Fin n) :
    Raw G (Val r) where
  table i z b := avg fun u => avg fun v => node G p l m u v i z b
  loc i z z' e := by funext b; simp only [node_loc _ _ _ _ _ e]
  nn i z b := by
    unfold avg
    refine div_nonneg (sum_nonneg fun u _ => div_nonneg (sum_nonneg fun v _ => ?_)
      (by norm_num)) (by norm_num)
    unfold node
    split_ifs
    · exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
    · exact zero_le_one
    · exact le_rfl
  norm i z := by
    have k : ∀ u v, ∑ b, node G p l m u v i z b = 1 := by
      intro u v
      by_cases h : Named r i
      · simp only [node, dite_eq_left h]
        rw [← Equiv.sum_comp (bitEq h)]
        simp only [Equiv.symm_apply_apply, tab_sum]
      · simp [node, h]
    unfold avg
    rw [← sum_div, sum_comm]
    simp_rw [← sum_div, sum_comm (s := (univ : Finset (Val r i))) (t := (univ : Finset B)), k]
    norm_num [Fin.sum_univ_two]

-- Each seed affects a local table only at its source. Pull its average
-- through the product, once per seed, even if the two sources coincide.
theorem prod_avg {s : Finset (Fin n)} (c : Fin n) (f : Fin n → B → ℝ)
    (h : ∀ i, i ≠ c → ∀ b, f i b = f i 0) :
    ∏ i ∈ s, avg (f i) = avg (fun b => ∏ i ∈ s, f i b) := by
  have a : ∀ i, i ≠ c → avg (f i) = f i 0 := by
    intro i hi
    rw [show f i = fun _ => f i 0 from funext (h i hi), avg_const]
  have e : ∀ t : Finset (Fin n), c ∉ t → ∀ b,
      ∏ i ∈ t, f i b = ∏ i ∈ t, avg (f i) := by
    intro t ht b
    exact prod_congr rfl fun i hi => (h i (ne_of_mem_of_not_mem hi ht) b).trans
      (a i (ne_of_mem_of_not_mem hi ht)).symm
  by_cases hc : c ∈ s
  · conv => lhs; rw [← prod_erase_mul _ _ hc]
    have e' : ∀ b, ∏ i ∈ s, f i b = (∏ i ∈ s.erase c, avg (f i)) * f c b := by
      intro b
      rw [← prod_erase_mul _ _ hc, e _ (notMem_erase _ _)]
    simp only [e', avg, ← mul_sum, mul_div_assoc]
  · simp only [e s hc, avg_const]

theorem prod_net (s : Finset (Fin n)) (z : World r) :
    ∏ i ∈ s, (network G r p l m).table i z (z i) =
    avg (fun u => avg fun v => ∏ i ∈ s, node G p l m u v i z (z i)) := by
  have key : ∀ i u v u' v', (i = l → u = u') → (i = m → v = v') →
      node G p l m u v i z = node G p l m u' v' i z := by
    intro i u v u' v' h k
    have a : relay G l m i z u v = relay G l m i z u' v' := by
      funext q
      unfold relay
      split
      next he =>
        rcases q with q | (_|_)
        · rfl
        · exact h he.symm
        · exact k he.symm
      next => rfl
    funext b
    simp only [node, a]
  change ∏ i ∈ s, avg (fun u => avg fun v => node G p l m u v i z (z i)) = _
  rw [prod_avg l _ (by
    intro i hi b
    simp only [key i b _ 0 _ (fun e => (hi e).elim) (fun _ => rfl)])]
  congr 1
  funext u
  exact prod_avg m (fun i v => node G p l m u v i z (z i))
    fun i hi b => congrFun (key i _ _ _ _ (fun _ => rfl) (fun e => (hi e).elim)) _

theorem node_role (hr : Function.Injective r) (hp : Fits G r p l m)
    (w : Bits) (u v : B) (i : R) :
    let z := fill G r l m w u v
    node G p l m u v (r i) z (z (r i)) = (tab p i w u v (w i) : ℝ) / 16 := by
  let z := fill G r l m w u v
  let L := listen G l m (r i) z
  have cnt : countIn p i (fun j => L (.inl j)) (L (.inr false)) (L (.inr true)) =
      countIn p i w u v := by
    unfold countIn
    refine congrArg₂ Nat.add (congrArg₂ Nat.add ?_ ?_) ?_
    · congr 1
      apply List.map_congr_left
      intro e he
      split
      next a =>
        have d := hp.dr e he
        unfold D at d
        rw [a] at d
        exact congrArg Fin.val (listen_fill (l := l) (m := m) hr w u v (r i) (.inl e.1) d)
      next => rfl
    · split
      next h =>
        obtain ⟨a,b⟩ := hp.left _ h
        have e := listen_fill (l := l) (m := m) hr w u v (r i) (.inr false) b
        simp [msg, site, a, seed] at e
        exact congrArg Fin.val e
      next => rfl
    · split
      next h =>
        obtain ⟨a,b⟩ := hp.right _ h
        have e := listen_fill (l := l) (m := m) hr w u v (r i) (.inr true) b
        simp [msg, site, a, seed] at e
        exact congrArg Fin.val e
      next => rfl
  dsimp only
  unfold node
  rw [dite_eq_left (namedAt r i), hr (namedAt r i).choose_spec, fill_role hr, Equiv.symm_apply_apply]
  change (tab p i (fun j => L (.inl j)) (L (.inr false)) (L (.inr true)) (w i) : ℝ) / 16 = _
  unfold tab
  rw [cnt]

def hiddenSet (r : R → Fin n) (s : Finset R) (t : Finset (Fin n)) :=
  (∀ i, ¬Named r i → i ∈ t) ∧ ∀ i, r i ∈ t ↔ i ∈ s

theorem prod_fill (hr : Function.Injective r) (hp : Fits G r p l m)
    {s t} (hs : hiddenSet r s t) (w : Bits) (u v : B) :
    let z := fill G r l m w u v
    ∏ i ∈ t, node G p l m u v i z (z i) =
      ∏ i ∈ s, (tab p i w u v (w i) : ℝ) / 16 := by
  dsimp only
  simp_rw [← node_role hr hp w u v]
  rw [← prod_image (f := fun i => node G p l m u v i (fill G r l m w u v)
    (fill G r l m w u v i)) hr.injOn]
  symm
  refine prod_subset (fun i hi => ?_) ?_
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact (hs.2 a).mpr ha
  · intro i hi h
    have hn : ¬ Named r i := by
      rintro ⟨a,rfl⟩
      exact h (mem_image.mpr ⟨_,(hs.2 a).mp hi,rfl⟩)
    rw [node, dite_eq_right hn, ite_eq_left (relay_fill hr _ _ _ hn)]

theorem support_net (hg : Acyclic G) (hr : Function.Injective r)
    {s t} (hs : hiddenSet r s t) (z : World r) (u v : B)
    (h : ∏ i ∈ t, node G p l m u v i z (z i) ≠ 0) :
    z = fill G r l m (view z) u v := by
  obtain ⟨k,hk⟩ := hg
  let w := fill G r l m (view z) u v
  have a : ∀ d i, k i < d → z i = w i := by
    intro d
    induction d with
    | zero => intros; omega
    | succ d ih =>
      intro i hi
      by_cases hn : Named r i
      · obtain ⟨a,rfl⟩ := hn
        simp [w,fill_role hr,view]
      have eq := node_loc p l m u v (i := i) (z := z) (z' := w)
        (fun j hj => ih j (lt_of_lt_of_le (hk i j hj) (Nat.le_of_lt_succ hi)))
      have nz := (prod_ne_zero_iff.mp h) i (hs.1 i hn)
      rw [eq, node, dite_eq_right hn, show packEq hn (relay G l m i w u v) = w i from
        relay_fill hr _ _ _ hn] at nz
      by_contra he
      exact nz (ite_eq_right (Ne.symm he))
  exact funext fun i => a _ i (Nat.lt_succ_self _)

def full (r : R → Fin n) : Finset (Fin n) := {r 1,r 0,r 2,r 3}

def mass (p : Pattern) (s : Finset R) (w : Bits) : ℝ :=
  avg fun u => avg fun v => ∏ i ∈ s, (tab p i w u v (w i) : ℝ) / 16

theorem sum_avg {α : Type} (s : Finset α) (f : α → B → ℝ) :
    ∑ i ∈ s, avg (f i) = avg fun u => ∑ i ∈ s, f i u := by
  simp only [avg, ← sum_div]
  rw [sum_comm]

theorem full_net (hg : Acyclic G) (hr : Function.Injective r) (hp : Fits G r p l m)
    {s t} (hs : hiddenSet r s t) (z : World r) :
    marg (fun x => ∏ i ∈ t, (network G r p l m).table i x (x i)) (full r) z =
      mass p s (view z) := by
  have eq : ∀ x : World r, (∀ j ∈ full r, x j = z j) → view x = view z := by
    intro x hx
    funext a
    have ha : r a ∈ full r := by
      have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := (by decide : ∀ b : R, b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) a
      rcases this with rfl|rfl|rfl|rfl <;> simp [full]
    unfold view
    rw [hx _ ha]
  unfold marg mass
  simp only [prod_net, sum_avg]
  congr 1
  funext u
  congr 1
  funext v
  rw [sum_eq_single_of_mem (fill G r l m (view z) u v) (by
    simp only [mem_filter, mem_univ, true_and]
    intro i hi
    simp only [full, mem_insert, mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> simp [fill_role hr,view])]
  · exact prod_fill hr hp hs _ _ _
  · intro x hx hne
    by_contra nz
    simp only [mem_filter, mem_univ, true_and] at hx
    exact hne ((support_net hg hr hs x u v nz).trans (by rw [eq x hx]))

def bits (t y a b : B) : Bits := fun i =>
  if i = 0 then t else if i = 1 then y else if i = 2 then a else b

def both {α : Type} [Add α] (f : B → α) := f 0 + f 1

-- Sum the four seed assignments using integer weights. The denominators
-- are 4 * 16^4 for observation and 4 * 16^3 after fixing T.
def numer (p : Pattern) (w : Bits) (inter : Bool) : ℕ :=
  both fun u => both fun v =>
    let k := fun i => tab p i w u v (w i)
    (if inter then 1 else k 0) * k 1 * k 2 * k 3

def prob4 (p : Pattern) (t y a b : B) : ℚ :=
  (numer p (bits t y a b) false : ℚ) / 262144

def abProb (p : Pattern) (a b : B) : ℚ :=
  both fun t => both fun y => prob4 p t y a b

def sc (p : Pattern) (y a b : B) : ℚ :=
  both (abProb p a) * (both (fun x => abProb p x b) * (prob4 p 0 y a b / abProb p a b))

def rhsQ (p : Pattern) : ℚ :=
  both fun b => both fun a => (numer p (bits 0 1 a b) true : ℚ) / 16384

def gap (p : Pattern) : Prop :=
  (both fun b => both fun a => sc p 1 a b) ≠
    rhsQ p * (both fun b => both fun a => both fun y => sc p y a b)

instance (p : Pattern) : Decidable (gap p) := by unfold gap; infer_instance

theorem massEq (p : Pattern) (w : Bits) :
    mass p univ w = (numer p w false : ℝ) / 262144 ∧
    mass p {1,2,3} w = (numer p w true : ℝ) / 16384 := by
  have hu : (univ : Finset R) = {0,1,2,3} := by decide
  rw [hu]
  simp only [mass, avg, Fin.sum_univ_two, prod_insert (by decide : (0 : R) ∉ ({1,2,3} : Finset R)),
    prod_insert (by decide : (1 : R) ∉ ({2,3} : Finset R)),
    prod_insert (by decide : (2 : R) ∉ ({3} : Finset R)), prod_singleton, numer, both,
    Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  constructor <;> ring

def put (z : World r) (i : R) (b : B) : World r :=
  Function.update z (r i) (bitEq (namedAt r i) b)

theorem view_put (hr : Function.Injective r) (z : World r) (i : R) (b : B) (j : R) :
    view (put z i b) j = if j = i then b else view z j := by
  by_cases h : j = i
  · subst j; simp [view, put]
  · simp [view, put, h, hr.ne h]

theorem sumBit (f : World r → ℝ) {i : R} {s : Finset (Fin n)} (hi : r i ∉ s)
    (z : World r) :
    marg f s z = ∑ b : B, marg f (insert (r i) s) (put z i b) := by
  unfold put
  rw [Equiv.sum_comp (bitEq (namedAt r i)) (fun b => marg f (insert (r i) s) (Function.update z (r i) b))]
  exact (sum_marg_insert f hi z).symm

theorem offBit (f : World r → ℝ) {i : R} {s : Finset (Fin n)} (hi : r i ∉ s)
    (z : World r) :
    ∑ w ∈ off (insert (r i) s) z, f w =
      ∑ w ∈ off s z, ∑ b : B, f (put w i b) := by
  rw [sum_off_insert hi]
  apply sum_congr rfl
  intro w _
  unfold put
  rw [Equiv.sum_comp (bitEq (namedAt r i)) (fun b => f (Function.update w (r i) b))]

theorem asBits (w : Bits) : bits (w 0) (w 1) (w 2) (w 3) = w := by
  funext i
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
  rcases this with rfl|rfl|rfl|rfl <;> simp [bits]

theorem obs4 (hg : Acyclic G) (hr : Function.Injective r) (hp : Fits G r p l m) (z : World r) :
    marg (obs (network G r p l m)) (full r) z =
      (prob4 p (view z 0) (view z 1) (view z 2) (view z 3) : ℝ) := by
  unfold obs
  rw [full_net hg hr hp (s := univ) (by simp [hiddenSet]), (massEq _ _).1]
  simp [prob4, asBits]

theorem obsAB (hg : Acyclic G) (hr : Function.Injective r) (hp : Fits G r p l m) (z : World r) :
    marg (obs (network G r p l m)) {r 2,r 3} z = (abProb p (view z 2) (view z 3) : ℝ) := by
  rw [sumBit _ (i := 0) (by simp [hr.eq_iff])]
  have e : ∀ t : B, marg (obs (network G r p l m)) {r 0,r 2,r 3} (put z 0 t) =
      ∑ y : B, marg (obs (network G r p l m)) (full r) (put (put z 0 t) 1 y) :=
    fun _ => sumBit _ (i := 1) (by simp [hr.eq_iff]) _
  simp [e, obs4 hg hr hp, view_put hr, abProb, both, Fin.sum_univ_two]

theorem obsABpos (hg : Acyclic G) (hr : Function.Injective r) (hp : Fits G r p l m) (z : World r) :
    0 < marg (obs (network G r p l m)) {r 2,r 3} z := by
  rw [obsAB hg hr hp]
  have pos : ∀ t y a b, 0 < prob4 p t y a b := by
    intro t y a b
    have h : 0 < numer p (bits t y a b) false := by
      simp only [numer, both, Bool.false_eq_true, ↓reduceIte]
      repeat' first | apply add_pos | apply Nat.mul_pos | apply tab_pos
    exact div_pos (by exact_mod_cast h) (by norm_num)
  unfold abProb both
  exact_mod_cast add_pos (add_pos (pos _ _ _ _) (pos _ _ _ _)) (add_pos (pos _ _ _ _) (pos _ _ _ _))

theorem scoreEq (hg : Acyclic G) (hr : Function.Injective r) (hp : Fits G r p l m)
    (z : World r) (hz : view z 0 = 0) :
    score r (obs (network G r p l m)) z = (sc p (view z 1) (view z 2) (view z 3) : ℝ) := by
  unfold score
  rw [sumBit _ (i := 3) (by simp [hr.eq_iff]), sumBit _ (i := 2) (s := {r 3})
    (by simp [hr.eq_iff]), show ({r 3,r 2} : Finset _) = {r 2,r 3} by ext; simp [or_comm]]
  have e := obs4 hg hr hp z
  unfold full at e
  rw [e, hz]
  simp [obsAB hg hr hp, view_put hr, sc, both, Fin.sum_univ_two]

theorem effectEq (hg : Acyclic G) (hr : Function.Injective r) (hp : Fits G r p l m)
    (z : World r) (ht : view z 0 = 0) (hy : view z 1 = 1) :
    marg (act (network G r p l m) (r 0) z) {r 1} z = (rhsQ p : ℝ) := by
  let K := network G r p l m
  let f := fun w : World r => ∏ i ∈ univ \ {r 0}, K.table i w (w i)
  have he : marg (act K (r 0) z) {r 1} z = marg f {r 1,r 0} z := by
    simp only [marg, sum_filter, mem_singleton, mem_insert, forall_eq_or_imp, act, f]
    apply sum_congr rfl
    intro w _
    split_ifs <;> simp_all
  rw [he, sumBit _ (i := 3) (by simp [hr.eq_iff])]
  have hs : hiddenSet r {1,2,3} (univ \ {r 0}) := by
    refine ⟨fun i hi => mem_sdiff.mpr ⟨mem_univ _,fun e => hi ⟨0,(mem_singleton.mp e).symm⟩⟩,?_⟩
    intro i
    simp only [mem_sdiff,mem_univ,true_and,mem_singleton,hr.eq_iff,mem_insert]
    exact (by decide : ∀ j : R, j ≠ 0 ↔ j = 1 ∨ j = 2 ∨ j = 3) i
  have k : ∀ b, marg f {r 3,r 1,r 0} (put z 3 b) =
      ∑ a : B, (numer p (bits 0 1 a b) true : ℝ) / 16384 := by
    intro b
    rw [sumBit _ (i := 2) (by simp [hr.eq_iff]),
      show ({r 2,r 3,r 1,r 0} : Finset _) = full r by ext; simp [full]; tauto]
    refine sum_congr rfl fun a _ => ?_
    have e : view (put (put z 3 b) 2 a) = bits 0 1 a b := by
      rw [← asBits (view _)]
      simp [view_put hr,ht,hy]
    change marg (fun w => ∏ i ∈ univ \ {r 0}, (network G r p l m).table i w (w i)) _ _ = _
    rw [full_net hg hr hp hs, e, (massEq _ _).2]
  simp [k, rhsQ, both, Fin.sum_univ_two]

theorem forbid (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hp : Fits G r p l m) (bad : gap p) : False := by
  let z := fill G r l m (bits 0 1 0 0) 0 0
  have ht : view z 0 = 0 := by simp [z,view_fill hr,bits]
  have hy : view z 1 = 1 := by simp [z,view_fill hr,bits]
  have e := idRaw hg (hv (sizeAt r)) (network G r p l m) z (obsABpos hg hr hp)
  let f := score r (obs (network G r p l m))
  have k : ∀ b a, f (put (put z 3 b) 2 a) = (sc p 1 a b : ℝ) := by
    intro b a
    unfold f
    rw [scoreEq hg hr hp _ (by simp [view_put hr,ht])]
    simp [view_put hr,hy]
  have j : ∀ b a y, f (put (put (put z 3 b) 2 a) 1 y) = (sc p y a b : ℝ) := by
    intro b a y
    unfold f
    rw [scoreEq hg hr hp _ (by simp [view_put hr,ht])]
    simp [view_put hr]
  unfold Identity26 at e
  rw [effectEq hg hr hp z ht hy, offBit _ (i := 2) (by simp [hr.eq_iff]),
    offBit _ (i := 1) (by simp [hr.eq_iff]), offBit _ (i := 2) (by simp [hr.eq_iff]),
    show ({r 3} : Finset _) = insert (r 3) ∅ from rfl,
    offBit _ (i := 3) (by simp), offBit _ (i := 3) (by simp), off_empty,
    sum_singleton, sum_singleton] at e
  unfold f at k j
  simp only [k, j, Fin.sum_univ_two] at e
  apply bad
  unfold both
  exact_mod_cast e

-- Bound the ancestral closure and the two searches in the moral graph
-- by an invariant for each iteration.
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem iter_closed (f : Finset ι → Finset ι) (P : ι → Prop)
    (h : ∀ s, (∀ i ∈ s, P i) → ∀ i ∈ f s, P i)
    {s : Finset ι} (init : ∀ i ∈ s, P i) (k : ℕ) : ∀ i ∈ f^[k] s, P i := by
  induction k with
  | zero => exact init
  | succ k ih => rw [Function.iterate_succ_apply']; exact h _ ih

theorem sep_side {g : Graph ι} {x y z : Finset ι} (P Q : ι → Prop)
    (hx : ∀ i ∈ x, P i) (hy : ∀ i ∈ y, Q i)
    (hz : ∀ i ∈ z, P i ∨ Q i)
    (disj : ∀ i, P i → Q i → False)
    (cp : ∀ i, P i → ∀ j ∈ g i, j ∉ z → P j)
    (cq : ∀ i, Q i → ∀ j ∈ g i, j ∉ z → Q j) :
    DSepDir g x y z := by
  let A := ancestors g (x ∪ y ∪ z)
  have ha : ∀ i ∈ A, P i ∨ Q i := by
    apply iter_closed (addParents g) (fun i => P i ∨ Q i)
    · intro s hs j hj
      rcases mem_union.mp hj with h|h
      · exact hs j h
      obtain ⟨i,hi,hij⟩ := (mem_filter.mp h).2
      by_cases e : j ∈ z
      · exact hz _ e
      exact (hs _ hi).imp (fun a => cp _ a _ hij e) (fun a => cq _ a _ hij e)
    · intro i h
      rcases mem_union.mp h with h|h
      · exact (mem_union.mp h).imp (hx i) (hy i)
      · exact hz i h
  have h : ∀ i ∈ (addNeighbours g A z)^[Fintype.card ι] (x \ z), P i ∧ i ∉ z := by
    apply iter_closed _ (fun i => P i ∧ i ∉ z)
    · intro s hs j hj
      rcases mem_union.mp hj with h|h
      · exact hs j h
      obtain ⟨jz,i,hi,ia,ja,e⟩ := (mem_filter.mp h).2
      obtain ⟨pi,iz⟩ := hs i hi
      refine ⟨?_,jz⟩
      rcases e with e|e|⟨c,hc,ic,jc⟩
      · exact cp i pi j e jz
      · exact (ha j ja).resolve_right fun q => disj i pi (cq j q i e iz)
      · have pc := (ha c hc).resolve_right fun q => disj i pi (cq c q i ic iz)
        exact cp c pc j jc jz
    · intro i hi
      exact ⟨hx _ (mem_sdiff.mp hi).1, (mem_sdiff.mp hi).2⟩
  exact disjoint_left.mpr fun {i} hi hj => disj _ (h _ hi).1 (hy _ (mem_sdiff.mp hj).1)
end

theorem memRoles {s : List R} {i : Fin n} :
    i ∈ roleSet r s ↔ ∃ a ∈ s, r a = i := by simp [roleSet]

theorem roleMem (hr : Function.Injective r) {s : List R} {a : R} :
    r a ∈ roleSet r s ↔ a ∈ s := by simp [memRoles,hr.eq_iff]

-- Lift one side of the cut to its roles and their non-role predecessors.
-- Every parent outside Z of a node on this side must stay on the side.
def cone (G : Graph (Fin n)) (r : R → Fin n) (m : Mut 4) (L : List R) (i : Fin n) :=
  ∃ a ∈ L, r a = i ∨ (¬Named r i ∧ a ∉ m.bar ∧ Wire G r i (r a))

def incoming (G : Graph (Fin n)) (r : R → Fin n) (m : Mut 4) (Z L : List R) :=
  ∀ a ∈ L, a ∉ m.bar → ∀ b : R, b ∉ L → b ∉ Z → b ∉ m.under → ¬ D G r b a

theorem cone_closed {m : Mut 4} {Z L : List R} (hr : Function.Injective r)
    (h : incoming G r m Z L) (i : Fin n) (hi : cone G r m L i)
    (j : Fin n) (e : j ∈ m.graph G r i) (hj : j ∉ roleSet r Z) :
    cone G r m L j := by
  obtain ⟨a,ha,hi⟩ := hi
  unfold Mut.graph under bar at e
  obtain ⟨e,ju⟩ := mem_sdiff.mp e
  split at e
  next b => exact (notMem_empty _ e).elim
  next b =>
    have k : a ∉ m.bar ∧ Wire G r j (r a) := by
      rcases hi with rfl | ⟨ni,nb,w⟩
      · exact ⟨fun u => b ((roleMem hr).mpr u),.edge e⟩
      · refine ⟨nb,?_⟩
        clear b h ha
        generalize r a = t at w ⊢
        induction w with
        | edge g => exact .step (.edge e) ni g
        | step _ n' g ih => exact .step ih n' g
    by_cases nj : Named r j
    · obtain ⟨c,rfl⟩ := nj
      refine ⟨c,?_,.inl rfl⟩
      by_contra hc
      exact h a ha k.1 c hc (fun u => hj ((roleMem hr).mpr u))
        (fun u => ju ((roleMem hr).mpr u)) k.2
    · exact ⟨a,ha,.inr ⟨nj,k⟩⟩

def apart (G : Graph (Fin n)) (r : R → Fin n) (m : Mut 4) (L N : List R) :=
  ∀ a ∈ L, a ∉ m.bar → ∀ b ∈ N, b ∉ m.bar → ¬ H G r a b

theorem cut {m : Mut 4} {X Y Z : List R} (hr : Function.Injective r) (L N : List R)
    (hx : ∀ x ∈ X, x ∈ L) (hy : ∀ y ∈ Y, y ∈ N) (hz : ∀ z ∈ Z, z ∈ L ∨ z ∈ N)
    (hd : ∀ a ∈ L, a ∉ N)
    (hl : incoming G r m Z L) (hn : incoming G r m Z N)
    (hc : apart G r m L N) :
    DSep (m.graph G r) (roleSet r X) (roleSet r Y) (roleSet r Z) := by
  have x : ∀ i ∈ roleSet r X, cone G r m L i := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := memRoles.mp hi
    exact ⟨a,hx a ha,.inl rfl⟩
  have y : ∀ i ∈ roleSet r Y, cone G r m N i := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := memRoles.mp hi
    exact ⟨a,hy a ha,.inl rfl⟩
  have z : ∀ i ∈ roleSet r Z, cone G r m L i ∨ cone G r m N i := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := memRoles.mp hi
    exact (hz a ha).imp (fun k => ⟨a,k,.inl rfl⟩) (fun k => ⟨a,k,.inl rfl⟩)
  have disj : ∀ i, cone G r m L i → cone G r m N i → False := by
    rintro i ⟨a,ha,e⟩ ⟨b,hb,f⟩
    rcases e with e|⟨ni,ab,w⟩ <;> rcases f with f|⟨nj,bb,v⟩
    · exact hd b (hr (e.trans f.symm) ▸ ha) hb
    · exact nj ⟨a,e⟩
    · exact ni ⟨b,f⟩
    · exact hc a ha ab b hb bb ⟨i,ni,w,v⟩
  exact ⟨sep_side _ _ x y z disj (cone_closed hr hl) (cone_closed hr hn),
    sep_side _ _ y x (fun i h => (z i h).symm) (fun i a b => disj i b a)
      (cone_closed hr hn) (cone_closed hr hl)⟩

-- Sufficient conditions for a cut, expressed as missing paths and
-- missing common sources between the four terminals.
abbrev Pairs := List (R × R)
def Absent (G : Graph (Fin n)) (r : R → Fin n) (d h : Pairs) :=
  (∀ e ∈ d, ¬ D G r e.1 e.2) ∧ (∀ e ∈ h, ¬ H G r e.1 e.2)

def blockIn (d : Pairs) (m : Mut 4) (Z L : List R) : Prop :=
  ∀ a ∈ L, a ∉ m.bar → ∀ b : R, b ∉ L → b ∉ Z → b ∉ m.under → (b,a) ∈ d

instance (d : Pairs) (m : Mut 4) (Z L : List R) : Decidable (blockIn d m Z L) := by
  unfold blockIn
  infer_instance

def colors (d h : Pairs) (m : Mut 4) (X Y Z L N : List R) :=
  (∀ x ∈ X, x ∈ L) ∧ (∀ y ∈ Y, y ∈ N) ∧ (∀ z ∈ Z, z ∈ L ∨ z ∈ N) ∧
  (∀ a ∈ L, a ∉ N) ∧ blockIn d m Z L ∧ blockIn d m Z N ∧
  (∀ a ∈ L, a ∉ m.bar → ∀ b ∈ N, b ∉ m.bar → (a,b) ∈ h ∨ (b,a) ∈ h)

instance (d h : Pairs) (m : Mut 4) (X Y Z L N : List R) :
    Decidable (colors d h m X Y Z L N) := by
  unfold colors
  repeat' first | refine @instDecidableAnd _ _ ?_ ?_ | infer_instance

theorem safe {d h : Pairs} {m : Mut 4} {X Y Z : List R}
    (hr : Function.Injective r) (e : Absent G r d h) (L N : List R)
    (c : colors d h m X Y Z L N) :
    DSep (m.graph G r) (roleSet r X) (roleSet r Y) (roleSet r Z) := by
  obtain ⟨x,y,z,sep,left,right,across⟩ := c
  refine cut hr L N x y z sep (fun a ha u b hb v w => e.1 (b,a) (left a ha u b hb v w))
    (fun a ha u b hb v w => e.1 (b,a) (right a ha u b hb v w)) ?_
  intro a ha u b hb v k
  rcases across a ha u b hb v with f|f
  · exact e.2 _ f k
  · obtain ⟨i,hi,k1,k2⟩ := k
    exact e.2 _ f ⟨i,hi,k2,k1⟩

theorem consAll {α : Type} {P : α → Prop} {x : α} {l : List α}
    (a : P x) (b : ∀ y ∈ l, P y) : ∀ y ∈ x :: l, P y := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl|h
  · exact a
  · exact b y h

theorem nilAll {α : Type} {P : α → Prop} : ∀ y ∈ ([] : List α), P y := by simp

-- Each good lemma supplies one cut for every separation in a branch of C.
-- The finite checks concern the two lists of colors and the absent pairs.
-- In hypothesis names, hat refers to the path A to T and hasb refers to
-- a common source of A and B. The letter s marks a shared source.
theorem good0 (hr : Function.Injective r)
    (hay : ¬ D G r 2 1) (hby : ¬ D G r 3 1) (htsy : ¬ H G r 0 1) (hya : ¬ D G r 1 2)
    (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0) (hysa : ¬ H G r 1 2) (hysb : ¬ H G r 1 3)
    : C.Holds G r := by
  have miss : Absent G r [(2,1),(3,1),(1,2),(1,3),(1,0)] [(0,1),(1,2),(1,3)] :=
    ⟨(consAll hay (consAll hby (consAll hya (consAll hyb (consAll hyt nilAll))))),
     (consAll htsy (consAll hysa (consAll hysb nilAll)))⟩
  simp only [C, Crit.Holds]
  exact (Or.inl ⟨(safe hr miss [0,2,3] [1] (by decide +kernel)),
    (Or.inr (Or.inl (safe hr miss [1] [0,2,3] (by decide +kernel))))⟩)

theorem good1 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (hat : ¬ D G r 2 0) (hay : ¬ D G r 2 1) (hasb : ¬ H G r 2 3)
    (hba : ¬ D G r 3 2) (hbt : ¬ D G r 3 0) (htb : ¬ D G r 0 3) (htsb : ¬ H G r 0 3)
    (htsy : ¬ H G r 0 1) (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0)
    : C.Holds G r := by
  have miss : Absent G r [(2,3),(2,0),(2,1),(3,2),(3,0),(0,3),(1,2),(1,3),(1,0)] [(2,3),(0,3),(0,1)] :=
    ⟨(consAll hab (consAll hat (consAll hay (consAll hba (consAll hbt (consAll htb
       (consAll hya (consAll hyb (consAll hyt nilAll))))))))),
     (consAll hasb (consAll htsb (consAll htsy nilAll)))⟩
  simp only [C, Crit.Holds]
  exact (Or.inl ⟨(safe hr miss [0] [1,3] (by decide +kernel)),
    (Or.inl (safe hr miss [0,2] [3] (by decide +kernel)))⟩)

theorem good2 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (hat : ¬ D G r 2 0) (hay : ¬ D G r 2 1) (hasb : ¬ H G r 2 3)
    (hbt : ¬ D G r 3 0) (hby : ¬ D G r 3 1) (hta : ¬ D G r 0 2) (htsa : ¬ H G r 0 2)
    (htsy : ¬ H G r 0 1) (hya : ¬ D G r 1 2) (hyt : ¬ D G r 1 0) (hysa : ¬ H G r 1 2)
    : C.Holds G r := by
  have miss : Absent G r [(2,3),(2,0),(2,1),(3,0),(3,1),(0,2),(1,2),(1,0)] [(2,3),(0,2),(0,1),(1,2)] :=
    ⟨(consAll hab (consAll hat (consAll hay (consAll hbt (consAll hby (consAll hta
       (consAll hya (consAll hyt nilAll)))))))),
     (consAll hasb (consAll htsa (consAll htsy (consAll hysa nilAll))))⟩
  simp only [C, Crit.Holds]
  exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(safe hr miss [2] [0,1] (by decide +kernel)),
    ⟨(safe hr miss [0] [1,2] (by decide +kernel)),
    ⟨(safe hr miss [2] [0,1,3] (by decide +kernel)),
    (safe hr miss [2] [0,1,3] (by decide +kernel))⟩⟩⟩))))

theorem good3 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (hat : ¬ D G r 2 0) (hay : ¬ D G r 2 1) (hasb : ¬ H G r 2 3)
    (hbt : ¬ D G r 3 0) (hta : ¬ D G r 0 2) (htsa : ¬ H G r 0 2) (htsb : ¬ H G r 0 3)
    (htsy : ¬ H G r 0 1) (hya : ¬ D G r 1 2) (hyt : ¬ D G r 1 0) (hysa : ¬ H G r 1 2)
    : C.Holds G r := by
  have miss : Absent G r [(2,3),(2,0),(2,1),(3,0),(0,2),(1,2),(1,0)] [(2,3),(0,2),(0,3),(0,1),(1,2)] :=
    ⟨(consAll hab (consAll hat (consAll hay (consAll hbt (consAll hta (consAll hya
       (consAll hyt nilAll))))))),
     (consAll hasb (consAll htsa (consAll htsb (consAll htsy (consAll hysa nilAll)))))⟩
  simp only [C, Crit.Holds]
  exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(safe hr miss [2] [0,1,3] (by decide +kernel)),
    ⟨(safe hr miss [0] [1,2,3] (by decide +kernel)),
    ⟨(safe hr miss [2] [0,1,3] (by decide +kernel)),
    (safe hr miss [2] [0,1,3] (by decide +kernel))⟩⟩⟩))))

theorem good4 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (hat : ¬ D G r 2 0) (hasb : ¬ H G r 2 3) (hba : ¬ D G r 3 2)
    (hbt : ¬ D G r 3 0) (hby : ¬ D G r 3 1) (hta : ¬ D G r 0 2) (htsa : ¬ H G r 0 2)
    (htsy : ¬ H G r 0 1) (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0)
    : C.Holds G r := by
  have miss : Absent G r [(2,3),(2,0),(3,2),(3,0),(3,1),(0,2),(1,2),(1,3),(1,0)] [(2,3),(0,2),(0,1)] :=
    ⟨(consAll hab (consAll hat (consAll hba (consAll hbt (consAll hby (consAll hta
       (consAll hya (consAll hyb (consAll hyt nilAll))))))))),
     (consAll hasb (consAll htsa (consAll htsy nilAll)))⟩
  simp only [C, Crit.Holds]
  exact (Or.inl ⟨(safe hr miss [0] [1,2] (by decide +kernel)),
    (Or.inl (safe hr miss [2] [0,3] (by decide +kernel)))⟩)

theorem good5 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (hat : ¬ D G r 2 0) (hasb : ¬ H G r 2 3) (hba : ¬ D G r 3 2)
    (hbt : ¬ D G r 3 0) (hta : ¬ D G r 0 2) (htsa : ¬ H G r 0 2) (htsb : ¬ H G r 0 3)
    (htsy : ¬ H G r 0 1) (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0)
    : C.Holds G r := by
  have miss : Absent G r [(2,3),(2,0),(3,2),(3,0),(0,2),(1,2),(1,3),(1,0)] [(2,3),(0,2),(0,3),(0,1)] :=
    ⟨(consAll hab (consAll hat (consAll hba (consAll hbt (consAll hta (consAll hya
       (consAll hyb (consAll hyt nilAll)))))))),
     (consAll hasb (consAll htsa (consAll htsb (consAll htsy nilAll))))⟩
  simp only [C, Crit.Holds]
  exact (Or.inl ⟨(safe hr miss [0] [1,2,3] (by decide +kernel)),
    (Or.inl (safe hr miss [2] [0,3] (by decide +kernel)))⟩)

theorem good6 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (hat : ¬ D G r 2 0) (hasb : ¬ H G r 2 3) (hba : ¬ D G r 3 2)
    (hbt : ¬ D G r 3 0) (htb : ¬ D G r 0 3) (htsa : ¬ H G r 0 2) (htsb : ¬ H G r 0 3)
    (htsy : ¬ H G r 0 1) (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0)
    : C.Holds G r := by
  have miss : Absent G r [(2,3),(2,0),(3,2),(3,0),(0,3),(1,2),(1,3),(1,0)] [(2,3),(0,2),(0,3),(0,1)] :=
    ⟨(consAll hab (consAll hat (consAll hba (consAll hbt (consAll htb (consAll hya
       (consAll hyb (consAll hyt nilAll)))))))),
     (consAll hasb (consAll htsa (consAll htsb (consAll htsy nilAll))))⟩
  simp only [C, Crit.Holds]
  exact (Or.inl ⟨(safe hr miss [0] [1,2,3] (by decide +kernel)),
    (Or.inl (safe hr miss [0,2] [3] (by decide +kernel)))⟩)

theorem good7 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (hat : ¬ D G r 2 0) (hasb : ¬ H G r 2 3) (hba : ¬ D G r 3 2)
    (hby : ¬ D G r 3 1) (hta : ¬ D G r 0 2) (hty : ¬ D G r 0 1) (htsa : ¬ H G r 0 2)
    (htsy : ¬ H G r 0 1) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0) (hysb : ¬ H G r 1 3)
    : C.Holds G r := by
  have miss : Absent G r [(2,3),(2,0),(3,2),(3,1),(0,2),(0,1),(1,3),(1,0)] [(2,3),(0,2),(0,1),(1,3)] :=
    ⟨(consAll hab (consAll hat (consAll hba (consAll hby (consAll hta (consAll hty
       (consAll hyb (consAll hyt nilAll)))))))),
     (consAll hasb (consAll htsa (consAll htsy (consAll hysb nilAll))))⟩
  simp only [C, Crit.Holds]
  exact (Or.inr (Or.inl ⟨(safe hr miss [0] [1,2] (by decide +kernel)),
    ⟨(safe hr miss [0,3] [1,2] (by decide +kernel)),
    ⟨(safe hr miss [0,3] [1,2] (by decide +kernel)),
    (safe hr miss [1,2] [0,3] (by decide +kernel))⟩⟩⟩))

theorem good8 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (hat : ¬ D G r 2 0) (hasb : ¬ H G r 2 3) (hba : ¬ D G r 3 2)
    (hby : ¬ D G r 3 1) (hta : ¬ D G r 0 2) (htsa : ¬ H G r 0 2) (htsy : ¬ H G r 0 1)
    (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0) (hysb : ¬ H G r 1 3)
    : C.Holds G r := by
  have miss : Absent G r [(2,3),(2,0),(3,2),(3,1),(0,2),(1,2),(1,3),(1,0)] [(2,3),(0,2),(0,1),(1,3)] :=
    ⟨(consAll hab (consAll hat (consAll hba (consAll hby (consAll hta (consAll hya
       (consAll hyb (consAll hyt nilAll)))))))),
     (consAll hasb (consAll htsa (consAll htsy (consAll hysb nilAll))))⟩
  simp only [C, Crit.Holds]
  exact (Or.inr (Or.inl ⟨(safe hr miss [0] [2] (by decide +kernel)),
    ⟨(safe hr miss [0,3] [1,2] (by decide +kernel)),
    ⟨(safe hr miss [0,3] [2] (by decide +kernel)),
    (safe hr miss [1,2] [0,3] (by decide +kernel))⟩⟩⟩))

theorem good9 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (hay : ¬ D G r 2 1) (hasb : ¬ H G r 2 3) (hba : ¬ D G r 3 2)
    (hbt : ¬ D G r 3 0) (htb : ¬ D G r 0 3) (hty : ¬ D G r 0 1) (htsb : ¬ H G r 0 3)
    (htsy : ¬ H G r 0 1) (hya : ¬ D G r 1 2) (hyt : ¬ D G r 1 0) (hysa : ¬ H G r 1 2)
    : C.Holds G r := by
  have miss : Absent G r [(2,3),(2,1),(3,2),(3,0),(0,3),(0,1),(1,2),(1,0)] [(2,3),(0,3),(0,1),(1,2)] :=
    ⟨(consAll hab (consAll hay (consAll hba (consAll hbt (consAll htb (consAll hty
       (consAll hya (consAll hyt nilAll)))))))),
     (consAll hasb (consAll htsb (consAll htsy (consAll hysa nilAll))))⟩
  simp only [C, Crit.Holds]
  exact (Or.inr (Or.inr (Or.inl ⟨(safe hr miss [0] [1,3] (by decide +kernel)),
    ⟨(safe hr miss [0,2] [1,3] (by decide +kernel)),
    ⟨(safe hr miss [0,2] [1,3] (by decide +kernel)),
    (safe hr miss [1,3] [0,2] (by decide +kernel))⟩⟩⟩)))

theorem good10 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (hay : ¬ D G r 2 1) (hasb : ¬ H G r 2 3) (hba : ¬ D G r 3 2)
    (hbt : ¬ D G r 3 0) (htb : ¬ D G r 0 3) (htsb : ¬ H G r 0 3) (htsy : ¬ H G r 0 1)
    (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0) (hysa : ¬ H G r 1 2)
    : C.Holds G r := by
  have miss : Absent G r [(2,3),(2,1),(3,2),(3,0),(0,3),(1,2),(1,3),(1,0)] [(2,3),(0,3),(0,1),(1,2)] :=
    ⟨(consAll hab (consAll hay (consAll hba (consAll hbt (consAll htb (consAll hya
       (consAll hyb (consAll hyt nilAll)))))))),
     (consAll hasb (consAll htsb (consAll htsy (consAll hysa nilAll))))⟩
  simp only [C, Crit.Holds]
  exact (Or.inr (Or.inr (Or.inl ⟨(safe hr miss [0] [3] (by decide +kernel)),
    ⟨(safe hr miss [0,2] [1,3] (by decide +kernel)),
    ⟨(safe hr miss [0,2] [3] (by decide +kernel)),
    (safe hr miss [1,3] [0,2] (by decide +kernel))⟩⟩⟩)))

theorem good11 (hr : Function.Injective r)
    (hat : ¬ D G r 2 0) (hay : ¬ D G r 2 1) (hasb : ¬ H G r 2 3) (hba : ¬ D G r 3 2)
    (hbt : ¬ D G r 3 0) (hby : ¬ D G r 3 1) (htb : ¬ D G r 0 3) (htsb : ¬ H G r 0 3)
    (htsy : ¬ H G r 0 1) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0) (hysb : ¬ H G r 1 3)
    : C.Holds G r := by
  have miss : Absent G r [(2,0),(2,1),(3,2),(3,0),(3,1),(0,3),(1,3),(1,0)] [(2,3),(0,3),(0,1),(1,3)] :=
    ⟨(consAll hat (consAll hay (consAll hba (consAll hbt (consAll hby (consAll htb
       (consAll hyb (consAll hyt nilAll)))))))),
     (consAll hasb (consAll htsb (consAll htsy (consAll hysb nilAll))))⟩
  simp only [C, Crit.Holds]
  exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(safe hr miss [3] [0,1] (by decide +kernel)),
    ⟨(safe hr miss [0] [1,3] (by decide +kernel)),
    ⟨(safe hr miss [3] [0,1,2] (by decide +kernel)),
    (safe hr miss [3] [0,1,2] (by decide +kernel))⟩⟩⟩))))

theorem good12 (hr : Function.Injective r)
    (hat : ¬ D G r 2 0) (hasb : ¬ H G r 2 3) (hba : ¬ D G r 3 2) (hbt : ¬ D G r 3 0)
    (hby : ¬ D G r 3 1) (htb : ¬ D G r 0 3) (htsa : ¬ H G r 0 2) (htsb : ¬ H G r 0 3)
    (htsy : ¬ H G r 0 1) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0) (hysb : ¬ H G r 1 3)
    : C.Holds G r := by
  have miss : Absent G r [(2,0),(3,2),(3,0),(3,1),(0,3),(1,3),(1,0)] [(2,3),(0,2),(0,3),(0,1),(1,3)] :=
    ⟨(consAll hat (consAll hba (consAll hbt (consAll hby (consAll htb (consAll hyb
       (consAll hyt nilAll))))))),
     (consAll hasb (consAll htsa (consAll htsb (consAll htsy (consAll hysb nilAll)))))⟩
  simp only [C, Crit.Holds]
  exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(safe hr miss [3] [0,1,2] (by decide +kernel)),
    ⟨(safe hr miss [0] [1,2,3] (by decide +kernel)),
    ⟨(safe hr miss [3] [0,1,2] (by decide +kernel)),
    (safe hr miss [3] [0,1,2] (by decide +kernel))⟩⟩⟩))))

theorem good13 (hr : Function.Injective r)
    (hat : ¬ D G r 2 0) (hby : ¬ D G r 3 1) (hta : ¬ D G r 0 2) (htb : ¬ D G r 0 3)
    (htsa : ¬ H G r 0 2) (htsb : ¬ H G r 0 3) (htsy : ¬ H G r 0 1) (hya : ¬ D G r 1 2)
    (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0) (hysa : ¬ H G r 1 2) (hysb : ¬ H G r 1 3)
    : C.Holds G r := by
  have miss : Absent G r [(2,0),(3,1),(0,2),(0,3),(1,2),(1,3),(1,0)] [(0,2),(0,3),(0,1),(1,2),(1,3)] :=
    ⟨(consAll hat (consAll hby (consAll hta (consAll htb (consAll hya (consAll hyb
       (consAll hyt nilAll))))))),
     (consAll htsa (consAll htsb (consAll htsy (consAll hysa (consAll hysb nilAll)))))⟩
  simp only [C, Crit.Holds]
  exact (Or.inr (Or.inl ⟨(safe hr miss [0] [2,3] (by decide +kernel)),
    ⟨(safe hr miss [0,2,3] [1] (by decide +kernel)),
    ⟨(safe hr miss [0] [2,3] (by decide +kernel)),
    (safe hr miss [1] [0,2,3] (by decide +kernel))⟩⟩⟩))

theorem good14 (hr : Function.Injective r)
    (hay : ¬ D G r 2 1) (hbt : ¬ D G r 3 0) (hta : ¬ D G r 0 2) (htb : ¬ D G r 0 3)
    (htsa : ¬ H G r 0 2) (htsb : ¬ H G r 0 3) (htsy : ¬ H G r 0 1) (hya : ¬ D G r 1 2)
    (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0) (hysa : ¬ H G r 1 2) (hysb : ¬ H G r 1 3)
    : C.Holds G r := by
  have miss : Absent G r [(2,1),(3,0),(0,2),(0,3),(1,2),(1,3),(1,0)] [(0,2),(0,3),(0,1),(1,2),(1,3)] :=
    ⟨(consAll hay (consAll hbt (consAll hta (consAll htb (consAll hya (consAll hyb
       (consAll hyt nilAll))))))),
     (consAll htsa (consAll htsb (consAll htsy (consAll hysa (consAll hysb nilAll)))))⟩
  simp only [C, Crit.Holds]
  exact (Or.inr (Or.inr (Or.inl ⟨(safe hr miss [0] [2,3] (by decide +kernel)),
    ⟨(safe hr miss [0,2,3] [1] (by decide +kernel)),
    ⟨(safe hr miss [0] [2,3] (by decide +kernel)),
    (safe hr miss [1] [0,2,3] (by decide +kernel))⟩⟩⟩)))

theorem good15 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (hat : ¬ D G r 2 0) (hay : ¬ D G r 2 1) (hasb : ¬ H G r 2 3)
    (hba : ¬ D G r 3 2) (hbt : ¬ D G r 3 0) (hby : ¬ D G r 3 1) (hta : ¬ D G r 0 2)
    (htb : ¬ D G r 0 3) (htsy : ¬ H G r 0 1) (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3)
    (hyt : ¬ D G r 1 0)
    : C.Holds G r := by
  have miss : Absent G r [(2,3),(2,0),(2,1),(3,2),(3,0),(3,1),(0,2),(0,3),(1,2),(1,3),(1,0)] [(2,3),(0,1)] :=
    ⟨(consAll hab (consAll hat (consAll hay (consAll hba (consAll hbt (consAll hby
       (consAll hta (consAll htb (consAll hya (consAll hyb (consAll hyt nilAll))))))))))),
     (consAll hasb (consAll htsy nilAll))⟩
  simp only [C, Crit.Holds]
  exact (Or.inl ⟨(safe hr miss [0] [1] (by decide +kernel)),
    (Or.inl (safe hr miss [2] [3] (by decide +kernel)))⟩)

theorem good16 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (hat : ¬ D G r 2 0) (hay : ¬ D G r 2 1) (hasb : ¬ H G r 2 3)
    (hba : ¬ D G r 3 2) (hby : ¬ D G r 3 1) (hta : ¬ D G r 0 2) (htb : ¬ D G r 0 3)
    (hty : ¬ D G r 0 1) (htsy : ¬ H G r 0 1) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0)
    (hysb : ¬ H G r 1 3)
    : C.Holds G r := by
  have miss : Absent G r [(2,3),(2,0),(2,1),(3,2),(3,1),(0,2),(0,3),(0,1),(1,3),(1,0)] [(2,3),(0,1),(1,3)] :=
    ⟨(consAll hab (consAll hat (consAll hay (consAll hba (consAll hby (consAll hta
       (consAll htb (consAll hty (consAll hyb (consAll hyt nilAll)))))))))),
     (consAll hasb (consAll htsy (consAll hysb nilAll)))⟩
  simp only [C, Crit.Holds]
  exact (Or.inl ⟨(safe hr miss [0,3] [1] (by decide +kernel)),
    (Or.inl (safe hr miss [1,2] [3] (by decide +kernel)))⟩)

theorem good17 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (hat : ¬ D G r 2 0) (hay : ¬ D G r 2 1) (hasb : ¬ H G r 2 3)
    (hba : ¬ D G r 3 2) (hby : ¬ D G r 3 1) (hta : ¬ D G r 0 2) (htb : ¬ D G r 0 3)
    (htsy : ¬ H G r 0 1) (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0)
    (hysb : ¬ H G r 1 3)
    : C.Holds G r := by
  have miss : Absent G r [(2,3),(2,0),(2,1),(3,2),(3,1),(0,2),(0,3),(1,2),(1,3),(1,0)] [(2,3),(0,1),(1,3)] :=
    ⟨(consAll hab (consAll hat (consAll hay (consAll hba (consAll hby (consAll hta
       (consAll htb (consAll hya (consAll hyb (consAll hyt nilAll)))))))))),
     (consAll hasb (consAll htsy (consAll hysb nilAll)))⟩
  simp only [C, Crit.Holds]
  exact (Or.inl ⟨(safe hr miss [0,3] [1] (by decide +kernel)),
    (Or.inl (safe hr miss [2] [3] (by decide +kernel)))⟩)

theorem good18 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (hat : ¬ D G r 2 0) (hasb : ¬ H G r 2 3) (hby : ¬ D G r 3 1)
    (hta : ¬ D G r 0 2) (htb : ¬ D G r 0 3) (htsa : ¬ H G r 0 2) (htsy : ¬ H G r 0 1)
    (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0) (hysa : ¬ H G r 1 2)
    (hysb : ¬ H G r 1 3)
    : C.Holds G r := by
  have miss : Absent G r [(2,3),(2,0),(3,1),(0,2),(0,3),(1,2),(1,3),(1,0)] [(2,3),(0,2),(0,1),(1,2),(1,3)] :=
    ⟨(consAll hab (consAll hat (consAll hby (consAll hta (consAll htb (consAll hya
       (consAll hyb (consAll hyt nilAll)))))))),
     (consAll hasb (consAll htsa (consAll htsy (consAll hysa (consAll hysb nilAll)))))⟩
  simp only [C, Crit.Holds]
  exact (Or.inr (Or.inl ⟨(safe hr miss [0] [2,3] (by decide +kernel)),
    ⟨(safe hr miss [0,2,3] [1] (by decide +kernel)),
    ⟨(safe hr miss [0,3] [2] (by decide +kernel)),
    (safe hr miss [1] [0,2,3] (by decide +kernel))⟩⟩⟩))

theorem good19 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (hay : ¬ D G r 2 1) (hasb : ¬ H G r 2 3) (hba : ¬ D G r 3 2)
    (hbt : ¬ D G r 3 0) (hby : ¬ D G r 3 1) (hta : ¬ D G r 0 2) (htb : ¬ D G r 0 3)
    (hty : ¬ D G r 0 1) (htsy : ¬ H G r 0 1) (hya : ¬ D G r 1 2) (hyt : ¬ D G r 1 0)
    (hysa : ¬ H G r 1 2)
    : C.Holds G r := by
  have miss : Absent G r [(2,3),(2,1),(3,2),(3,0),(3,1),(0,2),(0,3),(0,1),(1,2),(1,0)] [(2,3),(0,1),(1,2)] :=
    ⟨(consAll hab (consAll hay (consAll hba (consAll hbt (consAll hby (consAll hta
       (consAll htb (consAll hty (consAll hya (consAll hyt nilAll)))))))))),
     (consAll hasb (consAll htsy (consAll hysa nilAll)))⟩
  simp only [C, Crit.Holds]
  exact (Or.inl ⟨(safe hr miss [0,2] [1] (by decide +kernel)),
    (Or.inl (safe hr miss [2] [1,3] (by decide +kernel)))⟩)

theorem good20 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (hay : ¬ D G r 2 1) (hasb : ¬ H G r 2 3) (hba : ¬ D G r 3 2)
    (hbt : ¬ D G r 3 0) (hby : ¬ D G r 3 1) (hta : ¬ D G r 0 2) (htb : ¬ D G r 0 3)
    (htsy : ¬ H G r 0 1) (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0)
    (hysa : ¬ H G r 1 2)
    : C.Holds G r := by
  have miss : Absent G r [(2,3),(2,1),(3,2),(3,0),(3,1),(0,2),(0,3),(1,2),(1,3),(1,0)] [(2,3),(0,1),(1,2)] :=
    ⟨(consAll hab (consAll hay (consAll hba (consAll hbt (consAll hby (consAll hta
       (consAll htb (consAll hya (consAll hyb (consAll hyt nilAll)))))))))),
     (consAll hasb (consAll htsy (consAll hysa nilAll)))⟩
  simp only [C, Crit.Holds]
  exact (Or.inl ⟨(safe hr miss [0,2] [1] (by decide +kernel)),
    (Or.inl (safe hr miss [2] [3] (by decide +kernel)))⟩)

theorem good21 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (hay : ¬ D G r 2 1) (hasb : ¬ H G r 2 3) (hbt : ¬ D G r 3 0)
    (hby : ¬ D G r 3 1) (hta : ¬ D G r 0 2) (htb : ¬ D G r 0 3) (hty : ¬ D G r 0 1)
    (htsa : ¬ H G r 0 2) (htsy : ¬ H G r 0 1) (hya : ¬ D G r 1 2) (hyt : ¬ D G r 1 0)
    (hysa : ¬ H G r 1 2)
    : C.Holds G r := by
  have miss : Absent G r [(2,3),(2,1),(3,0),(3,1),(0,2),(0,3),(0,1),(1,2),(1,0)] [(2,3),(0,2),(0,1),(1,2)] :=
    ⟨(consAll hab (consAll hay (consAll hbt (consAll hby (consAll hta (consAll htb
       (consAll hty (consAll hya (consAll hyt nilAll))))))))),
     (consAll hasb (consAll htsa (consAll htsy (consAll hysa nilAll))))⟩
  simp only [C, Crit.Holds]
  exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(safe hr miss [2] [0,1] (by decide +kernel)),
    ⟨(safe hr miss [0] [1,2] (by decide +kernel)),
    ⟨(safe hr miss [2] [1,3] (by decide +kernel)),
    (safe hr miss [2] [0,1,3] (by decide +kernel))⟩⟩⟩))))

theorem good22 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (hay : ¬ D G r 2 1) (hasb : ¬ H G r 2 3) (hbt : ¬ D G r 3 0)
    (hby : ¬ D G r 3 1) (hta : ¬ D G r 0 2) (htb : ¬ D G r 0 3) (htsa : ¬ H G r 0 2)
    (htsy : ¬ H G r 0 1) (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0)
    (hysa : ¬ H G r 1 2)
    : C.Holds G r := by
  have miss : Absent G r [(2,3),(2,1),(3,0),(3,1),(0,2),(0,3),(1,2),(1,3),(1,0)] [(2,3),(0,2),(0,1),(1,2)] :=
    ⟨(consAll hab (consAll hay (consAll hbt (consAll hby (consAll hta (consAll htb
       (consAll hya (consAll hyb (consAll hyt nilAll))))))))),
     (consAll hasb (consAll htsa (consAll htsy (consAll hysa nilAll))))⟩
  simp only [C, Crit.Holds]
  exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(safe hr miss [2] [0,1] (by decide +kernel)),
    ⟨(safe hr miss [0] [1,2] (by decide +kernel)),
    ⟨(safe hr miss [2] [3] (by decide +kernel)),
    (safe hr miss [2] [0,1,3] (by decide +kernel))⟩⟩⟩))))

theorem good23 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (hay : ¬ D G r 2 1) (hasb : ¬ H G r 2 3) (hbt : ¬ D G r 3 0)
    (hta : ¬ D G r 0 2) (htb : ¬ D G r 0 3) (hty : ¬ D G r 0 1) (htsa : ¬ H G r 0 2)
    (htsb : ¬ H G r 0 3) (htsy : ¬ H G r 0 1) (hya : ¬ D G r 1 2) (hyt : ¬ D G r 1 0)
    (hysa : ¬ H G r 1 2)
    : C.Holds G r := by
  have miss : Absent G r [(2,3),(2,1),(3,0),(0,2),(0,3),(0,1),(1,2),(1,0)] [(2,3),(0,2),(0,3),(0,1),(1,2)] :=
    ⟨(consAll hab (consAll hay (consAll hbt (consAll hta (consAll htb (consAll hty
       (consAll hya (consAll hyt nilAll)))))))),
     (consAll hasb (consAll htsa (consAll htsb (consAll htsy (consAll hysa nilAll)))))⟩
  simp only [C, Crit.Holds]
  exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(safe hr miss [2] [0,1,3] (by decide +kernel)),
    ⟨(safe hr miss [0] [1,2,3] (by decide +kernel)),
    ⟨(safe hr miss [2] [1,3] (by decide +kernel)),
    (safe hr miss [2] [0,1,3] (by decide +kernel))⟩⟩⟩))))

theorem good24 (hr : Function.Injective r)
    (hab : ¬ D G r 2 3) (hay : ¬ D G r 2 1) (hasb : ¬ H G r 2 3) (hbt : ¬ D G r 3 0)
    (hta : ¬ D G r 0 2) (htb : ¬ D G r 0 3) (htsa : ¬ H G r 0 2) (htsb : ¬ H G r 0 3)
    (htsy : ¬ H G r 0 1) (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0)
    (hysa : ¬ H G r 1 2)
    : C.Holds G r := by
  have miss : Absent G r [(2,3),(2,1),(3,0),(0,2),(0,3),(1,2),(1,3),(1,0)] [(2,3),(0,2),(0,3),(0,1),(1,2)] :=
    ⟨(consAll hab (consAll hay (consAll hbt (consAll hta (consAll htb (consAll hya
       (consAll hyb (consAll hyt nilAll)))))))),
     (consAll hasb (consAll htsa (consAll htsb (consAll htsy (consAll hysa nilAll)))))⟩
  simp only [C, Crit.Holds]
  exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(safe hr miss [2] [0,1,3] (by decide +kernel)),
    ⟨(safe hr miss [0] [1,2,3] (by decide +kernel)),
    ⟨(safe hr miss [2] [3] (by decide +kernel)),
    (safe hr miss [2] [0,1,3] (by decide +kernel))⟩⟩⟩))))

theorem good25 (hr : Function.Injective r)
    (hat : ¬ D G r 2 0) (hay : ¬ D G r 2 1) (hasb : ¬ H G r 2 3) (hba : ¬ D G r 3 2)
    (hby : ¬ D G r 3 1) (hta : ¬ D G r 0 2) (htb : ¬ D G r 0 3) (hty : ¬ D G r 0 1)
    (htsb : ¬ H G r 0 3) (htsy : ¬ H G r 0 1) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0)
    (hysb : ¬ H G r 1 3)
    : C.Holds G r := by
  have miss : Absent G r [(2,0),(2,1),(3,2),(3,1),(0,2),(0,3),(0,1),(1,3),(1,0)] [(2,3),(0,3),(0,1),(1,3)] :=
    ⟨(consAll hat (consAll hay (consAll hba (consAll hby (consAll hta (consAll htb
       (consAll hty (consAll hyb (consAll hyt nilAll))))))))),
     (consAll hasb (consAll htsb (consAll htsy (consAll hysb nilAll))))⟩
  simp only [C, Crit.Holds]
  exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(safe hr miss [3] [0,1] (by decide +kernel)),
    ⟨(safe hr miss [0] [1,3] (by decide +kernel)),
    ⟨(safe hr miss [3] [1,2] (by decide +kernel)),
    (safe hr miss [3] [0,1,2] (by decide +kernel))⟩⟩⟩))))

theorem good26 (hr : Function.Injective r)
    (hat : ¬ D G r 2 0) (hay : ¬ D G r 2 1) (hasb : ¬ H G r 2 3) (hba : ¬ D G r 3 2)
    (hby : ¬ D G r 3 1) (hta : ¬ D G r 0 2) (htb : ¬ D G r 0 3) (htsb : ¬ H G r 0 3)
    (htsy : ¬ H G r 0 1) (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0)
    (hysb : ¬ H G r 1 3)
    : C.Holds G r := by
  have miss : Absent G r [(2,0),(2,1),(3,2),(3,1),(0,2),(0,3),(1,2),(1,3),(1,0)] [(2,3),(0,3),(0,1),(1,3)] :=
    ⟨(consAll hat (consAll hay (consAll hba (consAll hby (consAll hta (consAll htb
       (consAll hya (consAll hyb (consAll hyt nilAll))))))))),
     (consAll hasb (consAll htsb (consAll htsy (consAll hysb nilAll))))⟩
  simp only [C, Crit.Holds]
  exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(safe hr miss [3] [0,1] (by decide +kernel)),
    ⟨(safe hr miss [0] [1,3] (by decide +kernel)),
    ⟨(safe hr miss [3] [2] (by decide +kernel)),
    (safe hr miss [3] [0,1,2] (by decide +kernel))⟩⟩⟩))))

theorem good27 (hr : Function.Injective r)
    (hat : ¬ D G r 2 0) (hasb : ¬ H G r 2 3) (hba : ¬ D G r 3 2) (hby : ¬ D G r 3 1)
    (hta : ¬ D G r 0 2) (htb : ¬ D G r 0 3) (hty : ¬ D G r 0 1) (htsa : ¬ H G r 0 2)
    (htsb : ¬ H G r 0 3) (htsy : ¬ H G r 0 1) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0)
    (hysb : ¬ H G r 1 3)
    : C.Holds G r := by
  have miss : Absent G r [(2,0),(3,2),(3,1),(0,2),(0,3),(0,1),(1,3),(1,0)] [(2,3),(0,2),(0,3),(0,1),(1,3)] :=
    ⟨(consAll hat (consAll hba (consAll hby (consAll hta (consAll htb (consAll hty
       (consAll hyb (consAll hyt nilAll)))))))),
     (consAll hasb (consAll htsa (consAll htsb (consAll htsy (consAll hysb nilAll)))))⟩
  simp only [C, Crit.Holds]
  exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(safe hr miss [3] [0,1,2] (by decide +kernel)),
    ⟨(safe hr miss [0] [1,2,3] (by decide +kernel)),
    ⟨(safe hr miss [3] [1,2] (by decide +kernel)),
    (safe hr miss [3] [0,1,2] (by decide +kernel))⟩⟩⟩))))

theorem good28 (hr : Function.Injective r)
    (hat : ¬ D G r 2 0) (hasb : ¬ H G r 2 3) (hba : ¬ D G r 3 2) (hby : ¬ D G r 3 1)
    (hta : ¬ D G r 0 2) (htb : ¬ D G r 0 3) (htsa : ¬ H G r 0 2) (htsb : ¬ H G r 0 3)
    (htsy : ¬ H G r 0 1) (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0)
    (hysb : ¬ H G r 1 3)
    : C.Holds G r := by
  have miss : Absent G r [(2,0),(3,2),(3,1),(0,2),(0,3),(1,2),(1,3),(1,0)] [(2,3),(0,2),(0,3),(0,1),(1,3)] :=
    ⟨(consAll hat (consAll hba (consAll hby (consAll hta (consAll htb (consAll hya
       (consAll hyb (consAll hyt nilAll)))))))),
     (consAll hasb (consAll htsa (consAll htsb (consAll htsy (consAll hysb nilAll)))))⟩
  simp only [C, Crit.Holds]
  exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(safe hr miss [3] [0,1,2] (by decide +kernel)),
    ⟨(safe hr miss [0] [1,2,3] (by decide +kernel)),
    ⟨(safe hr miss [3] [2] (by decide +kernel)),
    (safe hr miss [3] [0,1,2] (by decide +kernel))⟩⟩⟩))))

theorem good29 (hr : Function.Injective r)
    (hay : ¬ D G r 2 1) (hasb : ¬ H G r 2 3) (hba : ¬ D G r 3 2) (hbt : ¬ D G r 3 0)
    (hta : ¬ D G r 0 2) (htb : ¬ D G r 0 3) (htsb : ¬ H G r 0 3) (htsy : ¬ H G r 0 1)
    (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0) (hysa : ¬ H G r 1 2)
    (hysb : ¬ H G r 1 3)
    : C.Holds G r := by
  have miss : Absent G r [(2,1),(3,2),(3,0),(0,2),(0,3),(1,2),(1,3),(1,0)] [(2,3),(0,3),(0,1),(1,2),(1,3)] :=
    ⟨(consAll hay (consAll hba (consAll hbt (consAll hta (consAll htb (consAll hya
       (consAll hyb (consAll hyt nilAll)))))))),
     (consAll hasb (consAll htsb (consAll htsy (consAll hysa (consAll hysb nilAll)))))⟩
  simp only [C, Crit.Holds]
  exact (Or.inr (Or.inr (Or.inl ⟨(safe hr miss [0] [2,3] (by decide +kernel)),
    ⟨(safe hr miss [0,2,3] [1] (by decide +kernel)),
    ⟨(safe hr miss [0,2] [3] (by decide +kernel)),
    (safe hr miss [1] [0,2,3] (by decide +kernel))⟩⟩⟩)))

-- Each bad lemma selects only the required inputs in Fits. All other
-- available inputs can be ignored. The kernel checks the inequality at
-- t = 0 and y = 1 by exact arithmetic on the binary mechanism.
section
variable (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
include hg hr hv

theorem bad0 (htsy : H G r 0 1) : False := by
  obtain ⟨l,nl,al,bl⟩ := htsy
  have fit : Fits G r ⟨[], [0,1], []⟩ l (r 0) :=
    ⟨nilAll, (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)), nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad1 (hyt : D G r 1 0) : False := by
  have fit : Fits G r ⟨[(1,0)], [], []⟩ (r 0) (r 0) :=
    ⟨(consAll hyt nilAll), nilAll, nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad2 (hab : D G r 2 3) (hyb : D G r 1 3) : False := by
  have fit : Fits G r ⟨[(2,3),(1,3)], [], []⟩ (r 0) (r 0) :=
    ⟨(consAll hab (consAll hyb nilAll)), nilAll, nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad3 (hab : D G r 2 3) (hysb : H G r 1 3) : False := by
  obtain ⟨l,nl,al,bl⟩ := hysb
  have fit : Fits G r ⟨[(2,3)], [1,3], []⟩ l (r 0) :=
    ⟨(consAll hab nilAll), (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)), nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad4 (hat : D G r 2 0) (hay : D G r 2 1) : False := by
  have fit : Fits G r ⟨[(2,0),(2,1)], [], []⟩ (r 0) (r 0) :=
    ⟨(consAll hat (consAll hay nilAll)), nilAll, nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad5 (hat : D G r 2 0) (hya : D G r 1 2) : False := by
  have fit : Fits G r ⟨[(2,0),(1,2)], [], []⟩ (r 0) (r 0) :=
    ⟨(consAll hat (consAll hya nilAll)), nilAll, nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad6 (hat : D G r 2 0) (hysa : H G r 1 2) : False := by
  obtain ⟨l,nl,al,bl⟩ := hysa
  have fit : Fits G r ⟨[(2,0)], [1,2], []⟩ l (r 0) :=
    ⟨(consAll hat nilAll), (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)), nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad7 (hay : D G r 2 1) (htsa : H G r 0 2) : False := by
  obtain ⟨l,nl,al,bl⟩ := htsa
  have fit : Fits G r ⟨[(2,1)], [0,2], []⟩ l (r 0) :=
    ⟨(consAll hay nilAll), (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)), nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad8 (hay : D G r 2 1) (hyb : D G r 1 3) : False := by
  have fit : Fits G r ⟨[(2,1),(1,3)], [], []⟩ (r 0) (r 0) :=
    ⟨(consAll hay (consAll hyb nilAll)), nilAll, nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad9 (hasb : H G r 2 3) (hya : D G r 1 2) : False := by
  obtain ⟨l,nl,al,bl⟩ := hasb
  have fit : Fits G r ⟨[(1,2)], [2,3], []⟩ l (r 0) :=
    ⟨(consAll hya nilAll), (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)), nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad10 (hasb : H G r 2 3) (hyb : D G r 1 3) : False := by
  obtain ⟨l,nl,al,bl⟩ := hasb
  have fit : Fits G r ⟨[(1,3)], [2,3], []⟩ l (r 0) :=
    ⟨(consAll hyb nilAll), (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)), nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad11 (hasb : H G r 2 3) (hysa : H G r 1 2) : False := by
  obtain ⟨l,nl,al,bl⟩ := hasb
  obtain ⟨m,nm,am,bm⟩ := hysa
  have fit : Fits G r ⟨[], [2,3], [1,2]⟩ l m :=
    ⟨nilAll, (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)), (consAll ⟨nm,am⟩ (consAll ⟨nm,bm⟩ nilAll))⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad12 (hasb : H G r 2 3) (hysb : H G r 1 3) : False := by
  obtain ⟨l,nl,al,bl⟩ := hasb
  obtain ⟨m,nm,am,bm⟩ := hysb
  have fit : Fits G r ⟨[], [2,3], [1,3]⟩ l m :=
    ⟨nilAll, (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)), (consAll ⟨nm,am⟩ (consAll ⟨nm,bm⟩ nilAll))⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad13 (hba : D G r 3 2) (hya : D G r 1 2) : False := by
  have fit : Fits G r ⟨[(3,2),(1,2)], [], []⟩ (r 0) (r 0) :=
    ⟨(consAll hba (consAll hya nilAll)), nilAll, nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad14 (hba : D G r 3 2) (hysa : H G r 1 2) : False := by
  obtain ⟨l,nl,al,bl⟩ := hysa
  have fit : Fits G r ⟨[(3,2)], [1,2], []⟩ l (r 0) :=
    ⟨(consAll hba nilAll), (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)), nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad15 (hbt : D G r 3 0) (hby : D G r 3 1) : False := by
  have fit : Fits G r ⟨[(3,0),(3,1)], [], []⟩ (r 0) (r 0) :=
    ⟨(consAll hbt (consAll hby nilAll)), nilAll, nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad16 (hbt : D G r 3 0) (hyb : D G r 1 3) : False := by
  have fit : Fits G r ⟨[(3,0),(1,3)], [], []⟩ (r 0) (r 0) :=
    ⟨(consAll hbt (consAll hyb nilAll)), nilAll, nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad17 (hbt : D G r 3 0) (hysb : H G r 1 3) : False := by
  obtain ⟨l,nl,al,bl⟩ := hysb
  have fit : Fits G r ⟨[(3,0)], [1,3], []⟩ l (r 0) :=
    ⟨(consAll hbt nilAll), (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)), nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad18 (hby : D G r 3 1) (htsb : H G r 0 3) : False := by
  obtain ⟨l,nl,al,bl⟩ := htsb
  have fit : Fits G r ⟨[(3,1)], [0,3], []⟩ l (r 0) :=
    ⟨(consAll hby nilAll), (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)), nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad19 (hby : D G r 3 1) (hya : D G r 1 2) : False := by
  have fit : Fits G r ⟨[(3,1),(1,2)], [], []⟩ (r 0) (r 0) :=
    ⟨(consAll hby (consAll hya nilAll)), nilAll, nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad20 (hya : D G r 1 2) (hyb : D G r 1 3) : False := by
  have fit : Fits G r ⟨[(1,2),(1,3)], [], []⟩ (r 0) (r 0) :=
    ⟨(consAll hya (consAll hyb nilAll)), nilAll, nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad21 (hya : D G r 1 2) (hysb : H G r 1 3) : False := by
  obtain ⟨l,nl,al,bl⟩ := hysb
  have fit : Fits G r ⟨[(1,2)], [1,3], []⟩ l (r 0) :=
    ⟨(consAll hya nilAll), (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)), nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad22 (hyb : D G r 1 3) (hysa : H G r 1 2) : False := by
  obtain ⟨l,nl,al,bl⟩ := hysa
  have fit : Fits G r ⟨[(1,3)], [1,2], []⟩ l (r 0) :=
    ⟨(consAll hyb nilAll), (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)), nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad23 (hab : D G r 2 3) (hay : D G r 2 1) (hby : D G r 3 1) : False := by
  have fit : Fits G r ⟨[(2,3),(2,1),(3,1)], [], []⟩ (r 0) (r 0) :=
    ⟨(consAll hab (consAll hay (consAll hby nilAll))), nilAll, nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad24 (hab : D G r 2 3) (hay : D G r 2 1) (htb : D G r 0 3) : False := by
  have fit : Fits G r ⟨[(2,3),(2,1),(0,3)], [], []⟩ (r 0) (r 0) :=
    ⟨(consAll hab (consAll hay (consAll htb nilAll))), nilAll, nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad25 (hab : D G r 2 3) (hay : D G r 2 1) (htsb : H G r 0 3) : False := by
  obtain ⟨l,nl,al,bl⟩ := htsb
  have fit : Fits G r ⟨[(2,3),(2,1)], [0,3], []⟩ l (r 0) :=
    ⟨(consAll hab (consAll hay nilAll)), (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)), nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad26 (hab : D G r 2 3) (hby : D G r 3 1) (hta : D G r 0 2) : False := by
  have fit : Fits G r ⟨[(2,3),(3,1),(0,2)], [], []⟩ (r 0) (r 0) :=
    ⟨(consAll hab (consAll hby (consAll hta nilAll))), nilAll, nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad27 (hab : D G r 2 3) (hby : D G r 3 1) (htb : D G r 0 3) : False := by
  have fit : Fits G r ⟨[(2,3),(3,1),(0,3)], [], []⟩ (r 0) (r 0) :=
    ⟨(consAll hab (consAll hby (consAll htb nilAll))), nilAll, nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad28 (hab : D G r 2 3) (hby : D G r 3 1) (hysa : H G r 1 2) : False := by
  obtain ⟨l,nl,al,bl⟩ := hysa
  have fit : Fits G r ⟨[(2,3),(3,1)], [1,2], []⟩ l (r 0) :=
    ⟨(consAll hab (consAll hby nilAll)), (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)), nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad29 (hab : D G r 2 3) (htb : D G r 0 3) (hya : D G r 1 2) : False := by
  have fit : Fits G r ⟨[(2,3),(0,3),(1,2)], [], []⟩ (r 0) (r 0) :=
    ⟨(consAll hab (consAll htb (consAll hya nilAll))), nilAll, nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad30 (hab : D G r 2 3) (htb : D G r 0 3) (hysa : H G r 1 2) : False := by
  obtain ⟨l,nl,al,bl⟩ := hysa
  have fit : Fits G r ⟨[(2,3),(0,3)], [1,2], []⟩ l (r 0) :=
    ⟨(consAll hab (consAll htb nilAll)), (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)), nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad31 (hab : D G r 2 3) (htsb : H G r 0 3) (hya : D G r 1 2) : False := by
  obtain ⟨l,nl,al,bl⟩ := htsb
  have fit : Fits G r ⟨[(2,3),(1,2)], [0,3], []⟩ l (r 0) :=
    ⟨(consAll hab (consAll hya nilAll)), (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)), nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad32 (hab : D G r 2 3) (htsb : H G r 0 3) (hysa : H G r 1 2) : False := by
  obtain ⟨l,nl,al,bl⟩ := htsb
  obtain ⟨m,nm,am,bm⟩ := hysa
  have fit : Fits G r ⟨[(2,3)], [0,3], [1,2]⟩ l m :=
    ⟨(consAll hab nilAll),
     (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)),
     (consAll ⟨nm,am⟩ (consAll ⟨nm,bm⟩ nilAll))⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad33 (hat : D G r 2 0) (hby : D G r 3 1) (htb : D G r 0 3) : False := by
  have fit : Fits G r ⟨[(2,0),(3,1),(0,3)], [], []⟩ (r 0) (r 0) :=
    ⟨(consAll hat (consAll hby (consAll htb nilAll))), nilAll, nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad34 (hat : D G r 2 0) (htb : D G r 0 3) (hyb : D G r 1 3) : False := by
  have fit : Fits G r ⟨[(2,0),(0,3),(1,3)], [], []⟩ (r 0) (r 0) :=
    ⟨(consAll hat (consAll htb (consAll hyb nilAll))), nilAll, nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad35 (hat : D G r 2 0) (htb : D G r 0 3) (hysb : H G r 1 3) : False := by
  obtain ⟨l,nl,al,bl⟩ := hysb
  have fit : Fits G r ⟨[(2,0),(0,3)], [1,3], []⟩ l (r 0) :=
    ⟨(consAll hat (consAll htb nilAll)), (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)), nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad36 (hat : D G r 2 0) (hty : D G r 0 1) (hyb : D G r 1 3) : False := by
  have fit : Fits G r ⟨[(2,0),(0,1),(1,3)], [], []⟩ (r 0) (r 0) :=
    ⟨(consAll hat (consAll hty (consAll hyb nilAll))), nilAll, nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad37 (hay : D G r 2 1) (hasb : H G r 2 3) (hby : D G r 3 1) : False := by
  obtain ⟨l,nl,al,bl⟩ := hasb
  have fit : Fits G r ⟨[(2,1),(3,1)], [2,3], []⟩ l (r 0) :=
    ⟨(consAll hay (consAll hby nilAll)), (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)), nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad38 (hay : D G r 2 1) (hasb : H G r 2 3) (hta : D G r 0 2) : False := by
  obtain ⟨l,nl,al,bl⟩ := hasb
  have fit : Fits G r ⟨[(2,1),(0,2)], [2,3], []⟩ l (r 0) :=
    ⟨(consAll hay (consAll hta nilAll)), (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)), nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad39 (hay : D G r 2 1) (hasb : H G r 2 3) (htb : D G r 0 3) : False := by
  obtain ⟨l,nl,al,bl⟩ := hasb
  have fit : Fits G r ⟨[(2,1),(0,3)], [2,3], []⟩ l (r 0) :=
    ⟨(consAll hay (consAll htb nilAll)), (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)), nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad40 (hay : D G r 2 1) (hasb : H G r 2 3) (htsb : H G r 0 3) : False := by
  obtain ⟨l,nl,al,bl⟩ := hasb
  obtain ⟨m,nm,am,bm⟩ := htsb
  have fit : Fits G r ⟨[(2,1)], [2,3], [0,3]⟩ l m :=
    ⟨(consAll hay nilAll),
     (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)),
     (consAll ⟨nm,am⟩ (consAll ⟨nm,bm⟩ nilAll))⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad41 (hay : D G r 2 1) (hba : D G r 3 2) (hby : D G r 3 1) : False := by
  have fit : Fits G r ⟨[(2,1),(3,2),(3,1)], [], []⟩ (r 0) (r 0) :=
    ⟨(consAll hay (consAll hba (consAll hby nilAll))), nilAll, nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad42 (hay : D G r 2 1) (hba : D G r 3 2) (hta : D G r 0 2) : False := by
  have fit : Fits G r ⟨[(2,1),(3,2),(0,2)], [], []⟩ (r 0) (r 0) :=
    ⟨(consAll hay (consAll hba (consAll hta nilAll))), nilAll, nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad43 (hay : D G r 2 1) (hba : D G r 3 2) (htb : D G r 0 3) : False := by
  have fit : Fits G r ⟨[(2,1),(3,2),(0,3)], [], []⟩ (r 0) (r 0) :=
    ⟨(consAll hay (consAll hba (consAll htb nilAll))), nilAll, nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad44 (hay : D G r 2 1) (hba : D G r 3 2) (hysb : H G r 1 3) : False := by
  obtain ⟨l,nl,al,bl⟩ := hysb
  have fit : Fits G r ⟨[(2,1),(3,2)], [1,3], []⟩ l (r 0) :=
    ⟨(consAll hay (consAll hba nilAll)), (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)), nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad45 (hay : D G r 2 1) (hbt : D G r 3 0) (hta : D G r 0 2) : False := by
  have fit : Fits G r ⟨[(2,1),(3,0),(0,2)], [], []⟩ (r 0) (r 0) :=
    ⟨(consAll hay (consAll hbt (consAll hta nilAll))), nilAll, nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad46 (hay : D G r 2 1) (hta : D G r 0 2) (htb : D G r 0 3) : False := by
  have fit : Fits G r ⟨[(2,1),(0,2),(0,3)], [], []⟩ (r 0) (r 0) :=
    ⟨(consAll hay (consAll hta (consAll htb nilAll))), nilAll, nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad47 (hay : D G r 2 1) (hta : D G r 0 2) (htsb : H G r 0 3) : False := by
  obtain ⟨l,nl,al,bl⟩ := htsb
  have fit : Fits G r ⟨[(2,1),(0,2)], [0,3], []⟩ l (r 0) :=
    ⟨(consAll hay (consAll hta nilAll)), (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)), nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad48 (hasb : H G r 2 3) (hby : D G r 3 1) (hta : D G r 0 2) : False := by
  obtain ⟨l,nl,al,bl⟩ := hasb
  have fit : Fits G r ⟨[(3,1),(0,2)], [2,3], []⟩ l (r 0) :=
    ⟨(consAll hby (consAll hta nilAll)), (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)), nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad49 (hasb : H G r 2 3) (hby : D G r 3 1) (htb : D G r 0 3) : False := by
  obtain ⟨l,nl,al,bl⟩ := hasb
  have fit : Fits G r ⟨[(3,1),(0,3)], [2,3], []⟩ l (r 0) :=
    ⟨(consAll hby (consAll htb nilAll)), (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)), nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad50 (hasb : H G r 2 3) (hby : D G r 3 1) (htsa : H G r 0 2) : False := by
  obtain ⟨l,nl,al,bl⟩ := hasb
  obtain ⟨m,nm,am,bm⟩ := htsa
  have fit : Fits G r ⟨[(3,1)], [2,3], [0,2]⟩ l m :=
    ⟨(consAll hby nilAll),
     (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)),
     (consAll ⟨nm,am⟩ (consAll ⟨nm,bm⟩ nilAll))⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad51 (hba : D G r 3 2) (hby : D G r 3 1) (hta : D G r 0 2) : False := by
  have fit : Fits G r ⟨[(3,2),(3,1),(0,2)], [], []⟩ (r 0) (r 0) :=
    ⟨(consAll hba (consAll hby (consAll hta nilAll))), nilAll, nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad52 (hba : D G r 3 2) (hby : D G r 3 1) (htsa : H G r 0 2) : False := by
  obtain ⟨l,nl,al,bl⟩ := htsa
  have fit : Fits G r ⟨[(3,2),(3,1)], [0,2], []⟩ l (r 0) :=
    ⟨(consAll hba (consAll hby nilAll)), (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)), nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad53 (hba : D G r 3 2) (hta : D G r 0 2) (hyb : D G r 1 3) : False := by
  have fit : Fits G r ⟨[(3,2),(0,2),(1,3)], [], []⟩ (r 0) (r 0) :=
    ⟨(consAll hba (consAll hta (consAll hyb nilAll))), nilAll, nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad54 (hba : D G r 3 2) (hta : D G r 0 2) (hysb : H G r 1 3) : False := by
  obtain ⟨l,nl,al,bl⟩ := hysb
  have fit : Fits G r ⟨[(3,2),(0,2)], [1,3], []⟩ l (r 0) :=
    ⟨(consAll hba (consAll hta nilAll)), (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)), nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad55 (hba : D G r 3 2) (htsa : H G r 0 2) (hyb : D G r 1 3) : False := by
  obtain ⟨l,nl,al,bl⟩ := htsa
  have fit : Fits G r ⟨[(3,2),(1,3)], [0,2], []⟩ l (r 0) :=
    ⟨(consAll hba (consAll hyb nilAll)), (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)), nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad56 (hba : D G r 3 2) (htsa : H G r 0 2) (hysb : H G r 1 3) : False := by
  obtain ⟨l,nl,al,bl⟩ := htsa
  obtain ⟨m,nm,am,bm⟩ := hysb
  have fit : Fits G r ⟨[(3,2)], [0,2], [1,3]⟩ l m :=
    ⟨(consAll hba nilAll),
     (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)),
     (consAll ⟨nm,am⟩ (consAll ⟨nm,bm⟩ nilAll))⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad57 (hbt : D G r 3 0) (hta : D G r 0 2) (hya : D G r 1 2) : False := by
  have fit : Fits G r ⟨[(3,0),(0,2),(1,2)], [], []⟩ (r 0) (r 0) :=
    ⟨(consAll hbt (consAll hta (consAll hya nilAll))), nilAll, nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad58 (hbt : D G r 3 0) (hta : D G r 0 2) (hysa : H G r 1 2) : False := by
  obtain ⟨l,nl,al,bl⟩ := hysa
  have fit : Fits G r ⟨[(3,0),(0,2)], [1,2], []⟩ l (r 0) :=
    ⟨(consAll hbt (consAll hta nilAll)), (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)), nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad59 (hbt : D G r 3 0) (hty : D G r 0 1) (hya : D G r 1 2) : False := by
  have fit : Fits G r ⟨[(3,0),(0,1),(1,2)], [], []⟩ (r 0) (r 0) :=
    ⟨(consAll hbt (consAll hty (consAll hya nilAll))), nilAll, nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad60 (hby : D G r 3 1) (hta : D G r 0 2) (htb : D G r 0 3) : False := by
  have fit : Fits G r ⟨[(3,1),(0,2),(0,3)], [], []⟩ (r 0) (r 0) :=
    ⟨(consAll hby (consAll hta (consAll htb nilAll))), nilAll, nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad61 (hby : D G r 3 1) (htb : D G r 0 3) (htsa : H G r 0 2) : False := by
  obtain ⟨l,nl,al,bl⟩ := htsa
  have fit : Fits G r ⟨[(3,1),(0,3)], [0,2], []⟩ l (r 0) :=
    ⟨(consAll hby (consAll htb nilAll)), (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)), nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad62 (hta : D G r 0 2) (htb : D G r 0 3) (hya : D G r 1 2) : False := by
  have fit : Fits G r ⟨[(0,2),(0,3),(1,2)], [], []⟩ (r 0) (r 0) :=
    ⟨(consAll hta (consAll htb (consAll hya nilAll))), nilAll, nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad63 (hta : D G r 0 2) (htb : D G r 0 3) (hyb : D G r 1 3) : False := by
  have fit : Fits G r ⟨[(0,2),(0,3),(1,3)], [], []⟩ (r 0) (r 0) :=
    ⟨(consAll hta (consAll htb (consAll hyb nilAll))), nilAll, nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad64 (hta : D G r 0 2) (htb : D G r 0 3) (hysa : H G r 1 2) : False := by
  obtain ⟨l,nl,al,bl⟩ := hysa
  have fit : Fits G r ⟨[(0,2),(0,3)], [1,2], []⟩ l (r 0) :=
    ⟨(consAll hta (consAll htb nilAll)), (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)), nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad65 (hta : D G r 0 2) (htb : D G r 0 3) (hysb : H G r 1 3) : False := by
  obtain ⟨l,nl,al,bl⟩ := hysb
  have fit : Fits G r ⟨[(0,2),(0,3)], [1,3], []⟩ l (r 0) :=
    ⟨(consAll hta (consAll htb nilAll)), (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)), nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad66 (hta : D G r 0 2) (hty : D G r 0 1) (hyb : D G r 1 3) : False := by
  have fit : Fits G r ⟨[(0,2),(0,1),(1,3)], [], []⟩ (r 0) (r 0) :=
    ⟨(consAll hta (consAll hty (consAll hyb nilAll))), nilAll, nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad67 (hta : D G r 0 2) (htsb : H G r 0 3) (hya : D G r 1 2) : False := by
  obtain ⟨l,nl,al,bl⟩ := htsb
  have fit : Fits G r ⟨[(0,2),(1,2)], [0,3], []⟩ l (r 0) :=
    ⟨(consAll hta (consAll hya nilAll)), (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)), nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad68 (hta : D G r 0 2) (htsb : H G r 0 3) (hyb : D G r 1 3) : False := by
  obtain ⟨l,nl,al,bl⟩ := htsb
  have fit : Fits G r ⟨[(0,2),(1,3)], [0,3], []⟩ l (r 0) :=
    ⟨(consAll hta (consAll hyb nilAll)), (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)), nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad69 (hta : D G r 0 2) (htsb : H G r 0 3) (hysa : H G r 1 2) : False := by
  obtain ⟨l,nl,al,bl⟩ := htsb
  obtain ⟨m,nm,am,bm⟩ := hysa
  have fit : Fits G r ⟨[(0,2)], [0,3], [1,2]⟩ l m :=
    ⟨(consAll hta nilAll),
     (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)),
     (consAll ⟨nm,am⟩ (consAll ⟨nm,bm⟩ nilAll))⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad70 (hta : D G r 0 2) (htsb : H G r 0 3) (hysb : H G r 1 3) : False := by
  obtain ⟨l,nl,al,bl⟩ := htsb
  obtain ⟨m,nm,am,bm⟩ := hysb
  have fit : Fits G r ⟨[(0,2)], [0,3], [1,3]⟩ l m :=
    ⟨(consAll hta nilAll),
     (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)),
     (consAll ⟨nm,am⟩ (consAll ⟨nm,bm⟩ nilAll))⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad71 (htb : D G r 0 3) (hty : D G r 0 1) (hya : D G r 1 2) : False := by
  have fit : Fits G r ⟨[(0,3),(0,1),(1,2)], [], []⟩ (r 0) (r 0) :=
    ⟨(consAll htb (consAll hty (consAll hya nilAll))), nilAll, nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad72 (htb : D G r 0 3) (htsa : H G r 0 2) (hya : D G r 1 2) : False := by
  obtain ⟨l,nl,al,bl⟩ := htsa
  have fit : Fits G r ⟨[(0,3),(1,2)], [0,2], []⟩ l (r 0) :=
    ⟨(consAll htb (consAll hya nilAll)), (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)), nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad73 (htb : D G r 0 3) (htsa : H G r 0 2) (hyb : D G r 1 3) : False := by
  obtain ⟨l,nl,al,bl⟩ := htsa
  have fit : Fits G r ⟨[(0,3),(1,3)], [0,2], []⟩ l (r 0) :=
    ⟨(consAll htb (consAll hyb nilAll)), (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)), nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad74 (htb : D G r 0 3) (htsa : H G r 0 2) (hysa : H G r 1 2) : False := by
  obtain ⟨l,nl,al,bl⟩ := htsa
  obtain ⟨m,nm,am,bm⟩ := hysa
  have fit : Fits G r ⟨[(0,3)], [0,2], [1,2]⟩ l m :=
    ⟨(consAll htb nilAll),
     (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)),
     (consAll ⟨nm,am⟩ (consAll ⟨nm,bm⟩ nilAll))⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad75 (htb : D G r 0 3) (htsa : H G r 0 2) (hysb : H G r 1 3) : False := by
  obtain ⟨l,nl,al,bl⟩ := htsa
  obtain ⟨m,nm,am,bm⟩ := hysb
  have fit : Fits G r ⟨[(0,3)], [0,2], [1,3]⟩ l m :=
    ⟨(consAll htb nilAll),
     (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)),
     (consAll ⟨nm,am⟩ (consAll ⟨nm,bm⟩ nilAll))⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad76 (hty : D G r 0 1) (htsa : H G r 0 2) (hyb : D G r 1 3) : False := by
  obtain ⟨l,nl,al,bl⟩ := htsa
  have fit : Fits G r ⟨[(0,1),(1,3)], [0,2], []⟩ l (r 0) :=
    ⟨(consAll hty (consAll hyb nilAll)), (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)), nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)

theorem bad77 (hty : D G r 0 1) (htsb : H G r 0 3) (hya : D G r 1 2) : False := by
  obtain ⟨l,nl,al,bl⟩ := htsb
  have fit : Fits G r ⟨[(0,1),(1,2)], [0,3], []⟩ l (r 0) :=
    ⟨(consAll hty (consAll hya nilAll)), (consAll ⟨nl,al⟩ (consAll ⟨nl,bl⟩ nilAll)), nilAll⟩
  exact forbid hg hr hv fit (by decide +kernel)
end

-- Resolve the path alternatives. Positive path hypotheses rule out
-- other paths by a binary witness or by the strict topological order.
theorem necessary : Formula.Necessary F C := by
  intro n G hg r hr hv
  obtain ⟨k,hk⟩ := (show Acyclic G from hg)
  have htsy : ¬ H G r 0 1 := fun h => bad0 hg hr hv h
  have hyt : ¬ D G r 1 0 := fun h => bad1 hg hr hv h
  by_cases hya : D G r 1 2
  · have hat : ¬ D G r 2 0 := fun h => bad5 hg hr hv h hya
    have hasb : ¬ H G r 2 3 := fun h => bad9 hg hr hv h hya
    have hba : ¬ D G r 3 2 := fun h => bad13 hg hr hv h hya
    have hby : ¬ D G r 3 1 := fun h => bad19 hg hr hv h hya
    have hyb : ¬ D G r 1 3 := fun h => bad20 hg hr hv hya h
    have hysb : ¬ H G r 1 3 := fun h => bad21 hg hr hv hya h
    have hay : ¬ D G r 2 1 := fun h => by
      have := ranked hk h
      have := ranked hk hya
      omega
    by_cases htb : D G r 0 3
    · have hab : ¬ D G r 2 3 := fun h => bad29 hg hr hv h htb hya
      have hta : ¬ D G r 0 2 := fun h => bad62 hg hr hv h htb hya
      have hty : ¬ D G r 0 1 := fun h => bad71 hg hr hv htb h hya
      have htsa : ¬ H G r 0 2 := fun h => bad72 hg hr hv htb h hya
      exact good7 hr hab hat hasb hba hby hta hty htsa htsy hyb hyt hysb
    by_cases htsb : H G r 0 3
    · have hab : ¬ D G r 2 3 := fun h => bad31 hg hr hv h htsb hya
      have hta : ¬ D G r 0 2 := fun h => bad67 hg hr hv h htsb hya
      have hty : ¬ D G r 0 1 := fun h => bad77 hg hr hv h htsb hya
      exact good16 hr hab hat hay hasb hba hby hta htb hty htsy hyb hyt hysb
    by_cases hbt : D G r 3 0
    · have hta : ¬ D G r 0 2 := fun h => bad57 hg hr hv hbt h hya
      have hty : ¬ D G r 0 1 := fun h => bad59 hg hr hv hbt h hya
      exact good25 hr hat hay hasb hba hby hta htb hty htsb htsy hyb hyt hysb
    exact good11 hr hat hay hasb hba hbt hby htb htsb htsy hyb hyt hysb
  by_cases hyb : D G r 1 3
  · have hab : ¬ D G r 2 3 := fun h => bad2 hg hr hv h hyb
    have hay : ¬ D G r 2 1 := fun h => bad8 hg hr hv h hyb
    have hasb : ¬ H G r 2 3 := fun h => bad10 hg hr hv h hyb
    have hbt : ¬ D G r 3 0 := fun h => bad16 hg hr hv h hyb
    have hysa : ¬ H G r 1 2 := fun h => bad22 hg hr hv hyb h
    have hby : ¬ D G r 3 1 := fun h => by
      have := ranked hk h
      have := ranked hk hyb
      omega
    by_cases hta : D G r 0 2
    · have hba : ¬ D G r 3 2 := fun h => bad53 hg hr hv h hta hyb
      have htb : ¬ D G r 0 3 := fun h => bad63 hg hr hv hta h hyb
      have hty : ¬ D G r 0 1 := fun h => bad66 hg hr hv hta h hyb
      have htsb : ¬ H G r 0 3 := fun h => bad68 hg hr hv hta h hyb
      exact good9 hr hab hay hasb hba hbt htb hty htsb htsy hya hyt hysa
    by_cases htsa : H G r 0 2
    · have hba : ¬ D G r 3 2 := fun h => bad55 hg hr hv h htsa hyb
      have htb : ¬ D G r 0 3 := fun h => bad73 hg hr hv h htsa hyb
      have hty : ¬ D G r 0 1 := fun h => bad76 hg hr hv h htsa hyb
      exact good19 hr hab hay hasb hba hbt hby hta htb hty htsy hya hyt hysa
    by_cases hat : D G r 2 0
    · have htb : ¬ D G r 0 3 := fun h => bad34 hg hr hv hat h hyb
      have hty : ¬ D G r 0 1 := fun h => bad36 hg hr hv hat h hyb
      exact good21 hr hab hay hasb hbt hby hta htb hty htsa htsy hya hyt hysa
    exact good2 hr hab hat hay hasb hbt hby hta htsa htsy hya hyt hysa
  by_cases hay : D G r 2 1
  · have hat : ¬ D G r 2 0 := fun h => bad4 hg hr hv h hay
    have htsa : ¬ H G r 0 2 := fun h => bad7 hg hr hv hay h
    by_cases hta : D G r 0 2
    · have hasb : ¬ H G r 2 3 := fun h => bad38 hg hr hv hay h hta
      have hba : ¬ D G r 3 2 := fun h => bad42 hg hr hv hay h hta
      have hbt : ¬ D G r 3 0 := fun h => bad45 hg hr hv hay h hta
      have htb : ¬ D G r 0 3 := fun h => bad46 hg hr hv hay hta h
      have htsb : ¬ H G r 0 3 := fun h => bad47 hg hr hv hay hta h
      by_cases hab : D G r 2 3
      · have hysb : ¬ H G r 1 3 := fun h => bad3 hg hr hv hab h
        have hby : ¬ D G r 3 1 := fun h => bad23 hg hr hv hab hay h
        exact good12 hr hat hasb hba hbt hby htb htsa htsb htsy hyb hyt hysb
      exact good6 hr hab hat hasb hba hbt htb htsa htsb htsy hya hyb hyt
    by_cases hby : D G r 3 1
    · have hbt : ¬ D G r 3 0 := fun h => bad15 hg hr hv h hby
      have htsb : ¬ H G r 0 3 := fun h => bad18 hg hr hv hby h
      have hab : ¬ D G r 2 3 := fun h => bad23 hg hr hv h hay hby
      have hasb : ¬ H G r 2 3 := fun h => bad37 hg hr hv hay h hby
      have hba : ¬ D G r 3 2 := fun h => bad41 hg hr hv hay h hby
      exact good5 hr hab hat hasb hba hbt hta htsa htsb htsy hya hyb hyt
    by_cases hasb : H G r 2 3
    · have hysa : ¬ H G r 1 2 := fun h => bad11 hg hr hv hasb h
      have hysb : ¬ H G r 1 3 := fun h => bad12 hg hr hv hasb h
      have htb : ¬ D G r 0 3 := fun h => bad39 hg hr hv hay hasb h
      have htsb : ¬ H G r 0 3 := fun h => bad40 hg hr hv hay hasb h
      exact good13 hr hat hby hta htb htsa htsb htsy hya hyb hyt hysa hysb
    by_cases hab : D G r 2 3
    · have hysb : ¬ H G r 1 3 := fun h => bad3 hg hr hv hab h
      have htb : ¬ D G r 0 3 := fun h => bad24 hg hr hv hab hay h
      have htsb : ¬ H G r 0 3 := fun h => bad25 hg hr hv hab hay h
      have hba : ¬ D G r 3 2 := fun h => by
        have := ranked hk hab
        have := ranked hk h
        omega
      exact good28 hr hat hasb hba hby hta htb htsa htsb htsy hya hyb hyt hysb
    by_cases hba : D G r 3 2
    · have hysa : ¬ H G r 1 2 := fun h => bad14 hg hr hv hba h
      have htb : ¬ D G r 0 3 := fun h => bad43 hg hr hv hay hba h
      have hysb : ¬ H G r 1 3 := fun h => bad44 hg hr hv hay hba h
      exact good18 hr hab hat hasb hby hta htb htsa htsy hya hyb hyt hysa hysb
    by_cases hbt : D G r 3 0
    · have hysb : ¬ H G r 1 3 := fun h => bad17 hg hr hv hbt h
      exact good8 hr hab hat hasb hba hby hta htsa htsy hya hyb hyt hysb
    exact good4 hr hab hat hasb hba hbt hby hta htsa htsy hya hyb hyt
  by_cases hby : D G r 3 1
  · have hbt : ¬ D G r 3 0 := fun h => bad15 hg hr hv h hby
    have htsb : ¬ H G r 0 3 := fun h => bad18 hg hr hv hby h
    by_cases htb : D G r 0 3
    · have hab : ¬ D G r 2 3 := fun h => bad27 hg hr hv h hby htb
      have hat : ¬ D G r 2 0 := fun h => bad33 hg hr hv h hby htb
      have hasb : ¬ H G r 2 3 := fun h => bad49 hg hr hv h hby htb
      have hta : ¬ D G r 0 2 := fun h => bad60 hg hr hv hby h htb
      have htsa : ¬ H G r 0 2 := fun h => bad61 hg hr hv hby htb h
      by_cases hba : D G r 3 2
      · have hysa : ¬ H G r 1 2 := fun h => bad14 hg hr hv hba h
        exact good3 hr hab hat hay hasb hbt hta htsa htsb htsy hya hyt hysa
      exact good5 hr hab hat hasb hba hbt hta htsa htsb htsy hya hyb hyt
    by_cases hasb : H G r 2 3
    · have hysa : ¬ H G r 1 2 := fun h => bad11 hg hr hv hasb h
      have hysb : ¬ H G r 1 3 := fun h => bad12 hg hr hv hasb h
      have hta : ¬ D G r 0 2 := fun h => bad48 hg hr hv hasb hby h
      have htsa : ¬ H G r 0 2 := fun h => bad50 hg hr hv hasb hby h
      exact good14 hr hay hbt hta htb htsa htsb htsy hya hyb hyt hysa hysb
    by_cases hba : D G r 3 2
    · have hysa : ¬ H G r 1 2 := fun h => bad14 hg hr hv hba h
      have hta : ¬ D G r 0 2 := fun h => bad51 hg hr hv hba hby h
      have htsa : ¬ H G r 0 2 := fun h => bad52 hg hr hv hba hby h
      have hab : ¬ D G r 2 3 := fun h => by
        have := ranked hk h
        have := ranked hk hba
        omega
      exact good24 hr hab hay hasb hbt hta htb htsa htsb htsy hya hyb hyt hysa
    by_cases hab : D G r 2 3
    · have hysb : ¬ H G r 1 3 := fun h => bad3 hg hr hv hab h
      have hta : ¬ D G r 0 2 := fun h => bad26 hg hr hv hab hby h
      have hysa : ¬ H G r 1 2 := fun h => bad28 hg hr hv hab hby h
      exact good29 hr hay hasb hba hbt hta htb htsb htsy hya hyb hyt hysa hysb
    by_cases hat : D G r 2 0
    · have hysa : ¬ H G r 1 2 := fun h => bad6 hg hr hv hat h
      exact good10 hr hab hay hasb hba hbt htb htsb htsy hya hyb hyt hysa
    exact good1 hr hab hat hay hasb hba hbt htb htsb htsy hya hyb hyt
  by_cases hysa : H G r 1 2
  · have hat : ¬ D G r 2 0 := fun h => bad6 hg hr hv h hysa
    have hasb : ¬ H G r 2 3 := fun h => bad11 hg hr hv h hysa
    have hba : ¬ D G r 3 2 := fun h => bad14 hg hr hv h hysa
    by_cases htb : D G r 0 3
    · have hab : ¬ D G r 2 3 := fun h => bad30 hg hr hv h htb hysa
      have hta : ¬ D G r 0 2 := fun h => bad64 hg hr hv h htb hysa
      have htsa : ¬ H G r 0 2 := fun h => bad74 hg hr hv htb h hysa
      have hbt : ¬ D G r 3 0 := fun h => by
        have := ranked hk h
        have := ranked hk htb
        omega
      exact good4 hr hab hat hasb hba hbt hby hta htsa htsy hya hyb hyt
    by_cases hta : D G r 0 2
    · have hbt : ¬ D G r 3 0 := fun h => bad58 hg hr hv h hta hysa
      have htsb : ¬ H G r 0 3 := fun h => bad69 hg hr hv hta h hysa
      by_cases hab : D G r 2 3
      · have hysb : ¬ H G r 1 3 := fun h => bad3 hg hr hv hab h
        exact good11 hr hat hay hasb hba hbt hby htb htsb htsy hyb hyt hysb
      exact good1 hr hab hat hay hasb hba hbt htb htsb htsy hya hyb hyt
    by_cases hysb : H G r 1 3
    · have hab : ¬ D G r 2 3 := fun h => bad3 hg hr hv h hysb
      have hbt : ¬ D G r 3 0 := fun h => bad17 hg hr hv h hysb
      exact good15 hr hab hat hay hasb hba hbt hby hta htb htsy hya hyb hyt
    by_cases hab : D G r 2 3
    · have htsb : ¬ H G r 0 3 := fun h => bad32 hg hr hv hab h hysa
      exact good26 hr hat hay hasb hba hby hta htb htsb htsy hya hyb hyt hysb
    exact good17 hr hab hat hay hasb hba hby hta htb htsy hya hyb hyt hysb
  by_cases hysb : H G r 1 3
  · have hab : ¬ D G r 2 3 := fun h => bad3 hg hr hv h hysb
    have hasb : ¬ H G r 2 3 := fun h => bad12 hg hr hv h hysb
    have hbt : ¬ D G r 3 0 := fun h => bad17 hg hr hv h hysb
    by_cases hta : D G r 0 2
    · have hba : ¬ D G r 3 2 := fun h => bad54 hg hr hv h hta hysb
      have htb : ¬ D G r 0 3 := fun h => bad65 hg hr hv hta h hysb
      have htsb : ¬ H G r 0 3 := fun h => bad70 hg hr hv hta h hysb
      have hat : ¬ D G r 2 0 := fun h => by
        have := ranked hk h
        have := ranked hk hta
        omega
      exact good1 hr hab hat hay hasb hba hbt htb htsb htsy hya hyb hyt
    by_cases htb : D G r 0 3
    · have hat : ¬ D G r 2 0 := fun h => bad35 hg hr hv h htb hysb
      have htsa : ¬ H G r 0 2 := fun h => bad75 hg hr hv htb h hysb
      exact good2 hr hab hat hay hasb hbt hby hta htsa htsy hya hyt hysa
    by_cases hba : D G r 3 2
    · have htsa : ¬ H G r 0 2 := fun h => bad56 hg hr hv hba h hysb
      exact good22 hr hab hay hasb hbt hby hta htb htsa htsy hya hyb hyt hysa
    exact good20 hr hab hay hasb hba hbt hby hta htb htsy hya hyb hyt hysa
  exact good0 hr hay hby htsy hya hyb hyt hysa hysb

end

end IdTheory.Discovered.Shape26

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape26.F IdTheory.Discovered.Shape26.C :=
  IdTheory.Discovered.Shape26.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape26.F IdTheory.Discovered.Shape26.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape26.necessary

#print axioms IdTheory.Discovered.Shape26.necessary
