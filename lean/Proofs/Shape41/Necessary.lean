import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape41

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b) P(b | t) (sum_{t} P(t) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {3}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 ∅) (.prob 1 {0, 2, 3}))))))

/-- The criterion: (({T} ⊥ {Y} | {} in G[bar T,B]) ∧ (((({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B, T} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ (({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G[under B])))) ∨ (({T} ⊥ {Y} | {A, B} in G) ∧ (({T} ⊥ {B} | {} in G) ∨ ({B} ⊥ {Y} | {} in G))))). -/
def C : Crit 4 := (.and (.dsep ⟨[0, 3], []⟩ [0] [1] []) (.or (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.dsep ⟨[], [3]⟩ [3] [1] [0])))) (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [3] [1] [])))))
/-
Proof outline

* Extend validity to nonnegative tables at which the conditioning events
  in F have positive probability, by mixing each row with the uniform law.
* For a chosen collection of directed paths and forks with hidden interiors,
  construct tables which relay the required bits. The sum over each fibre
  of the four roles gives the binary test law, both before and after
  removing the treatment factor. Each violated identity therefore rules
  out the corresponding conjunction of paths in any valid DAG.
* Prove separation using regions closed under taking unconditioned parents
  in the mutilated graph. Use the path exclusions to supply the cuts for C.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

/- Right continuity at zero lets us use deterministic relay tables.
Only the conditioning events have to retain positive mass at zero. -/
def RC (f : ℝ → ℝ) := ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧
  ∀ p : ℝ, 0 < p → p < d → |f p - f 0| < ε

namespace RC
variable {f g : ℝ → ℝ}
theorem const (c : ℝ) : RC (fun _ => c) :=
  fun _ h => ⟨1, one_pos, fun _ _ _ => by simpa⟩
theorem self : RC (fun p => p) := fun ε h =>
  ⟨ε, h, fun _ hp e => by simpa [abs_of_pos hp]⟩
theorem add (hf : RC f) (hg : RC g) : RC (fun p => f p + g p) := by
  intro ε h
  obtain ⟨a, ha, ua⟩ := hf (ε/2) (half_pos h)
  obtain ⟨b, hb, ub⟩ := hg (ε/2) (half_pos h)
  refine ⟨min a b, lt_min ha hb, fun p hp hd => ?_⟩
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans_lt (by linarith [ua p hp (lt_min_iff.mp hd).1, ub p hp (lt_min_iff.mp hd).2])

theorem mul (hf : RC f) (hg : RC g) : RC (fun p => f p * g p) := by
  intro ε h
  have af : 0 < |f 0| + 1 := by linarith [abs_nonneg (f 0)]
  have ag : 0 < |g 0| + 1 := by linarith [abs_nonneg (g 0)]
  obtain ⟨a, ha, ua⟩ := hf (min 1 (ε/2 / (|g 0|+1))) (lt_min one_pos (div_pos (half_pos h) ag))
  obtain ⟨b, hb, ub⟩ := hg (ε/2 / (|f 0|+1)) (div_pos (half_pos h) af)
  refine ⟨min a b, lt_min ha hb, fun p hp hd => ?_⟩
  obtain ⟨e, e'⟩ := lt_min_iff.mp (ua p hp (lt_min_iff.mp hd).1)
  have j := (lt_div_iff₀ ag).mp e'
  have k := (lt_div_iff₀ af).mp (ub p hp (lt_min_iff.mp hd).2)
  have l : |f p| < |f 0|+1 := by linarith [abs_sub_abs_le_abs_sub (f p) (f 0)]
  rw [show f p*g p - f 0*g 0 = (f p - f 0)*g 0 + (g p - g 0)*f p by ring]
  apply (abs_add_le _ _).trans_lt
  rw [abs_mul, abs_mul]
  linarith [abs_nonneg (f p - f 0), mul_le_mul_of_nonneg_left l.le (abs_nonneg (g p - g 0))]

theorem inv (hf : RC f) (nz : f 0 ≠ 0) : RC (fun p => (f p)⁻¹) := by
  intro ε h
  have a := abs_pos.mpr nz
  obtain ⟨d, hd, u⟩ := hf (min (|f 0|/2) (ε*(|f 0| *(|f 0|/2))))
    (lt_min (half_pos a) (mul_pos h (mul_pos a (half_pos a))))
  refine ⟨d,hd,fun p hp he => ?_⟩
  obtain ⟨j,k⟩ := lt_min_iff.mp (u p hp he)
  have l : |f 0|/2 < |f p| := by
    rw [abs_sub_comm] at j
    linarith [abs_sub_abs_le_abs_sub (f 0) (f p)]
  have b := (half_pos a).trans l
  rw [inv_sub_inv (abs_pos.mp b) nz, abs_div, abs_mul, abs_sub_comm]
  apply (div_lt_iff₀ (mul_pos b a)).mpr
  exact k.trans_le (mul_le_mul_of_nonneg_left (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right l.le a.le) h.le)

theorem div (hf : RC f) (hg : RC g) (nz : g 0 ≠ 0) : RC (fun p => f p / g p) := by
  simp_rw [div_eq_mul_inv]
  exact hf.mul (hg.inv nz)
theorem sum {α : Type} (s : Finset α) (k : ℝ → α → ℝ) (h : ∀ i, RC (fun p => k p i)) :
    RC (fun p => ∑ i ∈ s, k p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (h a).add ih
theorem prod {α : Type} (s : Finset α) (k : ℝ → α → ℝ) (h : ∀ i, RC (fun p => k p i)) :
    RC (fun p => ∏ i ∈ s, k p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | @insert a s ha ih => simp_rw [Finset.prod_insert ha]; exact (h a).mul ih
theorem transfer (hf : RC f) (hg : RC g) (e : ∀ p, 0 < p → p < 1 → f p = g p) :
    f 0 = g 0 := by
  by_contra ne
  have h := half_pos (abs_pos.mpr (sub_ne_zero.mpr ne))
  obtain ⟨a, ha, ua⟩ := hf _ h
  obtain ⟨b, hb, ub⟩ := hg _ h
  let p := min (min a b) 1 / 2
  have u := lt_min (lt_min ha hb) one_pos
  have hp : 0 < p := half_pos u
  obtain ⟨v,w⟩ := lt_min_iff.mp (half_lt_self u)
  have j := ua p hp (lt_min_iff.mp v).1
  have k := ub p hp (lt_min_iff.mp v).2
  rw [e p hp w, abs_sub_comm] at j
  have := abs_add_le (f 0 - g p) (g p - g 0)
  rw [sub_add_sub_cancel] at this
  linarith
end RC

section
variable {n : ℕ} {G : Graph (Fin n)} {c : Fin n → ℕ}
abbrev Val (c : Fin n → ℕ) (i : Fin n) := Fin (c i)
abbrev Asn (c : Fin n → ℕ) := ∀ i, Val c i
abbrev Table (c : Fin n → ℕ) := ∀ i, Asn c → Val c i → ℝ
def law (q : Table c) (x : Asn c) := ∏ i, q i x (x i)
def forced (q : Table c) (T : Fin n) (z x : Asn c) :=
  if x T = z T then ∏ i ∈ univ \ {T}, q i x (x i) else 0

def Safe (P : Asn c → ℝ) : Formula (Fin n) → Prop
  | .prob _ B => ∀ x, marg P B x ≠ 0
  | .mul f g => Safe P f ∧ Safe P g
  | .sum _ f => Safe P f
  | .div _ _ => False

theorem rc_eval (P : ℝ → Asn c → ℝ) (h : ∀ x, RC (fun p => P p x))
    (f : Formula (Fin n)) (safe : Safe (P 0) f) (x : Asn c) :
    RC (fun p => f.eval (P p) x) := by
  have hm (S : Finset (Fin n)) (z : Asn c) : RC (fun p => marg (P p) S z) :=
    RC.sum _ P h
  induction f generalizing x with
  | prob v B => exact (hm _ x).div (hm B x) (safe x)
  | mul f g u v => exact (u safe.1 x).mul (v safe.2 x)
  | sum S f ih =>
    simp only [Formula.eval_sum]
    exact RC.sum _ (fun p z => f.eval (P p) z) (ih safe)
  | div => contradiction

theorem extend_valid (f : Formula (Fin n)) (T Y : Fin n) (hv : Formula.ValidAll G f T Y)
    (q : Table c) (loc : ∀ i x x', (∀ j ∈ G i, x j = x' j) → q i x = q i x')
    (nn : ∀ i x v, 0 ≤ q i x v) (norm : ∀ i x, ∑ v, q i x v = 1)
    (hc : ∀ i, 0 < c i) (safe : Safe (law q) f) (x : Asn c) :
    f.eval (law q) x = marg (forced q T x) {Y} x := by
  let m : ℝ → Table c := fun p i z v => (1-p) * q i z v + p * (c i : ℝ)⁻¹
  have hm (i : Fin n) (z : Asn c) (v : Val c i) : RC (fun p => m p i z v) := by
    have u : RC (fun p => 1 - p) := by
      simpa [sub_eq_add_neg] using (RC.const 1).add ((RC.const (-1)).mul RC.self)
    exact (u.mul (RC.const _)).add (RC.self.mul (RC.const _))
  have e0 : m 0 = q := by funext i z v; simp [m]
  have h1 := rc_eval (fun p => law (m p)) (fun z =>
    RC.prod _ (fun p i => m p i z (z i)) (fun i => hm i z (z i))) f (by simpa only [e0]) x
  have h2 : RC (fun p => marg (forced (m p) T x) {Y} x) := by
    refine RC.sum _ (fun p => forced (m p) T x) fun z => ?_
    unfold forced
    by_cases e : z T = x T
    · simp only [ite_eq_left e]
      exact RC.prod _ (fun p i => m p i z (z i)) (fun i => hm i z (z i))
    · simp only [ite_eq_right e]; exact RC.const _
  rw [← e0]
  refine h1.transfer h2 fun p hp hlt => ?_
  have pos (i) : 0 < (c i : ℝ) := by exact_mod_cast hc i
  let M : Model G (Val c) := {
    cpt := m p
    local_ := by intro i z z' h; funext v; simp only [m, loc i z z' h]
    pos := fun i z v => add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr hlt.le) (nn i z v)) (mul_pos hp (inv_pos.mpr (pos i)))
    norm := by
      intro i z
      simp only [m, sum_add_distrib, ← mul_sum, norm, sum_const, card_univ,
        Val, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_inv_cancel₀ (pos i).ne']
      ring }
  have eq : M.doJoint {T} x = forced (m p) T x := by funext z; simp [Model.doJoint, forced, M]
  have h := hv c M x
  rw [Model.effect, eq] at h
  exact h
end

/- Binary test tables. Each input is either a role or one of three
independent fair bits. The clamp just makes every table normalized. -/
abbrev R := Fin 4
abbrev J := Fin 3
abbrev Ch := R ⊕ J
abbrev Bits := Ch → Bool
abbrev Seed := J → Bool
abbrev World := R → Bool
abbrev Rule := R → Bits → ℕ
def vec (t y a b : Bool) : World := fun i => match i.val with
  | 0 => t | 1 => y | 2 => a | _ => b
def tri (a b c : Bool) : Seed := fun i => match i.val with
  | 0 => a | 1 => b | _ => c
def join (w : World) (u : Seed) : Bits := Sum.elim w u
def wt (W : Rule) (i : R) (d : Bits) (v : Bool) : ℕ :=
  let k := 1 + min (W i d) 3
  if v then k else 5 - k
theorem wt_pos (W : Rule) (i : R) (d : Bits) (v : Bool) : 0 < wt W i d v := by
  cases v <;> simp [wt]; omega
theorem wt_norm (W : Rule) (i : R) (d : Bits) :
    ∑ v, (wt W i d v : ℝ) / 5 = 1 := by
  rw [← Finset.sum_div, Fintype.sum_bool, ← Nat.cast_add,
    show wt W i d true + wt W i d false = 5 by simp [wt]; omega]
  norm_num
def obs (W : Rule) (w : World) (u : Seed) : ℕ :=
  let d := join w u
  wt W 0 d (w 0) * wt W 1 d (w 1) * wt W 2 d (w 2) * wt W 3 d (w 3)
def act (W : Rule) (w : World) (u : Seed) : ℕ :=
  let d := join w u
  5 * wt W 1 d (w 1) * wt W 2 d (w 2) * wt W 3 d (w 3)
def both (f : Bool → ℕ) := f true + f false
def count3 (f : Seed → ℕ) :=
  both fun a => both fun b => both fun c => f (tri a b c)
def P4 (W : Rule) (t y a b : Bool) := count3 (obs W (vec t y a b))
def P3 (W : Rule) (t a b : Bool) := both fun y => P4 W t y a b
def Ptb (W : Rule) (t b : Bool) := both fun a => P3 W t a b
def Pt (W : Rule) (t : Bool) := both fun b => Ptb W t b
def Pab (W : Rule) (a b : Bool) := both fun t => P3 W t a b
def Pb (W : Rule) (b : Bool) := both fun t => Ptb W t b
def P0 (W : Rule) := both fun t => Pt W t
def goalNum (W : Rule) :=
  both fun b => both fun a => count3 (act W (vec true true a b))

/- Exact fractions, with positive denominators proved separately.
The final inequality uses just products and sums of naturals. -/
structure Fr where
  num : ℕ
  den : ℕ
def Fr.val (f : Fr) := (f.num : ℝ) / f.den
def Fr.times (a b : Fr) : Fr := ⟨a.num*b.num, a.den*b.den⟩
def Fr.plus (a b : Fr) : Fr := ⟨a.num*b.den+a.den*b.num, a.den*b.den⟩
def Fr.total (f : Bool → Fr) := (f true).plus (f false)
def inner (W : Rule) (a b t : Bool) : Fr :=
  Fr.times ⟨Pt W t, P0 W⟩ ⟨P4 W t true a b, P3 W t a b⟩
def outer (W : Rule) (b a : Bool) : Fr :=
  Fr.times ⟨Pab W a b, Pb W b⟩
    (Fr.times ⟨Ptb W true b, Pt W true⟩ (Fr.total (inner W a b)))
def ans (W : Rule) := Fr.total (fun b => Fr.total (outer W b))
def Fails (W : Rule) := (ans W).num * 5000 ≠ goalNum W * (ans W).den

theorem Fr.val_times (a b : Fr) : (a.times b).val = a.val*b.val := by
  simp [Fr.val, Fr.times, div_mul_div_comm]
theorem Fr.val_total (f : Bool → Fr) (h : ∀ b, 0 < (f b).den) :
    (Fr.total f).val = ∑ b, (f b).val := by
  have hn (b) : ((f b).den : ℝ) ≠ 0 := by exact_mod_cast (h b).ne'
  simp [Fr.val, Fr.total, Fr.plus, div_add_div _ _ (hn true) (hn false)]

theorem both_pos {f : Bool → ℕ} (h : ∀ b, 0 < f b) : 0 < both f :=
  Nat.add_pos_left (h true) _
theorem P4pos (W : Rule) (t y a b) : 0 < P4 W t y a b := by
  unfold P4 count3; apply both_pos; intro; apply both_pos; intro; apply both_pos; intro
  unfold obs
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (wt_pos ..) (wt_pos ..)) (wt_pos ..)) (wt_pos ..)
theorem P3pos (W : Rule) (t a b) : 0 < P3 W t a b := both_pos fun y => P4pos W t y a b
theorem Ptbpos (W : Rule) (t b) : 0 < Ptb W t b := both_pos fun a => P3pos W t a b
theorem Ptpos (W : Rule) (t) : 0 < Pt W t := both_pos fun b => Ptbpos W t b
theorem Pbpos (W : Rule) (b) : 0 < Pb W b := both_pos fun t => Ptbpos W t b
theorem P0pos (W : Rule) : 0 < P0 W := both_pos fun t => Ptpos W t
theorem totalpos {f : Bool → Fr} (h : ∀ b, 0 < (f b).den) : 0 < (Fr.total f).den :=
  Nat.mul_pos (h true) (h false)
theorem innerpos (W : Rule) (a b t) : 0 < (inner W a b t).den :=
  Nat.mul_pos (P0pos W) (P3pos W t a b)
theorem outerpos (W : Rule) (b a) : 0 < (outer W b a).den :=
  Nat.mul_pos (Pbpos W b) (Nat.mul_pos (Ptpos W true) (totalpos (innerpos W a b)))
theorem Fails.ne {W : Rule} (h : Fails W) : (ans W).val ≠ (goalNum W : ℝ)/5000 := by
  have ha : 0 < (ans W).den := totalpos fun b => totalpos (outerpos W b)
  have hn : ((ans W).den : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  intro e
  apply h
  exact_mod_cast (div_eq_div_iff hn (by norm_num : (5000 : ℝ) ≠ 0)).mp e

theorem sumSeed (f : Seed → ℕ) : ∑ u, (f u : ℝ) = (count3 f : ℝ) := by
  let e : Seed ≃ Bool × Bool × Bool :=
    { toFun := fun u => (u 0,u 1,u 2)
      invFun := fun v => tri v.1 v.2.1 v.2.2
      left_inv := by
        intro u; funext i
        rcases i with ⟨i,h⟩
        match i with
        | 0 | 1 | 2 => rfl
        | n+3 => omega
      right_inv := by intro v; rfl }
  rw [← Equiv.sum_comp e.symm]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, count3, both, Nat.cast_add]
  rfl

/- Coordinates of the four distinguished nodes and of the relays. -/
structure Layout (n : ℕ) where
  r : R → Fin n
  inj : Function.Injective r

namespace Layout
variable {n : ℕ} (D : Layout n)
def roles := univ.image D.r
theorem mem (k) : D.r k ∈ D.roles := mem_image.mpr ⟨k,mem_univ _,rfl⟩
def size (i : Fin n) := if i ∈ D.roles then Fintype.card Bool else Fintype.card Bits
theorem sizepos (i) : 0 < D.size i := by unfold size; split <;> exact Fintype.card_pos
abbrev X := Asn D.size
def vis (k : R) : Val D.size (D.r k) ≃ Bool :=
  (Fintype.equivFinOfCardEq (by simp [size, D.mem] : Fintype.card Bool = D.size (D.r k))).symm
def hid (i : Fin n) (h : i ∉ D.roles) : Val D.size i ≃ Bits :=
  (Fintype.equivFinOfCardEq (by simp [size,h] : Fintype.card Bits = D.size i)).symm
def read (x : D.X) (k : R) := D.vis k (x (D.r k))
def put (x : D.X) (k : R) (v : Bool) := Function.update x (D.r k) ((D.vis k).symm v)
theorem read_put (x : D.X) (k : R) (v : Bool) (j : R) :
    D.read (D.put x k v) j = if j = k then v else D.read x j := by
  by_cases e : j = k
  · subst j; simp [put,read]
  · simp [put,read, e, Function.update_of_ne (D.inj.ne e)]

theorem more (p : D.X → ℝ) (x : D.X) (k : R) (s : Finset (Fin n)) (h : D.r k ∉ s) :
    marg p s x = ∑ v, marg p (insert (D.r k) s) (D.put x k v) := by
  unfold put
  rw [← sum_marg_insert p h x]
  exact (Equiv.sum_comp (D.vis k).symm (fun u =>
    marg p (insert (D.r k) s) (Function.update x (D.r k) u))).symm

theorem bindSum (f : Formula (Fin n)) (p : D.X → ℝ) (x : D.X) (k : R) (s : Finset (Fin n))
    (h : D.r k ∉ s) :
    (Formula.sum (insert (D.r k) s) f).eval p x =
      ∑ z ∈ off s x, ∑ v, f.eval p (D.put z k v) := by
  change ∑ z ∈ off (insert (D.r k) s) x, f.eval p z = _
  rw [sum_off_insert h]
  refine sum_congr rfl fun z _ => ?_
  exact (Equiv.sum_comp (D.vis k).symm (fun u => f.eval p (Function.update z (D.r k) u))).symm

theorem lastSum (f : Formula (Fin n)) (p : D.X → ℝ) (x : D.X) (k : R) :
    (Formula.sum {D.r k} f).eval p x = ∑ v, f.eval p (D.put x k v) := by
  simpa [off_empty] using D.bindSum f p x k ∅ (notMem_empty _)

theorem doubleSum (f : Formula (Fin n)) (p : D.X → ℝ) (x : D.X) :
    (Formula.sum {D.r 2, D.r 3} f).eval p x = ∑ b, ∑ a, f.eval p (D.put (D.put x 3 b) 2 a) := by
  rw [D.bindSum f p x 2 {D.r 3} (by simp [D.inj.eq_iff])]
  change ∑ z ∈ off (insert (D.r 3) ∅) x, _ = _
  rw [sum_off_insert (notMem_empty _), off_empty, sum_singleton]
  exact (Equiv.sum_comp (D.vis 3).symm (fun v => ∑ a,
    f.eval p (D.put (Function.update x (D.r 3) v) 2 a))).symm

def Full (W : Rule) (p : D.X → ℝ) := ∀ x, marg p {D.r 1,D.r 0,D.r 2,D.r 3} x =
    (P4 W (D.read x 0) (D.read x 1) (D.read x 2) (D.read x 3) : ℝ)/5000

theorem calcF (W : Rule) (p : D.X → ℝ) (h4 : D.Full W p)
    (x : D.X) (ht : D.read x 0 = true) (hy : D.read x 1 = true) :
    Safe p (F.map D.r) ∧ (F.map D.r).eval p x = (ans W).val := by
  unfold Full at h4
  have pair : ({D.r 3,D.r 0} : Finset _) = {D.r 0,D.r 3} := Finset.insert_comm _ _ (∅ : Finset (Fin n))
  have h3 (z) : marg p {D.r 0,D.r 2,D.r 3} z =
      (P3 W (D.read z 0) (D.read z 2) (D.read z 3) : ℝ)/5000 := by
    rw [D.more p z 1 _ (by simp [D.inj.eq_iff])]
    simp [h4, read_put, P3, both, add_div]
  have hab (z) : marg p {D.r 2,D.r 3} z = (Pab W (D.read z 2) (D.read z 3) : ℝ)/5000 := by
    rw [D.more p z 0 _ (by simp [D.inj.eq_iff])]
    simp [h3, read_put, Pab, both, add_div]
  have htb (z) : marg p {D.r 0,D.r 3} z = (Ptb W (D.read z 0) (D.read z 3) : ℝ)/5000 := by
    rw [D.more p z 2 _ (by simp [D.inj.eq_iff])]
    simp [Finset.insert_comm (D.r 2) (D.r 0), h3, read_put, Ptb, both, add_div]
  have hb (z) : marg p {D.r 3} z = (Pb W (D.read z 3) : ℝ)/5000 := by
    rw [D.more p z 0 _ (by simp [D.inj.eq_iff])]
    simp [htb, read_put, Pb, both, add_div]
  have h0 (z) : marg p {D.r 0} z = (Pt W (D.read z 0) : ℝ)/5000 := by
    rw [D.more p z 3 _ (by simp [D.inj.eq_iff])]
    simp [pair, htb, read_put, Pt, both, add_div]
  have he (z) : marg p ∅ z = (P0 W : ℝ)/5000 := by
    rw [D.more p z 0 _ (by simp)]
    simp [h0, read_put, P0, both, add_div]
  have nz : (5000 : ℝ) ≠ 0 := by norm_num
  simp only [F, Formula.map, image_insert, image_singleton, image_empty]
  constructor
  · simp only [Safe]
    refine ⟨fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_⟩
    · rw [hb]; exact div_ne_zero (by exact_mod_cast (Pbpos W _).ne') nz
    · rw [h0]; exact div_ne_zero (by exact_mod_cast (Ptpos W _).ne') nz
    · rw [he]; exact div_ne_zero (by exact_mod_cast (P0pos W).ne') nz
    · rw [h3]; exact div_ne_zero (by exact_mod_cast (P3pos W _ _ _).ne') nz
  · rw [doubleSum, ans, Fr.val_total _ (fun b => totalpos (outerpos W b))]
    refine Fintype.sum_congr _ _ fun b => ?_
    rw [Fr.val_total _ (outerpos W b)]
    refine Fintype.sum_congr _ _ fun a => ?_
    rw [outer, Fr.val_times, Fr.val_times, Fr.val_total _ (innerpos W a b)]
    simp only [Formula.eval_mul, Formula.eval_prob, D.lastSum, cond,
      ← Finset.insert_eq, union_empty, pair, hb, h0, he, hab, htb,
      h4, h3, div_div_div_cancel_right₀ nz, inner, Fr.val_times]
    simp [read_put, ht, hy, Fr.val]
end Layout

/- A nonempty directed path with no distinguished interior node. -/
inductive Path {n : ℕ} (D : Layout n) (G : Graph (Fin n)) (i : Fin n) : Fin n → Prop
  | edge {j} : i ∈ G j → Path D G i j
  | step {j k} : Path D G i j → j ∉ D.roles → j ∈ G k → Path D G i k

def Fork {n : ℕ} (D : Layout n) (G : Graph (Fin n)) (a b : R) :=
  ∃ i, i ∉ D.roles ∧ Path D G i (D.r a) ∧ Path D G i (D.r b)

theorem Fork.rev {n : ℕ} {D : Layout n} {G : Graph (Fin n)} {a b : R}
    (h : Fork D G a b) : Fork D G b a := by
  obtain ⟨i,p,q,s⟩ := h
  exact ⟨i,p,s,q⟩

/- One channel per role and per independent bit. At a relay, write the
locally generated bits and copy all other available channels from parents.
Channels may share any number of relays. -/
structure Net (n : ℕ) where
  D : Layout n
  G : Graph (Fin n)
  s : J → Fin n

namespace Net
variable {n : ℕ} (N : Net n)
def src : Ch → Fin n := Sum.elim N.D.r N.s
def live : Ch → Prop := Sum.elim (fun _ => True) (fun j => N.s j ∉ N.D.roles)
def link (i : Fin n) (c : Ch) := N.live c ∧ Path N.D N.G (N.src c) i
def fits (W : Rule) := ∀ k (d e : Bits),
  (∀ c, N.link (N.D.r k) c → d c = e c) → W k d = W k e

abbrev Noise (i : Fin n) := {j : J // N.s j = i} → Bool
def splitSeed : Seed ≃ ((i : Fin n) → N.Noise i) where
  toFun u _ j := u j.val
  invFun z j := z (N.s j) ⟨j,rfl⟩
  left_inv _ := rfl
  right_inv := by
    intro z; funext i j
    rcases j with ⟨j,rfl⟩; rfl

theorem back {i : Fin n} {c : Ch} (h : N.link i c) :
    ∃ j ∈ N.G i, j = N.src c ∨ j ∉ N.D.roles ∧ N.link j c := by
  rcases h with ⟨a,b⟩
  cases b with
  | edge e => exact ⟨_,e,.inl rfl⟩
  | step p f e => exact ⟨_,e,.inr ⟨f,a,p⟩⟩

def home (i : Fin n) (h : i ∈ N.D.roles) := (mem_image.mp h).choose
theorem at_home (i : Fin n) (h : i ∈ N.D.roles) : N.D.r (N.home i h) = i :=
  (mem_image.mp h).choose_spec.2
theorem home_at (k : R) (h : N.D.r k ∈ N.D.roles) : N.home (N.D.r k) h = k :=
  N.D.inj (N.at_home _ h)

def signal (x : N.D.X) (i : Fin n) (c : Ch) : Bool :=
  if h : i ∈ N.D.roles then N.D.read x (N.home i h) else N.D.hid i h (x i) c

def input (x : N.D.X) (i : Fin n) : Bits := by
  classical
  exact fun c => if h : N.link i c then N.signal x (N.back h).choose c else false

theorem input_local {x z : N.D.X} {i : Fin n} (h : ∀ j ∈ N.G i, x j = z j) :
    N.input x i = N.input z i := by
  funext c
  unfold input
  split
  next e =>
    have hj := h _ (N.back e).choose_spec.1
    unfold signal
    split
    · simp only [Layout.read]
      congr 1
      rw [N.at_home]
      exact hj
    · rw [hj]
  · rfl

def write (i : Fin n) (v : N.Noise i) (d : Bits) : Bits := fun c =>
  match c with
  | .inl _ => d c
  | .inr j => if e : N.s j = i then v ⟨j,e⟩ else d c

def ideal (w : World) (u : Seed) (i : Fin n) : Bits := by
  classical
  exact fun c => if N.link i c then join w u c else false

def fill (w : World) (u : Seed) : N.D.X := fun i =>
  if h : i ∈ N.D.roles then
    (N.at_home i h) ▸ (N.D.vis (N.home i h)).symm (w (N.home i h))
  else (N.D.hid i h).symm (N.write i (N.splitSeed u i) (N.ideal w u i))

theorem fill_at (w : World) (u : Seed) (k) :
    N.fill w u (N.D.r k) = (N.D.vis k).symm (w k) := by
  unfold fill
  rw [dite_eq_left (N.D.mem k)]
  have aux (j : R) (e : N.D.r j = N.D.r k) :
      (e ▸ (N.D.vis j).symm (w j) : Val N.D.size (N.D.r k)) = (N.D.vis k).symm (w k) := by
    obtain rfl := N.D.inj e
    rfl
  exact aux _ (N.at_home _ _)

theorem read_fill (w : World) (u : Seed) : N.D.read (N.fill w u) = w := by
  funext k
  simp [Layout.read, N.fill_at]

theorem hid_fill (w : World) (u : Seed) (i) (h : i ∉ N.D.roles) :
    N.D.hid i h (N.fill w u i) = N.write i (N.splitSeed u i) (N.ideal w u i) := by
  simp [fill,h]

theorem incoming (w : World) (u : Seed) (i) : N.input (N.fill w u) i = N.ideal w u i := by
  classical
  funext c
  unfold input ideal
  split
  next h =>
    have aux (j) (hj : j = N.src c ∨ j ∉ N.D.roles ∧ N.link j c) :
        N.signal (N.fill w u) j c = join w u c := by
      by_cases v : j ∈ N.D.roles
      · rw [signal, dite_eq_left v, N.read_fill]
        have e := hj.resolve_right (fun a => a.1 v)
        subst j
        cases c with
        | inl k => exact congrArg w (N.home_at k _)
        | inr k => exact False.elim (h.1 v)
      rw [signal, dite_eq_right v, N.hid_fill]
      cases c with
      | inl k =>
        have a := hj.resolve_left (fun e => v (e.symm ▸ N.D.mem k))
        simp [write, ideal, a.2]
      | inr k =>
        by_cases e : N.s k = j
        · simp [write,e,splitSeed,join]
        · have a := hj.resolve_left (Ne.symm e)
          simp [write,e,ideal,a.2]
    exact aux _ (N.back h).choose_spec.2
  · rfl

def consistent (u : Seed) (x : N.D.X) := ∀ i (h : i ∉ N.D.roles),
  N.D.hid i h (x i) = N.write i (N.splitSeed u i) (N.input x i)

theorem fixed (w : World) (u : Seed) : N.consistent u (N.fill w u) := by
  intro i h
  rw [N.hid_fill w u i h, N.incoming]

theorem unique (acyc : Acyclic N.G) (u : Seed) (x : N.D.X) (h : N.consistent u x) :
    x = N.fill (N.D.read x) u := by
  obtain ⟨rank, lt⟩ := acyc
  let z := N.fill (N.D.read x) u
  have hz : N.consistent u z := N.fixed _ _
  have aux (m : ℕ) (i) (l : rank i < m) : x i = z i := by
    induction m generalizing i with
    | zero => omega
    | succ m ih =>
      by_cases v : i ∈ N.D.roles
      · obtain ⟨k,_,rfl⟩ := mem_image.mp v
        simp [z, N.fill_at, Layout.read]
      apply (N.D.hid i v).injective
      rw [h i v, hz i v, N.input_local (x:=x) (z:=z) (i:=i) (fun j e => ih j (by have := lt i j e; omega))]
  funext i; exact aux _ i (Nat.lt_succ_self _)
end Net

namespace Net
variable {n : ℕ} (N : Net n)
def decode (i) (h : i ∈ N.D.roles) : Val N.D.size i ≃ Bool :=
  (N.at_home i h) ▸ N.D.vis (N.home i h)
theorem decode_vis (k) (h : N.D.r k ∈ N.D.roles) :
    N.decode (N.D.r k) h = N.D.vis k := by
  have aux (j) (e : N.D.r j = N.D.r k) :
      (e ▸ N.D.vis j : Val N.D.size (N.D.r k) ≃ Bool) = N.D.vis k := by
    obtain rfl := N.D.inj e; rfl
  exact aux _ (N.at_home _ h)

def row (W : Rule) (i : Fin n) (x : N.D.X) (v : Val N.D.size i) (z : N.Noise i) : ℝ :=
  if h : i ∈ N.D.roles then
    (wt W (N.home i h) (N.input x i) (N.decode i h v) : ℝ) / 5
  else if N.D.hid i h v = N.write i z (N.input x i) then 1 else 0

theorem row_vis (W : Rule) (k) (x : N.D.X) (v z) :
    N.row W (N.D.r k) x v z =
    (wt W k (N.input x (N.D.r k)) (N.D.vis k v) : ℝ) / 5 := by
  simp [row,N.D.mem,N.home_at,N.decode_vis]

theorem row_sum (W : Rule) (i) (x : N.D.X) (z) : ∑ v, N.row W i x v z = 1 := by
  by_cases h : i ∈ N.D.roles
  · simp only [row, dite_eq_left h]
    exact (Equiv.sum_comp (N.decode i h)
      (fun b => (wt W (N.home i h) (N.input x i) b : ℝ)/5)).trans (wt_norm ..)
  · simp only [row,dite_eq_right h]
    rw [← Equiv.sum_comp (N.D.hid i h).symm]
    simp

def q (W : Rule) : Table N.D.size := fun i x v =>
  (∑ z, N.row W i x v z) / (Fintype.card (N.Noise i) : ℝ)

theorem q_local (W : Rule) (i) (x y : N.D.X) (h : ∀ j ∈ N.G i, x j = y j) :
    N.q W i x = N.q W i y := by
  funext v
  simp only [q,row,N.input_local h]
theorem q_nn (W : Rule) (i) (x : N.D.X) (v) : 0 ≤ N.q W i x v := by
  refine div_nonneg (sum_nonneg fun z _ => ?_) (Nat.cast_nonneg _)
  unfold row
  split
  · exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
  · split <;> norm_num
theorem q_sum (W : Rule) (i) (x : N.D.X) : ∑ v, N.q W i x v = 1 := by
  unfold q
  rw [← sum_div, sum_comm]
  simp [N.row_sum]

/- With cut = true we omit the treatment factor. The margin below
will also fix the treatment value. -/
def skip (cut : Bool) (i : Fin n) := cut = true ∧ i = N.D.r 0
instance (cut : Bool) (i : Fin n) : Decidable (N.skip cut i) := by
  unfold skip; infer_instance
def factor (W : Rule) (cut : Bool) (x : N.D.X) (i) (z : N.Noise i) :=
  if N.skip cut i then (1 : ℝ) else N.row W i x (x i) z
def mass (W : Rule) (cut : Bool) (x : N.D.X) :=
  ∏ i, if N.skip cut i then 1 else N.q W i x (x i)
def term (W : Rule) (cut : Bool) (x : N.D.X) (u : Seed) :=
  ∏ i, N.factor W cut x i (N.splitSeed u i)

theorem expand (W : Rule) (cut : Bool) (x : N.D.X) :
    N.mass W cut x = (∑ u, N.term W cut x u) / 8 := by
  have eq (i) : (if N.skip cut i then 1 else N.q W i x (x i)) =
      (∑ z, N.factor W cut x i z) / (Fintype.card (N.Noise i) : ℝ) := by
    by_cases e : N.skip cut i <;> simp [factor,q,e]
  have card : (∏ i, (Fintype.card (N.Noise i) : ℝ)) = 8 := by
    rw [← Nat.cast_prod, ← Fintype.card_pi, ← Fintype.card_congr N.splitSeed]
    norm_num [Seed,J,Fintype.card_fun]
  unfold mass
  simp_rw [eq]
  rw [prod_div_distrib, card, Fintype.prod_sum, ← Equiv.sum_comp N.splitSeed]
  rfl

theorem nonzero (W : Rule) (cut : Bool) (x : N.D.X) (u : Seed)
    (h : N.term W cut x u ≠ 0) : N.consistent u x := by
  intro i hi
  by_contra ne
  have ns : ¬ N.skip cut i := fun a => hi (a.2.symm ▸ N.D.mem 0)
  exact h (prod_eq_zero (mem_univ i) (by simp [factor,ns,row,hi,ne]))

theorem on_fill (W : Rule) (ok : N.fits W) (cut : Bool) (w : World) (u : Seed) :
    N.term W cut (N.fill w u) u =
      ((if cut then act W w u else obs W w u : ℕ) : ℝ) / 625 := by
  let x := N.fill w u
  let f := fun i => N.factor W cut x i (N.splitSeed u i)
  have hv (k) : f (N.D.r k) =
      if cut = true ∧ k = 0 then 1 else (wt W k (join w u) (w k) : ℝ) / 5 := by
    have he : W k (N.input x (N.D.r k)) = W k (join w u) := by
      apply ok
      intro c h
      simp [x, N.incoming,ideal,h]
    have hw : N.D.vis k (x (N.D.r k)) = w k := congrFun (N.read_fill w u) k
    simp only [f,factor,skip,N.D.inj.eq_iff,N.row_vis,hw,wt,he]
  have he : (∏ i ∈ N.D.roles, f i) = ∏ i, f i := by
    apply prod_subset (subset_univ _)
    intro i _ hi
    have ns : ¬ N.skip cut i := fun a => hi (a.2.symm ▸ N.D.mem 0)
    have hx : N.consistent u x := N.fixed _ _
    simp [f,factor,ns,row,hi,hx i hi]
  change (∏ i, f i) = _
  rw [← he, Layout.roles, prod_image N.D.inj.injOn, Fin.prod_univ_four]
  simp only [hv]
  cases cut <;> norm_num [act, obs] <;> ring

def number (W : Rule) (cut : Bool) (w : World) :=
  count3 (fun u => if cut then act W w u else obs W w u)

theorem fibre (acyc : Acyclic N.G) (W : Rule) (ok : N.fits W) (cut : Bool) (w : World) :
    (∑ x : N.D.X with N.D.read x = w, N.mass W cut x) =
    (number W cut w : ℝ) / 5000 := by
  have one (u) : ∑ x : N.D.X with N.D.read x = w, N.term W cut x u =
      ((if cut then act W w u else obs W w u : ℕ) : ℝ) / 625 := by
    rw [sum_eq_single (N.fill w u), N.on_fill W ok]
    · intro x hx ne
      by_contra h
      apply ne
      have e := N.unique acyc u x (N.nonzero W cut x u h)
      rwa [(mem_filter.mp hx).2] at e
    · simp [N.read_fill]
  simp_rw [N.expand]
  rw [← sum_div, sum_comm]
  simp_rw [one]
  rw [← sum_div, sumSeed]
  unfold number
  ring
end Net

namespace Net
variable {n : ℕ} (N : Net n)
theorem all_four (acyc : Acyclic N.G) (W : Rule) (ok : N.fits W) (cut : Bool) (x : N.D.X) :
    marg (N.mass W cut) {N.D.r 1,N.D.r 0,N.D.r 2,N.D.r 3} x =
      (number W cut (vec (N.D.read x 0) (N.D.read x 1) (N.D.read x 2) (N.D.read x 3)) : ℝ) / 5000 := by
  rw [← N.fibre acyc W ok]
  apply sum_congr _ (fun _ _ => rfl)
  ext y
  simp only [mem_filter,mem_univ,true_and]
  simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
  constructor
  · rintro ⟨h1,h0,h2,h3⟩
    funext k
    rcases k with ⟨k,h⟩
    match k with
    | 0 => exact congrArg (N.D.vis 0) h0
    | 1 => exact congrArg (N.D.vis 1) h1
    | 2 => exact congrArg (N.D.vis 2) h2
    | 3 => exact congrArg (N.D.vis 3) h3
    | k+4 => omega
  · intro e
    exact ⟨(N.D.vis 1).injective (congrFun e 1), (N.D.vis 0).injective (congrFun e 0),
      (N.D.vis 2).injective (congrFun e 2), (N.D.vis 3).injective (congrFun e 3)⟩

theorem full (acyc : Acyclic N.G) (W : Rule) (ok : N.fits W) :
    N.D.Full W (law (N.q W)) := by
  have eq : law (N.q W) = N.mass W false := by
    funext x; simp [law,mass,skip]
  rw [eq]
  intro x
  exact N.all_four acyc W ok false x

theorem force_restrict (W : Rule) (x : N.D.X) :
    marg (forced (N.q W) (N.D.r 0) x) {N.D.r 1} x =
      marg (N.mass W true) {N.D.r 0,N.D.r 1} x := by
  have rem (z : N.D.X) : N.mass W true z = ∏ i ∈ univ \ {N.D.r 0}, N.q W i z (z i) := by
    let f := fun i => if N.skip true i then (1 : ℝ) else N.q W i z (z i)
    change ∏ i, f i = _
    rw [← prod_erase univ (a := N.D.r 0) (show f (N.D.r 0) = 1 by simp [f,skip]),
      sdiff_singleton_eq_erase]
    exact prod_congr rfl fun i h => by simp [f, skip,(mem_erase.mp h).1]
  simp only [marg, sum_filter,forced,rem,mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
  refine Fintype.sum_congr _ _ fun z => ?_
  by_cases a : z (N.D.r 0) = x (N.D.r 0) <;> simp [a]

theorem goal_eq (acyc : Acyclic N.G) (W : Rule) (ok : N.fits W) (x : N.D.X)
    (ht : N.D.read x 0 = true) (hy : N.D.read x 1 = true) :
    marg (forced (N.q W) (N.D.r 0) x) {N.D.r 1} x = (goalNum W : ℝ) / 5000 := by
  have order : ({N.D.r 2,N.D.r 3,N.D.r 0,N.D.r 1} : Finset _) =
      {N.D.r 1,N.D.r 0,N.D.r 2,N.D.r 3} := by
    ext i; simp only [mem_insert,mem_singleton]; tauto
  have each (b) :
      marg (N.mass W true) {N.D.r 3,N.D.r 0,N.D.r 1} (N.D.put x 3 b) =
      ((both fun a => count3 (act W (vec true true a b))) : ℝ) / 5000 := by
    rw [N.D.more _ _ 2 _ (by simp [N.D.inj.eq_iff])]
    simp [order,N.all_four acyc W ok,Layout.read_put,ht,hy,both,number,add_div]
  rw [N.force_restrict, N.D.more _ _ 3 _ (by simp [N.D.inj.eq_iff])]
  simp only [each,goalNum,Fintype.sum_bool,both,Nat.cast_add,add_div]

theorem exclude (acyc : Acyclic N.G)
    (hv : Formula.ValidAll N.G (F.map N.D.r) (N.D.r 0) (N.D.r 1))
    (W : Rule) (ok : N.fits W) (bad : Fails W) : False := by
  let x := N.fill (fun _ => true) (fun _ => false)
  have ht : N.D.read x 0 = true := congrFun (N.read_fill _ _) 0
  have hy : N.D.read x 1 = true := congrFun (N.read_fill _ _) 1
  obtain ⟨s,e⟩ := N.D.calcF W _ (N.full acyc W ok) x ht hy
  have h := extend_valid _ _ _ hv (N.q W) (N.q_local W) (N.q_nn W) (N.q_sum W) N.D.sizepos s x
  rw [e, N.goal_eq acyc W ok x ht hy] at h
  exact bad.ne h
end Net

/- Each lemma excludes a conjunction of paths. Lowercase pairs stand
for directed paths, capitals for forks. The checks compute only the
eight-term arithmetic discrepancy of the specified test tables. -/
def rules (t y a b : Bits → ℕ) : Rule := fun i =>
  match i.val with
  | 0 => t | 1 => y | 2 => a | _ => b
def sources {n : ℕ} (x y z : Fin n) : J → Fin n := fun j =>
  match j.val with
  | 0 => x | 1 => y | _ => z
def allows {n : ℕ} (N : Net n) (k : R) (f : Bits → ℕ) :=
  ∀ d e, (∀ c, N.link (N.D.r k) c → d c = e c) → f d = f e
theorem parts {n : ℕ} {N : Net n} {t y a b : Bits → ℕ}
    (p : allows N 0 t) (q : allows N 1 y) (s : allows N 2 a) (u : allows N 3 b) :
    N.fits (rules t y a b) := by
  rintro ⟨i,h⟩
  match i with
  | 0 => exact p
  | 1 => exact q
  | 2 => exact s
  | 3 => exact u
  | i+4 => omega

section
variable {n : ℕ} {D : Layout n} {G : Graph (Fin n)}
  (acyc : Acyclic G) (hv : Formula.ValidAll G (F.map D.r) (D.r 0) (D.r 1))
include acyc hv

theorem block_ty
    (hty : Path D G (D.r 0) (D.r 1))
    : False := by
  let N : Net n := ⟨D, G, sources (D.r 0) (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun _ => 0)
    (fun d => (d (.inl 0)).toNat)
    (fun _ => 0)
    (fun _ => 0)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inl 0) ⟨trivial,hty⟩]
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ => rfl

theorem block_ta_ya
    (hta : Path D G (D.r 0) (D.r 2))
    (hya : Path D G (D.r 1) (D.r 2))
    : False := by
  let N : Net n := ⟨D, G, sources (D.r 0) (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun _ => 0)
    (fun _ => 0)
    (fun d => (d (.inl 0)).toNat + (d (.inl 1)).toNat)
    (fun _ => 0)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inl 0) ⟨trivial,hta⟩, h (.inl 1) ⟨trivial,hya⟩]
  · exact fun _ _ _ => rfl

theorem block_ta_ay
    (hta : Path D G (D.r 0) (D.r 2))
    (hay : Path D G (D.r 2) (D.r 1))
    : False := by
  let N : Net n := ⟨D, G, sources (D.r 0) (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun _ => 0)
    (fun d => (d (.inl 2)).toNat)
    (fun d => (d (.inl 0)).toNat)
    (fun _ => 0)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hay⟩]
  · intro d e h; simp only [h (.inl 0) ⟨trivial,hta⟩]
  · exact fun _ _ _ => rfl

theorem block_ta_YA
    (hta : Path D G (D.r 0) (D.r 2))
    (hYA : Fork D G 1 2)
    : False := by
  obtain ⟨iYA, nYA, lYA, rYA⟩ := hYA
  let N : Net n := ⟨D, G, sources iYA (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun _ => 0)
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inl 0)).toNat + (d (.inr 0)).toNat)
    (fun _ => 0)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inr 0) ⟨nYA,lYA⟩]
  · intro d e h; simp only [h (.inl 0) ⟨trivial,hta⟩, h (.inr 0) ⟨nYA,rYA⟩]
  · exact fun _ _ _ => rfl

theorem block_tb_yb
    (htb : Path D G (D.r 0) (D.r 3))
    (hyb : Path D G (D.r 1) (D.r 3))
    : False := by
  let N : Net n := ⟨D, G, sources (D.r 0) (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun _ => 0)
    (fun _ => 0)
    (fun _ => 0)
    (fun d => (d (.inl 0)).toNat + (d (.inl 1)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inl 0) ⟨trivial,htb⟩, h (.inl 1) ⟨trivial,hyb⟩]

theorem block_tb_YB
    (htb : Path D G (D.r 0) (D.r 3))
    (hYB : Fork D G 1 3)
    : False := by
  obtain ⟨iYB, nYB, lYB, rYB⟩ := hYB
  let N : Net n := ⟨D, G, sources iYB (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun _ => 0)
    (fun d => (d (.inr 0)).toNat)
    (fun _ => 0)
    (fun d => (d (.inl 0)).toNat + (d (.inr 0)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inr 0) ⟨nYB,lYB⟩]
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inl 0) ⟨trivial,htb⟩, h (.inr 0) ⟨nYB,rYB⟩]

theorem block_yt_ya
    (hyt : Path D G (D.r 1) (D.r 0))
    (hya : Path D G (D.r 1) (D.r 2))
    : False := by
  let N : Net n := ⟨D, G, sources (D.r 0) (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 1)).toNat)
    (fun _ => 0)
    (fun d => (d (.inl 1)).toNat)
    (fun _ => 0)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 1) ⟨trivial,hyt⟩]
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inl 1) ⟨trivial,hya⟩]
  · exact fun _ _ _ => rfl

theorem block_yt_yb
    (hyt : Path D G (D.r 1) (D.r 0))
    (hyb : Path D G (D.r 1) (D.r 3))
    : False := by
  let N : Net n := ⟨D, G, sources (D.r 0) (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 1)).toNat)
    (fun _ => 0)
    (fun _ => 0)
    (fun d => (d (.inl 1)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 1) ⟨trivial,hyt⟩]
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inl 1) ⟨trivial,hyb⟩]

theorem block_yt_at
    (hyt : Path D G (D.r 1) (D.r 0))
    (hat : Path D G (D.r 2) (D.r 0))
    : False := by
  let N : Net n := ⟨D, G, sources (D.r 0) (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 1)).toNat + (d (.inl 2)).toNat)
    (fun _ => 0)
    (fun _ => 0)
    (fun _ => 0)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 1) ⟨trivial,hyt⟩, h (.inl 2) ⟨trivial,hat⟩]
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ => rfl

theorem block_yt_ay
    (hyt : Path D G (D.r 1) (D.r 0))
    (hay : Path D G (D.r 2) (D.r 1))
    : False := by
  let N : Net n := ⟨D, G, sources (D.r 0) (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 1)).toNat)
    (fun d => (d (.inl 2)).toNat)
    (fun _ => 0)
    (fun _ => 0)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 1) ⟨trivial,hyt⟩]
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hay⟩]
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ => rfl

theorem block_yt_bt
    (hyt : Path D G (D.r 1) (D.r 0))
    (hbt : Path D G (D.r 3) (D.r 0))
    : False := by
  let N : Net n := ⟨D, G, sources (D.r 0) (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 1)).toNat + (d (.inl 3)).toNat)
    (fun _ => 0)
    (fun _ => 0)
    (fun _ => 0)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 1) ⟨trivial,hyt⟩, h (.inl 3) ⟨trivial,hbt⟩]
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ => rfl

theorem block_yt_by
    (hyt : Path D G (D.r 1) (D.r 0))
    (hby : Path D G (D.r 3) (D.r 1))
    : False := by
  let N : Net n := ⟨D, G, sources (D.r 0) (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 1)).toNat)
    (fun d => (d (.inl 3)).toNat)
    (fun _ => 0)
    (fun _ => 0)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 1) ⟨trivial,hyt⟩]
  · intro d e h; simp only [h (.inl 3) ⟨trivial,hby⟩]
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ => rfl

theorem block_yt_TA
    (hyt : Path D G (D.r 1) (D.r 0))
    (hTA : Fork D G 0 2)
    : False := by
  obtain ⟨iTA, nTA, lTA, rTA⟩ := hTA
  let N : Net n := ⟨D, G, sources iTA (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 1)).toNat + (d (.inr 0)).toNat)
    (fun _ => 0)
    (fun d => (d (.inr 0)).toNat)
    (fun _ => 0)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 1) ⟨trivial,hyt⟩, h (.inr 0) ⟨nTA,lTA⟩]
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inr 0) ⟨nTA,rTA⟩]
  · exact fun _ _ _ => rfl

theorem block_yt_TB
    (hyt : Path D G (D.r 1) (D.r 0))
    (hTB : Fork D G 0 3)
    : False := by
  obtain ⟨iTB, nTB, lTB, rTB⟩ := hTB
  let N : Net n := ⟨D, G, sources iTB (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 1)).toNat + (d (.inr 0)).toNat)
    (fun _ => 0)
    (fun _ => 0)
    (fun d => (d (.inr 0)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 1) ⟨trivial,hyt⟩, h (.inr 0) ⟨nTB,lTB⟩]
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inr 0) ⟨nTB,rTB⟩]

theorem block_yt_YA
    (hyt : Path D G (D.r 1) (D.r 0))
    (hYA : Fork D G 1 2)
    : False := by
  obtain ⟨iYA, nYA, lYA, rYA⟩ := hYA
  let N : Net n := ⟨D, G, sources iYA (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 1)).toNat)
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inr 0)).toNat)
    (fun _ => 0)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 1) ⟨trivial,hyt⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nYA,lYA⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nYA,rYA⟩]
  · exact fun _ _ _ => rfl

theorem block_yt_YB
    (hyt : Path D G (D.r 1) (D.r 0))
    (hYB : Fork D G 1 3)
    : False := by
  obtain ⟨iYB, nYB, lYB, rYB⟩ := hYB
  let N : Net n := ⟨D, G, sources iYB (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 1)).toNat)
    (fun d => (d (.inr 0)).toNat)
    (fun _ => 0)
    (fun d => (d (.inr 0)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 1) ⟨trivial,hyt⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nYB,lYB⟩]
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inr 0) ⟨nYB,rYB⟩]

theorem block_ya_TY
    (hya : Path D G (D.r 1) (D.r 2))
    (hTY : Fork D G 0 1)
    : False := by
  obtain ⟨iTY, nTY, lTY, rTY⟩ := hTY
  let N : Net n := ⟨D, G, sources iTY (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inl 1)).toNat)
    (fun _ => 0)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inr 0) ⟨nTY,lTY⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nTY,rTY⟩]
  · intro d e h; simp only [h (.inl 1) ⟨trivial,hya⟩]
  · exact fun _ _ _ => rfl

theorem block_ya_TA
    (hya : Path D G (D.r 1) (D.r 2))
    (hTA : Fork D G 0 2)
    : False := by
  obtain ⟨iTA, nTA, lTA, rTA⟩ := hTA
  let N : Net n := ⟨D, G, sources iTA (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inr 0)).toNat)
    (fun _ => 0)
    (fun d => (d (.inl 1)).toNat + (d (.inr 0)).toNat)
    (fun _ => 0)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inr 0) ⟨nTA,lTA⟩]
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inl 1) ⟨trivial,hya⟩, h (.inr 0) ⟨nTA,rTA⟩]
  · exact fun _ _ _ => rfl

theorem block_yb_bt
    (hyb : Path D G (D.r 1) (D.r 3))
    (hbt : Path D G (D.r 3) (D.r 0))
    : False := by
  let N : Net n := ⟨D, G, sources (D.r 0) (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 3)).toNat)
    (fun _ => 0)
    (fun _ => 0)
    (fun d => (d (.inl 1)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 3) ⟨trivial,hbt⟩]
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inl 1) ⟨trivial,hyb⟩]

theorem block_yb_TY
    (hyb : Path D G (D.r 1) (D.r 3))
    (hTY : Fork D G 0 1)
    : False := by
  obtain ⟨iTY, nTY, lTY, rTY⟩ := hTY
  let N : Net n := ⟨D, G, sources iTY (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inr 0)).toNat)
    (fun _ => 0)
    (fun d => (d (.inl 1)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inr 0) ⟨nTY,lTY⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nTY,rTY⟩]
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inl 1) ⟨trivial,hyb⟩]

theorem block_yb_TB
    (hyb : Path D G (D.r 1) (D.r 3))
    (hTB : Fork D G 0 3)
    : False := by
  obtain ⟨iTB, nTB, lTB, rTB⟩ := hTB
  let N : Net n := ⟨D, G, sources iTB (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inr 0)).toNat)
    (fun _ => 0)
    (fun _ => 0)
    (fun d => (d (.inl 1)).toNat + (d (.inr 0)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inr 0) ⟨nTB,lTB⟩]
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inl 1) ⟨trivial,hyb⟩, h (.inr 0) ⟨nTB,rTB⟩]

theorem block_at_TY
    (hat : Path D G (D.r 2) (D.r 0))
    (hTY : Fork D G 0 1)
    : False := by
  obtain ⟨iTY, nTY, lTY, rTY⟩ := hTY
  let N : Net n := ⟨D, G, sources iTY (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 2)).toNat + (d (.inr 0)).toNat)
    (fun d => (d (.inr 0)).toNat)
    (fun _ => 0)
    (fun _ => 0)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hat⟩, h (.inr 0) ⟨nTY,lTY⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nTY,rTY⟩]
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ => rfl

theorem block_bt_by
    (hbt : Path D G (D.r 3) (D.r 0))
    (hby : Path D G (D.r 3) (D.r 1))
    : False := by
  let N : Net n := ⟨D, G, sources (D.r 0) (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 3)).toNat)
    (fun d => (d (.inl 3)).toNat)
    (fun _ => 0)
    (fun _ => 0)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 3) ⟨trivial,hbt⟩]
  · intro d e h; simp only [h (.inl 3) ⟨trivial,hby⟩]
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ => rfl

theorem block_bt_TY
    (hbt : Path D G (D.r 3) (D.r 0))
    (hTY : Fork D G 0 1)
    : False := by
  obtain ⟨iTY, nTY, lTY, rTY⟩ := hTY
  let N : Net n := ⟨D, G, sources iTY (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 3)).toNat + (d (.inr 0)).toNat)
    (fun d => (d (.inr 0)).toNat)
    (fun _ => 0)
    (fun _ => 0)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 3) ⟨trivial,hbt⟩, h (.inr 0) ⟨nTY,lTY⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nTY,rTY⟩]
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ => rfl

theorem block_bt_YB
    (hbt : Path D G (D.r 3) (D.r 0))
    (hYB : Fork D G 1 3)
    : False := by
  obtain ⟨iYB, nYB, lYB, rYB⟩ := hYB
  let N : Net n := ⟨D, G, sources iYB (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 3)).toNat)
    (fun d => (d (.inr 0)).toNat)
    (fun _ => 0)
    (fun d => (d (.inr 0)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 3) ⟨trivial,hbt⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nYB,lYB⟩]
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inr 0) ⟨nYB,rYB⟩]

theorem block_by_TB
    (hby : Path D G (D.r 3) (D.r 1))
    (hTB : Fork D G 0 3)
    : False := by
  obtain ⟨iTB, nTB, lTB, rTB⟩ := hTB
  let N : Net n := ⟨D, G, sources iTB (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inl 3)).toNat)
    (fun _ => 0)
    (fun d => (d (.inr 0)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inr 0) ⟨nTB,lTB⟩]
  · intro d e h; simp only [h (.inl 3) ⟨trivial,hby⟩]
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inr 0) ⟨nTB,rTB⟩]

theorem block_TY_TA
    (hTY : Fork D G 0 1)
    (hTA : Fork D G 0 2)
    : False := by
  obtain ⟨iTY, nTY, lTY, rTY⟩ := hTY
  obtain ⟨iTA, nTA, lTA, rTA⟩ := hTA
  let N : Net n := ⟨D, G, sources iTY iTA (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inr 0)).toNat + (d (.inr 1)).toNat)
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inr 1)).toNat)
    (fun _ => 0)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inr 0) ⟨nTY,lTY⟩, h (.inr 1) ⟨nTA,lTA⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nTY,rTY⟩]
  · intro d e h; simp only [h (.inr 1) ⟨nTA,rTA⟩]
  · exact fun _ _ _ => rfl

theorem block_TY_TB
    (hTY : Fork D G 0 1)
    (hTB : Fork D G 0 3)
    : False := by
  obtain ⟨iTY, nTY, lTY, rTY⟩ := hTY
  obtain ⟨iTB, nTB, lTB, rTB⟩ := hTB
  let N : Net n := ⟨D, G, sources iTY iTB (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inr 0)).toNat + (d (.inr 1)).toNat)
    (fun d => (d (.inr 0)).toNat)
    (fun _ => 0)
    (fun d => (d (.inr 1)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inr 0) ⟨nTY,lTY⟩, h (.inr 1) ⟨nTB,lTB⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nTY,rTY⟩]
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inr 1) ⟨nTB,rTB⟩]

theorem block_TA_YA
    (hTA : Fork D G 0 2)
    (hYA : Fork D G 1 2)
    : False := by
  obtain ⟨iTA, nTA, lTA, rTA⟩ := hTA
  obtain ⟨iYA, nYA, lYA, rYA⟩ := hYA
  let N : Net n := ⟨D, G, sources iTA iYA (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inr 1)).toNat)
    (fun d => (d (.inr 0)).toNat + (d (.inr 1)).toNat)
    (fun _ => 0)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inr 0) ⟨nTA,lTA⟩]
  · intro d e h; simp only [h (.inr 1) ⟨nYA,lYA⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nTA,rTA⟩, h (.inr 1) ⟨nYA,rYA⟩]
  · exact fun _ _ _ => rfl

theorem block_TB_YB
    (hTB : Fork D G 0 3)
    (hYB : Fork D G 1 3)
    : False := by
  obtain ⟨iTB, nTB, lTB, rTB⟩ := hTB
  obtain ⟨iYB, nYB, lYB, rYB⟩ := hYB
  let N : Net n := ⟨D, G, sources iTB iYB (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inr 1)).toNat)
    (fun _ => 0)
    (fun d => (d (.inr 0)).toNat + (d (.inr 1)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inr 0) ⟨nTB,lTB⟩]
  · intro d e h; simp only [h (.inr 1) ⟨nYB,lYB⟩]
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inr 0) ⟨nTB,rTB⟩, h (.inr 1) ⟨nYB,rYB⟩]

theorem block_ta_yb_ab
    (hta : Path D G (D.r 0) (D.r 2))
    (hyb : Path D G (D.r 1) (D.r 3))
    (hab : Path D G (D.r 2) (D.r 3))
    : False := by
  let N : Net n := ⟨D, G, sources (D.r 0) (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun _ => 0)
    (fun _ => 0)
    (fun d => (d (.inl 0)).toNat)
    (fun d => (d (.inl 1)).toNat + (d (.inl 2)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inl 0) ⟨trivial,hta⟩]
  · intro d e h; simp only [h (.inl 1) ⟨trivial,hyb⟩, h (.inl 2) ⟨trivial,hab⟩]

theorem block_ta_yb_AB
    (hta : Path D G (D.r 0) (D.r 2))
    (hyb : Path D G (D.r 1) (D.r 3))
    (hAB : Fork D G 2 3)
    : False := by
  obtain ⟨iAB, nAB, lAB, rAB⟩ := hAB
  let N : Net n := ⟨D, G, sources iAB (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun _ => 0)
    (fun _ => 0)
    (fun d => (d (.inl 0)).toNat + (d (.inr 0)).toNat)
    (fun d => (d (.inl 1)).toNat + (d (.inr 0)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inl 0) ⟨trivial,hta⟩, h (.inr 0) ⟨nAB,lAB⟩]
  · intro d e h; simp only [h (.inl 1) ⟨trivial,hyb⟩, h (.inr 0) ⟨nAB,rAB⟩]

theorem block_ta_ab_YB
    (hta : Path D G (D.r 0) (D.r 2))
    (hab : Path D G (D.r 2) (D.r 3))
    (hYB : Fork D G 1 3)
    : False := by
  obtain ⟨iYB, nYB, lYB, rYB⟩ := hYB
  let N : Net n := ⟨D, G, sources iYB (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun _ => 0)
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inl 0)).toNat)
    (fun d => (d (.inl 2)).toNat + (d (.inr 0)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inr 0) ⟨nYB,lYB⟩]
  · intro d e h; simp only [h (.inl 0) ⟨trivial,hta⟩]
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hab⟩, h (.inr 0) ⟨nYB,rYB⟩]

theorem block_ta_YB_AB
    (hta : Path D G (D.r 0) (D.r 2))
    (hYB : Fork D G 1 3)
    (hAB : Fork D G 2 3)
    : False := by
  obtain ⟨iYB, nYB, lYB, rYB⟩ := hYB
  obtain ⟨iAB, nAB, lAB, rAB⟩ := hAB
  let N : Net n := ⟨D, G, sources iYB iAB (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun _ => 0)
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inl 0)).toNat + (d (.inr 1)).toNat)
    (fun d => (d (.inr 0)).toNat + (d (.inr 1)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inr 0) ⟨nYB,lYB⟩]
  · intro d e h; simp only [h (.inl 0) ⟨trivial,hta⟩, h (.inr 1) ⟨nAB,lAB⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nYB,rYB⟩, h (.inr 1) ⟨nAB,rAB⟩]

theorem block_tb_ya_at
    (htb : Path D G (D.r 0) (D.r 3))
    (hya : Path D G (D.r 1) (D.r 2))
    (hat : Path D G (D.r 2) (D.r 0))
    : False := by
  let N : Net n := ⟨D, G, sources (D.r 0) (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 2)).toNat)
    (fun _ => 0)
    (fun d => (d (.inl 1)).toNat)
    (fun d => (d (.inl 0)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hat⟩]
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inl 1) ⟨trivial,hya⟩]
  · intro d e h; simp only [h (.inl 0) ⟨trivial,htb⟩]

theorem block_tb_ya_ab
    (htb : Path D G (D.r 0) (D.r 3))
    (hya : Path D G (D.r 1) (D.r 2))
    (hab : Path D G (D.r 2) (D.r 3))
    : False := by
  let N : Net n := ⟨D, G, sources (D.r 0) (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun _ => 0)
    (fun _ => 0)
    (fun d => (d (.inl 1)).toNat)
    (fun d => (d (.inl 0)).toNat + (d (.inl 2)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inl 1) ⟨trivial,hya⟩]
  · intro d e h; simp only [h (.inl 0) ⟨trivial,htb⟩, h (.inl 2) ⟨trivial,hab⟩]

theorem block_tb_ya_AB
    (htb : Path D G (D.r 0) (D.r 3))
    (hya : Path D G (D.r 1) (D.r 2))
    (hAB : Fork D G 2 3)
    : False := by
  obtain ⟨iAB, nAB, lAB, rAB⟩ := hAB
  let N : Net n := ⟨D, G, sources iAB (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun _ => 0)
    (fun _ => 0)
    (fun d => (d (.inl 1)).toNat + (d (.inr 0)).toNat)
    (fun d => (d (.inl 0)).toNat + (d (.inr 0)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inl 1) ⟨trivial,hya⟩, h (.inr 0) ⟨nAB,lAB⟩]
  · intro d e h; simp only [h (.inl 0) ⟨trivial,htb⟩, h (.inr 0) ⟨nAB,rAB⟩]

theorem block_tb_at_ay
    (htb : Path D G (D.r 0) (D.r 3))
    (hat : Path D G (D.r 2) (D.r 0))
    (hay : Path D G (D.r 2) (D.r 1))
    : False := by
  let N : Net n := ⟨D, G, sources (D.r 0) (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 2)).toNat)
    (fun d => (d (.inl 2)).toNat)
    (fun _ => 0)
    (fun d => (d (.inl 0)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hat⟩]
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hay⟩]
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inl 0) ⟨trivial,htb⟩]

theorem block_tb_at_YA
    (htb : Path D G (D.r 0) (D.r 3))
    (hat : Path D G (D.r 2) (D.r 0))
    (hYA : Fork D G 1 2)
    : False := by
  obtain ⟨iYA, nYA, lYA, rYA⟩ := hYA
  let N : Net n := ⟨D, G, sources iYA (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 2)).toNat)
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inl 0)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hat⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nYA,lYA⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nYA,rYA⟩]
  · intro d e h; simp only [h (.inl 0) ⟨trivial,htb⟩]

theorem block_tb_ay_ab
    (htb : Path D G (D.r 0) (D.r 3))
    (hay : Path D G (D.r 2) (D.r 1))
    (hab : Path D G (D.r 2) (D.r 3))
    : False := by
  let N : Net n := ⟨D, G, sources (D.r 0) (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun _ => 0)
    (fun d => (d (.inl 2)).toNat)
    (fun _ => 0)
    (fun d => (d (.inl 0)).toNat + (d (.inl 2)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hay⟩]
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inl 0) ⟨trivial,htb⟩, h (.inl 2) ⟨trivial,hab⟩]

theorem block_tb_ay_TA
    (htb : Path D G (D.r 0) (D.r 3))
    (hay : Path D G (D.r 2) (D.r 1))
    (hTA : Fork D G 0 2)
    : False := by
  obtain ⟨iTA, nTA, lTA, rTA⟩ := hTA
  let N : Net n := ⟨D, G, sources iTA (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inl 2)).toNat)
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inl 0)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inr 0) ⟨nTA,lTA⟩]
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hay⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nTA,rTA⟩]
  · intro d e h; simp only [h (.inl 0) ⟨trivial,htb⟩]

theorem block_tb_ay_AB
    (htb : Path D G (D.r 0) (D.r 3))
    (hay : Path D G (D.r 2) (D.r 1))
    (hAB : Fork D G 2 3)
    : False := by
  obtain ⟨iAB, nAB, lAB, rAB⟩ := hAB
  let N : Net n := ⟨D, G, sources iAB (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun _ => 0)
    (fun d => (d (.inl 2)).toNat)
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inl 0)).toNat + (d (.inr 0)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hay⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nAB,lAB⟩]
  · intro d e h; simp only [h (.inl 0) ⟨trivial,htb⟩, h (.inr 0) ⟨nAB,rAB⟩]

theorem block_tb_ab_YA
    (htb : Path D G (D.r 0) (D.r 3))
    (hab : Path D G (D.r 2) (D.r 3))
    (hYA : Fork D G 1 2)
    : False := by
  obtain ⟨iYA, nYA, lYA, rYA⟩ := hYA
  let N : Net n := ⟨D, G, sources iYA (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun _ => 0)
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inl 0)).toNat + (d (.inl 2)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inr 0) ⟨nYA,lYA⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nYA,rYA⟩]
  · intro d e h; simp only [h (.inl 0) ⟨trivial,htb⟩, h (.inl 2) ⟨trivial,hab⟩]

theorem block_tb_YA_AB
    (htb : Path D G (D.r 0) (D.r 3))
    (hYA : Fork D G 1 2)
    (hAB : Fork D G 2 3)
    : False := by
  obtain ⟨iYA, nYA, lYA, rYA⟩ := hYA
  obtain ⟨iAB, nAB, lAB, rAB⟩ := hAB
  let N : Net n := ⟨D, G, sources iYA iAB (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun _ => 0)
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inr 0)).toNat + (d (.inr 1)).toNat)
    (fun d => (d (.inl 0)).toNat + (d (.inr 1)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inr 0) ⟨nYA,lYA⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nYA,rYA⟩, h (.inr 1) ⟨nAB,lAB⟩]
  · intro d e h; simp only [h (.inl 0) ⟨trivial,htb⟩, h (.inr 1) ⟨nAB,rAB⟩]

theorem block_ya_yb_at
    (hya : Path D G (D.r 1) (D.r 2))
    (hyb : Path D G (D.r 1) (D.r 3))
    (hat : Path D G (D.r 2) (D.r 0))
    : False := by
  let N : Net n := ⟨D, G, sources (D.r 0) (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 2)).toNat)
    (fun _ => 0)
    (fun d => (d (.inl 1)).toNat)
    (fun d => (d (.inl 1)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hat⟩]
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inl 1) ⟨trivial,hya⟩]
  · intro d e h; simp only [h (.inl 1) ⟨trivial,hyb⟩]

theorem block_ya_at_ab
    (hya : Path D G (D.r 1) (D.r 2))
    (hat : Path D G (D.r 2) (D.r 0))
    (hab : Path D G (D.r 2) (D.r 3))
    : False := by
  let N : Net n := ⟨D, G, sources (D.r 0) (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 2)).toNat)
    (fun _ => 0)
    (fun d => (d (.inl 1)).toNat)
    (fun d => (d (.inl 2)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hat⟩]
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inl 1) ⟨trivial,hya⟩]
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hab⟩]

theorem block_ya_at_by
    (hya : Path D G (D.r 1) (D.r 2))
    (hat : Path D G (D.r 2) (D.r 0))
    (hby : Path D G (D.r 3) (D.r 1))
    : False := by
  let N : Net n := ⟨D, G, sources (D.r 0) (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 2)).toNat)
    (fun d => (d (.inl 3)).toNat)
    (fun d => (d (.inl 1)).toNat)
    (fun _ => 0)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hat⟩]
  · intro d e h; simp only [h (.inl 3) ⟨trivial,hby⟩]
  · intro d e h; simp only [h (.inl 1) ⟨trivial,hya⟩]
  · exact fun _ _ _ => rfl

theorem block_ya_at_YB
    (hya : Path D G (D.r 1) (D.r 2))
    (hat : Path D G (D.r 2) (D.r 0))
    (hYB : Fork D G 1 3)
    : False := by
  obtain ⟨iYB, nYB, lYB, rYB⟩ := hYB
  let N : Net n := ⟨D, G, sources iYB (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 2)).toNat)
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inl 1)).toNat)
    (fun d => (d (.inr 0)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hat⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nYB,lYB⟩]
  · intro d e h; simp only [h (.inl 1) ⟨trivial,hya⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nYB,rYB⟩]

theorem block_ya_ab_bt
    (hya : Path D G (D.r 1) (D.r 2))
    (hab : Path D G (D.r 2) (D.r 3))
    (hbt : Path D G (D.r 3) (D.r 0))
    : False := by
  let N : Net n := ⟨D, G, sources (D.r 0) (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 3)).toNat)
    (fun _ => 0)
    (fun d => (d (.inl 1)).toNat)
    (fun d => (d (.inl 2)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 3) ⟨trivial,hbt⟩]
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inl 1) ⟨trivial,hya⟩]
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hab⟩]

theorem block_ya_ab_TB
    (hya : Path D G (D.r 1) (D.r 2))
    (hab : Path D G (D.r 2) (D.r 3))
    (hTB : Fork D G 0 3)
    : False := by
  obtain ⟨iTB, nTB, lTB, rTB⟩ := hTB
  let N : Net n := ⟨D, G, sources iTB (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inr 0)).toNat)
    (fun _ => 0)
    (fun d => (d (.inl 1)).toNat)
    (fun d => (d (.inl 2)).toNat + (d (.inr 0)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inr 0) ⟨nTB,lTB⟩]
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inl 1) ⟨trivial,hya⟩]
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hab⟩, h (.inr 0) ⟨nTB,rTB⟩]

theorem block_ya_TB_AB
    (hya : Path D G (D.r 1) (D.r 2))
    (hTB : Fork D G 0 3)
    (hAB : Fork D G 2 3)
    : False := by
  obtain ⟨iTB, nTB, lTB, rTB⟩ := hTB
  obtain ⟨iAB, nAB, lAB, rAB⟩ := hAB
  let N : Net n := ⟨D, G, sources iTB iAB (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inr 0)).toNat)
    (fun _ => 0)
    (fun d => (d (.inl 1)).toNat + (d (.inr 1)).toNat)
    (fun d => (d (.inr 0)).toNat + (d (.inr 1)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inr 0) ⟨nTB,lTB⟩]
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inl 1) ⟨trivial,hya⟩, h (.inr 1) ⟨nAB,lAB⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nTB,rTB⟩, h (.inr 1) ⟨nAB,rAB⟩]

theorem block_yb_at_ay
    (hyb : Path D G (D.r 1) (D.r 3))
    (hat : Path D G (D.r 2) (D.r 0))
    (hay : Path D G (D.r 2) (D.r 1))
    : False := by
  let N : Net n := ⟨D, G, sources (D.r 0) (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 2)).toNat)
    (fun d => (d (.inl 2)).toNat)
    (fun _ => 0)
    (fun d => (d (.inl 1)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hat⟩]
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hay⟩]
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inl 1) ⟨trivial,hyb⟩]

theorem block_yb_at_ab
    (hyb : Path D G (D.r 1) (D.r 3))
    (hat : Path D G (D.r 2) (D.r 0))
    (hab : Path D G (D.r 2) (D.r 3))
    : False := by
  let N : Net n := ⟨D, G, sources (D.r 0) (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 2)).toNat)
    (fun _ => 0)
    (fun _ => 0)
    (fun d => (d (.inl 1)).toNat + (d (.inl 2)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hat⟩]
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inl 1) ⟨trivial,hyb⟩, h (.inl 2) ⟨trivial,hab⟩]

theorem block_yb_at_ba
    (hyb : Path D G (D.r 1) (D.r 3))
    (hat : Path D G (D.r 2) (D.r 0))
    (hba : Path D G (D.r 3) (D.r 2))
    : False := by
  let N : Net n := ⟨D, G, sources (D.r 0) (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 2)).toNat)
    (fun _ => 0)
    (fun d => (d (.inl 3)).toNat)
    (fun d => (d (.inl 1)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hat⟩]
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inl 3) ⟨trivial,hba⟩]
  · intro d e h; simp only [h (.inl 1) ⟨trivial,hyb⟩]

theorem block_yb_at_YA
    (hyb : Path D G (D.r 1) (D.r 3))
    (hat : Path D G (D.r 2) (D.r 0))
    (hYA : Fork D G 1 2)
    : False := by
  obtain ⟨iYA, nYA, lYA, rYA⟩ := hYA
  let N : Net n := ⟨D, G, sources iYA (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 2)).toNat)
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inl 1)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hat⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nYA,lYA⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nYA,rYA⟩]
  · intro d e h; simp only [h (.inl 1) ⟨trivial,hyb⟩]

theorem block_yb_at_AB
    (hyb : Path D G (D.r 1) (D.r 3))
    (hat : Path D G (D.r 2) (D.r 0))
    (hAB : Fork D G 2 3)
    : False := by
  obtain ⟨iAB, nAB, lAB, rAB⟩ := hAB
  let N : Net n := ⟨D, G, sources iAB (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 2)).toNat)
    (fun _ => 0)
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inl 1)).toNat + (d (.inr 0)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hat⟩]
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inr 0) ⟨nAB,lAB⟩]
  · intro d e h; simp only [h (.inl 1) ⟨trivial,hyb⟩, h (.inr 0) ⟨nAB,rAB⟩]

theorem block_yb_ay_TA
    (hyb : Path D G (D.r 1) (D.r 3))
    (hay : Path D G (D.r 2) (D.r 1))
    (hTA : Fork D G 0 2)
    : False := by
  obtain ⟨iTA, nTA, lTA, rTA⟩ := hTA
  let N : Net n := ⟨D, G, sources iTA (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inl 2)).toNat)
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inl 1)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inr 0) ⟨nTA,lTA⟩]
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hay⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nTA,rTA⟩]
  · intro d e h; simp only [h (.inl 1) ⟨trivial,hyb⟩]

theorem block_yb_ab_TA
    (hyb : Path D G (D.r 1) (D.r 3))
    (hab : Path D G (D.r 2) (D.r 3))
    (hTA : Fork D G 0 2)
    : False := by
  obtain ⟨iTA, nTA, lTA, rTA⟩ := hTA
  let N : Net n := ⟨D, G, sources iTA (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inr 0)).toNat)
    (fun _ => 0)
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inl 1)).toNat + (d (.inl 2)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inr 0) ⟨nTA,lTA⟩]
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inr 0) ⟨nTA,rTA⟩]
  · intro d e h; simp only [h (.inl 1) ⟨trivial,hyb⟩, h (.inl 2) ⟨trivial,hab⟩]

theorem block_yb_TA_AB
    (hyb : Path D G (D.r 1) (D.r 3))
    (hTA : Fork D G 0 2)
    (hAB : Fork D G 2 3)
    : False := by
  obtain ⟨iTA, nTA, lTA, rTA⟩ := hTA
  obtain ⟨iAB, nAB, lAB, rAB⟩ := hAB
  let N : Net n := ⟨D, G, sources iTA iAB (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inr 0)).toNat)
    (fun _ => 0)
    (fun d => (d (.inr 0)).toNat + (d (.inr 1)).toNat)
    (fun d => (d (.inl 1)).toNat + (d (.inr 1)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inr 0) ⟨nTA,lTA⟩]
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inr 0) ⟨nTA,rTA⟩, h (.inr 1) ⟨nAB,lAB⟩]
  · intro d e h; simp only [h (.inl 1) ⟨trivial,hyb⟩, h (.inr 1) ⟨nAB,rAB⟩]

theorem block_at_ay_ab
    (hat : Path D G (D.r 2) (D.r 0))
    (hay : Path D G (D.r 2) (D.r 1))
    (hab : Path D G (D.r 2) (D.r 3))
    : False := by
  let N : Net n := ⟨D, G, sources (D.r 0) (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 2)).toNat)
    (fun d => (d (.inl 2)).toNat)
    (fun _ => 0)
    (fun d => (d (.inl 2)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hat⟩]
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hay⟩]
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hab⟩]

theorem block_at_ay_ba
    (hat : Path D G (D.r 2) (D.r 0))
    (hay : Path D G (D.r 2) (D.r 1))
    (hba : Path D G (D.r 3) (D.r 2))
    : False := by
  let N : Net n := ⟨D, G, sources (D.r 0) (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 2)).toNat)
    (fun d => (d (.inl 2)).toNat)
    (fun d => (d (.inl 3)).toNat)
    (fun _ => 0)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hat⟩]
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hay⟩]
  · intro d e h; simp only [h (.inl 3) ⟨trivial,hba⟩]
  · exact fun _ _ _ => rfl

theorem block_at_ay_AB
    (hat : Path D G (D.r 2) (D.r 0))
    (hay : Path D G (D.r 2) (D.r 1))
    (hAB : Fork D G 2 3)
    : False := by
  obtain ⟨iAB, nAB, lAB, rAB⟩ := hAB
  let N : Net n := ⟨D, G, sources iAB (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 2)).toNat)
    (fun d => (d (.inl 2)).toNat)
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inr 0)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hat⟩]
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hay⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nAB,lAB⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nAB,rAB⟩]

theorem block_at_ab_by
    (hat : Path D G (D.r 2) (D.r 0))
    (hab : Path D G (D.r 2) (D.r 3))
    (hby : Path D G (D.r 3) (D.r 1))
    : False := by
  let N : Net n := ⟨D, G, sources (D.r 0) (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 2)).toNat)
    (fun d => (d (.inl 3)).toNat)
    (fun _ => 0)
    (fun d => (d (.inl 2)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hat⟩]
  · intro d e h; simp only [h (.inl 3) ⟨trivial,hby⟩]
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hab⟩]

theorem block_at_ab_YA
    (hat : Path D G (D.r 2) (D.r 0))
    (hab : Path D G (D.r 2) (D.r 3))
    (hYA : Fork D G 1 2)
    : False := by
  obtain ⟨iYA, nYA, lYA, rYA⟩ := hYA
  let N : Net n := ⟨D, G, sources iYA (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 2)).toNat)
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inl 2)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hat⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nYA,lYA⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nYA,rYA⟩]
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hab⟩]

theorem block_at_ab_YB
    (hat : Path D G (D.r 2) (D.r 0))
    (hab : Path D G (D.r 2) (D.r 3))
    (hYB : Fork D G 1 3)
    : False := by
  obtain ⟨iYB, nYB, lYB, rYB⟩ := hYB
  let N : Net n := ⟨D, G, sources iYB (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 2)).toNat)
    (fun d => (d (.inr 0)).toNat)
    (fun _ => 0)
    (fun d => (d (.inl 2)).toNat + (d (.inr 0)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hat⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nYB,lYB⟩]
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hab⟩, h (.inr 0) ⟨nYB,rYB⟩]

theorem block_at_by_ba
    (hat : Path D G (D.r 2) (D.r 0))
    (hby : Path D G (D.r 3) (D.r 1))
    (hba : Path D G (D.r 3) (D.r 2))
    : False := by
  let N : Net n := ⟨D, G, sources (D.r 0) (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 2)).toNat)
    (fun d => (d (.inl 3)).toNat)
    (fun d => (d (.inl 3)).toNat)
    (fun _ => 0)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hat⟩]
  · intro d e h; simp only [h (.inl 3) ⟨trivial,hby⟩]
  · intro d e h; simp only [h (.inl 3) ⟨trivial,hba⟩]
  · exact fun _ _ _ => rfl

theorem block_at_by_AB
    (hat : Path D G (D.r 2) (D.r 0))
    (hby : Path D G (D.r 3) (D.r 1))
    (hAB : Fork D G 2 3)
    : False := by
  obtain ⟨iAB, nAB, lAB, rAB⟩ := hAB
  let N : Net n := ⟨D, G, sources iAB (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 2)).toNat)
    (fun d => (d (.inl 3)).toNat)
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inr 0)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hat⟩]
  · intro d e h; simp only [h (.inl 3) ⟨trivial,hby⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nAB,lAB⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nAB,rAB⟩]

theorem block_at_ba_YB
    (hat : Path D G (D.r 2) (D.r 0))
    (hba : Path D G (D.r 3) (D.r 2))
    (hYB : Fork D G 1 3)
    : False := by
  obtain ⟨iYB, nYB, lYB, rYB⟩ := hYB
  let N : Net n := ⟨D, G, sources iYB (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 2)).toNat)
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inl 3)).toNat)
    (fun d => (d (.inr 0)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hat⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nYB,lYB⟩]
  · intro d e h; simp only [h (.inl 3) ⟨trivial,hba⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nYB,rYB⟩]

theorem block_at_YB_AB
    (hat : Path D G (D.r 2) (D.r 0))
    (hYB : Fork D G 1 3)
    (hAB : Fork D G 2 3)
    : False := by
  obtain ⟨iYB, nYB, lYB, rYB⟩ := hYB
  obtain ⟨iAB, nAB, lAB, rAB⟩ := hAB
  let N : Net n := ⟨D, G, sources iYB iAB (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 2)).toNat)
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inr 1)).toNat)
    (fun d => (d (.inr 0)).toNat + (d (.inr 1)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hat⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nYB,lYB⟩]
  · intro d e h; simp only [h (.inr 1) ⟨nAB,lAB⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nYB,rYB⟩, h (.inr 1) ⟨nAB,rAB⟩]

theorem block_ay_ab_bt
    (hay : Path D G (D.r 2) (D.r 1))
    (hab : Path D G (D.r 2) (D.r 3))
    (hbt : Path D G (D.r 3) (D.r 0))
    : False := by
  let N : Net n := ⟨D, G, sources (D.r 0) (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 3)).toNat)
    (fun d => (d (.inl 2)).toNat)
    (fun _ => 0)
    (fun d => (d (.inl 2)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 3) ⟨trivial,hbt⟩]
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hay⟩]
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hab⟩]

theorem block_ay_ab_TA
    (hay : Path D G (D.r 2) (D.r 1))
    (hab : Path D G (D.r 2) (D.r 3))
    (hTA : Fork D G 0 2)
    : False := by
  obtain ⟨iTA, nTA, lTA, rTA⟩ := hTA
  let N : Net n := ⟨D, G, sources iTA (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inl 2)).toNat)
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inl 2)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inr 0) ⟨nTA,lTA⟩]
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hay⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nTA,rTA⟩]
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hab⟩]

theorem block_ay_ab_TB
    (hay : Path D G (D.r 2) (D.r 1))
    (hab : Path D G (D.r 2) (D.r 3))
    (hTB : Fork D G 0 3)
    : False := by
  obtain ⟨iTB, nTB, lTB, rTB⟩ := hTB
  let N : Net n := ⟨D, G, sources iTB (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inl 2)).toNat)
    (fun _ => 0)
    (fun d => (d (.inl 2)).toNat + (d (.inr 0)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inr 0) ⟨nTB,lTB⟩]
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hay⟩]
  · exact fun _ _ _ => rfl
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hab⟩, h (.inr 0) ⟨nTB,rTB⟩]

theorem block_ay_bt_ba
    (hay : Path D G (D.r 2) (D.r 1))
    (hbt : Path D G (D.r 3) (D.r 0))
    (hba : Path D G (D.r 3) (D.r 2))
    : False := by
  let N : Net n := ⟨D, G, sources (D.r 0) (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 3)).toNat)
    (fun d => (d (.inl 2)).toNat)
    (fun d => (d (.inl 3)).toNat)
    (fun _ => 0)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 3) ⟨trivial,hbt⟩]
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hay⟩]
  · intro d e h; simp only [h (.inl 3) ⟨trivial,hba⟩]
  · exact fun _ _ _ => rfl

theorem block_ay_bt_AB
    (hay : Path D G (D.r 2) (D.r 1))
    (hbt : Path D G (D.r 3) (D.r 0))
    (hAB : Fork D G 2 3)
    : False := by
  obtain ⟨iAB, nAB, lAB, rAB⟩ := hAB
  let N : Net n := ⟨D, G, sources iAB (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 3)).toNat)
    (fun d => (d (.inl 2)).toNat)
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inr 0)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 3) ⟨trivial,hbt⟩]
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hay⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nAB,lAB⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nAB,rAB⟩]

theorem block_ay_ba_TB
    (hay : Path D G (D.r 2) (D.r 1))
    (hba : Path D G (D.r 3) (D.r 2))
    (hTB : Fork D G 0 3)
    : False := by
  obtain ⟨iTB, nTB, lTB, rTB⟩ := hTB
  let N : Net n := ⟨D, G, sources iTB (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inl 2)).toNat)
    (fun d => (d (.inl 3)).toNat)
    (fun d => (d (.inr 0)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inr 0) ⟨nTB,lTB⟩]
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hay⟩]
  · intro d e h; simp only [h (.inl 3) ⟨trivial,hba⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nTB,rTB⟩]

theorem block_ay_TB_AB
    (hay : Path D G (D.r 2) (D.r 1))
    (hTB : Fork D G 0 3)
    (hAB : Fork D G 2 3)
    : False := by
  obtain ⟨iTB, nTB, lTB, rTB⟩ := hTB
  obtain ⟨iAB, nAB, lAB, rAB⟩ := hAB
  let N : Net n := ⟨D, G, sources iTB iAB (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inl 2)).toNat)
    (fun d => (d (.inr 1)).toNat)
    (fun d => (d (.inr 0)).toNat + (d (.inr 1)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inr 0) ⟨nTB,lTB⟩]
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hay⟩]
  · intro d e h; simp only [h (.inr 1) ⟨nAB,lAB⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nTB,rTB⟩, h (.inr 1) ⟨nAB,rAB⟩]

theorem block_ab_bt_YA
    (hab : Path D G (D.r 2) (D.r 3))
    (hbt : Path D G (D.r 3) (D.r 0))
    (hYA : Fork D G 1 2)
    : False := by
  obtain ⟨iYA, nYA, lYA, rYA⟩ := hYA
  let N : Net n := ⟨D, G, sources iYA (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inl 3)).toNat)
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inl 2)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inl 3) ⟨trivial,hbt⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nYA,lYA⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nYA,rYA⟩]
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hab⟩]

theorem block_ab_by_TA
    (hab : Path D G (D.r 2) (D.r 3))
    (hby : Path D G (D.r 3) (D.r 1))
    (hTA : Fork D G 0 2)
    : False := by
  obtain ⟨iTA, nTA, lTA, rTA⟩ := hTA
  let N : Net n := ⟨D, G, sources iTA (D.r 0) (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inl 3)).toNat)
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inl 2)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inr 0) ⟨nTA,lTA⟩]
  · intro d e h; simp only [h (.inl 3) ⟨trivial,hby⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nTA,rTA⟩]
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hab⟩]

theorem block_ab_TA_YB
    (hab : Path D G (D.r 2) (D.r 3))
    (hTA : Fork D G 0 2)
    (hYB : Fork D G 1 3)
    : False := by
  obtain ⟨iTA, nTA, lTA, rTA⟩ := hTA
  obtain ⟨iYB, nYB, lYB, rYB⟩ := hYB
  let N : Net n := ⟨D, G, sources iTA iYB (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inr 1)).toNat)
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inl 2)).toNat + (d (.inr 1)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inr 0) ⟨nTA,lTA⟩]
  · intro d e h; simp only [h (.inr 1) ⟨nYB,lYB⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nTA,rTA⟩]
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hab⟩, h (.inr 1) ⟨nYB,rYB⟩]

theorem block_ab_TB_YA
    (hab : Path D G (D.r 2) (D.r 3))
    (hTB : Fork D G 0 3)
    (hYA : Fork D G 1 2)
    : False := by
  obtain ⟨iTB, nTB, lTB, rTB⟩ := hTB
  obtain ⟨iYA, nYA, lYA, rYA⟩ := hYA
  let N : Net n := ⟨D, G, sources iTB iYA (D.r 0)⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inr 1)).toNat)
    (fun d => (d (.inr 1)).toNat)
    (fun d => (d (.inl 2)).toNat + (d (.inr 0)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inr 0) ⟨nTB,lTB⟩]
  · intro d e h; simp only [h (.inr 1) ⟨nYA,lYA⟩]
  · intro d e h; simp only [h (.inr 1) ⟨nYA,rYA⟩]
  · intro d e h; simp only [h (.inl 2) ⟨trivial,hab⟩, h (.inr 0) ⟨nTB,rTB⟩]

theorem block_TA_YB_AB
    (hTA : Fork D G 0 2)
    (hYB : Fork D G 1 3)
    (hAB : Fork D G 2 3)
    : False := by
  obtain ⟨iTA, nTA, lTA, rTA⟩ := hTA
  obtain ⟨iYB, nYB, lYB, rYB⟩ := hYB
  obtain ⟨iAB, nAB, lAB, rAB⟩ := hAB
  let N : Net n := ⟨D, G, sources iTA iYB iAB⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inr 1)).toNat)
    (fun d => (d (.inr 0)).toNat + (d (.inr 2)).toNat)
    (fun d => (d (.inr 1)).toNat + (d (.inr 2)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inr 0) ⟨nTA,lTA⟩]
  · intro d e h; simp only [h (.inr 1) ⟨nYB,lYB⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nTA,rTA⟩, h (.inr 2) ⟨nAB,lAB⟩]
  · intro d e h; simp only [h (.inr 1) ⟨nYB,rYB⟩, h (.inr 2) ⟨nAB,rAB⟩]

theorem block_TB_YA_AB
    (hTB : Fork D G 0 3)
    (hYA : Fork D G 1 2)
    (hAB : Fork D G 2 3)
    : False := by
  obtain ⟨iTB, nTB, lTB, rTB⟩ := hTB
  obtain ⟨iYA, nYA, lYA, rYA⟩ := hYA
  obtain ⟨iAB, nAB, lAB, rAB⟩ := hAB
  let N : Net n := ⟨D, G, sources iTB iYA iAB⟩
  refine N.exclude acyc hv (rules
    (fun d => (d (.inr 0)).toNat)
    (fun d => (d (.inr 1)).toNat)
    (fun d => (d (.inr 1)).toNat + (d (.inr 2)).toNat)
    (fun d => (d (.inr 0)).toNat + (d (.inr 2)).toNat)) ?_ (by unfold Fails; decide +kernel)
  refine parts ?_ ?_ ?_ ?_
  · intro d e h; simp only [h (.inr 0) ⟨nTB,lTB⟩]
  · intro d e h; simp only [h (.inr 1) ⟨nYA,lYA⟩]
  · intro d e h; simp only [h (.inr 1) ⟨nYA,rYA⟩, h (.inr 2) ⟨nAB,lAB⟩]
  · intro d e h; simp only [h (.inr 0) ⟨nTB,rTB⟩, h (.inr 2) ⟨nAB,rAB⟩]

end

/- Separation by two disjoint regions. Ancestors stay in their union.
A parent outside Z stays in the region of its child, so moralization
cannot introduce a crossing edge between unconditioned vertices. -/
section
variable {n : ℕ} {G : Graph (Fin n)} {Z : Finset (Fin n)}
  {L H : Fin n → Prop} {x y : Fin n}

def ClosedUp (G : Graph (Fin n)) (Z : Finset (Fin n)) (L : Fin n → Prop) :=
  ∀ i j, L i → j ∈ G i → j ∉ Z → L j

theorem one_way (xl : L x) (yh : H y) (dis : ∀ i, L i → H i → False)
    (cover : ∀ i ∈ Z, L i ∨ H i) (cl : ClosedUp G Z L) (ch : ClosedUp G Z H) :
    DSepDir G {x} {y} Z := by
  let A := ancestors G ({x} ∪ {y} ∪ Z)
  have anc (m : ℕ) : ∀ i ∈ (addParents G)^[m] ({x} ∪ {y} ∪ Z), L i ∨ H i := by
    induction m with
    | zero =>
      intro i hi
      simp only [Function.iterate_zero_apply, mem_union, mem_singleton] at hi
      rcases hi with (rfl|rfl)|a
      · exact .inl xl
      · exact .inr yh
      · exact cover _ a
    | succ m ih =>
      intro i hi
      rw [Function.iterate_succ_apply'] at hi
      rcases mem_union.mp hi with h|h
      · exact ih _ h
      simp only [mem_filter] at h
      obtain ⟨_,j,hj,e⟩ := h
      by_cases z : i ∈ Z
      · exact cover i z
      exact (ih j hj).imp (fun u => cl j i u e z) (fun u => ch j i u e z)
  have ac : ∀ i ∈ A, L i ∨ H i := anc _
  have reach (m : ℕ) : ∀ i ∈ (addNeighbours G A Z)^[m] ({x} \ Z), L i ∧ i ∉ Z := by
    induction m with
    | zero =>
      intro i hi
      obtain ⟨h,z⟩ := mem_sdiff.mp hi
      obtain rfl := mem_singleton.mp h
      exact ⟨xl,z⟩
    | succ m ih =>
      intro i hi
      rw [Function.iterate_succ_apply'] at hi
      rcases mem_union.mp hi with h|h
      · exact ih _ h
      simp only [mem_filter] at h
      obtain ⟨_,iz,j,hj,_,ia,adj⟩ := h
      obtain ⟨jl,jz⟩ := ih j hj
      refine ⟨?_,iz⟩
      rcases adj with e|e|⟨k,ka,ej,ei⟩
      · exact cl _ _ jl e iz
      · exact (ac i ia).resolve_right fun u => dis j jl (ch i j u e jz)
      · have kl := (ac k ka).resolve_right fun u => dis j jl (ch k j u ej jz)
        exact cl k i kl ei iz
  apply disjoint_left.mpr
  intro i hi hy
  have e := mem_singleton.mp (mem_sdiff.mp hy).1
  exact dis i (reach _ i hi).1 (e.symm ▸ yh)

theorem regions (xl : L x) (yh : H y) (dis : ∀ i, L i → H i → False)
    (cover : ∀ i ∈ Z, L i ∨ H i) (cl : ClosedUp G Z L) (ch : ClosedUp G Z H) :
    DSep G {x} {y} Z :=
  ⟨one_way xl yh dis cover cl ch,
   one_way yh xl (fun i a b => dis i b a) (fun i h => (cover i h).symm) ch cl⟩
end

section
variable {n : ℕ} {D : Layout n} {G : Graph (Fin n)}

theorem Path.prepend {i j k : Fin n} (p : Path D G j k) (h : i ∈ G j) (v : j ∉ D.roles) :
    Path D G i k := by
  induction p with
  | edge e => exact .step (.edge h) v e
  | step _ b c ih => exact .step ih b c

def Region (D : Layout n) (G : Graph (Fin n)) (B S : List R) (i : Fin n) :=
  ∃ k ∈ S, i = D.r k ∨ (i ∉ D.roles ∧ k ∉ B ∧ Path D G i (D.r k))

theorem intoRegion {k} {S B : List R} (h : k ∈ S) : Region D G B S (D.r k) :=
  ⟨k,h,.inl rfl⟩

def NoPaths (D : Layout n) (G : Graph (Fin n)) (ps : List (R × R)) :=
  ∀ e ∈ ps, ¬ Path D G (D.r e.1) (D.r e.2)
def NoForks (D : Layout n) (G : Graph (Fin n)) (fs : List (R × R)) :=
  ∀ e ∈ fs, ¬ Fork D G e.1 e.2

theorem closed_region (B U Z S : List R) (ps : List (R × R)) (hp : NoPaths D G ps)
    (border : ∀ i j : R, i ∉ S ∧ i ∉ Z ∧ i ∉ U ∧ j ∈ S ∧ j ∉ B → (i,j) ∈ ps) :
    ClosedUp (Mut.graph ⟨B,U⟩ G D.r) (roleSet D.r Z) (Region D G B S) := by
  intro i j hi hj hz
  obtain ⟨k,hs,alt⟩ := hi
  simp only [Mut.graph,under,mem_sdiff,bar] at hj
  obtain ⟨m,u⟩ := hj
  split at m
  · exact False.elim (notMem_empty _ m)
  next b =>
    have key : k ∉ B ∧ Path D G j (D.r k) := by
      rcases alt with rfl|⟨v,kb,p⟩
      · exact ⟨fun e => b (List.mem_toFinset.mpr (List.mem_map.mpr ⟨k,e,rfl⟩)),.edge m⟩
      · exact ⟨kb,p.prepend m v⟩
    by_cases v : j ∈ D.roles
    · obtain ⟨a,_,rfl⟩ := mem_image.mp v
      apply intoRegion
      by_contra na
      have az : a ∉ Z := fun e => hz (List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,e,rfl⟩))
      have au : a ∉ U := fun e => u (List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,e,rfl⟩))
      exact hp _ (border a k ⟨na,az,au,hs,key.1⟩) key.2
    · exact ⟨k,hs,.inr ⟨v,key⟩⟩

theorem cut (D : Layout n) (G : Graph (Fin n)) (x y : R) (B U Z L H : List R)
    (ps fs : List (R × R))
    (inside : x ∈ L ∧ y ∈ H ∧ (∀ k : R, k ∈ Z → k ∈ L ∨ k ∈ H) ∧
      (∀ k : R, k ∈ L → k ∉ H))
    (left : ∀ i j : R, i ∉ L ∧ i ∉ Z ∧ i ∉ U ∧ j ∈ L ∧ j ∉ B → (i,j) ∈ ps)
    (right : ∀ i j : R, i ∉ H ∧ i ∉ Z ∧ i ∉ U ∧ j ∈ H ∧ j ∉ B → (i,j) ∈ ps)
    (fork : ∀ i j : R, i ∈ L ∧ i ∉ B ∧ j ∈ H ∧ j ∉ B → (i,j) ∈ fs)
    (hp : NoPaths D G ps) (hf : NoForks D G fs) :
    DSep (Mut.graph ⟨B,U⟩ G D.r) (roleSet D.r [x]) (roleSet D.r [y]) (roleSet D.r Z) := by
  obtain ⟨xl,yh,cover,apart⟩ := inside
  simp only [roleSet_cons,roleSet_nil,insert_empty_eq]
  refine regions (intoRegion xl) (intoRegion yh) ?_ ?_ (closed_region B U Z L ps hp left)
    (closed_region B U Z H ps hp right)
  · rintro i ⟨a,al,ea⟩ ⟨b,bh,eb⟩
    rcases ea with ea|⟨v,ab,pa⟩ <;> rcases eb with eb|⟨v',bb,pb⟩
    · exact apart a al (D.inj (eb.symm.trans ea) ▸ bh)
    · exact v' (ea.symm ▸ D.mem a)
    · exact v (eb.symm ▸ D.mem b)
    · exact hf _ (fork a b ⟨al,ab,bh,bb⟩) ⟨i,v,pa,pb⟩
  · intro i hi
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    exact (cover a ha).imp intoRegion intoRegion
end

/- Certificates for the individual separation atoms. The letters in
each lemma name give the sides of T,Y,A,B (u means unused). -/
section
variable {n : ℕ} {D : Layout n} {G : Graph (Fin n)}

theorem sepD_lrur
    (nay : ¬ Path D G (D.r 2) (D.r 1))
    (nty : ¬ Path D G (D.r 0) (D.r 1))
    : DSep (Mut.graph ⟨[0,3],[]⟩ G D.r) (roleSet D.r [0]) (roleSet D.r [1]) (roleSet D.r []) := by
  refine cut D G 0 1 [0,3] [] [] [0] [1,3]
    [(2,1),(0,1)] []
    (by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · simp only [NoPaths, List.forall_mem_cons]
    exact ⟨nay, nty, List.forall_mem_nil _⟩
  · exact List.forall_mem_nil _

theorem sepD_lrrr
    (nta : ¬ Path D G (D.r 0) (D.r 2))
    (nty : ¬ Path D G (D.r 0) (D.r 1))
    : DSep (Mut.graph ⟨[0,3],[]⟩ G D.r) (roleSet D.r [0]) (roleSet D.r [1]) (roleSet D.r []) := by
  refine cut D G 0 1 [0,3] [] [] [0] [1,2,3]
    [(0,2),(0,1)] []
    (by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · simp only [NoPaths, List.forall_mem_cons]
    exact ⟨nta, nty, List.forall_mem_nil _⟩
  · exact List.forall_mem_nil _

theorem sepK_lurl
    (nAB : ¬ Fork D G 2 3)
    (nTA : ¬ Fork D G 0 2)
    (nab : ¬ Path D G (D.r 2) (D.r 3))
    (nat : ¬ Path D G (D.r 2) (D.r 0))
    (nta : ¬ Path D G (D.r 0) (D.r 2))
    (nya : ¬ Path D G (D.r 1) (D.r 2))
    (nyb : ¬ Path D G (D.r 1) (D.r 3))
    (nyt : ¬ Path D G (D.r 1) (D.r 0))
    : DSep (Mut.graph ⟨[],[]⟩ G D.r) (roleSet D.r [0]) (roleSet D.r [2]) (roleSet D.r [3]) := by
  refine cut D G 0 2 [] [] [3] [0,3] [2]
    [(2,3),(2,0),(0,2),(1,2),(1,3),(1,0)] [(3,2),(0,2)]
    (by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · simp only [NoPaths, List.forall_mem_cons]
    exact ⟨nab, nat, nta, nya, nyb, nyt, List.forall_mem_nil _⟩
  · simp only [NoForks, List.forall_mem_cons]
    exact ⟨(fun h => nAB h.rev), nTA, List.forall_mem_nil _⟩

theorem sepK_lurr
    (nTA : ¬ Fork D G 0 2)
    (nTB : ¬ Fork D G 0 3)
    (nat : ¬ Path D G (D.r 2) (D.r 0))
    (nta : ¬ Path D G (D.r 0) (D.r 2))
    (ntb : ¬ Path D G (D.r 0) (D.r 3))
    (nya : ¬ Path D G (D.r 1) (D.r 2))
    (nyb : ¬ Path D G (D.r 1) (D.r 3))
    (nyt : ¬ Path D G (D.r 1) (D.r 0))
    : DSep (Mut.graph ⟨[],[]⟩ G D.r) (roleSet D.r [0]) (roleSet D.r [2]) (roleSet D.r [3]) := by
  refine cut D G 0 2 [] [] [3] [0] [2,3]
    [(2,0),(0,2),(0,3),(1,2),(1,3),(1,0)] [(0,2),(0,3)]
    (by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · simp only [NoPaths, List.forall_mem_cons]
    exact ⟨nat, nta, ntb, nya, nyb, nyt, List.forall_mem_nil _⟩
  · simp only [NoForks, List.forall_mem_cons]
    exact ⟨nTA, nTB, List.forall_mem_nil _⟩

theorem sepK_lrrl
    (nAB : ¬ Fork D G 2 3)
    (nTA : ¬ Fork D G 0 2)
    (nTY : ¬ Fork D G 0 1)
    (nYB : ¬ Fork D G 1 3)
    (nab : ¬ Path D G (D.r 2) (D.r 3))
    (nat : ¬ Path D G (D.r 2) (D.r 0))
    (nta : ¬ Path D G (D.r 0) (D.r 2))
    (nty : ¬ Path D G (D.r 0) (D.r 1))
    (nyb : ¬ Path D G (D.r 1) (D.r 3))
    (nyt : ¬ Path D G (D.r 1) (D.r 0))
    : DSep (Mut.graph ⟨[],[]⟩ G D.r) (roleSet D.r [0]) (roleSet D.r [2]) (roleSet D.r [3]) := by
  refine cut D G 0 2 [] [] [3] [0,3] [1,2]
    [(2,3),(2,0),(0,2),(0,1),(1,3),(1,0)] [(3,2),(0,2),(0,1),(3,1)]
    (by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · simp only [NoPaths, List.forall_mem_cons]
    exact ⟨nab, nat, nta, nty, nyb, nyt, List.forall_mem_nil _⟩
  · simp only [NoForks, List.forall_mem_cons]
    exact ⟨(fun h => nAB h.rev), nTA, nTY, (fun h => nYB h.rev), List.forall_mem_nil _⟩

theorem sepK_lrrr
    (nTA : ¬ Fork D G 0 2)
    (nTB : ¬ Fork D G 0 3)
    (nTY : ¬ Fork D G 0 1)
    (nat : ¬ Path D G (D.r 2) (D.r 0))
    (nta : ¬ Path D G (D.r 0) (D.r 2))
    (ntb : ¬ Path D G (D.r 0) (D.r 3))
    (nty : ¬ Path D G (D.r 0) (D.r 1))
    (nyt : ¬ Path D G (D.r 1) (D.r 0))
    : DSep (Mut.graph ⟨[],[]⟩ G D.r) (roleSet D.r [0]) (roleSet D.r [2]) (roleSet D.r [3]) := by
  refine cut D G 0 2 [] [] [3] [0] [1,2,3]
    [(2,0),(0,2),(0,3),(0,1),(1,0)] [(0,2),(0,3),(0,1)]
    (by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · simp only [NoPaths, List.forall_mem_cons]
    exact ⟨nat, nta, ntb, nty, nyt, List.forall_mem_nil _⟩
  · simp only [NoForks, List.forall_mem_cons]
    exact ⟨nTA, nTB, nTY, List.forall_mem_nil _⟩

theorem sepL_llrl
    (nAB : ¬ Fork D G 2 3)
    (nTA : ¬ Fork D G 0 2)
    (nYA : ¬ Fork D G 1 2)
    (nab : ¬ Path D G (D.r 2) (D.r 3))
    (nat : ¬ Path D G (D.r 2) (D.r 0))
    (nay : ¬ Path D G (D.r 2) (D.r 1))
    (nya : ¬ Path D G (D.r 1) (D.r 2))
    : DSep (Mut.graph ⟨[],[]⟩ G D.r) (roleSet D.r [1]) (roleSet D.r [2]) (roleSet D.r [3,0]) := by
  refine cut D G 1 2 [] [] [3,0] [0,1,3] [2]
    [(2,3),(2,0),(2,1),(1,2)] [(3,2),(0,2),(1,2)]
    (by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · simp only [NoPaths, List.forall_mem_cons]
    exact ⟨nab, nat, nay, nya, List.forall_mem_nil _⟩
  · simp only [NoForks, List.forall_mem_cons]
    exact ⟨(fun h => nAB h.rev), nTA, nYA, List.forall_mem_nil _⟩

theorem sepL_llrr
    (nTA : ¬ Fork D G 0 2)
    (nTB : ¬ Fork D G 0 3)
    (nYA : ¬ Fork D G 1 2)
    (nYB : ¬ Fork D G 1 3)
    (nat : ¬ Path D G (D.r 2) (D.r 0))
    (nay : ¬ Path D G (D.r 2) (D.r 1))
    (nya : ¬ Path D G (D.r 1) (D.r 2))
    (nyb : ¬ Path D G (D.r 1) (D.r 3))
    : DSep (Mut.graph ⟨[],[]⟩ G D.r) (roleSet D.r [1]) (roleSet D.r [2]) (roleSet D.r [3,0]) := by
  refine cut D G 1 2 [] [] [3,0] [0,1] [2,3]
    [(2,0),(2,1),(1,2),(1,3)] [(0,2),(0,3),(1,2),(1,3)]
    (by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · simp only [NoPaths, List.forall_mem_cons]
    exact ⟨nat, nay, nya, nyb, List.forall_mem_nil _⟩
  · simp only [NoForks, List.forall_mem_cons]
    exact ⟨nTA, nTB, nYA, nYB, List.forall_mem_nil _⟩

theorem sepL_rlrl
    (nAB : ¬ Fork D G 2 3)
    (nTB : ¬ Fork D G 0 3)
    (nTY : ¬ Fork D G 0 1)
    (nYA : ¬ Fork D G 1 2)
    (nab : ¬ Path D G (D.r 2) (D.r 3))
    (nay : ¬ Path D G (D.r 2) (D.r 1))
    (nya : ¬ Path D G (D.r 1) (D.r 2))
    (nyt : ¬ Path D G (D.r 1) (D.r 0))
    : DSep (Mut.graph ⟨[],[]⟩ G D.r) (roleSet D.r [1]) (roleSet D.r [2]) (roleSet D.r [3,0]) := by
  refine cut D G 1 2 [] [] [3,0] [1,3] [0,2]
    [(2,3),(2,1),(1,2),(1,0)] [(3,2),(3,0),(1,0),(1,2)]
    (by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · simp only [NoPaths, List.forall_mem_cons]
    exact ⟨nab, nay, nya, nyt, List.forall_mem_nil _⟩
  · simp only [NoForks, List.forall_mem_cons]
    exact ⟨(fun h => nAB h.rev), (fun h => nTB h.rev), (fun h => nTY h.rev), nYA, List.forall_mem_nil _⟩

theorem sepL_rlrr
    (nTY : ¬ Fork D G 0 1)
    (nYA : ¬ Fork D G 1 2)
    (nYB : ¬ Fork D G 1 3)
    (nay : ¬ Path D G (D.r 2) (D.r 1))
    (nya : ¬ Path D G (D.r 1) (D.r 2))
    (nyb : ¬ Path D G (D.r 1) (D.r 3))
    (nyt : ¬ Path D G (D.r 1) (D.r 0))
    : DSep (Mut.graph ⟨[],[]⟩ G D.r) (roleSet D.r [1]) (roleSet D.r [2]) (roleSet D.r [3,0]) := by
  refine cut D G 1 2 [] [] [3,0] [1] [0,2,3]
    [(2,1),(1,2),(1,3),(1,0)] [(1,0),(1,2),(1,3)]
    (by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · simp only [NoPaths, List.forall_mem_cons]
    exact ⟨nay, nya, nyb, nyt, List.forall_mem_nil _⟩
  · simp only [NoForks, List.forall_mem_cons]
    exact ⟨(fun h => nTY h.rev), nYA, nYB, List.forall_mem_nil _⟩

theorem sepS_luur
    (nTB : ¬ Fork D G 0 3)
    (nab : ¬ Path D G (D.r 2) (D.r 3))
    (nat : ¬ Path D G (D.r 2) (D.r 0))
    (nbt : ¬ Path D G (D.r 3) (D.r 0))
    (ntb : ¬ Path D G (D.r 0) (D.r 3))
    (nyb : ¬ Path D G (D.r 1) (D.r 3))
    (nyt : ¬ Path D G (D.r 1) (D.r 0))
    : DSep (Mut.graph ⟨[],[]⟩ G D.r) (roleSet D.r [0]) (roleSet D.r [3]) (roleSet D.r []) := by
  refine cut D G 0 3 [] [] [] [0] [3]
    [(2,3),(2,0),(3,0),(0,3),(1,3),(1,0)] [(0,3)]
    (by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · simp only [NoPaths, List.forall_mem_cons]
    exact ⟨nab, nat, nbt, ntb, nyb, nyt, List.forall_mem_nil _⟩
  · simp only [NoForks, List.forall_mem_cons]
    exact ⟨nTB, List.forall_mem_nil _⟩

theorem sepS_lulr
    (nAB : ¬ Fork D G 2 3)
    (nTB : ¬ Fork D G 0 3)
    (nab : ¬ Path D G (D.r 2) (D.r 3))
    (nba : ¬ Path D G (D.r 3) (D.r 2))
    (nbt : ¬ Path D G (D.r 3) (D.r 0))
    (ntb : ¬ Path D G (D.r 0) (D.r 3))
    (nya : ¬ Path D G (D.r 1) (D.r 2))
    (nyb : ¬ Path D G (D.r 1) (D.r 3))
    (nyt : ¬ Path D G (D.r 1) (D.r 0))
    : DSep (Mut.graph ⟨[],[]⟩ G D.r) (roleSet D.r [0]) (roleSet D.r [3]) (roleSet D.r []) := by
  refine cut D G 0 3 [] [] [] [0,2] [3]
    [(2,3),(3,2),(3,0),(0,3),(1,2),(1,3),(1,0)] [(2,3),(0,3)]
    (by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · simp only [NoPaths, List.forall_mem_cons]
    exact ⟨nab, nba, nbt, ntb, nya, nyb, nyt, List.forall_mem_nil _⟩
  · simp only [NoForks, List.forall_mem_cons]
    exact ⟨nAB, nTB, List.forall_mem_nil _⟩

theorem sepS_lurr
    (nTA : ¬ Fork D G 0 2)
    (nTB : ¬ Fork D G 0 3)
    (nat : ¬ Path D G (D.r 2) (D.r 0))
    (nbt : ¬ Path D G (D.r 3) (D.r 0))
    (nta : ¬ Path D G (D.r 0) (D.r 2))
    (ntb : ¬ Path D G (D.r 0) (D.r 3))
    (nya : ¬ Path D G (D.r 1) (D.r 2))
    (nyb : ¬ Path D G (D.r 1) (D.r 3))
    (nyt : ¬ Path D G (D.r 1) (D.r 0))
    : DSep (Mut.graph ⟨[],[]⟩ G D.r) (roleSet D.r [0]) (roleSet D.r [3]) (roleSet D.r []) := by
  refine cut D G 0 3 [] [] [] [0] [2,3]
    [(2,0),(3,0),(0,2),(0,3),(1,2),(1,3),(1,0)] [(0,2),(0,3)]
    (by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · simp only [NoPaths, List.forall_mem_cons]
    exact ⟨nat, nbt, nta, ntb, nya, nyb, nyt, List.forall_mem_nil _⟩
  · simp only [NoForks, List.forall_mem_cons]
    exact ⟨nTA, nTB, List.forall_mem_nil _⟩

theorem sepS_lrur
    (nTB : ¬ Fork D G 0 3)
    (nTY : ¬ Fork D G 0 1)
    (nab : ¬ Path D G (D.r 2) (D.r 3))
    (nat : ¬ Path D G (D.r 2) (D.r 0))
    (nay : ¬ Path D G (D.r 2) (D.r 1))
    (nbt : ¬ Path D G (D.r 3) (D.r 0))
    (ntb : ¬ Path D G (D.r 0) (D.r 3))
    (nty : ¬ Path D G (D.r 0) (D.r 1))
    (nyt : ¬ Path D G (D.r 1) (D.r 0))
    : DSep (Mut.graph ⟨[],[]⟩ G D.r) (roleSet D.r [0]) (roleSet D.r [3]) (roleSet D.r []) := by
  refine cut D G 0 3 [] [] [] [0] [1,3]
    [(2,3),(2,0),(2,1),(3,0),(0,3),(0,1),(1,0)] [(0,3),(0,1)]
    (by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · simp only [NoPaths, List.forall_mem_cons]
    exact ⟨nab, nat, nay, nbt, ntb, nty, nyt, List.forall_mem_nil _⟩
  · simp only [NoForks, List.forall_mem_cons]
    exact ⟨nTB, nTY, List.forall_mem_nil _⟩

theorem sepS_lrlr
    (nAB : ¬ Fork D G 2 3)
    (nTB : ¬ Fork D G 0 3)
    (nTY : ¬ Fork D G 0 1)
    (nYA : ¬ Fork D G 1 2)
    (nab : ¬ Path D G (D.r 2) (D.r 3))
    (nay : ¬ Path D G (D.r 2) (D.r 1))
    (nba : ¬ Path D G (D.r 3) (D.r 2))
    (nbt : ¬ Path D G (D.r 3) (D.r 0))
    (ntb : ¬ Path D G (D.r 0) (D.r 3))
    (nty : ¬ Path D G (D.r 0) (D.r 1))
    (nya : ¬ Path D G (D.r 1) (D.r 2))
    (nyt : ¬ Path D G (D.r 1) (D.r 0))
    : DSep (Mut.graph ⟨[],[]⟩ G D.r) (roleSet D.r [0]) (roleSet D.r [3]) (roleSet D.r []) := by
  refine cut D G 0 3 [] [] [] [0,2] [1,3]
    [(2,3),(2,1),(3,2),(3,0),(0,3),(0,1),(1,2),(1,0)] [(2,3),(0,3),(0,1),(2,1)]
    (by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · simp only [NoPaths, List.forall_mem_cons]
    exact ⟨nab, nay, nba, nbt, ntb, nty, nya, nyt, List.forall_mem_nil _⟩
  · simp only [NoForks, List.forall_mem_cons]
    exact ⟨nAB, nTB, nTY, (fun h => nYA h.rev), List.forall_mem_nil _⟩

theorem sepS_lrrr
    (nTA : ¬ Fork D G 0 2)
    (nTB : ¬ Fork D G 0 3)
    (nTY : ¬ Fork D G 0 1)
    (nat : ¬ Path D G (D.r 2) (D.r 0))
    (nbt : ¬ Path D G (D.r 3) (D.r 0))
    (nta : ¬ Path D G (D.r 0) (D.r 2))
    (ntb : ¬ Path D G (D.r 0) (D.r 3))
    (nty : ¬ Path D G (D.r 0) (D.r 1))
    (nyt : ¬ Path D G (D.r 1) (D.r 0))
    : DSep (Mut.graph ⟨[],[]⟩ G D.r) (roleSet D.r [0]) (roleSet D.r [3]) (roleSet D.r []) := by
  refine cut D G 0 3 [] [] [] [0] [1,2,3]
    [(2,0),(3,0),(0,2),(0,3),(0,1),(1,0)] [(0,2),(0,3),(0,1)]
    (by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · simp only [NoPaths, List.forall_mem_cons]
    exact ⟨nat, nbt, nta, ntb, nty, nyt, List.forall_mem_nil _⟩
  · simp only [NoForks, List.forall_mem_cons]
    exact ⟨nTA, nTB, nTY, List.forall_mem_nil _⟩

theorem sepQ_luur
    (nTB : ¬ Fork D G 0 3)
    (nab : ¬ Path D G (D.r 2) (D.r 3))
    (nat : ¬ Path D G (D.r 2) (D.r 0))
    (nbt : ¬ Path D G (D.r 3) (D.r 0))
    (nyb : ¬ Path D G (D.r 1) (D.r 3))
    (nyt : ¬ Path D G (D.r 1) (D.r 0))
    : DSep (Mut.graph ⟨[],[0]⟩ G D.r) (roleSet D.r [0]) (roleSet D.r [3]) (roleSet D.r []) := by
  refine cut D G 0 3 [] [0] [] [0] [3]
    [(2,3),(2,0),(3,0),(1,3),(1,0)] [(0,3)]
    (by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · simp only [NoPaths, List.forall_mem_cons]
    exact ⟨nab, nat, nbt, nyb, nyt, List.forall_mem_nil _⟩
  · simp only [NoForks, List.forall_mem_cons]
    exact ⟨nTB, List.forall_mem_nil _⟩

theorem sepQ_lulr
    (nAB : ¬ Fork D G 2 3)
    (nTB : ¬ Fork D G 0 3)
    (nab : ¬ Path D G (D.r 2) (D.r 3))
    (nba : ¬ Path D G (D.r 3) (D.r 2))
    (nbt : ¬ Path D G (D.r 3) (D.r 0))
    (nya : ¬ Path D G (D.r 1) (D.r 2))
    (nyb : ¬ Path D G (D.r 1) (D.r 3))
    (nyt : ¬ Path D G (D.r 1) (D.r 0))
    : DSep (Mut.graph ⟨[],[0]⟩ G D.r) (roleSet D.r [0]) (roleSet D.r [3]) (roleSet D.r []) := by
  refine cut D G 0 3 [] [0] [] [0,2] [3]
    [(2,3),(3,2),(3,0),(1,2),(1,3),(1,0)] [(2,3),(0,3)]
    (by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · simp only [NoPaths, List.forall_mem_cons]
    exact ⟨nab, nba, nbt, nya, nyb, nyt, List.forall_mem_nil _⟩
  · simp only [NoForks, List.forall_mem_cons]
    exact ⟨nAB, nTB, List.forall_mem_nil _⟩

theorem sepQ_lurr
    (nTA : ¬ Fork D G 0 2)
    (nTB : ¬ Fork D G 0 3)
    (nat : ¬ Path D G (D.r 2) (D.r 0))
    (nbt : ¬ Path D G (D.r 3) (D.r 0))
    (nya : ¬ Path D G (D.r 1) (D.r 2))
    (nyb : ¬ Path D G (D.r 1) (D.r 3))
    (nyt : ¬ Path D G (D.r 1) (D.r 0))
    : DSep (Mut.graph ⟨[],[0]⟩ G D.r) (roleSet D.r [0]) (roleSet D.r [3]) (roleSet D.r []) := by
  refine cut D G 0 3 [] [0] [] [0] [2,3]
    [(2,0),(3,0),(1,2),(1,3),(1,0)] [(0,2),(0,3)]
    (by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · simp only [NoPaths, List.forall_mem_cons]
    exact ⟨nat, nbt, nya, nyb, nyt, List.forall_mem_nil _⟩
  · simp only [NoForks, List.forall_mem_cons]
    exact ⟨nTA, nTB, List.forall_mem_nil _⟩

theorem sepQ_llrr
    (nTA : ¬ Fork D G 0 2)
    (nTB : ¬ Fork D G 0 3)
    (nYA : ¬ Fork D G 1 2)
    (nYB : ¬ Fork D G 1 3)
    (nat : ¬ Path D G (D.r 2) (D.r 0))
    (nay : ¬ Path D G (D.r 2) (D.r 1))
    (nbt : ¬ Path D G (D.r 3) (D.r 0))
    (nby : ¬ Path D G (D.r 3) (D.r 1))
    (nya : ¬ Path D G (D.r 1) (D.r 2))
    (nyb : ¬ Path D G (D.r 1) (D.r 3))
    : DSep (Mut.graph ⟨[],[0]⟩ G D.r) (roleSet D.r [0]) (roleSet D.r [3]) (roleSet D.r []) := by
  refine cut D G 0 3 [] [0] [] [0,1] [2,3]
    [(2,0),(2,1),(3,0),(3,1),(1,2),(1,3)] [(0,2),(0,3),(1,2),(1,3)]
    (by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · simp only [NoPaths, List.forall_mem_cons]
    exact ⟨nat, nay, nbt, nby, nya, nyb, List.forall_mem_nil _⟩
  · simp only [NoForks, List.forall_mem_cons]
    exact ⟨nTA, nTB, nYA, nYB, List.forall_mem_nil _⟩

theorem sepR_lrul
    (nTY : ¬ Fork D G 0 1)
    (nYB : ¬ Fork D G 1 3)
    (nab : ¬ Path D G (D.r 2) (D.r 3))
    (nat : ¬ Path D G (D.r 2) (D.r 0))
    (nay : ¬ Path D G (D.r 2) (D.r 1))
    (nyb : ¬ Path D G (D.r 1) (D.r 3))
    (nyt : ¬ Path D G (D.r 1) (D.r 0))
    : DSep (Mut.graph ⟨[],[3]⟩ G D.r) (roleSet D.r [3]) (roleSet D.r [1]) (roleSet D.r [0]) := by
  refine cut D G 3 1 [] [3] [0] [0,3] [1]
    [(2,3),(2,0),(2,1),(1,3),(1,0)] [(0,1),(3,1)]
    (by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · simp only [NoPaths, List.forall_mem_cons]
    exact ⟨nab, nat, nay, nyb, nyt, List.forall_mem_nil _⟩
  · simp only [NoForks, List.forall_mem_cons]
    exact ⟨nTY, (fun h => nYB h.rev), List.forall_mem_nil _⟩

theorem sepR_lrll
    (nTY : ¬ Fork D G 0 1)
    (nYA : ¬ Fork D G 1 2)
    (nYB : ¬ Fork D G 1 3)
    (nay : ¬ Path D G (D.r 2) (D.r 1))
    (nya : ¬ Path D G (D.r 1) (D.r 2))
    (nyb : ¬ Path D G (D.r 1) (D.r 3))
    (nyt : ¬ Path D G (D.r 1) (D.r 0))
    : DSep (Mut.graph ⟨[],[3]⟩ G D.r) (roleSet D.r [3]) (roleSet D.r [1]) (roleSet D.r [0]) := by
  refine cut D G 3 1 [] [3] [0] [0,2,3] [1]
    [(2,1),(1,2),(1,3),(1,0)] [(0,1),(2,1),(3,1)]
    (by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · simp only [NoPaths, List.forall_mem_cons]
    exact ⟨nay, nya, nyb, nyt, List.forall_mem_nil _⟩
  · simp only [NoForks, List.forall_mem_cons]
    exact ⟨nTY, (fun h => nYA h.rev), (fun h => nYB h.rev), List.forall_mem_nil _⟩

theorem sepR_lrrl
    (nAB : ¬ Fork D G 2 3)
    (nTA : ¬ Fork D G 0 2)
    (nTY : ¬ Fork D G 0 1)
    (nYB : ¬ Fork D G 1 3)
    (nab : ¬ Path D G (D.r 2) (D.r 3))
    (nat : ¬ Path D G (D.r 2) (D.r 0))
    (nyb : ¬ Path D G (D.r 1) (D.r 3))
    (nyt : ¬ Path D G (D.r 1) (D.r 0))
    : DSep (Mut.graph ⟨[],[3]⟩ G D.r) (roleSet D.r [3]) (roleSet D.r [1]) (roleSet D.r [0]) := by
  refine cut D G 3 1 [] [3] [0] [0,3] [1,2]
    [(2,3),(2,0),(1,3),(1,0)] [(3,2),(0,2),(0,1),(3,1)]
    (by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · simp only [NoPaths, List.forall_mem_cons]
    exact ⟨nab, nat, nyb, nyt, List.forall_mem_nil _⟩
  · simp only [NoForks, List.forall_mem_cons]
    exact ⟨(fun h => nAB h.rev), nTA, nTY, (fun h => nYB h.rev), List.forall_mem_nil _⟩

theorem sepR_rrll
    (nTA : ¬ Fork D G 0 2)
    (nTB : ¬ Fork D G 0 3)
    (nYA : ¬ Fork D G 1 2)
    (nYB : ¬ Fork D G 1 3)
    (nat : ¬ Path D G (D.r 2) (D.r 0))
    (nay : ¬ Path D G (D.r 2) (D.r 1))
    (nya : ¬ Path D G (D.r 1) (D.r 2))
    (nyb : ¬ Path D G (D.r 1) (D.r 3))
    : DSep (Mut.graph ⟨[],[3]⟩ G D.r) (roleSet D.r [3]) (roleSet D.r [1]) (roleSet D.r [0]) := by
  refine cut D G 3 1 [] [3] [0] [2,3] [0,1]
    [(2,0),(2,1),(1,2),(1,3)] [(2,0),(3,0),(2,1),(3,1)]
    (by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · simp only [NoPaths, List.forall_mem_cons]
    exact ⟨nat, nay, nya, nyb, List.forall_mem_nil _⟩
  · simp only [NoForks, List.forall_mem_cons]
    exact ⟨(fun h => nTA h.rev), (fun h => nTB h.rev), (fun h => nYA h.rev), (fun h => nYB h.rev), List.forall_mem_nil _⟩

theorem sepR_rrrl
    (nAB : ¬ Fork D G 2 3)
    (nTB : ¬ Fork D G 0 3)
    (nYB : ¬ Fork D G 1 3)
    (nab : ¬ Path D G (D.r 2) (D.r 3))
    (nyb : ¬ Path D G (D.r 1) (D.r 3))
    : DSep (Mut.graph ⟨[],[3]⟩ G D.r) (roleSet D.r [3]) (roleSet D.r [1]) (roleSet D.r [0]) := by
  refine cut D G 3 1 [] [3] [0] [3] [0,1,2]
    [(2,3),(1,3)] [(3,2),(3,0),(3,1)]
    (by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · simp only [NoPaths, List.forall_mem_cons]
    exact ⟨nab, nyb, List.forall_mem_nil _⟩
  · simp only [NoForks, List.forall_mem_cons]
    exact ⟨(fun h => nAB h.rev), (fun h => nTB h.rev), (fun h => nYB h.rev), List.forall_mem_nil _⟩

theorem sepM_lrll
    (nTY : ¬ Fork D G 0 1)
    (nYA : ¬ Fork D G 1 2)
    (nYB : ¬ Fork D G 1 3)
    (nty : ¬ Path D G (D.r 0) (D.r 1))
    (nya : ¬ Path D G (D.r 1) (D.r 2))
    (nyb : ¬ Path D G (D.r 1) (D.r 3))
    (nyt : ¬ Path D G (D.r 1) (D.r 0))
    : DSep (Mut.graph ⟨[],[]⟩ G D.r) (roleSet D.r [0]) (roleSet D.r [1]) (roleSet D.r [2,3]) := by
  refine cut D G 0 1 [] [] [2,3] [0,2,3] [1]
    [(0,1),(1,2),(1,3),(1,0)] [(0,1),(2,1),(3,1)]
    (by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · simp only [NoPaths, List.forall_mem_cons]
    exact ⟨nty, nya, nyb, nyt, List.forall_mem_nil _⟩
  · simp only [NoForks, List.forall_mem_cons]
    exact ⟨nTY, (fun h => nYA h.rev), (fun h => nYB h.rev), List.forall_mem_nil _⟩

theorem sepM_lrlr
    (nAB : ¬ Fork D G 2 3)
    (nTB : ¬ Fork D G 0 3)
    (nTY : ¬ Fork D G 0 1)
    (nYA : ¬ Fork D G 1 2)
    (ntb : ¬ Path D G (D.r 0) (D.r 3))
    (nty : ¬ Path D G (D.r 0) (D.r 1))
    (nya : ¬ Path D G (D.r 1) (D.r 2))
    (nyt : ¬ Path D G (D.r 1) (D.r 0))
    : DSep (Mut.graph ⟨[],[]⟩ G D.r) (roleSet D.r [0]) (roleSet D.r [1]) (roleSet D.r [2,3]) := by
  refine cut D G 0 1 [] [] [2,3] [0,2] [1,3]
    [(0,3),(0,1),(1,2),(1,0)] [(2,3),(0,3),(0,1),(2,1)]
    (by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · simp only [NoPaths, List.forall_mem_cons]
    exact ⟨ntb, nty, nya, nyt, List.forall_mem_nil _⟩
  · simp only [NoForks, List.forall_mem_cons]
    exact ⟨nAB, nTB, nTY, (fun h => nYA h.rev), List.forall_mem_nil _⟩

theorem sepM_lrrl
    (nAB : ¬ Fork D G 2 3)
    (nTA : ¬ Fork D G 0 2)
    (nTY : ¬ Fork D G 0 1)
    (nYB : ¬ Fork D G 1 3)
    (nta : ¬ Path D G (D.r 0) (D.r 2))
    (nty : ¬ Path D G (D.r 0) (D.r 1))
    (nyb : ¬ Path D G (D.r 1) (D.r 3))
    (nyt : ¬ Path D G (D.r 1) (D.r 0))
    : DSep (Mut.graph ⟨[],[]⟩ G D.r) (roleSet D.r [0]) (roleSet D.r [1]) (roleSet D.r [2,3]) := by
  refine cut D G 0 1 [] [] [2,3] [0,3] [1,2]
    [(0,2),(0,1),(1,3),(1,0)] [(3,2),(0,2),(0,1),(3,1)]
    (by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · simp only [NoPaths, List.forall_mem_cons]
    exact ⟨nta, nty, nyb, nyt, List.forall_mem_nil _⟩
  · simp only [NoForks, List.forall_mem_cons]
    exact ⟨(fun h => nAB h.rev), nTA, nTY, (fun h => nYB h.rev), List.forall_mem_nil _⟩

theorem sepM_lrrr
    (nTA : ¬ Fork D G 0 2)
    (nTB : ¬ Fork D G 0 3)
    (nTY : ¬ Fork D G 0 1)
    (nta : ¬ Path D G (D.r 0) (D.r 2))
    (ntb : ¬ Path D G (D.r 0) (D.r 3))
    (nty : ¬ Path D G (D.r 0) (D.r 1))
    (nyt : ¬ Path D G (D.r 1) (D.r 0))
    : DSep (Mut.graph ⟨[],[]⟩ G D.r) (roleSet D.r [0]) (roleSet D.r [1]) (roleSet D.r [2,3]) := by
  refine cut D G 0 1 [] [] [2,3] [0] [1,2,3]
    [(0,2),(0,3),(0,1),(1,0)] [(0,2),(0,3),(0,1)]
    (by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · simp only [NoPaths, List.forall_mem_cons]
    exact ⟨nta, ntb, nty, nyt, List.forall_mem_nil _⟩
  · simp only [NoForks, List.forall_mem_cons]
    exact ⟨nTA, nTB, nTY, List.forall_mem_nil _⟩

theorem sepN_urul
    (nYB : ¬ Fork D G 1 3)
    (nab : ¬ Path D G (D.r 2) (D.r 3))
    (nay : ¬ Path D G (D.r 2) (D.r 1))
    (nby : ¬ Path D G (D.r 3) (D.r 1))
    (ntb : ¬ Path D G (D.r 0) (D.r 3))
    (nty : ¬ Path D G (D.r 0) (D.r 1))
    (nyb : ¬ Path D G (D.r 1) (D.r 3))
    : DSep (Mut.graph ⟨[],[]⟩ G D.r) (roleSet D.r [3]) (roleSet D.r [1]) (roleSet D.r []) := by
  refine cut D G 3 1 [] [] [] [3] [1]
    [(2,3),(2,1),(3,1),(0,3),(0,1),(1,3)] [(3,1)]
    (by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · simp only [NoPaths, List.forall_mem_cons]
    exact ⟨nab, nay, nby, ntb, nty, nyb, List.forall_mem_nil _⟩
  · simp only [NoForks, List.forall_mem_cons]
    exact ⟨(fun h => nYB h.rev), List.forall_mem_nil _⟩

theorem sepN_urrl
    (nAB : ¬ Fork D G 2 3)
    (nYB : ¬ Fork D G 1 3)
    (nab : ¬ Path D G (D.r 2) (D.r 3))
    (nba : ¬ Path D G (D.r 3) (D.r 2))
    (nby : ¬ Path D G (D.r 3) (D.r 1))
    (nta : ¬ Path D G (D.r 0) (D.r 2))
    (ntb : ¬ Path D G (D.r 0) (D.r 3))
    (nty : ¬ Path D G (D.r 0) (D.r 1))
    (nyb : ¬ Path D G (D.r 1) (D.r 3))
    : DSep (Mut.graph ⟨[],[]⟩ G D.r) (roleSet D.r [3]) (roleSet D.r [1]) (roleSet D.r []) := by
  refine cut D G 3 1 [] [] [] [3] [1,2]
    [(2,3),(3,2),(3,1),(0,2),(0,3),(0,1),(1,3)] [(3,2),(3,1)]
    (by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · simp only [NoPaths, List.forall_mem_cons]
    exact ⟨nab, nba, nby, nta, ntb, nty, nyb, List.forall_mem_nil _⟩
  · simp only [NoForks, List.forall_mem_cons]
    exact ⟨(fun h => nAB h.rev), (fun h => nYB h.rev), List.forall_mem_nil _⟩

theorem sepN_lrul
    (nTY : ¬ Fork D G 0 1)
    (nYB : ¬ Fork D G 1 3)
    (nab : ¬ Path D G (D.r 2) (D.r 3))
    (nat : ¬ Path D G (D.r 2) (D.r 0))
    (nay : ¬ Path D G (D.r 2) (D.r 1))
    (nby : ¬ Path D G (D.r 3) (D.r 1))
    (nty : ¬ Path D G (D.r 0) (D.r 1))
    (nyb : ¬ Path D G (D.r 1) (D.r 3))
    (nyt : ¬ Path D G (D.r 1) (D.r 0))
    : DSep (Mut.graph ⟨[],[]⟩ G D.r) (roleSet D.r [3]) (roleSet D.r [1]) (roleSet D.r []) := by
  refine cut D G 3 1 [] [] [] [0,3] [1]
    [(2,3),(2,0),(2,1),(3,1),(0,1),(1,3),(1,0)] [(0,1),(3,1)]
    (by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · simp only [NoPaths, List.forall_mem_cons]
    exact ⟨nab, nat, nay, nby, nty, nyb, nyt, List.forall_mem_nil _⟩
  · simp only [NoForks, List.forall_mem_cons]
    exact ⟨nTY, (fun h => nYB h.rev), List.forall_mem_nil _⟩

theorem sepN_lrll
    (nTY : ¬ Fork D G 0 1)
    (nYA : ¬ Fork D G 1 2)
    (nYB : ¬ Fork D G 1 3)
    (nay : ¬ Path D G (D.r 2) (D.r 1))
    (nby : ¬ Path D G (D.r 3) (D.r 1))
    (nty : ¬ Path D G (D.r 0) (D.r 1))
    (nya : ¬ Path D G (D.r 1) (D.r 2))
    (nyb : ¬ Path D G (D.r 1) (D.r 3))
    (nyt : ¬ Path D G (D.r 1) (D.r 0))
    : DSep (Mut.graph ⟨[],[]⟩ G D.r) (roleSet D.r [3]) (roleSet D.r [1]) (roleSet D.r []) := by
  refine cut D G 3 1 [] [] [] [0,2,3] [1]
    [(2,1),(3,1),(0,1),(1,2),(1,3),(1,0)] [(0,1),(2,1),(3,1)]
    (by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · simp only [NoPaths, List.forall_mem_cons]
    exact ⟨nay, nby, nty, nya, nyb, nyt, List.forall_mem_nil _⟩
  · simp only [NoForks, List.forall_mem_cons]
    exact ⟨nTY, (fun h => nYA h.rev), (fun h => nYB h.rev), List.forall_mem_nil _⟩

theorem sepN_lrrl
    (nAB : ¬ Fork D G 2 3)
    (nTA : ¬ Fork D G 0 2)
    (nTY : ¬ Fork D G 0 1)
    (nYB : ¬ Fork D G 1 3)
    (nab : ¬ Path D G (D.r 2) (D.r 3))
    (nat : ¬ Path D G (D.r 2) (D.r 0))
    (nba : ¬ Path D G (D.r 3) (D.r 2))
    (nby : ¬ Path D G (D.r 3) (D.r 1))
    (nta : ¬ Path D G (D.r 0) (D.r 2))
    (nty : ¬ Path D G (D.r 0) (D.r 1))
    (nyb : ¬ Path D G (D.r 1) (D.r 3))
    (nyt : ¬ Path D G (D.r 1) (D.r 0))
    : DSep (Mut.graph ⟨[],[]⟩ G D.r) (roleSet D.r [3]) (roleSet D.r [1]) (roleSet D.r []) := by
  refine cut D G 3 1 [] [] [] [0,3] [1,2]
    [(2,3),(2,0),(3,2),(3,1),(0,2),(0,1),(1,3),(1,0)] [(3,2),(0,2),(0,1),(3,1)]
    (by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
  · simp only [NoPaths, List.forall_mem_cons]
    exact ⟨nab, nat, nba, nby, nta, nty, nyb, nyt, List.forall_mem_nil _⟩
  · simp only [NoForks, List.forall_mem_cons]
    exact ⟨(fun h => nAB h.rev), nTA, nTY, (fun h => nYB h.rev), List.forall_mem_nil _⟩

end

/- Combine the path exclusions with the separation certificates. -/
set_option maxHeartbeats 6000000 in
theorem criterion {n : ℕ} (D : Layout n) (G : Graph (Fin n))
    (acyc : Acyclic G) (hv : Formula.ValidAll G (F.map D.r) (D.r 0) (D.r 1)) :
    C.Holds G D.r := by
  simp only [C,Crit.Holds]
  have nty : ¬ Path D G (D.r 0) (D.r 1) := fun hty => block_ty acyc hv hty
  by_cases hyt : Path D G (D.r 1) (D.r 0)
  · have nya : ¬ Path D G (D.r 1) (D.r 2) := fun hya => block_yt_ya acyc hv hyt hya
    have nyb : ¬ Path D G (D.r 1) (D.r 3) := fun hyb => block_yt_yb acyc hv hyt hyb
    have nat : ¬ Path D G (D.r 2) (D.r 0) := fun hat => block_yt_at acyc hv hyt hat
    have nay : ¬ Path D G (D.r 2) (D.r 1) := fun hay => block_yt_ay acyc hv hyt hay
    have nbt : ¬ Path D G (D.r 3) (D.r 0) := fun hbt => block_yt_bt acyc hv hyt hbt
    have nby : ¬ Path D G (D.r 3) (D.r 1) := fun hby => block_yt_by acyc hv hyt hby
    have nTA : ¬ Fork D G 0 2 := fun hTA => block_yt_TA acyc hv hyt hTA
    have nTB : ¬ Fork D G 0 3 := fun hTB => block_yt_TB acyc hv hyt hTB
    have nYA : ¬ Fork D G 1 2 := fun hYA => block_yt_YA acyc hv hyt hYA
    have nYB : ¬ Fork D G 1 3 := fun hYB => block_yt_YB acyc hv hyt hYB
    exact ⟨sepD_lrur nay nty, .inl ⟨.inr (sepL_llrr nTA nTB nYA nYB nat nay nya nyb), .inr ⟨sepQ_llrr nTA nTB nYA nYB nat nay nbt nby nya nyb, sepR_rrll nTA nTB nYA nYB nat nay nya nyb⟩⟩⟩
  · have nyt := hyt
    by_cases hat : Path D G (D.r 2) (D.r 0)
    · have nTY : ¬ Fork D G 0 1 := fun hTY => block_at_TY acyc hv hat hTY
      by_cases hab : Path D G (D.r 2) (D.r 3)
      · have nya : ¬ Path D G (D.r 1) (D.r 2) := fun hya => block_ya_at_ab acyc hv hya hat hab
        have nyb : ¬ Path D G (D.r 1) (D.r 3) := fun hyb => block_yb_at_ab acyc hv hyb hat hab
        have nay : ¬ Path D G (D.r 2) (D.r 1) := fun hay => block_at_ay_ab acyc hv hat hay hab
        have nby : ¬ Path D G (D.r 3) (D.r 1) := fun hby => block_at_ab_by acyc hv hat hab hby
        have nYA : ¬ Fork D G 1 2 := fun hYA => block_at_ab_YA acyc hv hat hab hYA
        have nYB : ¬ Fork D G 1 3 := fun hYB => block_at_ab_YB acyc hv hat hab hYB
        exact ⟨sepD_lrur nay nty, .inr ⟨sepM_lrll nTY nYA nYB nty nya nyb nyt, .inr (sepN_lrll nTY nYA nYB nay nby nty nya nyb nyt)⟩⟩
      · have nab := hab
        by_cases hyb : Path D G (D.r 1) (D.r 3)
        · have ntb : ¬ Path D G (D.r 0) (D.r 3) := fun htb => block_tb_yb acyc hv htb hyb
          have nbt : ¬ Path D G (D.r 3) (D.r 0) := fun hbt => block_yb_bt acyc hv hyb hbt
          have nTB : ¬ Fork D G 0 3 := fun hTB => block_yb_TB acyc hv hyb hTB
          have nya : ¬ Path D G (D.r 1) (D.r 2) := fun hya => block_ya_yb_at acyc hv hya hyb hat
          have nay : ¬ Path D G (D.r 2) (D.r 1) := fun hay => block_yb_at_ay acyc hv hyb hat hay
          have nba : ¬ Path D G (D.r 3) (D.r 2) := fun hba => block_yb_at_ba acyc hv hyb hat hba
          have nYA : ¬ Fork D G 1 2 := fun hYA => block_yb_at_YA acyc hv hyb hat hYA
          have nAB : ¬ Fork D G 2 3 := fun hAB => block_yb_at_AB acyc hv hyb hat hAB
          exact ⟨sepD_lrur nay nty, .inl ⟨.inr (sepL_rlrl nAB nTB nTY nYA nab nay nya nyt), .inl (sepS_lrlr nAB nTB nTY nYA nab nay nba nbt ntb nty nya nyt)⟩⟩
        · have nyb := hyb
          by_cases hYB : Fork D G 1 3
          · have ntb : ¬ Path D G (D.r 0) (D.r 3) := fun htb => block_tb_YB acyc hv htb hYB
            have nbt : ¬ Path D G (D.r 3) (D.r 0) := fun hbt => block_bt_YB acyc hv hbt hYB
            have nTB : ¬ Fork D G 0 3 := fun hTB => block_TB_YB acyc hv hTB hYB
            have nya : ¬ Path D G (D.r 1) (D.r 2) := fun hya => block_ya_at_YB acyc hv hya hat hYB
            have nba : ¬ Path D G (D.r 3) (D.r 2) := fun hba => block_at_ba_YB acyc hv hat hba hYB
            have nAB : ¬ Fork D G 2 3 := fun hAB => block_at_YB_AB acyc hv hat hYB hAB
            by_cases hYA : Fork D G 1 2
            · have nta : ¬ Path D G (D.r 0) (D.r 2) := fun hta => block_ta_YA acyc hv hta hYA
              have nTA : ¬ Fork D G 0 2 := fun hTA => block_TA_YA acyc hv hTA hYA
              exact ⟨sepD_lrrr nta nty, .inr ⟨sepM_lrrr nTA nTB nTY nta ntb nty nyt, .inl (sepS_lulr nAB nTB nab nba nbt ntb nya nyb nyt)⟩⟩
            · have nYA := hYA
              by_cases hay : Path D G (D.r 2) (D.r 1)
              · have nta : ¬ Path D G (D.r 0) (D.r 2) := fun hta => block_ta_ay acyc hv hta hay
                exact ⟨sepD_lrrr nta nty, .inr ⟨sepM_lrlr nAB nTB nTY nYA ntb nty nya nyt, .inl (sepS_lulr nAB nTB nab nba nbt ntb nya nyb nyt)⟩⟩
              · have nay := hay
                exact ⟨sepD_lrur nay nty, .inl ⟨.inr (sepL_rlrl nAB nTB nTY nYA nab nay nya nyt), .inl (sepS_lulr nAB nTB nab nba nbt ntb nya nyb nyt)⟩⟩
          · have nYB := hYB
            by_cases hay : Path D G (D.r 2) (D.r 1)
            · have nta : ¬ Path D G (D.r 0) (D.r 2) := fun hta => block_ta_ay acyc hv hta hay
              have ntb : ¬ Path D G (D.r 0) (D.r 3) := fun htb => block_tb_at_ay acyc hv htb hat hay
              have nba : ¬ Path D G (D.r 3) (D.r 2) := fun hba => block_at_ay_ba acyc hv hat hay hba
              have nAB : ¬ Fork D G 2 3 := fun hAB => block_at_ay_AB acyc hv hat hay hAB
              by_cases hby : Path D G (D.r 3) (D.r 1)
              · have nbt : ¬ Path D G (D.r 3) (D.r 0) := fun hbt => block_bt_by acyc hv hbt hby
                have nTB : ¬ Fork D G 0 3 := fun hTB => block_by_TB acyc hv hby hTB
                have nya : ¬ Path D G (D.r 1) (D.r 2) := fun hya => block_ya_at_by acyc hv hya hat hby
                by_cases hTA : Fork D G 0 2
                · have nYA : ¬ Fork D G 1 2 := fun hYA => block_TA_YA acyc hv hTA hYA
                  exact ⟨sepD_lrrr nta nty, .inr ⟨sepM_lrll nTY nYA nYB nty nya nyb nyt, .inl (sepS_lulr nAB nTB nab nba nbt ntb nya nyb nyt)⟩⟩
                · have nTA := hTA
                  exact ⟨sepD_lrrr nta nty, .inr ⟨sepM_lrrl nAB nTA nTY nYB nta nty nyb nyt, .inl (sepS_lulr nAB nTB nab nba nbt ntb nya nyb nyt)⟩⟩
              · have nby := hby
                by_cases hTA : Fork D G 0 2
                · have nya : ¬ Path D G (D.r 1) (D.r 2) := fun hya => block_ya_TA acyc hv hya hTA
                  have nYA : ¬ Fork D G 1 2 := fun hYA => block_TA_YA acyc hv hTA hYA
                  exact ⟨sepD_lrrr nta nty, .inr ⟨sepM_lrll nTY nYA nYB nty nya nyb nyt, .inr (sepN_urrl nAB nYB nab nba nby nta ntb nty nyb)⟩⟩
                · have nTA := hTA
                  exact ⟨sepD_lrrr nta nty, .inr ⟨sepM_lrrl nAB nTA nTY nYB nta nty nyb nyt, .inr (sepN_urrl nAB nYB nab nba nby nta ntb nty nyb)⟩⟩
            · have nay := hay
              by_cases hby : Path D G (D.r 3) (D.r 1)
              · have nbt : ¬ Path D G (D.r 3) (D.r 0) := fun hbt => block_bt_by acyc hv hbt hby
                have nTB : ¬ Fork D G 0 3 := fun hTB => block_by_TB acyc hv hby hTB
                have nya : ¬ Path D G (D.r 1) (D.r 2) := fun hya => block_ya_at_by acyc hv hya hat hby
                have nba : ¬ Path D G (D.r 3) (D.r 2) := fun hba => block_at_by_ba acyc hv hat hby hba
                have nAB : ¬ Fork D G 2 3 := fun hAB => block_at_by_AB acyc hv hat hby hAB
                by_cases hYA : Fork D G 1 2
                · have nta : ¬ Path D G (D.r 0) (D.r 2) := fun hta => block_ta_YA acyc hv hta hYA
                  have nTA : ¬ Fork D G 0 2 := fun hTA => block_TA_YA acyc hv hTA hYA
                  have ntb : ¬ Path D G (D.r 0) (D.r 3) := fun htb => block_tb_at_YA acyc hv htb hat hYA
                  exact ⟨sepD_lrur nay nty, .inr ⟨sepM_lrrl nAB nTA nTY nYB nta nty nyb nyt, .inl (sepS_lulr nAB nTB nab nba nbt ntb nya nyb nyt)⟩⟩
                · have nYA := hYA
                  exact ⟨sepD_lrur nay nty, .inl ⟨.inr (sepL_rlrl nAB nTB nTY nYA nab nay nya nyt), .inr ⟨sepQ_lulr nAB nTB nab nba nbt nya nyb nyt, sepR_lrll nTY nYA nYB nay nya nyb nyt⟩⟩⟩
              · have nby := hby
                by_cases hYA : Fork D G 1 2
                · have nta : ¬ Path D G (D.r 0) (D.r 2) := fun hta => block_ta_YA acyc hv hta hYA
                  have nTA : ¬ Fork D G 0 2 := fun hTA => block_TA_YA acyc hv hTA hYA
                  have ntb : ¬ Path D G (D.r 0) (D.r 3) := fun htb => block_tb_at_YA acyc hv htb hat hYA
                  by_cases hAB : Fork D G 2 3
                  · have nTB : ¬ Fork D G 0 3 := fun hTB => block_TB_YA_AB acyc hv hTB hYA hAB
                    exact ⟨sepD_lrur nay nty, .inr ⟨sepM_lrrr nTA nTB nTY nta ntb nty nyt, .inr (sepN_urul nYB nab nay nby ntb nty nyb)⟩⟩
                  · have nAB := hAB
                    exact ⟨sepD_lrur nay nty, .inr ⟨sepM_lrrl nAB nTA nTY nYB nta nty nyb nyt, .inr (sepN_urul nYB nab nay nby ntb nty nyb)⟩⟩
                · have nYA := hYA
                  by_cases hya : Path D G (D.r 1) (D.r 2)
                  · have nta : ¬ Path D G (D.r 0) (D.r 2) := fun hta => block_ta_ya acyc hv hta hya
                    have nTA : ¬ Fork D G 0 2 := fun hTA => block_ya_TA acyc hv hya hTA
                    have ntb : ¬ Path D G (D.r 0) (D.r 3) := fun htb => block_tb_ya_at acyc hv htb hya hat
                    by_cases hAB : Fork D G 2 3
                    · have nTB : ¬ Fork D G 0 3 := fun hTB => block_ya_TB_AB acyc hv hya hTB hAB
                      exact ⟨sepD_lrur nay nty, .inr ⟨sepM_lrrr nTA nTB nTY nta ntb nty nyt, .inr (sepN_urul nYB nab nay nby ntb nty nyb)⟩⟩
                    · have nAB := hAB
                      exact ⟨sepD_lrur nay nty, .inr ⟨sepM_lrrl nAB nTA nTY nYB nta nty nyb nyt, .inr (sepN_urul nYB nab nay nby ntb nty nyb)⟩⟩
                  · have nya := hya
                    exact ⟨sepD_lrur nay nty, .inr ⟨sepM_lrll nTY nYA nYB nty nya nyb nyt, .inr (sepN_lrll nTY nYA nYB nay nby nty nya nyb nyt)⟩⟩
    · have nat := hat
      by_cases hTB : Fork D G 0 3
      · have nyb : ¬ Path D G (D.r 1) (D.r 3) := fun hyb => block_yb_TB acyc hv hyb hTB
        have nby : ¬ Path D G (D.r 3) (D.r 1) := fun hby => block_by_TB acyc hv hby hTB
        have nTY : ¬ Fork D G 0 1 := fun hTY => block_TY_TB acyc hv hTY hTB
        have nYB : ¬ Fork D G 1 3 := fun hYB => block_TB_YB acyc hv hTB hYB
        by_cases hay : Path D G (D.r 2) (D.r 1)
        · have nta : ¬ Path D G (D.r 0) (D.r 2) := fun hta => block_ta_ay acyc hv hta hay
          have nab : ¬ Path D G (D.r 2) (D.r 3) := fun hab => block_ay_ab_TB acyc hv hay hab hTB
          have nba : ¬ Path D G (D.r 3) (D.r 2) := fun hba => block_ay_ba_TB acyc hv hay hba hTB
          have nAB : ¬ Fork D G 2 3 := fun hAB => block_ay_TB_AB acyc hv hay hTB hAB
          by_cases hTA : Fork D G 0 2
          · have nya : ¬ Path D G (D.r 1) (D.r 2) := fun hya => block_ya_TA acyc hv hya hTA
            have nYA : ¬ Fork D G 1 2 := fun hYA => block_TA_YA acyc hv hTA hYA
            have ntb : ¬ Path D G (D.r 0) (D.r 3) := fun htb => block_tb_ay_TA acyc hv htb hay hTA
            exact ⟨sepD_lrrr nta nty, .inr ⟨sepM_lrll nTY nYA nYB nty nya nyb nyt, .inr (sepN_urrl nAB nYB nab nba nby nta ntb nty nyb)⟩⟩
          · have nTA := hTA
            exact ⟨sepD_lrrr nta nty, .inr ⟨sepM_lrrl nAB nTA nTY nYB nta nty nyb nyt, .inr (sepN_lrrl nAB nTA nTY nYB nab nat nba nby nta nty nyb nyt)⟩⟩
        · have nay := hay
          by_cases hYA : Fork D G 1 2
          · have nta : ¬ Path D G (D.r 0) (D.r 2) := fun hta => block_ta_YA acyc hv hta hYA
            have nTA : ¬ Fork D G 0 2 := fun hTA => block_TA_YA acyc hv hTA hYA
            have nab : ¬ Path D G (D.r 2) (D.r 3) := fun hab => block_ab_TB_YA acyc hv hab hTB hYA
            have nAB : ¬ Fork D G 2 3 := fun hAB => block_TB_YA_AB acyc hv hTB hYA hAB
            exact ⟨sepD_lrur nay nty, .inr ⟨sepM_lrrl nAB nTA nTY nYB nta nty nyb nyt, .inr (sepN_lrul nTY nYB nab nat nay nby nty nyb nyt)⟩⟩
          · have nYA := hYA
            by_cases hya : Path D G (D.r 1) (D.r 2)
            · have nta : ¬ Path D G (D.r 0) (D.r 2) := fun hta => block_ta_ya acyc hv hta hya
              have nTA : ¬ Fork D G 0 2 := fun hTA => block_ya_TA acyc hv hya hTA
              have nab : ¬ Path D G (D.r 2) (D.r 3) := fun hab => block_ya_ab_TB acyc hv hya hab hTB
              have nAB : ¬ Fork D G 2 3 := fun hAB => block_ya_TB_AB acyc hv hya hTB hAB
              exact ⟨sepD_lrur nay nty, .inr ⟨sepM_lrrl nAB nTA nTY nYB nta nty nyb nyt, .inr (sepN_lrul nTY nYB nab nat nay nby nty nyb nyt)⟩⟩
            · have nya := hya
              exact ⟨sepD_lrur nay nty, .inr ⟨sepM_lrll nTY nYA nYB nty nya nyb nyt, .inr (sepN_lrll nTY nYA nYB nay nby nty nya nyb nyt)⟩⟩
      · have nTB := hTB
        by_cases hTA : Fork D G 0 2
        · have nya : ¬ Path D G (D.r 1) (D.r 2) := fun hya => block_ya_TA acyc hv hya hTA
          have nTY : ¬ Fork D G 0 1 := fun hTY => block_TY_TA acyc hv hTY hTA
          have nYA : ¬ Fork D G 1 2 := fun hYA => block_TA_YA acyc hv hTA hYA
          by_cases hay : Path D G (D.r 2) (D.r 1)
          · have nta : ¬ Path D G (D.r 0) (D.r 2) := fun hta => block_ta_ay acyc hv hta hay
            have ntb : ¬ Path D G (D.r 0) (D.r 3) := fun htb => block_tb_ay_TA acyc hv htb hay hTA
            have nyb : ¬ Path D G (D.r 1) (D.r 3) := fun hyb => block_yb_ay_TA acyc hv hyb hay hTA
            have nab : ¬ Path D G (D.r 2) (D.r 3) := fun hab => block_ay_ab_TA acyc hv hay hab hTA
            by_cases hbt : Path D G (D.r 3) (D.r 0)
            · have nby : ¬ Path D G (D.r 3) (D.r 1) := fun hby => block_bt_by acyc hv hbt hby
              have nYB : ¬ Fork D G 1 3 := fun hYB => block_bt_YB acyc hv hbt hYB
              have nba : ¬ Path D G (D.r 3) (D.r 2) := fun hba => block_ay_bt_ba acyc hv hay hbt hba
              have nAB : ¬ Fork D G 2 3 := fun hAB => block_ay_bt_AB acyc hv hay hbt hAB
              exact ⟨sepD_lrrr nta nty, .inr ⟨sepM_lrll nTY nYA nYB nty nya nyb nyt, .inr (sepN_urrl nAB nYB nab nba nby nta ntb nty nyb)⟩⟩
            · have nbt := hbt
              by_cases hAB : Fork D G 2 3
              · have nYB : ¬ Fork D G 1 3 := fun hYB => block_TA_YB_AB acyc hv hTA hYB hAB
                exact ⟨sepD_lrrr nta nty, .inr ⟨sepM_lrll nTY nYA nYB nty nya nyb nyt, .inl (sepS_luur nTB nab nat nbt ntb nyb nyt)⟩⟩
              · have nAB := hAB
                exact ⟨sepD_lrrr nta nty, .inr ⟨sepM_lrlr nAB nTB nTY nYA ntb nty nya nyt, .inl (sepS_luur nTB nab nat nbt ntb nyb nyt)⟩⟩
          · have nay := hay
            by_cases hYB : Fork D G 1 3
            · have ntb : ¬ Path D G (D.r 0) (D.r 3) := fun htb => block_tb_YB acyc hv htb hYB
              have nbt : ¬ Path D G (D.r 3) (D.r 0) := fun hbt => block_bt_YB acyc hv hbt hYB
              have nab : ¬ Path D G (D.r 2) (D.r 3) := fun hab => block_ab_TA_YB acyc hv hab hTA hYB
              have nAB : ¬ Fork D G 2 3 := fun hAB => block_TA_YB_AB acyc hv hTA hYB hAB
              exact ⟨sepD_lrur nay nty, .inl ⟨.inr (sepL_rlrl nAB nTB nTY nYA nab nay nya nyt), .inl (sepS_lrur nTB nTY nab nat nay nbt ntb nty nyt)⟩⟩
            · have nYB := hYB
              by_cases hyb : Path D G (D.r 1) (D.r 3)
              · have ntb : ¬ Path D G (D.r 0) (D.r 3) := fun htb => block_tb_yb acyc hv htb hyb
                have nbt : ¬ Path D G (D.r 3) (D.r 0) := fun hbt => block_yb_bt acyc hv hyb hbt
                have nab : ¬ Path D G (D.r 2) (D.r 3) := fun hab => block_yb_ab_TA acyc hv hyb hab hTA
                have nAB : ¬ Fork D G 2 3 := fun hAB => block_yb_TA_AB acyc hv hyb hTA hAB
                exact ⟨sepD_lrur nay nty, .inl ⟨.inr (sepL_rlrl nAB nTB nTY nYA nab nay nya nyt), .inl (sepS_lrur nTB nTY nab nat nay nbt ntb nty nyt)⟩⟩
              · have nyb := hyb
                by_cases hby : Path D G (D.r 3) (D.r 1)
                · have nbt : ¬ Path D G (D.r 3) (D.r 0) := fun hbt => block_bt_by acyc hv hbt hby
                  have nab : ¬ Path D G (D.r 2) (D.r 3) := fun hab => block_ab_by_TA acyc hv hab hby hTA
                  exact ⟨sepD_lrur nay nty, .inl ⟨.inr (sepL_rlrr nTY nYA nYB nay nya nyb nyt), .inr ⟨sepQ_luur nTB nab nat nbt nyb nyt, sepR_lrul nTY nYB nab nat nay nyb nyt⟩⟩⟩
                · have nby := hby
                  exact ⟨sepD_lrur nay nty, .inr ⟨sepM_lrll nTY nYA nYB nty nya nyb nyt, .inr (sepN_lrll nTY nYA nYB nay nby nty nya nyb nyt)⟩⟩
        · have nTA := hTA
          by_cases hbt : Path D G (D.r 3) (D.r 0)
          · have nyb : ¬ Path D G (D.r 1) (D.r 3) := fun hyb => block_yb_bt acyc hv hyb hbt
            have nby : ¬ Path D G (D.r 3) (D.r 1) := fun hby => block_bt_by acyc hv hbt hby
            have nTY : ¬ Fork D G 0 1 := fun hTY => block_bt_TY acyc hv hbt hTY
            have nYB : ¬ Fork D G 1 3 := fun hYB => block_bt_YB acyc hv hbt hYB
            by_cases hay : Path D G (D.r 2) (D.r 1)
            · have nta : ¬ Path D G (D.r 0) (D.r 2) := fun hta => block_ta_ay acyc hv hta hay
              have nab : ¬ Path D G (D.r 2) (D.r 3) := fun hab => block_ay_ab_bt acyc hv hay hab hbt
              have nba : ¬ Path D G (D.r 3) (D.r 2) := fun hba => block_ay_bt_ba acyc hv hay hbt hba
              have nAB : ¬ Fork D G 2 3 := fun hAB => block_ay_bt_AB acyc hv hay hbt hAB
              exact ⟨sepD_lrrr nta nty, .inr ⟨sepM_lrrl nAB nTA nTY nYB nta nty nyb nyt, .inr (sepN_lrrl nAB nTA nTY nYB nab nat nba nby nta nty nyb nyt)⟩⟩
            · have nay := hay
              by_cases hYA : Fork D G 1 2
              · have nta : ¬ Path D G (D.r 0) (D.r 2) := fun hta => block_ta_YA acyc hv hta hYA
                have nab : ¬ Path D G (D.r 2) (D.r 3) := fun hab => block_ab_bt_YA acyc hv hab hbt hYA
                by_cases hAB : Fork D G 2 3
                · have ntb : ¬ Path D G (D.r 0) (D.r 3) := fun htb => block_tb_YA_AB acyc hv htb hYA hAB
                  exact ⟨sepD_lrur nay nty, .inr ⟨sepM_lrrr nTA nTB nTY nta ntb nty nyt, .inr (sepN_urul nYB nab nay nby ntb nty nyb)⟩⟩
                · have nAB := hAB
                  exact ⟨sepD_lrur nay nty, .inr ⟨sepM_lrrl nAB nTA nTY nYB nta nty nyb nyt, .inr (sepN_lrul nTY nYB nab nat nay nby nty nyb nyt)⟩⟩
              · have nYA := hYA
                by_cases hya : Path D G (D.r 1) (D.r 2)
                · have nta : ¬ Path D G (D.r 0) (D.r 2) := fun hta => block_ta_ya acyc hv hta hya
                  have nab : ¬ Path D G (D.r 2) (D.r 3) := fun hab => block_ya_ab_bt acyc hv hya hab hbt
                  by_cases hAB : Fork D G 2 3
                  · have ntb : ¬ Path D G (D.r 0) (D.r 3) := fun htb => block_tb_ya_AB acyc hv htb hya hAB
                    exact ⟨sepD_lrur nay nty, .inr ⟨sepM_lrrr nTA nTB nTY nta ntb nty nyt, .inr (sepN_urul nYB nab nay nby ntb nty nyb)⟩⟩
                  · have nAB := hAB
                    exact ⟨sepD_lrur nay nty, .inr ⟨sepM_lrrl nAB nTA nTY nYB nta nty nyb nyt, .inr (sepN_lrul nTY nYB nab nat nay nby nty nyb nyt)⟩⟩
                · have nya := hya
                  exact ⟨sepD_lrur nay nty, .inr ⟨sepM_lrll nTY nYA nYB nty nya nyb nyt, .inr (sepN_lrll nTY nYA nYB nay nby nty nya nyb nyt)⟩⟩
          · have nbt := hbt
            by_cases hta : Path D G (D.r 0) (D.r 2)
            · have nya : ¬ Path D G (D.r 1) (D.r 2) := fun hya => block_ta_ya acyc hv hta hya
              have nay : ¬ Path D G (D.r 2) (D.r 1) := fun hay => block_ta_ay acyc hv hta hay
              have nYA : ¬ Fork D G 1 2 := fun hYA => block_ta_YA acyc hv hta hYA
              by_cases hyb : Path D G (D.r 1) (D.r 3)
              · have ntb : ¬ Path D G (D.r 0) (D.r 3) := fun htb => block_tb_yb acyc hv htb hyb
                have nTY : ¬ Fork D G 0 1 := fun hTY => block_yb_TY acyc hv hyb hTY
                have nab : ¬ Path D G (D.r 2) (D.r 3) := fun hab => block_ta_yb_ab acyc hv hta hyb hab
                have nAB : ¬ Fork D G 2 3 := fun hAB => block_ta_yb_AB acyc hv hta hyb hAB
                exact ⟨sepD_lrur nay nty, .inl ⟨.inr (sepL_llrl nAB nTA nYA nab nat nay nya), .inl (sepS_lrur nTB nTY nab nat nay nbt ntb nty nyt)⟩⟩
              · have nyb := hyb
                by_cases hYB : Fork D G 1 3
                · have ntb : ¬ Path D G (D.r 0) (D.r 3) := fun htb => block_tb_YB acyc hv htb hYB
                  have nab : ¬ Path D G (D.r 2) (D.r 3) := fun hab => block_ta_ab_YB acyc hv hta hab hYB
                  have nAB : ¬ Fork D G 2 3 := fun hAB => block_ta_YB_AB acyc hv hta hYB hAB
                  exact ⟨sepD_lrur nay nty, .inl ⟨.inr (sepL_llrl nAB nTA nYA nab nat nay nya), .inl (sepS_luur nTB nab nat nbt ntb nyb nyt)⟩⟩
                · have nYB := hYB
                  exact ⟨sepD_lrur nay nty, .inl ⟨.inr (sepL_llrr nTA nTB nYA nYB nat nay nya nyb), .inr ⟨sepQ_lurr nTA nTB nat nbt nya nyb nyt, sepR_rrll nTA nTB nYA nYB nat nay nya nyb⟩⟩⟩
            · have nta := hta
              by_cases htb : Path D G (D.r 0) (D.r 3)
              · have nyb : ¬ Path D G (D.r 1) (D.r 3) := fun hyb => block_tb_yb acyc hv htb hyb
                have nYB : ¬ Fork D G 1 3 := fun hYB => block_tb_YB acyc hv htb hYB
                by_cases hAB : Fork D G 2 3
                · have nya : ¬ Path D G (D.r 1) (D.r 2) := fun hya => block_tb_ya_AB acyc hv htb hya hAB
                  have nay : ¬ Path D G (D.r 2) (D.r 1) := fun hay => block_tb_ay_AB acyc hv htb hay hAB
                  have nYA : ¬ Fork D G 1 2 := fun hYA => block_tb_YA_AB acyc hv htb hYA hAB
                  exact ⟨sepD_lrur nay nty, .inl ⟨.inr (sepL_llrr nTA nTB nYA nYB nat nay nya nyb), .inr ⟨sepQ_lurr nTA nTB nat nbt nya nyb nyt, sepR_rrll nTA nTB nYA nYB nat nay nya nyb⟩⟩⟩
                · have nAB := hAB
                  by_cases hab : Path D G (D.r 2) (D.r 3)
                  · have nya : ¬ Path D G (D.r 1) (D.r 2) := fun hya => block_tb_ya_ab acyc hv htb hya hab
                    have nay : ¬ Path D G (D.r 2) (D.r 1) := fun hay => block_tb_ay_ab acyc hv htb hay hab
                    have nYA : ¬ Fork D G 1 2 := fun hYA => block_tb_ab_YA acyc hv htb hab hYA
                    exact ⟨sepD_lrur nay nty, .inl ⟨.inr (sepL_llrr nTA nTB nYA nYB nat nay nya nyb), .inr ⟨sepQ_lurr nTA nTB nat nbt nya nyb nyt, sepR_rrll nTA nTB nYA nYB nat nay nya nyb⟩⟩⟩
                  · have nab := hab
                    by_cases hTY : Fork D G 0 1
                    · have nya : ¬ Path D G (D.r 1) (D.r 2) := fun hya => block_ya_TY acyc hv hya hTY
                      exact ⟨sepD_lrrr nta nty, .inl ⟨.inl (sepK_lurl nAB nTA nab nat nta nya nyb nyt), .inr ⟨sepQ_luur nTB nab nat nbt nyb nyt, sepR_rrrl nAB nTB nYB nab nyb⟩⟩⟩
                    · have nTY := hTY
                      exact ⟨sepD_lrrr nta nty, .inl ⟨.inl (sepK_lrrl nAB nTA nTY nYB nab nat nta nty nyb nyt), .inr ⟨sepQ_luur nTB nab nat nbt nyb nyt, sepR_lrrl nAB nTA nTY nYB nab nat nyb nyt⟩⟩⟩
              · have ntb := htb
                by_cases hTY : Fork D G 0 1
                · have nya : ¬ Path D G (D.r 1) (D.r 2) := fun hya => block_ya_TY acyc hv hya hTY
                  have nyb : ¬ Path D G (D.r 1) (D.r 3) := fun hyb => block_yb_TY acyc hv hyb hTY
                  exact ⟨sepD_lrrr nta nty, .inl ⟨.inl (sepK_lurr nTA nTB nat nta ntb nya nyb nyt), .inl (sepS_lurr nTA nTB nat nbt nta ntb nya nyb nyt)⟩⟩
                · have nTY := hTY
                  exact ⟨sepD_lrrr nta nty, .inl ⟨.inl (sepK_lrrr nTA nTB nTY nat nta ntb nty nyt), .inl (sepS_lrrr nTA nTB nTY nat nbt nta ntb nty nyt)⟩⟩

theorem necessary : Formula.Necessary F C := by
  intro n G acyc r inj hv
  exact criterion ⟨r,inj⟩ G acyc hv

end

end IdTheory.Discovered.Shape41

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape41.F IdTheory.Discovered.Shape41.C :=
  IdTheory.Discovered.Shape41.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape41.F IdTheory.Discovered.Shape41.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape41.necessary

#print axioms IdTheory.Discovered.Shape41.necessary
