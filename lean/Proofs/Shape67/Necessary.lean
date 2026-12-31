import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape67

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b) (P(t | a, y) P(y | a, b)) / ((sum_{y} P(t | a, y) P(y | a, b)))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.div (.mul (.prob 0 {1, 2}) (.prob 1 {2, 3})) (.sum {1} (.mul (.prob 0 {1, 2}) (.prob 1 {2, 3})))))))

/-- The criterion: (((({T} ⊥ {B} | {A, Y} in G) ∨ (({T} ⊥ {Y} | {A} in G) ∧ ({T} ⊥ {Y} | {A, B} in G))) ∧ ((({T} ⊥ {Y} | {B} in G[under T]) ∧ ¬(T ∈ An(B) in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G)))) ∨ (¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {A} in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B} in G)))). -/
def C : Crit 4 := (.or (.and (.or (.dsep ⟨[], []⟩ [0] [3] [2, 1]) (.and (.dsep ⟨[], []⟩ [0] [1] [2]) (.dsep ⟨[], []⟩ [0] [1] [2, 3]))) (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.not (.anc ⟨[], []⟩ 0 3))) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [3] [1] [0])))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [0] [1] [2]) (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [3])))))
/-! Binary experiments. A world consists of the four role values and m independent
fair bits. Each role has two integer weights summing to eight. Under treatment
the first weight becomes a point mass at true, still scaled by eight.
The functions here use rationals for direct reduction in the kernel. -/

section
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
abbrev R := Fin 4
abbrev W (m : ℕ) := (R → Bool) × (Fin m → Bool)
abbrev Rows (m : ℕ) := R → W m → Bool → ℕ
variable {m : ℕ}

def countBits : (m : ℕ) → ((Fin m → Bool) → ℕ) → ℕ
  | 0, f => f (fun _ => false)
  | n+1, f => countBits n (fun s => f (Fin.cons true s)) +
    countBits n (fun s => f (Fin.cons false s))

def wt (K : Rows m) (d : Bool) (w : W m) : ℕ :=
  (if d then (if w.1 0 then 8 else 0) else K 0 w (w.1 0)) *
    K 1 w (w.1 1) * K 2 w (w.1 2) * K 3 w (w.1 3)

def mass (K : Rows m) (d : Bool) (p : (R → Bool) → Bool) : ℚ :=
  (countBits 4 (fun s => if p s then countBits m (fun z => wt K d (s,z)) else 0) : ℚ) /
    (2^m * 8^4)

def two (f : Bool → ℚ) := f true + f false

def answer (K : Rows m) : ℚ :=
  let q := mass K false
  two fun b => two fun a =>
    let g := fun y =>
      (q (fun s => s 0 && s 1 == y && s 2 == a) / q (fun s => s 1 == y && s 2 == a)) *
      (q (fun s => s 1 == y && s 2 == a && s 3 == b) / q (fun s => s 2 == a && s 3 == b))
    (q (fun s => s 0 && s 2 == a && s 3 == b) / q (fun s => s 0 && s 3 == b)) *
    ((q (fun s => s 3 == b) / q (fun _ => true)) * (g true / two g))

def bump (b v : Bool) : ℕ := if b == v then 2 else 0

end

/-! Extending validity to tables with zeros. Near means convergence as the positive
smoothing parameter goes to zero. We add that parameter to every table entry
and renormalize. Positive role margins suffice for every division in the formula. -/

noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

abbrev Eps := {e : ℝ // 0 < e}

def Near (f : Eps → ℝ) (a : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ e : Eps, e.val < δ → |f e - a| < ε

namespace Near
variable {f g : Eps → ℝ} {a b : ℝ}

theorem const (a : ℝ) : Near (fun _ => a) a :=
  fun _ h => ⟨1, one_pos, fun _ _ => by simpa using h⟩

theorem small : Near (fun e => e.val) 0 :=
  fun ε h => ⟨ε, h, fun e he => by simpa [abs_of_pos e.property] using he⟩

theorem unique (u : Near f a) (v : Near f b) (hn : a ≠ b) : False := by
  have h : 0 < |a - b| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hn))
  obtain ⟨p,hp,u⟩ := u _ h
  obtain ⟨q,hq,v⟩ := v _ h
  let e : Eps := ⟨min p q / 2, half_pos (lt_min hp hq)⟩
  have l : e.val < min p q := half_lt_self (lt_min hp hq)
  have h1 := u e (lt_min_iff.mp l).1
  rw [abs_sub_comm] at h1
  linarith [v e (lt_min_iff.mp l).2, abs_sub_le a (f e) b]

theorem add (u : Near f a) (v : Near g b) : Near (fun e => f e + g e) (a+b) := by
  intro ε h
  obtain ⟨p,hp,u⟩ := u _ (half_pos h)
  obtain ⟨q,hq,v⟩ := v _ (half_pos h)
  refine ⟨min p q, lt_min hp hq, fun e he => ?_⟩
  rw [show f e + g e - (a+b) = f e - a + (g e - b) by ring]
  exact lt_of_le_of_lt (abs_add_le _ _) (by linarith [u e (lt_min_iff.mp he).1, v e (lt_min_iff.mp he).2])

theorem mul (u : Near f a) (v : Near g b) : Near (fun e => f e * g e) (a*b) := by
  intro ε h
  have ha : 0 < |a| + 1 := by linarith [abs_nonneg a]
  have hb : 0 < |b| + 1 := by linarith [abs_nonneg b]
  obtain ⟨p,hp,u⟩ := u _ (lt_min one_pos (div_pos (half_pos h) hb))
  obtain ⟨q,hq,v⟩ := v _ (div_pos (half_pos h) ha)
  refine ⟨min p q, lt_min hp hq, fun e he => ?_⟩
  obtain ⟨h1,h2⟩ := lt_min_iff.mp (u e (lt_min_iff.mp he).1)
  have h3 : |f e| ≤ |a| + 1 := by linarith [abs_sub_abs_le_abs_sub (f e) a]
  rw [show f e * g e - a*b = (f e - a)*b + (g e - b)*f e by ring]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul, abs_mul]
  have l := (mul_le_mul_of_nonneg_left (show |b| ≤ |b|+1 by linarith)
    (abs_nonneg (f e-a))).trans_lt ((lt_div_iff₀ hb).mp h2)
  have r := (mul_le_mul_of_nonneg_left h3 (abs_nonneg (g e-b))).trans_lt
    ((lt_div_iff₀ ha).mp (v e (lt_min_iff.mp he).2))
  linarith

theorem inv (u : Near f a) (ha : 0 < a) : Near (fun e => (f e)⁻¹) a⁻¹ := by
  intro ε h
  obtain ⟨p,hp,u⟩ := u _ (lt_min (half_pos ha) (mul_pos h (mul_pos (half_pos ha) ha)))
  refine ⟨p,hp,fun e he => ?_⟩
  obtain ⟨h1,h2⟩ := lt_min_iff.mp (u e he)
  have h3 : a/2 < f e := by linarith [(abs_lt.mp h1).1]
  have h4 := (half_pos ha).trans h3
  rw [inv_sub_inv h4.ne' ha.ne', abs_div, abs_of_pos (mul_pos h4 ha), abs_sub_comm]
  exact (div_lt_iff₀ (mul_pos h4 ha)).mpr
    (h2.trans (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h3 ha) h))

theorem div (u : Near f a) (v : Near g b) (hb : 0 < b) :
    Near (fun e => f e / g e) (a/b) := by
  simp only [div_eq_mul_inv]
  exact u.mul (v.inv hb)

variable {α : Type} {F : Eps → α → ℝ} {A : α → ℝ}

theorem sum (s : Finset α) (u : ∀ i, Near (fun e => F e i) (A i)) :
    Near (fun e => ∑ i ∈ s, F e i) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const _
  | insert i s hi ih => simp only [sum_insert hi]; exact (u i).add ih

theorem prod (s : Finset α) (u : ∀ i, Near (fun e => F e i) (A i)) :
    Near (fun e => ∏ i ∈ s, F e i) (∏ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact const _
  | insert i s hi ih => simp only [prod_insert hi]; exact (u i).mul ih

end Near

variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}
abbrev Asn (c : Fin n → ℕ) := ∀ i, Fin (c i)

structure Weak (G : Graph (Fin n)) (c : Fin n → ℕ) where
  p : ∀ i, Asn c → Fin (c i) → ℝ
  local_ : ∀ i x x', (∀ j ∈ G i, x j = x' j) → p i x = p i x'
  nn : ∀ i x v, 0 ≤ p i x v
  norm : ∀ i x, ∑ v, p i x v = 1

namespace Weak
variable {c : Fin n → ℕ} (M : Weak G c)

def smooth (e : Eps) : Model G (fun i => Fin (c i)) where
  cpt i x v := (M.p i x v + e.val) / (1 + (c i : ℝ)*e.val)
  local_ i x x' h := by rw [M.local_ i x x' h]
  pos i x v := div_pos (add_pos_of_nonneg_of_pos (M.nn i x v) e.property)
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (Nat.cast_nonneg _) e.property.le))
  norm i x := by
    rw [← Finset.sum_div, sum_add_distrib, M.norm]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact div_self (add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg (Nat.cast_nonneg _) e.property.le)).ne'

def joint (x : Asn c) := ∏ i, M.p i x (x i)
def post (t : Fin n) (z x : Asn c) :=
  if x t = z t then ∏ i ∈ univ \ {t}, M.p i x (x i) else 0

theorem nearP (i : Fin n) (x : Asn c) :
    Near (fun e => (M.smooth e).cpt i x (x i)) (M.p i x (x i)) := by
  have h := ((Near.const (M.p i x (x i))).add Near.small).div
    ((Near.const 1).add ((Near.const (c i : ℝ)).mul Near.small)) (by simp)
  simpa only [smooth,add_zero,mul_zero,div_one] using h

theorem nearJ (x : Asn c) : Near (fun e => (M.smooth e).joint x) (M.joint x) := by
  unfold Model.joint joint
  exact Near.prod _ (fun i => M.nearP i x)

theorem nearPost (t : Fin n) (z x : Asn c) :
    Near (fun e => (M.smooth e).doJoint {t} z x) (M.post t z x) := by
  simp only [Model.doJoint, post, mem_singleton, forall_eq]
  by_cases h : x t = z t
  · simp only [ite_eq_left h]
    exact Near.prod _ (fun i => M.nearP i x)
  · simp only [ite_eq_right h]
    exact Near.const _

theorem limitEval (h : ∀ S : Finset R, ∀ x : Asn c, 0 < marg M.joint (S.image r) x)
    (f : Formula R) (x : Asn c) :
    Near (fun e => (f.map r).eval (M.smooth e).joint x) ((f.map r).eval M.joint x) ∧
    0 < (f.map r).eval M.joint x := by
  induction f generalizing x with
  | prob v S =>
    have hm (A : Finset (Fin n)) :
        Near (fun e => marg (M.smooth e).joint A x) (marg M.joint A x) :=
      Near.sum _ M.nearJ
    have hn := h (insert v S) x
    rw [image_insert, ← singleton_union] at hn
    exact ⟨(hm _).div (hm _) (h S x), div_pos hn (h S x)⟩
  | mul a b ha hb =>
    exact ⟨(ha x).1.mul (hb x).1, mul_pos (ha x).2 (hb x).2⟩
  | div a b ha hb =>
    exact ⟨(ha x).1.div (hb x).1 (hb x).2, div_pos (ha x).2 (hb x).2⟩
  | sum S a ha =>
    simp only [Formula.map, Formula.eval_sum]
    exact ⟨Near.sum _ (fun z => (ha z).1),
      sum_pos' (fun z _ => (ha z).2.le) ⟨x,by simp,(ha x).2⟩⟩

theorem transfer (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h : ∀ S : Finset R, ∀ x : Asn c, 0 < marg M.joint (S.image r) x) (z : Asn c) :
    (F.map r).eval M.joint z = marg (M.post (r 0) z) {r 1} z := by
  have e := (M.limitEval h F z).1
  have hm : Near (fun ε => (M.smooth ε).effect (r 0) (r 1) z)
      (marg (M.post (r 0) z) {r 1} z) := Near.sum _ (M.nearPost _ z)
  have he (ε : Eps) := hv c (M.smooth ε) z
  simp only [he] at e
  exact Classical.byContradiction (e.unique hm)

end Weak
end

/-! Transmitting bits through the original DAG. A wire may have only non-role
vertices in its interior. Each non-role stores the reachable coordinates of the
world, using false for the rest. Each bit has one hidden source. A source draws
all its new bits independently, including when several forks share a source.
The choice in pick only fills out parent assignments to complete worlds.
The fit lemmas show that all choices agree on the coordinates actually read. -/

noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable {n m : ℕ} {G : Graph (Fin n)} {r : R → Fin n} {K : Rows m}

def Hidden (r : R → Fin n) (i : Fin n) := ∀ k, i ≠ r k

inductive Wire (G : Graph (Fin n)) (r : R → Fin n) (i : Fin n) : Fin n → Prop
  | edge {j} : i ∈ G j → Wire G r i j
  | step {j k} : Wire G r i j → Hidden r j → j ∈ G k → Wire G r i k

def Dir (G : Graph (Fin n)) (r : R → Fin n) (a b : R) := Wire G r (r a) (r b)
def Fork (G : Graph (Fin n)) (r : R → Fin n) (a b : R) :=
  ∃ i, Hidden r i ∧ Wire G r i (r a) ∧ Wire G r i (r b)

structure Net (G : Graph (Fin n)) (r : R → Fin n) (K : Rows m) where
  inj : Function.Injective r
  src : Fin m → Fin n
  hid : ∀ j, Hidden r (src j)
  dep : ∀ k (u w : W m), (∀ j, Dir G r j k → u.1 j = w.1 j) →
    (∀ j, Wire G r (src j) (r k) → u.2 j = w.2 j) → K k u = K k w
  pos : ∀ k w b, 0 < K k w b
  norm : ∀ k w, K k w true + K k w false = 8

namespace Net
variable (N : Net G r K)
open Classical

def size (r : R → Fin n) (m : ℕ) (i : Fin n) :=
  if Hidden r i then Fintype.card (W m) else Fintype.card Bool

abbrev Space (r : R → Fin n) (m : ℕ) := Asn (size r m)

def obs (m : ℕ) (k : R) : Fin (size r m (r k)) ≃ Bool :=
  (finCongr (show size r m (r k) = Fintype.card Bool from
    ite_eq_right (fun h => h k rfl))).trans (Fintype.equivFin Bool).symm

def aux (m : ℕ) {i : Fin n} (h : Hidden r i) : Fin (size r m i) ≃ W m :=
  (finCongr (show size r m i = Fintype.card (W m) from ite_eq_left h)).trans
    (Fintype.equivFin (W m)).symm

def view (x : Space r m) (k : R) := obs m (r := r) k (x (r k))

def mask (i : Fin n) (w : W m) : W m :=
  (fun k => if Wire G r (r k) i then w.1 k else false,
   fun k => if N.src k = i ∨ Wire G r (N.src k) i then w.2 k else false)

theorem seen {i : Fin n} (h : ¬Hidden r i) : ∃ k, i = r k := by
  simpa [Hidden] using h

def code (w : W m) : Space r m := fun i =>
  if h : Hidden r i then (aux m h).symm (N.mask i w)
  else
    let k := (seen h).choose
    let e := (seen h).choose_spec
    (finCongr (congrArg (size r m) e)).symm ((obs m (r := r) k).symm (w.1 k))

theorem atRole (w : W m) (k : R) :
    N.code w (r k) = (obs m (r := r) k).symm (w.1 k) := by
  have h : ¬ Hidden r (r k) := fun h => h k rfl
  unfold code
  rw [dite_eq_right h]
  have e := N.inj (seen h).choose_spec
  dsimp only
  generalize_proofs he
  generalize (seen h).choose = j at *
  subst j
  rfl

theorem atHidden (w : W m) {i : Fin n} (h : Hidden r i) :
    aux m h (N.code w i) = N.mask i w := by simp [code,h]

@[simp] theorem readCode (w : W m) (k : R) : view (N.code w) k = w.1 k := by
  simp [view,atRole]

def decode (x : Space r m) : W m :=
  (view x, fun k => (aux m (N.hid k) (x (N.src k))).2 k)

theorem inverse (w : W m) : N.decode (N.code w) = w := by
  apply Prod.ext
  · exact funext (N.readCode w)
  · funext k
    simp [decode,atHidden,mask]

theorem codeInj : Function.Injective N.code :=
  Function.LeftInverse.injective N.inverse

def Fit (i : Fin n) (x : Space r m) (w : W m) : Prop :=
  ∀ j ∈ G i, x j = N.code w j

def pick (i : Fin n) (x : Space r m) : W m :=
  if h : ∃ w, N.Fit i x w then h.choose else (fun _ => false, fun _ => false)

theorem picked (i : Fin n) (w : W m) : N.Fit i (N.code w) (N.pick i (N.code w)) := by
  have h : ∃ u, N.Fit i (N.code w) u := ⟨w,fun _ _ => rfl⟩
  rw [pick,dite_eq_left h]
  exact h.choose_spec

theorem fitObs {i : Fin n} {w u : W m} (h : N.Fit i (N.code w) u)
    (k : R) (l : Wire G r (r k) i) : w.1 k = u.1 k := by
  cases l with
  | edge e =>
    exact (obs m (r := r) k).symm.injective (by simpa only [atRole] using h _ e)
  | step p hj e =>
    have eq := congrArg (aux m hj) (h _ e)
    rw [atHidden,atHidden] at eq
    simpa [mask,p] using congrArg (fun s : W m => s.1 k) eq

theorem fitBit {i : Fin n} {w u : W m} (h : N.Fit i (N.code w) u)
    (k : Fin m) (l : Wire G r (N.src k) i) : w.2 k = u.2 k := by
  cases l with
  | edge e =>
    have eq := congrArg (aux m (N.hid k)) (h _ e)
    rw [atHidden,atHidden] at eq
    simpa [mask] using congrArg (fun s : W m => s.2 k) eq
  | step p hj e =>
    have eq := congrArg (aux m hj) (h _ e)
    rw [atHidden,atHidden] at eq
    simpa [mask,p] using congrArg (fun s : W m => s.2 k) eq

abbrev Seeds (i : Fin n) := {k // N.src k = i} → Bool

def replace (i : Fin n) (w : W m) (s : N.Seeds i) : W m :=
  (w.1,fun k => if h : N.src k = i then s ⟨k,h⟩ else w.2 k)

def noise (i : Fin n) : ℝ := (2⁻¹ : ℝ) ^ (univ.filter fun k => N.src k = i).card

theorem noisePos (i : Fin n) : 0 < N.noise i := by
  unfold noise
  exact pow_pos (inv_pos.mpr (by norm_num)) _

theorem noiseNorm (i : Fin n) : ∑ _ : N.Seeds i, N.noise i = 1 := by
  simp only [noise, sum_const, card_univ, Seeds, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_subtype,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
  simp

def table (i : Fin n) (x : Space r m) (v : Fin (size r m i)) : ℝ :=
  if h : Hidden r i then
    ∑ s : N.Seeds i, if N.code (N.replace i (N.pick i x) s) i = v then N.noise i else 0
  else
    let k := (seen h).choose
    let e := (seen h).choose_spec
    (K k (N.pick i x) (obs m (r := r) k (finCongr (congrArg (size r m) e) v)) : ℝ) / 8

theorem tRole (k : R) (x : Space r m) (v : Fin (size r m (r k))) :
    N.table (r k) x v = (K k (N.pick (r k) x) (obs m (r := r) k v) : ℝ) / 8 := by
  have h : ¬ Hidden r (r k) := fun h => h k rfl
  unfold table
  rw [dite_eq_right h]
  have e := N.inj (seen h).choose_spec
  dsimp only
  generalize_proofs he
  generalize (seen h).choose = j at *
  subst j
  rfl

def weak : Weak G (size r m) where
  p := N.table
  local_ i x x' e := by
    have eq : N.Fit i x = N.Fit i x' := by
      funext w
      unfold Fit
      exact propext (forall₂_congr fun j hj => by rw [e j hj])
    have u : N.pick i x = N.pick i x' := by unfold pick; rw [eq]
    funext v
    unfold table
    rw [u]
  nn i x v := by
    by_cases h : Hidden r i
    · rw [table,dite_eq_left h]
      apply sum_nonneg; intro s _; split
      · exact (N.noisePos i).le
      · exact le_rfl
    · obtain ⟨k,rfl⟩ := seen h
      rw [tRole]
      exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
  norm i x := by
    by_cases h : Hidden r i
    · simp only [table,dite_eq_left h]
      rw [sum_comm]
      simpa using N.noiseNorm i
    · obtain ⟨k,rfl⟩ := seen h
      simp only [tRole]
      rw [Equiv.sum_comp (obs m (r := r) k)
        (fun b => (K k (N.pick (r k) x) b : ℝ) / 8), Fintype.sum_bool, ← add_div,
        ← Nat.cast_add,N.norm]
      norm_num

end Net
end

/-! At a coded assignment every hidden table contributes just the probability of
the bits born there. Conversely, induction in a topological order shows that
a nonzero hidden product forces an assignment to equal the encoding of its
decoded world. This holds under intervention as well. -/

noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable {n m : ℕ} {G : Graph (Fin n)} {r : R → Fin n} {K : Rows m}

namespace Net
variable (N : Net G r K)
open Classical

theorem maskEq {i : Fin n} (hi : Hidden r i) (w : W m) (s : N.Seeds i)
    (h : N.Fit i (N.code w) (N.pick i (N.code w))) (e : ∀ k hk, s ⟨k,hk⟩ = w.2 k) :
    N.code (N.replace i (N.pick i (N.code w)) s) i = N.code w i := by
  apply (aux m hi).injective
  rw [atHidden,atHidden]
  apply Prod.ext
  · funext k
    by_cases a : Wire G r (r k) i
    · simp [mask,replace,a,N.fitObs h k a]
    · simp [mask,a]
  · funext k
    by_cases a : N.src k = i
    · simp [mask,replace,a,e]
    · by_cases b : Wire G r (N.src k) i
      · simp [mask,replace,a,b,N.fitBit h k b]
      · simp [mask,a,b]

theorem readSeed {i : Fin n} (hi : Hidden r i) (w : W m) (s : N.Seeds i)
    (k : {k // N.src k = i}) :
    (aux m hi (N.code (N.replace i w s) i)).2 k.val = s k := by
  simp [atHidden,mask,replace,k.property]

theorem hTable {i : Fin n} (hi : Hidden r i) (w : W m) :
    N.weak.p i (N.code w) (N.code w i) = N.noise i := by
  change N.table _ _ _ = _
  rw [table,dite_eq_left hi]
  let s : N.Seeds i := fun k => w.2 k.val
  rw [sum_eq_single s]
  · exact ite_eq_left (N.maskEq hi w s (N.picked i w) (fun _ _ => rfl))
  · intro b _ h
    apply ite_eq_right
    intro e
    apply h
    funext k
    rw [← N.readSeed hi (N.pick i (N.code w)) b k,e,atHidden]
    simp [mask,k.property,s]
  · simp

theorem oTable (k : R) (w : W m) :
    N.weak.p (r k) (N.code w) (N.code w (r k)) =
    (K k w (w.1 k) : ℝ) / 8 := by
  have h := N.picked (r k) w
  change N.table _ _ _ = _
  rw [tRole,← N.dep k w _ (N.fitObs h) (N.fitBit h),atRole,Equiv.apply_symm_apply]

theorem support (hG : Acyclic G) (x : Space r m)
    (hx : ∀ i, Hidden r i → N.weak.p i x (x i) ≠ 0) :
    x = N.code (N.decode x) := by
  obtain ⟨d,hd⟩ := hG
  funext i
  induction i using (measure d).wf.induction with
  | h i ih =>
    by_cases hi : Hidden r i
    · have h : N.table i x (x i) ≠ 0 := hx i hi
      rw [table,dite_eq_left hi] at h
      obtain ⟨s,hs⟩ : ∃ s : N.Seeds i, N.code (N.replace i (N.pick i x) s) i = x i := by
        by_contra! he
        exact h (sum_eq_zero fun s _ => ite_eq_right (he s))
      have f : N.pick i x = N.pick i (N.code (N.decode x)) := by
        have eq : N.Fit i x = N.Fit i (N.code (N.decode x)) := by
          funext w
          exact propext (forall₂_congr fun j hj => by rw [ih j (hd _ _ hj)])
        unfold pick
        rw [eq]
      refine hs.symm.trans ?_
      rw [f]
      apply N.maskEq hi _ s (N.picked _ _)
      intro k hk
      rw [← N.readSeed hi (N.pick i x) s ⟨k,hk⟩,hs]
      subst i
      rfl
    · obtain ⟨k,rfl⟩ := seen hi
      rw [atRole]
      exact ((obs m (r := r) k).symm_apply_apply (x (r k))).symm

theorem factor (w : W m) (S : Finset R) :
    (∏ i ∈ univ \ S.image r, N.weak.p i (N.code w) (N.code w i)) =
      (2⁻¹ : ℝ)^m * ∏ k ∈ univ \ S, (K k w (w.1 k) : ℝ) / 8 := by
  let f := fun i => N.weak.p i (N.code w) (N.code w i)
  let A := univ.image r
  have hn : (∏ i ∈ univ \ A, f i) = (2⁻¹ : ℝ)^m := by
    calc
      _ = ∏ i ∈ univ \ A, N.noise i := by
        apply prod_congr rfl
        intro i hi
        exact N.hTable (fun k e => (mem_sdiff.mp hi).2 (mem_image.mpr ⟨k,mem_univ _,e.symm⟩)) w
      _ = ∏ _ : Fin m, (2⁻¹ : ℝ) := by
        have hm (j : Fin m) (_ : j ∈ univ) : N.src j ∈ univ \ A := by
          simp only [A,mem_sdiff,mem_univ,mem_image,true_and]
          rintro ⟨k,e⟩
          exact N.hid j k e.symm
        rw [← prod_fiberwise_of_maps_to hm]
        simp only [noise,prod_const]
      _ = _ := by simp
  have ee : univ \ S.image r = (univ \ A) ∪ (univ \ S).image r := by
    ext i
    by_cases h : Hidden r i
    · have eh : ∀ k, r k ≠ i := fun k => (h k).symm
      simp [A,mem_image,eh]
    · obtain ⟨k,rfl⟩ := seen h
      simp [A,mem_image,N.inj.eq_iff]
  have dd : Disjoint (univ \ A) ((univ \ S).image r) := by
    apply disjoint_left.mpr
    intro i hi hh
    obtain ⟨k,_,rfl⟩ := mem_image.mp hh
    exact (mem_sdiff.mp hi).2 (mem_image.mpr ⟨k,mem_univ _,rfl⟩)
  rw [ee,prod_union dd,prod_image N.inj.injOn]
  exact congrArg₂ (· * ·) hn (prod_congr rfl fun k _ => N.oTable k w)

end Net
end

/-! Sum over the image of the encoding and use injectivity to sum over worlds.
This gives the same margin calculation for observations and interventions. -/

noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable {n m : ℕ} {G : Graph (Fin n)} {r : R → Fin n} {K : Rows m}

theorem cb_eq (l : ℕ) (f : (Fin l → Bool) → ℕ) : countBits l f = ∑ s, f s := by
  induction l with
  | zero =>
    rw [countBits,Fintype.sum_unique]
    exact congrArg f (Subsingleton.elim _ _)
  | succ l ih =>
    rw [countBits,ih,ih,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (l+1) => Bool)) f,
      Fintype.sum_prod_type,Fintype.sum_bool]
    rfl

theorem mass_eq (K : Rows m) (d : Bool) (p : (R → Bool) → Bool) :
    (mass K d p : ℝ) =
      ∑ w : W m, if p w.1 then (wt K d w : ℝ) / (2^m * 8^4) else 0 := by
  rw [Fintype.sum_prod_type]
  have cp (a : ℚ) (n : ℕ) : ((a ^ n : ℚ) : ℝ) = (a : ℝ)^n := by
    induction n <;> simp_all [pow_succ]
  unfold mass
  rw [Rat.cast_div,Rat.cast_mul,cp,cp,Rat.cast_natCast]
  simp only [cb_eq,Rat.cast_ofNat,Nat.cast_sum,sum_div]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : p s = true <;> simp [h,sum_div]

namespace Net
variable (N : Net G r K)

def ref : Space r m := N.code (fun _ => true, fun _ => false)
def law (d : Bool) := if d then N.weak.post (r 0) N.ref else N.weak.joint

theorem eqRole (x z : Space r m) (k : R) : x (r k) = z (r k) ↔ view x k = view z k :=
  (obs m (r := r) k).injective.eq_iff.symm

theorem lawCode (w : W m) (d : Bool) :
    N.law d (N.code w) = (wt K d w : ℝ) / (2^m * 8^4) := by
  cases d
  · have h := N.factor w ∅
    simp only [image_empty,sdiff_empty,Fin.prod_univ_four] at h
    rw [show N.law false (N.code w) = _ from h]
    simp only [wt,Bool.false_eq_true,↓reduceIte,Nat.cast_mul]
    rw [inv_pow]; ring
  · have h := N.factor w {0}
    have es : (univ : Finset R) \ {0} = {1,2,3} := by decide
    rw [image_singleton,es,prod_insert (by decide),prod_insert (by decide),prod_singleton] at h
    change N.weak.post (r 0) N.ref (N.code w) = _
    unfold Weak.post
    simp only [h,eqRole,ref,readCode,inv_pow]
    cases he : w.1 0 <;> simp [wt,he]
    ring

theorem lawMass (hG : Acyclic G) (d : Bool) (p : (R → Bool) → Bool) :
    (∑ x : Space r m, if p (view x) then N.law d x else 0) = (mass K d p : ℝ) := by
  rw [mass_eq,← sum_subset (subset_univ (univ.image N.code)) (f := fun x =>
    if p (view x) then N.law d x else 0),sum_image N.codeInj.injOn]
  · refine sum_congr rfl fun w _ => ?_
    rw [show view (N.code w) = w.1 from funext (N.readCode w),lawCode _]
  · intro x _ hx
    suffices N.law d x = 0 by simp [this]
    by_contra h
    apply hx
    refine mem_image.mpr ⟨N.decode x,mem_univ _,(N.support hG x ?_).symm⟩
    intro i hi h0
    apply h
    cases d
    · exact prod_eq_zero (mem_univ i) h0
    · change N.weak.post (r 0) N.ref x = 0
      unfold Weak.post
      split
      · exact prod_eq_zero (mem_sdiff.mpr ⟨mem_univ i, by simpa using hi 0⟩) h0
      · rfl

theorem lawPos (S : Finset R) (x : Space r m) :
    0 < marg N.weak.joint (S.image r) x := by
  let w : W m := (view x,fun _ => false)
  refine sum_pos' (fun z _ => prod_nonneg fun i _ => N.weak.nn _ _ _) ⟨N.code w,?_,?_⟩
  · simp only [mem_filter]
    refine ⟨mem_univ _,?_⟩
    intro i hi
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    exact (eqRole _ _ k).mpr (N.readCode _ _)
  · change 0 < N.law false (N.code w)
    rw [lawCode _]
    have hl : 0 < wt K false w := by
      simp only [wt,Bool.false_eq_true,↓reduceIte]
      exact mul_pos (mul_pos (mul_pos (N.pos _ _ _) (N.pos _ _ _)) (N.pos _ _ _)) (N.pos _ _ _)
    exact div_pos (by exact_mod_cast hl) (mul_pos (pow_pos (by norm_num) _) (by norm_num))

theorem margin (hG : Acyclic G) (d : Bool) (S : Finset (Fin n)) (x : Space r m)
    (p : (R → Bool) → Bool)
    (hp : ∀ z : Space r m, (∀ i ∈ S, z i = x i) ↔ p (view z) = true) :
    marg (N.law d) S x = (mass K d p : ℝ) := by
  rw [marg,sum_filter,← N.lawMass hG]
  refine sum_congr rfl fun z _ => ?_
  simp only [hp]

theorem marginO (hG : Acyclic G) (S : Finset (Fin n)) (x : Space r m)
    (p : (R → Bool) → Bool)
    (hp : ∀ z : Space r m, (∀ i ∈ S, z i = x i) ↔ p (view z) = true) :
    marg N.weak.joint S x = (mass K false p : ℝ) :=
  N.margin hG false S x p hp

end Net
end

/-! Compute the bound formula on the simulation. The outer sum ranges over B
and A, and the inner sum rebinds Y alone. The treatment and outcome are
both evaluated at true. -/

noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable {n m : ℕ} {G : Graph (Fin n)} {r : R → Fin n} {K : Rows m}

def score (K : Rows m) (a b y : Bool) :=
  let q := mass K false
  (q (fun s => s 0 && s 1 == y && s 2 == a) / q (fun s => s 1 == y && s 2 == a)) *
  (q (fun s => s 1 == y && s 2 == a && s 3 == b) / q (fun s => s 2 == a && s 3 == b))

def block (K : Rows m) (b a : Bool) :=
  let q := mass K false
  (q (fun s => s 0 && s 2 == a && s 3 == b) / q (fun s => s 0 && s 3 == b)) *
  ((q (fun s => s 3 == b) / q (fun _ => true)) * (score K a b true / two (score K a b)))

def num : Formula R := .mul (.prob 0 {1,2}) (.prob 1 {2,3})
def part : Formula R := .mul (.prob 2 {0,3}) (.mul (.prob 3 ∅) (.div num (.sum {1} num)))

namespace Net
variable (N : Net G r K)

def put (x : Space r m) (k : R) (b : Bool) : Space r m :=
  Function.update x (r k) ((obs m (r := r) k).symm b)

theorem atPut (x : Space r m) (i k : R) (b : Bool) (hr : Function.Injective r) :
    view (put x k b) i = if i = k then b else view x i := by
  by_cases h : i = k
  · subst i; simp [view,put]
  · simp [view,put,h,Function.update_of_ne (hr.ne h)]

theorem sumOne (x : Space r m) (k : R) (f : Space r m → ℝ) :
    ∑ z ∈ off {r k} x, f z = ∑ b : Bool, f (put x k b) := by
  rw [← insert_empty_eq, sum_off_insert (notMem_empty _),off_empty,sum_singleton]
  exact (Equiv.sum_comp (obs m (r := r) k).symm (fun v => f (Function.update x (r k) v))).symm

theorem sumTwo (x : Space r m) (f : Space r m → ℝ) (hr : Function.Injective r) :
    ∑ z ∈ off {r 2,r 3} x, f z = ∑ b : Bool, ∑ a : Bool, f (put (put x 3 b) 2 a) := by
  rw [sum_off_insert (show r 2 ∉ ({r 3} : Finset _) by simp [hr.eq_iff]), sumOne]
  exact sum_congr rfl fun b _ =>
    (Equiv.sum_comp (obs m (r := r) 2).symm (fun v => f (Function.update (put x 3 b) (r 2) v))).symm

theorem evalNum (hG : Acyclic G) (x : Space r m) (ht : view x 0 = true) :
    (num.map r).eval N.weak.joint x = (score K (view x 2) (view x 3) (view x 1) : ℝ) := by
  simp only [num,Formula.map,Formula.eval_mul,Formula.eval_prob,image_insert,
    image_singleton,IdTheory.cond,score,Rat.cast_mul,Rat.cast_div]
  refine congrArg₂ (· * ·) (congrArg₂ (· / ·) ?_ ?_) (congrArg₂ (· / ·) ?_ ?_)
  all_goals
    apply N.marginO hG
    intro z
    simp [eqRole,ht,and_assoc,and_left_comm]

theorem evalPart (hG : Acyclic G) (x : Space r m) (ht : view x 0 = true) (hy : view x 1 = true) :
    (part.map r).eval N.weak.joint x = (block K (view x 3) (view x 2) : ℝ) := by
  have hn : ((Formula.sum {1} num).map r).eval N.weak.joint x =
      (two (score K (view x 2) (view x 3)) : ℝ) := by
    rw [Formula.map,image_singleton,Formula.eval_sum]
    change ∑ z ∈ off {r 1} x, (num.map r).eval N.weak.joint z = _
    rw [sumOne,Fintype.sum_bool]
    simp [N.evalNum hG _ (show view (put x 1 true) 0 = true by simp [atPut _ _ _ _ N.inj,ht]),
      N.evalNum hG _ (show view (put x 1 false) 0 = true by simp [atPut _ _ _ _ N.inj,ht]),
      atPut _ _ _ _ N.inj,two]
  unfold part
  rw [Formula.map,Formula.eval_mul,Formula.map,Formula.map,Formula.eval_mul,Formula.map,Formula.map,Formula.eval_div,
    hn,N.evalNum hG x ht,hy]
  simp only [Formula.eval_prob,image_insert,image_singleton,image_empty,
    IdTheory.cond,block,Rat.cast_mul,Rat.cast_div]
  refine congrArg₂ (· * ·) (congrArg₂ (· / ·) ?_ ?_) (congrArg₂ (· * ·) (congrArg₂ (· / ·) ?_ ?_) rfl)
  all_goals
    apply N.marginO hG
    intro z
    simp [eqRole,ht,and_assoc]

theorem evalAnswer (hG : Acyclic G) :
    (F.map r).eval N.weak.joint N.ref = (answer K : ℝ) := by
  change ((Formula.sum {2,3} part).map r).eval _ _ = _
  rw [Formula.map,image_insert,image_singleton,Formula.eval_sum]
  change ∑ z ∈ off {r 2,r 3} N.ref, (part.map r).eval N.weak.joint z = _
  rw [sumTwo _ _ N.inj]
  have h (b a : Bool) :
      (part.map r).eval N.weak.joint (put (put N.ref 3 b) 2 a) = (block K b a : ℝ) := by
    rw [N.evalPart hG] <;> simp [atPut _ _ _ _ N.inj,ref]
  simp only [h,Fintype.sum_bool]
  change _ = (↑(two (fun b => two (block K b))) : ℝ)
  simp only [two,Rat.cast_add]

include N in
theorem consequence (hG : Acyclic G) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    answer K = mass K true (fun x => x 1) := by
  have he := N.weak.transfer hv (N.lawPos) N.ref
  apply (Rat.cast_injective (α := ℝ))
  rw [← N.evalAnswer hG,he]
  apply N.margin hG true
  intro z
  simp [eqRole,ref]

end Net
end

/-! Each row has three inputs. A missing input contributes one and a present
input contributes two for a match and zero otherwise. The extra one in row
ensures strict positivity. The feeds proofs certify locality for each row. -/

section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable {n m : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

theorem four {P : R → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ j, P j := by
  intro j
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j
  rcases h with rfl|rfl|rfl|rfl <;> assumption

inductive Port (m : ℕ)
  | nil
  | obs (k : R)
  | bit (k : Fin m)

abbrev Trio (m : ℕ) := Port m × Port m × Port m

def Port.val (a : Port m) (w : W m) (b : Bool) : ℕ :=
  match a with
  | .nil => 1
  | .obs k => bump (w.1 k) b
  | .bit k => bump (w.2 k) b

def Port.ok (G : Graph (Fin n)) (r : R → Fin n) (s : Fin m → Fin n) (i : R) (a : Port m) : Prop :=
  match a with
  | .nil => True
  | .obs k => Dir G r k i
  | .bit k => Wire G r (s k) (r i)

def feeds (G : Graph (Fin n)) (r : R → Fin n) (s : Fin m → Fin n) (i : R) (p : Trio m) :=
  p.1.ok G r s i ∧ p.2.1.ok G r s i ∧ p.2.2.ok G r s i

def row (p : Trio m) (w : W m) (b : Bool) :=
  1 + p.1.val w b + p.2.1.val w b + p.2.2.val w b

def rows (a b c d : Trio m) : Rows m := fun i =>
  row (if i == 0 then a else if i == 1 then b else if i == 2 then c else d)

theorem valSum (a : Port m) (w : W m) : a.val w true + a.val w false = 2 := by
  cases a with
  | nil => rfl
  | obs k => cases e : w.1 k <;> simp [Port.val,e,bump]
  | bit k => cases e : w.2 k <;> simp [Port.val,e,bump]

theorem reject (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (s : Fin m → Fin n) (hs : ∀ j, Hidden r (s j)) (a b c d : Trio m)
    (ha : feeds G r s 0 a) (hb : feeds G r s 1 b) (hc : feeds G r s 2 c) (hd : feeds G r s 3 d)
    (he : answer (rows a b c d) ≠ mass (rows a b c d) true (fun x => x 1)) : False := by
  let p := fun i : R => if i == 0 then a else if i == 1 then b else if i == 2 then c else d
  have h : ∀ i, feeds G r s i (p i) := four ha hb hc hd
  apply he
  refine Net.consequence (N := ⟨hr,s,hs,?_,?_,?_⟩) hG hv
  · intro i u w ho hz
    have l (j : Port m) (hj : j.ok G r s i) : j.val u = j.val w := by
      funext v
      cases j with
      | nil => rfl
      | obs k => simp only [Port.val,ho k hj]
      | bit k => simp only [Port.val,hz k hj]
    change row (p i) u = row (p i) w
    funext v
    unfold row
    rw [l _ (h i).1,l _ (h i).2.1,l _ (h i).2.2]
  · intro i w v
    change 0 < row (p i) w v
    unfold row
    omega
  · intro i w
    change row (p i) w true + row (p i) w false = 8
    have l := valSum (p i).1 w
    have j := valSum (p i).2.1 w
    have k := valSum (p i).2.2 w
    unfold row
    omega

theorem hide1 {i : Fin n} (hi : Hidden r i) : ∀ _ : Fin 1, Hidden r i := fun _ => hi
theorem hide2 {i j : Fin n} (hi : Hidden r i) (hj : Hidden r j) :
    ∀ k : Fin 2, Hidden r (if k == 0 then i else j) := by
  intro k; split <;> assumption
theorem hide3 {i j l : Fin n} (hi : Hidden r i) (hj : Hidden r j) (hl : Hidden r l) :
    ∀ k : Fin 3, Hidden r (if k == 0 then i else if k == 1 then j else l) := by
  intro k; split <;> first | assumption | (split <;> assumption)

end

/-! Local obstructions to validity. Each lemma uses only the indicated wires
and forks, regardless of other paths or intersections between the wires.
Each rational inequality is checked by reduction in the Lean kernel. -/

section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}


theorem bad0 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h3 : Dir G r 1 0) : False := by
  exact reject hG hr hv (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (.obs 1,.nil,.nil) (.nil,.nil,.nil) (.nil,.nil,.nil) (.nil,.nil,.nil)
    ⟨h3,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ (by decide +kernel)

theorem bad1 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h12 : Fork G r 0 1) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h12
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.bit 0,.nil,.nil) (.bit 0,.nil,.nil) (.nil,.nil,.nil) (.nil,.nil,.nil)
    ⟨l0,trivial,trivial⟩ ⟨r0,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ (by decide +kernel)

theorem bad2 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h0 : Dir G r 0 1) (h2 : Dir G r 0 3) : False := by
  exact reject hG hr hv (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (.nil,.nil,.nil) (.obs 0,.nil,.nil) (.nil,.nil,.nil) (.obs 0,.nil,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨h0,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h2,trivial,trivial⟩ (by decide +kernel)

theorem bad3 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h0 : Dir G r 0 1) (h5 : Dir G r 1 3) : False := by
  exact reject hG hr hv (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (.nil,.nil,.nil) (.obs 0,.nil,.nil) (.nil,.nil,.nil) (.obs 1,.nil,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨h0,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h5,trivial,trivial⟩ (by decide +kernel)

theorem bad4 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h0 : Dir G r 0 1) (h9 : Dir G r 3 0) : False := by
  exact reject hG hr hv (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (.obs 3,.nil,.nil) (.obs 0,.nil,.nil) (.nil,.nil,.nil) (.nil,.nil,.nil)
    ⟨h9,trivial,trivial⟩ ⟨h0,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ (by decide +kernel)

theorem bad5 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h0 : Dir G r 0 1) (h10 : Dir G r 3 1) : False := by
  exact reject hG hr hv (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (.nil,.nil,.nil) (.obs 0,.obs 3,.nil) (.nil,.nil,.nil) (.nil,.nil,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨h0,h10,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ (by decide +kernel)

theorem bad6 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h0 : Dir G r 0 1) (h14 : Fork G r 0 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h14
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.bit 0,.nil,.nil) (.obs 0,.nil,.nil) (.nil,.nil,.nil) (.bit 0,.nil,.nil)
    ⟨l0,trivial,trivial⟩ ⟨h0,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨r0,trivial,trivial⟩ (by decide +kernel)

theorem bad7 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h0 : Dir G r 0 1) (h16 : Fork G r 1 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h16
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.nil,.nil,.nil) (.obs 0,.bit 0,.nil) (.nil,.nil,.nil) (.bit 0,.nil,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨h0,l0,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨r0,trivial,trivial⟩ (by decide +kernel)

theorem bad8 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h2 : Dir G r 0 3) (h10 : Dir G r 3 1) : False := by
  exact reject hG hr hv (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (.nil,.nil,.nil) (.obs 3,.nil,.nil) (.nil,.nil,.nil) (.obs 0,.nil,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨h10,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h2,trivial,trivial⟩ (by decide +kernel)

theorem bad9 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h4 : Dir G r 1 2) (h6 : Dir G r 2 0) : False := by
  exact reject hG hr hv (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (.obs 2,.nil,.nil) (.nil,.nil,.nil) (.obs 1,.nil,.nil) (.nil,.nil,.nil)
    ⟨h6,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h4,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ (by decide +kernel)

theorem bad10 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h5 : Dir G r 1 3) (h9 : Dir G r 3 0) : False := by
  exact reject hG hr hv (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (.obs 3,.nil,.nil) (.nil,.nil,.nil) (.nil,.nil,.nil) (.obs 1,.nil,.nil)
    ⟨h9,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h5,trivial,trivial⟩ (by decide +kernel)

theorem bad11 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h6 : Dir G r 2 0) (h7 : Dir G r 2 1) : False := by
  exact reject hG hr hv (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (.obs 2,.nil,.nil) (.obs 2,.nil,.nil) (.nil,.nil,.nil) (.nil,.nil,.nil)
    ⟨h6,trivial,trivial⟩ ⟨h7,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ (by decide +kernel)

theorem bad12 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h6 : Dir G r 2 0) (h15 : Fork G r 1 2) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h15
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.obs 2,.nil,.nil) (.bit 0,.nil,.nil) (.bit 0,.nil,.nil) (.nil,.nil,.nil)
    ⟨h6,trivial,trivial⟩ ⟨l0,trivial,trivial⟩ ⟨r0,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ (by decide +kernel)

theorem bad13 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h7 : Dir G r 2 1) (h13 : Fork G r 0 2) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h13
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.bit 0,.nil,.nil) (.obs 2,.nil,.nil) (.bit 0,.nil,.nil) (.nil,.nil,.nil)
    ⟨l0,trivial,trivial⟩ ⟨h7,trivial,trivial⟩ ⟨r0,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ (by decide +kernel)

theorem bad14 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h9 : Dir G r 3 0) (h10 : Dir G r 3 1) : False := by
  exact reject hG hr hv (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (.obs 3,.nil,.nil) (.obs 3,.nil,.nil) (.nil,.nil,.nil) (.nil,.nil,.nil)
    ⟨h9,trivial,trivial⟩ ⟨h10,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ (by decide +kernel)

theorem bad15 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h9 : Dir G r 3 0) (h16 : Fork G r 1 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h16
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.obs 3,.nil,.nil) (.bit 0,.nil,.nil) (.nil,.nil,.nil) (.bit 0,.nil,.nil)
    ⟨h9,trivial,trivial⟩ ⟨l0,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨r0,trivial,trivial⟩ (by decide +kernel)

theorem bad16 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h10 : Dir G r 3 1) (h14 : Fork G r 0 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h14
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.bit 0,.nil,.nil) (.obs 3,.nil,.nil) (.nil,.nil,.nil) (.bit 0,.nil,.nil)
    ⟨l0,trivial,trivial⟩ ⟨h10,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨r0,trivial,trivial⟩ (by decide +kernel)

theorem bad17 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h0 : Dir G r 0 1) (h1 : Dir G r 0 2) (h11 : Dir G r 3 2) : False := by
  exact reject hG hr hv (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (.nil,.nil,.nil) (.obs 0,.nil,.nil) (.obs 0,.obs 3,.nil) (.nil,.nil,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨h0,trivial,trivial⟩ ⟨h1,h11,trivial⟩ ⟨trivial,trivial,trivial⟩ (by decide +kernel)

theorem bad18 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h0 : Dir G r 0 1) (h1 : Dir G r 0 2) (h17 : Fork G r 2 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h17
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.nil,.nil,.nil) (.obs 0,.nil,.nil) (.obs 0,.bit 0,.nil) (.bit 0,.nil,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨h0,trivial,trivial⟩ ⟨h1,l0,trivial⟩ ⟨r0,trivial,trivial⟩ (by decide +kernel)

theorem bad19 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h0 : Dir G r 0 1) (h4 : Dir G r 1 2) (h8 : Dir G r 2 3) : False := by
  exact reject hG hr hv (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (.nil,.nil,.nil) (.obs 0,.nil,.nil) (.obs 1,.nil,.nil) (.obs 2,.nil,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨h0,trivial,trivial⟩ ⟨h4,trivial,trivial⟩ ⟨h8,trivial,trivial⟩ (by decide +kernel)

theorem bad20 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h0 : Dir G r 0 1) (h11 : Dir G r 3 2) (h13 : Fork G r 0 2) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h13
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.bit 0,.nil,.nil) (.obs 0,.nil,.nil) (.obs 3,.bit 0,.nil) (.nil,.nil,.nil)
    ⟨l0,trivial,trivial⟩ ⟨h0,trivial,trivial⟩ ⟨h11,r0,trivial⟩ ⟨trivial,trivial,trivial⟩ (by decide +kernel)

theorem bad21 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h0 : Dir G r 0 1) (h11 : Dir G r 3 2) (h15 : Fork G r 1 2) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h15
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.nil,.nil,.nil) (.obs 0,.bit 0,.nil) (.obs 3,.bit 0,.nil) (.nil,.nil,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨h0,l0,trivial⟩ ⟨h11,r0,trivial⟩ ⟨trivial,trivial,trivial⟩ (by decide +kernel)

theorem bad22 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h0 : Dir G r 0 1) (h13 : Fork G r 0 2) (h17 : Fork G r 2 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h13
  obtain ⟨x1,u1,l1,r1⟩ := h17
  exact reject hG hr hv (fun j : Fin 2 => if j == 0 then x0 else x1) (hide2 u0 u1)
    (.bit 0,.nil,.nil) (.obs 0,.nil,.nil) (.bit 0,.bit 1,.nil) (.bit 1,.nil,.nil)
    ⟨l0,trivial,trivial⟩ ⟨h0,trivial,trivial⟩ ⟨r0,l1,trivial⟩ ⟨r1,trivial,trivial⟩ (by decide +kernel)

theorem bad23 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h0 : Dir G r 0 1) (h15 : Fork G r 1 2) (h17 : Fork G r 2 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h15
  obtain ⟨x1,u1,l1,r1⟩ := h17
  exact reject hG hr hv (fun j : Fin 2 => if j == 0 then x0 else x1) (hide2 u0 u1)
    (.nil,.nil,.nil) (.obs 0,.bit 0,.nil) (.bit 0,.bit 1,.nil) (.bit 1,.nil,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨h0,l0,trivial⟩ ⟨r0,l1,trivial⟩ ⟨r1,trivial,trivial⟩ (by decide +kernel)

theorem bad24 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h1 : Dir G r 0 2) (h2 : Dir G r 0 3) (h4 : Dir G r 1 2) : False := by
  exact reject hG hr hv (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (.nil,.nil,.nil) (.nil,.nil,.nil) (.obs 0,.obs 1,.nil) (.obs 0,.nil,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h1,h4,trivial⟩ ⟨h2,trivial,trivial⟩ (by decide +kernel)

theorem bad25 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h1 : Dir G r 0 2) (h2 : Dir G r 0 3) (h5 : Dir G r 1 3) : False := by
  exact reject hG hr hv (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (.nil,.nil,.nil) (.nil,.nil,.nil) (.obs 0,.nil,.nil) (.obs 0,.obs 1,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h1,trivial,trivial⟩ ⟨h2,h5,trivial⟩ (by decide +kernel)

theorem bad26 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h1 : Dir G r 0 2) (h2 : Dir G r 0 3) (h15 : Fork G r 1 2) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h15
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.nil,.nil,.nil) (.bit 0,.nil,.nil) (.obs 0,.bit 0,.nil) (.obs 0,.nil,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨l0,trivial,trivial⟩ ⟨h1,r0,trivial⟩ ⟨h2,trivial,trivial⟩ (by decide +kernel)

theorem bad27 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h1 : Dir G r 0 2) (h2 : Dir G r 0 3) (h16 : Fork G r 1 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h16
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.nil,.nil,.nil) (.bit 0,.nil,.nil) (.obs 0,.nil,.nil) (.obs 0,.bit 0,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨l0,trivial,trivial⟩ ⟨h1,trivial,trivial⟩ ⟨h2,r0,trivial⟩ (by decide +kernel)

theorem bad28 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h1 : Dir G r 0 2) (h4 : Dir G r 1 2) (h8 : Dir G r 2 3) : False := by
  exact reject hG hr hv (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (.nil,.nil,.nil) (.nil,.nil,.nil) (.obs 0,.obs 1,.nil) (.obs 2,.nil,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h1,h4,trivial⟩ ⟨h8,trivial,trivial⟩ (by decide +kernel)

theorem bad29 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h1 : Dir G r 0 2) (h4 : Dir G r 1 2) (h9 : Dir G r 3 0) : False := by
  exact reject hG hr hv (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (.obs 3,.nil,.nil) (.nil,.nil,.nil) (.obs 0,.obs 1,.nil) (.nil,.nil,.nil)
    ⟨h9,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h1,h4,trivial⟩ ⟨trivial,trivial,trivial⟩ (by decide +kernel)

theorem bad30 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h1 : Dir G r 0 2) (h4 : Dir G r 1 2) (h11 : Dir G r 3 2) : False := by
  exact reject hG hr hv (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (.nil,.nil,.nil) (.nil,.nil,.nil) (.obs 0,.obs 1,.obs 3) (.nil,.nil,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h1,h4,h11⟩ ⟨trivial,trivial,trivial⟩ (by decide +kernel)

theorem bad31 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h1 : Dir G r 0 2) (h4 : Dir G r 1 2) (h14 : Fork G r 0 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h14
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.bit 0,.nil,.nil) (.nil,.nil,.nil) (.obs 0,.obs 1,.nil) (.bit 0,.nil,.nil)
    ⟨l0,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h1,h4,trivial⟩ ⟨r0,trivial,trivial⟩ (by decide +kernel)

theorem bad32 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h1 : Dir G r 0 2) (h4 : Dir G r 1 2) (h17 : Fork G r 2 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h17
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.nil,.nil,.nil) (.nil,.nil,.nil) (.obs 0,.obs 1,.bit 0) (.bit 0,.nil,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h1,h4,l0⟩ ⟨r0,trivial,trivial⟩ (by decide +kernel)

theorem bad33 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h1 : Dir G r 0 2) (h5 : Dir G r 1 3) (h7 : Dir G r 2 1) : False := by
  exact reject hG hr hv (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (.nil,.nil,.nil) (.obs 2,.nil,.nil) (.obs 0,.nil,.nil) (.obs 1,.nil,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨h7,trivial,trivial⟩ ⟨h1,trivial,trivial⟩ ⟨h5,trivial,trivial⟩ (by decide +kernel)

theorem bad34 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h1 : Dir G r 0 2) (h5 : Dir G r 1 3) (h8 : Dir G r 2 3) : False := by
  exact reject hG hr hv (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (.nil,.nil,.nil) (.nil,.nil,.nil) (.obs 0,.nil,.nil) (.obs 1,.obs 2,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h1,trivial,trivial⟩ ⟨h5,h8,trivial⟩ (by decide +kernel)

theorem bad35 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h1 : Dir G r 0 2) (h5 : Dir G r 1 3) (h11 : Dir G r 3 2) : False := by
  exact reject hG hr hv (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (.nil,.nil,.nil) (.nil,.nil,.nil) (.obs 0,.obs 3,.nil) (.obs 1,.nil,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h1,h11,trivial⟩ ⟨h5,trivial,trivial⟩ (by decide +kernel)

theorem bad36 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h1 : Dir G r 0 2) (h5 : Dir G r 1 3) (h14 : Fork G r 0 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h14
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.bit 0,.nil,.nil) (.nil,.nil,.nil) (.obs 0,.nil,.nil) (.obs 1,.bit 0,.nil)
    ⟨l0,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h1,trivial,trivial⟩ ⟨h5,r0,trivial⟩ (by decide +kernel)

theorem bad37 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h1 : Dir G r 0 2) (h5 : Dir G r 1 3) (h17 : Fork G r 2 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h17
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.nil,.nil,.nil) (.nil,.nil,.nil) (.obs 0,.bit 0,.nil) (.obs 1,.bit 0,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h1,l0,trivial⟩ ⟨h5,r0,trivial⟩ (by decide +kernel)

theorem bad38 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h1 : Dir G r 0 2) (h7 : Dir G r 2 1) (h8 : Dir G r 2 3) : False := by
  exact reject hG hr hv (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (.nil,.nil,.nil) (.obs 2,.nil,.nil) (.obs 0,.nil,.nil) (.obs 2,.nil,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨h7,trivial,trivial⟩ ⟨h1,trivial,trivial⟩ ⟨h8,trivial,trivial⟩ (by decide +kernel)

theorem bad39 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h1 : Dir G r 0 2) (h8 : Dir G r 2 3) (h10 : Dir G r 3 1) : False := by
  exact reject hG hr hv (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (.nil,.nil,.nil) (.obs 3,.nil,.nil) (.obs 0,.nil,.nil) (.obs 2,.nil,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨h10,trivial,trivial⟩ ⟨h1,trivial,trivial⟩ ⟨h8,trivial,trivial⟩ (by decide +kernel)

theorem bad40 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h1 : Dir G r 0 2) (h8 : Dir G r 2 3) (h15 : Fork G r 1 2) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h15
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.nil,.nil,.nil) (.bit 0,.nil,.nil) (.obs 0,.bit 0,.nil) (.obs 2,.nil,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨l0,trivial,trivial⟩ ⟨h1,r0,trivial⟩ ⟨h8,trivial,trivial⟩ (by decide +kernel)

theorem bad41 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h1 : Dir G r 0 2) (h8 : Dir G r 2 3) (h16 : Fork G r 1 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h16
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.nil,.nil,.nil) (.bit 0,.nil,.nil) (.obs 0,.nil,.nil) (.obs 2,.bit 0,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨l0,trivial,trivial⟩ ⟨h1,trivial,trivial⟩ ⟨h8,r0,trivial⟩ (by decide +kernel)

theorem bad42 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h1 : Dir G r 0 2) (h9 : Dir G r 3 0) (h15 : Fork G r 1 2) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h15
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.obs 3,.nil,.nil) (.bit 0,.nil,.nil) (.obs 0,.bit 0,.nil) (.nil,.nil,.nil)
    ⟨h9,trivial,trivial⟩ ⟨l0,trivial,trivial⟩ ⟨h1,r0,trivial⟩ ⟨trivial,trivial,trivial⟩ (by decide +kernel)

theorem bad43 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h1 : Dir G r 0 2) (h10 : Dir G r 3 1) (h11 : Dir G r 3 2) : False := by
  exact reject hG hr hv (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (.nil,.nil,.nil) (.obs 3,.nil,.nil) (.obs 0,.obs 3,.nil) (.nil,.nil,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨h10,trivial,trivial⟩ ⟨h1,h11,trivial⟩ ⟨trivial,trivial,trivial⟩ (by decide +kernel)

theorem bad44 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h1 : Dir G r 0 2) (h10 : Dir G r 3 1) (h15 : Fork G r 1 2) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h15
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.nil,.nil,.nil) (.obs 3,.bit 0,.nil) (.obs 0,.bit 0,.nil) (.nil,.nil,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨h10,l0,trivial⟩ ⟨h1,r0,trivial⟩ ⟨trivial,trivial,trivial⟩ (by decide +kernel)

theorem bad45 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h1 : Dir G r 0 2) (h10 : Dir G r 3 1) (h17 : Fork G r 2 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h17
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.nil,.nil,.nil) (.obs 3,.nil,.nil) (.obs 0,.bit 0,.nil) (.bit 0,.nil,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨h10,trivial,trivial⟩ ⟨h1,l0,trivial⟩ ⟨r0,trivial,trivial⟩ (by decide +kernel)

theorem bad46 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h1 : Dir G r 0 2) (h11 : Dir G r 3 2) (h15 : Fork G r 1 2) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h15
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.nil,.nil,.nil) (.bit 0,.nil,.nil) (.obs 0,.obs 3,.bit 0) (.nil,.nil,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨l0,trivial,trivial⟩ ⟨h1,h11,r0⟩ ⟨trivial,trivial,trivial⟩ (by decide +kernel)

theorem bad47 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h1 : Dir G r 0 2) (h11 : Dir G r 3 2) (h16 : Fork G r 1 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h16
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.nil,.nil,.nil) (.bit 0,.nil,.nil) (.obs 0,.obs 3,.nil) (.bit 0,.nil,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨l0,trivial,trivial⟩ ⟨h1,h11,trivial⟩ ⟨r0,trivial,trivial⟩ (by decide +kernel)

theorem bad48 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h1 : Dir G r 0 2) (h14 : Fork G r 0 3) (h15 : Fork G r 1 2) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h14
  obtain ⟨x1,u1,l1,r1⟩ := h15
  exact reject hG hr hv (fun j : Fin 2 => if j == 0 then x0 else x1) (hide2 u0 u1)
    (.bit 0,.nil,.nil) (.bit 1,.nil,.nil) (.obs 0,.bit 1,.nil) (.bit 0,.nil,.nil)
    ⟨l0,trivial,trivial⟩ ⟨l1,trivial,trivial⟩ ⟨h1,r1,trivial⟩ ⟨r0,trivial,trivial⟩ (by decide +kernel)

theorem bad49 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h1 : Dir G r 0 2) (h14 : Fork G r 0 3) (h16 : Fork G r 1 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h14
  obtain ⟨x1,u1,l1,r1⟩ := h16
  exact reject hG hr hv (fun j : Fin 2 => if j == 0 then x0 else x1) (hide2 u0 u1)
    (.bit 0,.nil,.nil) (.bit 1,.nil,.nil) (.obs 0,.nil,.nil) (.bit 0,.bit 1,.nil)
    ⟨l0,trivial,trivial⟩ ⟨l1,trivial,trivial⟩ ⟨h1,trivial,trivial⟩ ⟨r0,r1,trivial⟩ (by decide +kernel)

theorem bad50 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h1 : Dir G r 0 2) (h15 : Fork G r 1 2) (h16 : Fork G r 1 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h15
  obtain ⟨x1,u1,l1,r1⟩ := h16
  exact reject hG hr hv (fun j : Fin 2 => if j == 0 then x0 else x1) (hide2 u0 u1)
    (.nil,.nil,.nil) (.bit 0,.bit 1,.nil) (.obs 0,.bit 0,.nil) (.bit 1,.nil,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨l0,l1,trivial⟩ ⟨h1,r0,trivial⟩ ⟨r1,trivial,trivial⟩ (by decide +kernel)

theorem bad51 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h1 : Dir G r 0 2) (h15 : Fork G r 1 2) (h17 : Fork G r 2 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h15
  obtain ⟨x1,u1,l1,r1⟩ := h17
  exact reject hG hr hv (fun j : Fin 2 => if j == 0 then x0 else x1) (hide2 u0 u1)
    (.nil,.nil,.nil) (.bit 0,.nil,.nil) (.obs 0,.bit 0,.bit 1) (.bit 1,.nil,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨l0,trivial,trivial⟩ ⟨h1,r0,l1⟩ ⟨r1,trivial,trivial⟩ (by decide +kernel)

theorem bad52 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h1 : Dir G r 0 2) (h16 : Fork G r 1 3) (h17 : Fork G r 2 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h16
  obtain ⟨x1,u1,l1,r1⟩ := h17
  exact reject hG hr hv (fun j : Fin 2 => if j == 0 then x0 else x1) (hide2 u0 u1)
    (.nil,.nil,.nil) (.bit 0,.nil,.nil) (.obs 0,.bit 1,.nil) (.bit 0,.bit 1,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨l0,trivial,trivial⟩ ⟨h1,l1,trivial⟩ ⟨r0,r1,trivial⟩ (by decide +kernel)

theorem bad53 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h2 : Dir G r 0 3) (h4 : Dir G r 1 2) (h5 : Dir G r 1 3) : False := by
  exact reject hG hr hv (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (.nil,.nil,.nil) (.nil,.nil,.nil) (.obs 1,.nil,.nil) (.obs 0,.obs 1,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h4,trivial,trivial⟩ ⟨h2,h5,trivial⟩ (by decide +kernel)

theorem bad54 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h2 : Dir G r 0 3) (h4 : Dir G r 1 2) (h8 : Dir G r 2 3) : False := by
  exact reject hG hr hv (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (.nil,.nil,.nil) (.nil,.nil,.nil) (.obs 1,.nil,.nil) (.obs 0,.obs 2,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h4,trivial,trivial⟩ ⟨h2,h8,trivial⟩ (by decide +kernel)

theorem bad55 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h2 : Dir G r 0 3) (h4 : Dir G r 1 2) (h11 : Dir G r 3 2) : False := by
  exact reject hG hr hv (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (.nil,.nil,.nil) (.nil,.nil,.nil) (.obs 1,.obs 3,.nil) (.obs 0,.nil,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h4,h11,trivial⟩ ⟨h2,trivial,trivial⟩ (by decide +kernel)

theorem bad56 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h2 : Dir G r 0 3) (h4 : Dir G r 1 2) (h13 : Fork G r 0 2) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h13
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.bit 0,.nil,.nil) (.nil,.nil,.nil) (.obs 1,.bit 0,.nil) (.obs 0,.nil,.nil)
    ⟨l0,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h4,r0,trivial⟩ ⟨h2,trivial,trivial⟩ (by decide +kernel)

theorem bad57 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h2 : Dir G r 0 3) (h4 : Dir G r 1 2) (h16 : Fork G r 1 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h16
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.nil,.nil,.nil) (.bit 0,.nil,.nil) (.obs 1,.nil,.nil) (.obs 0,.bit 0,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨l0,trivial,trivial⟩ ⟨h4,trivial,trivial⟩ ⟨h2,r0,trivial⟩ (by decide +kernel)

theorem bad58 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h2 : Dir G r 0 3) (h4 : Dir G r 1 2) (h17 : Fork G r 2 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h17
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.nil,.nil,.nil) (.nil,.nil,.nil) (.obs 1,.bit 0,.nil) (.obs 0,.bit 0,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h4,l0,trivial⟩ ⟨h2,r0,trivial⟩ (by decide +kernel)

theorem bad59 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h2 : Dir G r 0 3) (h5 : Dir G r 1 3) (h6 : Dir G r 2 0) : False := by
  exact reject hG hr hv (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (.obs 2,.nil,.nil) (.nil,.nil,.nil) (.nil,.nil,.nil) (.obs 0,.obs 1,.nil)
    ⟨h6,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h2,h5,trivial⟩ (by decide +kernel)

theorem bad60 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h2 : Dir G r 0 3) (h5 : Dir G r 1 3) (h7 : Dir G r 2 1) : False := by
  exact reject hG hr hv (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (.nil,.nil,.nil) (.obs 2,.nil,.nil) (.nil,.nil,.nil) (.obs 0,.obs 1,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨h7,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h2,h5,trivial⟩ (by decide +kernel)

theorem bad61 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h2 : Dir G r 0 3) (h5 : Dir G r 1 3) (h8 : Dir G r 2 3) : False := by
  exact reject hG hr hv (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (.nil,.nil,.nil) (.nil,.nil,.nil) (.nil,.nil,.nil) (.obs 0,.obs 1,.obs 2)
    ⟨trivial,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h2,h5,h8⟩ (by decide +kernel)

theorem bad62 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h2 : Dir G r 0 3) (h5 : Dir G r 1 3) (h11 : Dir G r 3 2) : False := by
  exact reject hG hr hv (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (.nil,.nil,.nil) (.nil,.nil,.nil) (.obs 3,.nil,.nil) (.obs 0,.obs 1,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h11,trivial,trivial⟩ ⟨h2,h5,trivial⟩ (by decide +kernel)

theorem bad63 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h2 : Dir G r 0 3) (h5 : Dir G r 1 3) (h13 : Fork G r 0 2) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h13
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.bit 0,.nil,.nil) (.nil,.nil,.nil) (.bit 0,.nil,.nil) (.obs 0,.obs 1,.nil)
    ⟨l0,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨r0,trivial,trivial⟩ ⟨h2,h5,trivial⟩ (by decide +kernel)

theorem bad64 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h2 : Dir G r 0 3) (h5 : Dir G r 1 3) (h15 : Fork G r 1 2) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h15
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.nil,.nil,.nil) (.bit 0,.nil,.nil) (.bit 0,.nil,.nil) (.obs 0,.obs 1,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨l0,trivial,trivial⟩ ⟨r0,trivial,trivial⟩ ⟨h2,h5,trivial⟩ (by decide +kernel)

theorem bad65 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h2 : Dir G r 0 3) (h5 : Dir G r 1 3) (h17 : Fork G r 2 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h17
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.nil,.nil,.nil) (.nil,.nil,.nil) (.bit 0,.nil,.nil) (.obs 0,.obs 1,.bit 0)
    ⟨trivial,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨l0,trivial,trivial⟩ ⟨h2,h5,r0⟩ (by decide +kernel)

theorem bad66 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h2 : Dir G r 0 3) (h6 : Dir G r 2 0) (h16 : Fork G r 1 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h16
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.obs 2,.nil,.nil) (.bit 0,.nil,.nil) (.nil,.nil,.nil) (.obs 0,.bit 0,.nil)
    ⟨h6,trivial,trivial⟩ ⟨l0,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h2,r0,trivial⟩ (by decide +kernel)

theorem bad67 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h2 : Dir G r 0 3) (h7 : Dir G r 2 1) (h8 : Dir G r 2 3) : False := by
  exact reject hG hr hv (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (.nil,.nil,.nil) (.obs 2,.nil,.nil) (.nil,.nil,.nil) (.obs 0,.obs 2,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨h7,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h2,h8,trivial⟩ (by decide +kernel)

theorem bad68 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h2 : Dir G r 0 3) (h7 : Dir G r 2 1) (h11 : Dir G r 3 2) : False := by
  exact reject hG hr hv (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (.nil,.nil,.nil) (.obs 2,.nil,.nil) (.obs 3,.nil,.nil) (.obs 0,.nil,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨h7,trivial,trivial⟩ ⟨h11,trivial,trivial⟩ ⟨h2,trivial,trivial⟩ (by decide +kernel)

theorem bad69 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h2 : Dir G r 0 3) (h7 : Dir G r 2 1) (h17 : Fork G r 2 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h17
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.nil,.nil,.nil) (.obs 2,.nil,.nil) (.bit 0,.nil,.nil) (.obs 0,.bit 0,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨h7,trivial,trivial⟩ ⟨l0,trivial,trivial⟩ ⟨h2,r0,trivial⟩ (by decide +kernel)

theorem bad70 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h2 : Dir G r 0 3) (h8 : Dir G r 2 3) (h15 : Fork G r 1 2) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h15
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.nil,.nil,.nil) (.bit 0,.nil,.nil) (.bit 0,.nil,.nil) (.obs 0,.obs 2,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨l0,trivial,trivial⟩ ⟨r0,trivial,trivial⟩ ⟨h2,h8,trivial⟩ (by decide +kernel)

theorem bad71 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h2 : Dir G r 0 3) (h8 : Dir G r 2 3) (h16 : Fork G r 1 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h16
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.nil,.nil,.nil) (.bit 0,.nil,.nil) (.nil,.nil,.nil) (.obs 0,.obs 2,.bit 0)
    ⟨trivial,trivial,trivial⟩ ⟨l0,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h2,h8,r0⟩ (by decide +kernel)

theorem bad72 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h2 : Dir G r 0 3) (h11 : Dir G r 3 2) (h15 : Fork G r 1 2) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h15
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.nil,.nil,.nil) (.bit 0,.nil,.nil) (.obs 3,.bit 0,.nil) (.obs 0,.nil,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨l0,trivial,trivial⟩ ⟨h11,r0,trivial⟩ ⟨h2,trivial,trivial⟩ (by decide +kernel)

theorem bad73 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h2 : Dir G r 0 3) (h11 : Dir G r 3 2) (h16 : Fork G r 1 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h16
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.nil,.nil,.nil) (.bit 0,.nil,.nil) (.obs 3,.nil,.nil) (.obs 0,.bit 0,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨l0,trivial,trivial⟩ ⟨h11,trivial,trivial⟩ ⟨h2,r0,trivial⟩ (by decide +kernel)

theorem bad74 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h2 : Dir G r 0 3) (h13 : Fork G r 0 2) (h15 : Fork G r 1 2) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h13
  obtain ⟨x1,u1,l1,r1⟩ := h15
  exact reject hG hr hv (fun j : Fin 2 => if j == 0 then x0 else x1) (hide2 u0 u1)
    (.bit 0,.nil,.nil) (.bit 1,.nil,.nil) (.bit 0,.bit 1,.nil) (.obs 0,.nil,.nil)
    ⟨l0,trivial,trivial⟩ ⟨l1,trivial,trivial⟩ ⟨r0,r1,trivial⟩ ⟨h2,trivial,trivial⟩ (by decide +kernel)

theorem bad75 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h2 : Dir G r 0 3) (h13 : Fork G r 0 2) (h16 : Fork G r 1 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h13
  obtain ⟨x1,u1,l1,r1⟩ := h16
  exact reject hG hr hv (fun j : Fin 2 => if j == 0 then x0 else x1) (hide2 u0 u1)
    (.bit 0,.nil,.nil) (.bit 1,.nil,.nil) (.bit 0,.nil,.nil) (.obs 0,.bit 1,.nil)
    ⟨l0,trivial,trivial⟩ ⟨l1,trivial,trivial⟩ ⟨r0,trivial,trivial⟩ ⟨h2,r1,trivial⟩ (by decide +kernel)

theorem bad76 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h2 : Dir G r 0 3) (h15 : Fork G r 1 2) (h17 : Fork G r 2 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h15
  obtain ⟨x1,u1,l1,r1⟩ := h17
  exact reject hG hr hv (fun j : Fin 2 => if j == 0 then x0 else x1) (hide2 u0 u1)
    (.nil,.nil,.nil) (.bit 0,.nil,.nil) (.bit 0,.bit 1,.nil) (.obs 0,.bit 1,.nil)
    ⟨trivial,trivial,trivial⟩ ⟨l0,trivial,trivial⟩ ⟨r0,l1,trivial⟩ ⟨h2,r1,trivial⟩ (by decide +kernel)

theorem bad77 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h2 : Dir G r 0 3) (h16 : Fork G r 1 3) (h17 : Fork G r 2 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h16
  obtain ⟨x1,u1,l1,r1⟩ := h17
  exact reject hG hr hv (fun j : Fin 2 => if j == 0 then x0 else x1) (hide2 u0 u1)
    (.nil,.nil,.nil) (.bit 0,.nil,.nil) (.bit 1,.nil,.nil) (.obs 0,.bit 0,.bit 1)
    ⟨trivial,trivial,trivial⟩ ⟨l0,trivial,trivial⟩ ⟨l1,trivial,trivial⟩ ⟨h2,r0,r1⟩ (by decide +kernel)

theorem bad78 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h4 : Dir G r 1 2) (h5 : Dir G r 1 3) (h14 : Fork G r 0 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h14
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.bit 0,.nil,.nil) (.nil,.nil,.nil) (.obs 1,.nil,.nil) (.obs 1,.bit 0,.nil)
    ⟨l0,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h4,trivial,trivial⟩ ⟨h5,r0,trivial⟩ (by decide +kernel)

theorem bad79 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h4 : Dir G r 1 2) (h8 : Dir G r 2 3) (h13 : Fork G r 0 2) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h13
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.bit 0,.nil,.nil) (.nil,.nil,.nil) (.obs 1,.bit 0,.nil) (.obs 2,.nil,.nil)
    ⟨l0,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h4,r0,trivial⟩ ⟨h8,trivial,trivial⟩ (by decide +kernel)

theorem bad80 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h4 : Dir G r 1 2) (h8 : Dir G r 2 3) (h14 : Fork G r 0 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h14
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.bit 0,.nil,.nil) (.nil,.nil,.nil) (.obs 1,.nil,.nil) (.obs 2,.bit 0,.nil)
    ⟨l0,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h4,trivial,trivial⟩ ⟨h8,r0,trivial⟩ (by decide +kernel)

theorem bad81 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h4 : Dir G r 1 2) (h9 : Dir G r 3 0) (h11 : Dir G r 3 2) : False := by
  exact reject hG hr hv (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (.obs 3,.nil,.nil) (.nil,.nil,.nil) (.obs 1,.obs 3,.nil) (.nil,.nil,.nil)
    ⟨h9,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h4,h11,trivial⟩ ⟨trivial,trivial,trivial⟩ (by decide +kernel)

theorem bad82 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h4 : Dir G r 1 2) (h9 : Dir G r 3 0) (h13 : Fork G r 0 2) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h13
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.obs 3,.bit 0,.nil) (.nil,.nil,.nil) (.obs 1,.bit 0,.nil) (.nil,.nil,.nil)
    ⟨h9,l0,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h4,r0,trivial⟩ ⟨trivial,trivial,trivial⟩ (by decide +kernel)

theorem bad83 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h4 : Dir G r 1 2) (h9 : Dir G r 3 0) (h17 : Fork G r 2 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h17
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.obs 3,.nil,.nil) (.nil,.nil,.nil) (.obs 1,.bit 0,.nil) (.bit 0,.nil,.nil)
    ⟨h9,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h4,l0,trivial⟩ ⟨r0,trivial,trivial⟩ (by decide +kernel)

theorem bad84 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h4 : Dir G r 1 2) (h11 : Dir G r 3 2) (h13 : Fork G r 0 2) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h13
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.bit 0,.nil,.nil) (.nil,.nil,.nil) (.obs 1,.obs 3,.bit 0) (.nil,.nil,.nil)
    ⟨l0,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h4,h11,r0⟩ ⟨trivial,trivial,trivial⟩ (by decide +kernel)

theorem bad85 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h4 : Dir G r 1 2) (h11 : Dir G r 3 2) (h14 : Fork G r 0 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h14
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.bit 0,.nil,.nil) (.nil,.nil,.nil) (.obs 1,.obs 3,.nil) (.bit 0,.nil,.nil)
    ⟨l0,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h4,h11,trivial⟩ ⟨r0,trivial,trivial⟩ (by decide +kernel)

theorem bad86 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h4 : Dir G r 1 2) (h13 : Fork G r 0 2) (h14 : Fork G r 0 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h13
  obtain ⟨x1,u1,l1,r1⟩ := h14
  exact reject hG hr hv (fun j : Fin 2 => if j == 0 then x0 else x1) (hide2 u0 u1)
    (.bit 0,.bit 1,.nil) (.nil,.nil,.nil) (.obs 1,.bit 0,.nil) (.bit 1,.nil,.nil)
    ⟨l0,l1,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h4,r0,trivial⟩ ⟨r1,trivial,trivial⟩ (by decide +kernel)

theorem bad87 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h4 : Dir G r 1 2) (h13 : Fork G r 0 2) (h17 : Fork G r 2 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h13
  obtain ⟨x1,u1,l1,r1⟩ := h17
  exact reject hG hr hv (fun j : Fin 2 => if j == 0 then x0 else x1) (hide2 u0 u1)
    (.bit 0,.nil,.nil) (.nil,.nil,.nil) (.obs 1,.bit 0,.bit 1) (.bit 1,.nil,.nil)
    ⟨l0,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h4,r0,l1⟩ ⟨r1,trivial,trivial⟩ (by decide +kernel)

theorem bad88 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h4 : Dir G r 1 2) (h14 : Fork G r 0 3) (h16 : Fork G r 1 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h14
  obtain ⟨x1,u1,l1,r1⟩ := h16
  exact reject hG hr hv (fun j : Fin 2 => if j == 0 then x0 else x1) (hide2 u0 u1)
    (.bit 0,.nil,.nil) (.bit 1,.nil,.nil) (.obs 1,.nil,.nil) (.bit 0,.bit 1,.nil)
    ⟨l0,trivial,trivial⟩ ⟨l1,trivial,trivial⟩ ⟨h4,trivial,trivial⟩ ⟨r0,r1,trivial⟩ (by decide +kernel)

theorem bad89 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h4 : Dir G r 1 2) (h14 : Fork G r 0 3) (h17 : Fork G r 2 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h14
  obtain ⟨x1,u1,l1,r1⟩ := h17
  exact reject hG hr hv (fun j : Fin 2 => if j == 0 then x0 else x1) (hide2 u0 u1)
    (.bit 0,.nil,.nil) (.nil,.nil,.nil) (.obs 1,.bit 1,.nil) (.bit 0,.bit 1,.nil)
    ⟨l0,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h4,l1,trivial⟩ ⟨r0,r1,trivial⟩ (by decide +kernel)

theorem bad90 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h5 : Dir G r 1 3) (h6 : Dir G r 2 0) (h8 : Dir G r 2 3) : False := by
  exact reject hG hr hv (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (.obs 2,.nil,.nil) (.nil,.nil,.nil) (.nil,.nil,.nil) (.obs 1,.obs 2,.nil)
    ⟨h6,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h5,h8,trivial⟩ (by decide +kernel)

theorem bad91 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h5 : Dir G r 1 3) (h6 : Dir G r 2 0) (h17 : Fork G r 2 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h17
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.obs 2,.nil,.nil) (.nil,.nil,.nil) (.bit 0,.nil,.nil) (.obs 1,.bit 0,.nil)
    ⟨h6,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨l0,trivial,trivial⟩ ⟨h5,r0,trivial⟩ (by decide +kernel)

theorem bad92 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h5 : Dir G r 1 3) (h7 : Dir G r 2 1) (h14 : Fork G r 0 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h14
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.bit 0,.nil,.nil) (.obs 2,.nil,.nil) (.nil,.nil,.nil) (.obs 1,.bit 0,.nil)
    ⟨l0,trivial,trivial⟩ ⟨h7,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h5,r0,trivial⟩ (by decide +kernel)

theorem bad93 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h5 : Dir G r 1 3) (h8 : Dir G r 2 3) (h13 : Fork G r 0 2) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h13
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.bit 0,.nil,.nil) (.nil,.nil,.nil) (.bit 0,.nil,.nil) (.obs 1,.obs 2,.nil)
    ⟨l0,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨r0,trivial,trivial⟩ ⟨h5,h8,trivial⟩ (by decide +kernel)

theorem bad94 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h5 : Dir G r 1 3) (h8 : Dir G r 2 3) (h14 : Fork G r 0 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h14
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.bit 0,.nil,.nil) (.nil,.nil,.nil) (.nil,.nil,.nil) (.obs 1,.obs 2,.bit 0)
    ⟨l0,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h5,h8,r0⟩ (by decide +kernel)

theorem bad95 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h5 : Dir G r 1 3) (h11 : Dir G r 3 2) (h13 : Fork G r 0 2) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h13
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.bit 0,.nil,.nil) (.nil,.nil,.nil) (.obs 3,.bit 0,.nil) (.obs 1,.nil,.nil)
    ⟨l0,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h11,r0,trivial⟩ ⟨h5,trivial,trivial⟩ (by decide +kernel)

theorem bad96 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h5 : Dir G r 1 3) (h11 : Dir G r 3 2) (h14 : Fork G r 0 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h14
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.bit 0,.nil,.nil) (.nil,.nil,.nil) (.obs 3,.nil,.nil) (.obs 1,.bit 0,.nil)
    ⟨l0,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h11,trivial,trivial⟩ ⟨h5,r0,trivial⟩ (by decide +kernel)

theorem bad97 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h5 : Dir G r 1 3) (h13 : Fork G r 0 2) (h17 : Fork G r 2 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h13
  obtain ⟨x1,u1,l1,r1⟩ := h17
  exact reject hG hr hv (fun j : Fin 2 => if j == 0 then x0 else x1) (hide2 u0 u1)
    (.bit 0,.nil,.nil) (.nil,.nil,.nil) (.bit 0,.bit 1,.nil) (.obs 1,.bit 1,.nil)
    ⟨l0,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨r0,l1,trivial⟩ ⟨h5,r1,trivial⟩ (by decide +kernel)

theorem bad98 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h5 : Dir G r 1 3) (h14 : Fork G r 0 3) (h15 : Fork G r 1 2) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h14
  obtain ⟨x1,u1,l1,r1⟩ := h15
  exact reject hG hr hv (fun j : Fin 2 => if j == 0 then x0 else x1) (hide2 u0 u1)
    (.bit 0,.nil,.nil) (.bit 1,.nil,.nil) (.bit 1,.nil,.nil) (.obs 1,.bit 0,.nil)
    ⟨l0,trivial,trivial⟩ ⟨l1,trivial,trivial⟩ ⟨r1,trivial,trivial⟩ ⟨h5,r0,trivial⟩ (by decide +kernel)

theorem bad99 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h5 : Dir G r 1 3) (h14 : Fork G r 0 3) (h17 : Fork G r 2 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h14
  obtain ⟨x1,u1,l1,r1⟩ := h17
  exact reject hG hr hv (fun j : Fin 2 => if j == 0 then x0 else x1) (hide2 u0 u1)
    (.bit 0,.nil,.nil) (.nil,.nil,.nil) (.bit 1,.nil,.nil) (.obs 1,.bit 0,.bit 1)
    ⟨l0,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨l1,trivial,trivial⟩ ⟨h5,r0,r1⟩ (by decide +kernel)

theorem bad100 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h6 : Dir G r 2 0) (h8 : Dir G r 2 3) (h16 : Fork G r 1 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h16
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.obs 2,.nil,.nil) (.bit 0,.nil,.nil) (.nil,.nil,.nil) (.obs 2,.bit 0,.nil)
    ⟨h6,trivial,trivial⟩ ⟨l0,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h8,r0,trivial⟩ (by decide +kernel)

theorem bad101 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h6 : Dir G r 2 0) (h16 : Fork G r 1 3) (h17 : Fork G r 2 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h16
  obtain ⟨x1,u1,l1,r1⟩ := h17
  exact reject hG hr hv (fun j : Fin 2 => if j == 0 then x0 else x1) (hide2 u0 u1)
    (.obs 2,.nil,.nil) (.bit 0,.nil,.nil) (.bit 1,.nil,.nil) (.bit 0,.bit 1,.nil)
    ⟨h6,trivial,trivial⟩ ⟨l0,trivial,trivial⟩ ⟨l1,trivial,trivial⟩ ⟨r0,r1,trivial⟩ (by decide +kernel)

theorem bad102 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h7 : Dir G r 2 1) (h8 : Dir G r 2 3) (h14 : Fork G r 0 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h14
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.bit 0,.nil,.nil) (.obs 2,.nil,.nil) (.nil,.nil,.nil) (.obs 2,.bit 0,.nil)
    ⟨l0,trivial,trivial⟩ ⟨h7,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h8,r0,trivial⟩ (by decide +kernel)

theorem bad103 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h7 : Dir G r 2 1) (h14 : Fork G r 0 3) (h17 : Fork G r 2 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h14
  obtain ⟨x1,u1,l1,r1⟩ := h17
  exact reject hG hr hv (fun j : Fin 2 => if j == 0 then x0 else x1) (hide2 u0 u1)
    (.bit 0,.nil,.nil) (.obs 2,.nil,.nil) (.bit 1,.nil,.nil) (.bit 0,.bit 1,.nil)
    ⟨l0,trivial,trivial⟩ ⟨h7,trivial,trivial⟩ ⟨l1,trivial,trivial⟩ ⟨r0,r1,trivial⟩ (by decide +kernel)

theorem bad104 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h8 : Dir G r 2 3) (h13 : Fork G r 0 2) (h15 : Fork G r 1 2) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h13
  obtain ⟨x1,u1,l1,r1⟩ := h15
  exact reject hG hr hv (fun j : Fin 2 => if j == 0 then x0 else x1) (hide2 u0 u1)
    (.bit 0,.nil,.nil) (.bit 1,.nil,.nil) (.bit 0,.bit 1,.nil) (.obs 2,.nil,.nil)
    ⟨l0,trivial,trivial⟩ ⟨l1,trivial,trivial⟩ ⟨r0,r1,trivial⟩ ⟨h8,trivial,trivial⟩ (by decide +kernel)

theorem bad105 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h8 : Dir G r 2 3) (h13 : Fork G r 0 2) (h16 : Fork G r 1 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h13
  obtain ⟨x1,u1,l1,r1⟩ := h16
  exact reject hG hr hv (fun j : Fin 2 => if j == 0 then x0 else x1) (hide2 u0 u1)
    (.bit 0,.nil,.nil) (.bit 1,.nil,.nil) (.bit 0,.nil,.nil) (.obs 2,.bit 1,.nil)
    ⟨l0,trivial,trivial⟩ ⟨l1,trivial,trivial⟩ ⟨r0,trivial,trivial⟩ ⟨h8,r1,trivial⟩ (by decide +kernel)

theorem bad106 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h8 : Dir G r 2 3) (h14 : Fork G r 0 3) (h15 : Fork G r 1 2) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h14
  obtain ⟨x1,u1,l1,r1⟩ := h15
  exact reject hG hr hv (fun j : Fin 2 => if j == 0 then x0 else x1) (hide2 u0 u1)
    (.bit 0,.nil,.nil) (.bit 1,.nil,.nil) (.bit 1,.nil,.nil) (.obs 2,.bit 0,.nil)
    ⟨l0,trivial,trivial⟩ ⟨l1,trivial,trivial⟩ ⟨r1,trivial,trivial⟩ ⟨h8,r0,trivial⟩ (by decide +kernel)

theorem bad107 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h8 : Dir G r 2 3) (h14 : Fork G r 0 3) (h16 : Fork G r 1 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h14
  obtain ⟨x1,u1,l1,r1⟩ := h16
  exact reject hG hr hv (fun j : Fin 2 => if j == 0 then x0 else x1) (hide2 u0 u1)
    (.bit 0,.nil,.nil) (.bit 1,.nil,.nil) (.nil,.nil,.nil) (.obs 2,.bit 0,.bit 1)
    ⟨l0,trivial,trivial⟩ ⟨l1,trivial,trivial⟩ ⟨trivial,trivial,trivial⟩ ⟨h8,r0,r1⟩ (by decide +kernel)

theorem bad108 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h9 : Dir G r 3 0) (h11 : Dir G r 3 2) (h15 : Fork G r 1 2) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h15
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.obs 3,.nil,.nil) (.bit 0,.nil,.nil) (.obs 3,.bit 0,.nil) (.nil,.nil,.nil)
    ⟨h9,trivial,trivial⟩ ⟨l0,trivial,trivial⟩ ⟨h11,r0,trivial⟩ ⟨trivial,trivial,trivial⟩ (by decide +kernel)

theorem bad109 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h9 : Dir G r 3 0) (h13 : Fork G r 0 2) (h15 : Fork G r 1 2) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h13
  obtain ⟨x1,u1,l1,r1⟩ := h15
  exact reject hG hr hv (fun j : Fin 2 => if j == 0 then x0 else x1) (hide2 u0 u1)
    (.obs 3,.bit 0,.nil) (.bit 1,.nil,.nil) (.bit 0,.bit 1,.nil) (.nil,.nil,.nil)
    ⟨h9,l0,trivial⟩ ⟨l1,trivial,trivial⟩ ⟨r0,r1,trivial⟩ ⟨trivial,trivial,trivial⟩ (by decide +kernel)

theorem bad110 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h9 : Dir G r 3 0) (h15 : Fork G r 1 2) (h17 : Fork G r 2 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h15
  obtain ⟨x1,u1,l1,r1⟩ := h17
  exact reject hG hr hv (fun j : Fin 2 => if j == 0 then x0 else x1) (hide2 u0 u1)
    (.obs 3,.nil,.nil) (.bit 0,.nil,.nil) (.bit 0,.bit 1,.nil) (.bit 1,.nil,.nil)
    ⟨h9,trivial,trivial⟩ ⟨l0,trivial,trivial⟩ ⟨r0,l1,trivial⟩ ⟨r1,trivial,trivial⟩ (by decide +kernel)

theorem bad111 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h10 : Dir G r 3 1) (h11 : Dir G r 3 2) (h13 : Fork G r 0 2) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h13
  exact reject hG hr hv (fun _ : Fin 1 => x0) (hide1 u0)
    (.bit 0,.nil,.nil) (.obs 3,.nil,.nil) (.obs 3,.bit 0,.nil) (.nil,.nil,.nil)
    ⟨l0,trivial,trivial⟩ ⟨h10,trivial,trivial⟩ ⟨h11,r0,trivial⟩ ⟨trivial,trivial,trivial⟩ (by decide +kernel)

theorem bad112 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h10 : Dir G r 3 1) (h13 : Fork G r 0 2) (h15 : Fork G r 1 2) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h13
  obtain ⟨x1,u1,l1,r1⟩ := h15
  exact reject hG hr hv (fun j : Fin 2 => if j == 0 then x0 else x1) (hide2 u0 u1)
    (.bit 0,.nil,.nil) (.obs 3,.bit 1,.nil) (.bit 0,.bit 1,.nil) (.nil,.nil,.nil)
    ⟨l0,trivial,trivial⟩ ⟨h10,l1,trivial⟩ ⟨r0,r1,trivial⟩ ⟨trivial,trivial,trivial⟩ (by decide +kernel)

theorem bad113 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h10 : Dir G r 3 1) (h13 : Fork G r 0 2) (h17 : Fork G r 2 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h13
  obtain ⟨x1,u1,l1,r1⟩ := h17
  exact reject hG hr hv (fun j : Fin 2 => if j == 0 then x0 else x1) (hide2 u0 u1)
    (.bit 0,.nil,.nil) (.obs 3,.nil,.nil) (.bit 0,.bit 1,.nil) (.bit 1,.nil,.nil)
    ⟨l0,trivial,trivial⟩ ⟨h10,trivial,trivial⟩ ⟨r0,l1,trivial⟩ ⟨r1,trivial,trivial⟩ (by decide +kernel)

theorem bad114 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h11 : Dir G r 3 2) (h13 : Fork G r 0 2) (h15 : Fork G r 1 2) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h13
  obtain ⟨x1,u1,l1,r1⟩ := h15
  exact reject hG hr hv (fun j : Fin 2 => if j == 0 then x0 else x1) (hide2 u0 u1)
    (.bit 0,.nil,.nil) (.bit 1,.nil,.nil) (.obs 3,.bit 0,.bit 1) (.nil,.nil,.nil)
    ⟨l0,trivial,trivial⟩ ⟨l1,trivial,trivial⟩ ⟨h11,r0,r1⟩ ⟨trivial,trivial,trivial⟩ (by decide +kernel)

theorem bad115 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h11 : Dir G r 3 2) (h13 : Fork G r 0 2) (h16 : Fork G r 1 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h13
  obtain ⟨x1,u1,l1,r1⟩ := h16
  exact reject hG hr hv (fun j : Fin 2 => if j == 0 then x0 else x1) (hide2 u0 u1)
    (.bit 0,.nil,.nil) (.bit 1,.nil,.nil) (.obs 3,.bit 0,.nil) (.bit 1,.nil,.nil)
    ⟨l0,trivial,trivial⟩ ⟨l1,trivial,trivial⟩ ⟨h11,r0,trivial⟩ ⟨r1,trivial,trivial⟩ (by decide +kernel)

theorem bad116 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h11 : Dir G r 3 2) (h14 : Fork G r 0 3) (h15 : Fork G r 1 2) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h14
  obtain ⟨x1,u1,l1,r1⟩ := h15
  exact reject hG hr hv (fun j : Fin 2 => if j == 0 then x0 else x1) (hide2 u0 u1)
    (.bit 0,.nil,.nil) (.bit 1,.nil,.nil) (.obs 3,.bit 1,.nil) (.bit 0,.nil,.nil)
    ⟨l0,trivial,trivial⟩ ⟨l1,trivial,trivial⟩ ⟨h11,r1,trivial⟩ ⟨r0,trivial,trivial⟩ (by decide +kernel)

theorem bad117 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h11 : Dir G r 3 2) (h14 : Fork G r 0 3) (h16 : Fork G r 1 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h14
  obtain ⟨x1,u1,l1,r1⟩ := h16
  exact reject hG hr hv (fun j : Fin 2 => if j == 0 then x0 else x1) (hide2 u0 u1)
    (.bit 0,.nil,.nil) (.bit 1,.nil,.nil) (.obs 3,.nil,.nil) (.bit 0,.bit 1,.nil)
    ⟨l0,trivial,trivial⟩ ⟨l1,trivial,trivial⟩ ⟨h11,trivial,trivial⟩ ⟨r0,r1,trivial⟩ (by decide +kernel)

theorem bad118 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h13 : Fork G r 0 2) (h14 : Fork G r 0 3) (h15 : Fork G r 1 2) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h13
  obtain ⟨x1,u1,l1,r1⟩ := h14
  obtain ⟨x2,u2,l2,r2⟩ := h15
  exact reject hG hr hv (fun j : Fin 3 => if j == 0 then x0 else if j == 1 then x1 else x2) (hide3 u0 u1 u2)
    (.bit 0,.bit 1,.nil) (.bit 2,.nil,.nil) (.bit 0,.bit 2,.nil) (.bit 1,.nil,.nil)
    ⟨l0,l1,trivial⟩ ⟨l2,trivial,trivial⟩ ⟨r0,r2,trivial⟩ ⟨r1,trivial,trivial⟩ (by decide +kernel)

theorem bad119 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h13 : Fork G r 0 2) (h15 : Fork G r 1 2) (h16 : Fork G r 1 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h13
  obtain ⟨x1,u1,l1,r1⟩ := h15
  obtain ⟨x2,u2,l2,r2⟩ := h16
  exact reject hG hr hv (fun j : Fin 3 => if j == 0 then x0 else if j == 1 then x1 else x2) (hide3 u0 u1 u2)
    (.bit 0,.nil,.nil) (.bit 1,.bit 2,.nil) (.bit 0,.bit 1,.nil) (.bit 2,.nil,.nil)
    ⟨l0,trivial,trivial⟩ ⟨l1,l2,trivial⟩ ⟨r0,r1,trivial⟩ ⟨r2,trivial,trivial⟩ (by decide +kernel)

theorem bad120 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h13 : Fork G r 0 2) (h15 : Fork G r 1 2) (h17 : Fork G r 2 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h13
  obtain ⟨x1,u1,l1,r1⟩ := h15
  obtain ⟨x2,u2,l2,r2⟩ := h17
  exact reject hG hr hv (fun j : Fin 3 => if j == 0 then x0 else if j == 1 then x1 else x2) (hide3 u0 u1 u2)
    (.bit 0,.nil,.nil) (.bit 1,.nil,.nil) (.bit 0,.bit 1,.bit 2) (.bit 2,.nil,.nil)
    ⟨l0,trivial,trivial⟩ ⟨l1,trivial,trivial⟩ ⟨r0,r1,l2⟩ ⟨r2,trivial,trivial⟩ (by decide +kernel)

theorem bad121 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h13 : Fork G r 0 2) (h16 : Fork G r 1 3) (h17 : Fork G r 2 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h13
  obtain ⟨x1,u1,l1,r1⟩ := h16
  obtain ⟨x2,u2,l2,r2⟩ := h17
  exact reject hG hr hv (fun j : Fin 3 => if j == 0 then x0 else if j == 1 then x1 else x2) (hide3 u0 u1 u2)
    (.bit 0,.nil,.nil) (.bit 1,.nil,.nil) (.bit 0,.bit 2,.nil) (.bit 1,.bit 2,.nil)
    ⟨l0,trivial,trivial⟩ ⟨l1,trivial,trivial⟩ ⟨r0,l2,trivial⟩ ⟨r1,r2,trivial⟩ (by decide +kernel)

theorem bad122 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h14 : Fork G r 0 3) (h15 : Fork G r 1 2) (h17 : Fork G r 2 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h14
  obtain ⟨x1,u1,l1,r1⟩ := h15
  obtain ⟨x2,u2,l2,r2⟩ := h17
  exact reject hG hr hv (fun j : Fin 3 => if j == 0 then x0 else if j == 1 then x1 else x2) (hide3 u0 u1 u2)
    (.bit 0,.nil,.nil) (.bit 1,.nil,.nil) (.bit 1,.bit 2,.nil) (.bit 0,.bit 2,.nil)
    ⟨l0,trivial,trivial⟩ ⟨l1,trivial,trivial⟩ ⟨r1,l2,trivial⟩ ⟨r0,r2,trivial⟩ (by decide +kernel)

theorem bad123 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h14 : Fork G r 0 3) (h16 : Fork G r 1 3) (h17 : Fork G r 2 3) : False := by
  obtain ⟨x0,u0,l0,r0⟩ := h14
  obtain ⟨x1,u1,l1,r1⟩ := h16
  obtain ⟨x2,u2,l2,r2⟩ := h17
  exact reject hG hr hv (fun j : Fin 3 => if j == 0 then x0 else if j == 1 then x1 else x2) (hide3 u0 u1 u2)
    (.bit 0,.nil,.nil) (.bit 1,.nil,.nil) (.bit 2,.nil,.nil) (.bit 0,.bit 1,.bit 2)
    ⟨l0,trivial,trivial⟩ ⟨l1,trivial,trivial⟩ ⟨l2,trivial,trivial⟩ ⟨r0,r1,r2⟩ (by decide +kernel)

end

/-! Separation certificates on the original graph. Pull role colors back along
wires to non-role ancestors. The fork condition guarantees that the color is
unique, and the directed condition passes the color to unconditioned parents.
Consequently the color is invariant along moral paths avoiding the given set. -/

section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G H : Graph (Fin n)} {r : R → Fin n}
  {U Z : Finset R} {c : R → ℕ}

theorem Wire.prepend {i j k : Fin n} (p : Wire H r j k) (hj : Hidden r j) (e : i ∈ H j) :
    Wire H r i k := by
  induction p with
  | edge a => exact .step (.edge e) hj a
  | step _ h a ih => exact .step ih h a

theorem Wire.restore {i j : Fin n} {S : Finset (Fin n)} (p : Wire (under G S) r i j) :
    Wire G r i j ∧ i ∉ S := by
  induction p with
  | edge a => exact ⟨.edge (mem_sdiff.mp a).1,(mem_sdiff.mp a).2⟩
  | step _ h a ih => exact ⟨.step ih.1 h (mem_sdiff.mp a).1,ih.2⟩

/-- A nonzero color includes a role in an ancestral superset.
At a conditioned role the color is that of its parents. -/
structure Paint (G : Graph (Fin n)) (r : R → Fin n) (U Z : Finset R) (c : R → ℕ) : Prop where
  arr : ∀ i j, Dir G r i j → i ∉ U → c j ≠ 0 → c i ≠ 0 ∧ (i ∉ Z → c i = c j)
  pair : ∀ i j, Fork G r i j → c i ≠ 0 → c j ≠ 0 → c i = c j

def Mark (H : Graph (Fin n)) (r : R → Fin n) (c : R → ℕ) (v : Fin n) (t : ℕ) :=
  ∃ j, c j ≠ 0 ∧ c j = t ∧ (v = r j ∨ (Hidden r v ∧ Wire H r v (r j)))

theorem markRole (H : Graph (Fin n)) {i : R} (h : c i ≠ 0) : Mark H r c (r i) (c i) :=
  ⟨i,h,rfl,Or.inl rfl⟩

theorem markAt (hr : Function.Injective r) {i : R} {t : ℕ}
    (h : Mark H r c (r i) t) : c i ≠ 0 ∧ c i = t := by
  obtain ⟨j,hj,ht,e|⟨e,_⟩⟩ := h
  · rw [hr e]; exact ⟨hj,ht⟩
  · exact (e i rfl).elim

namespace Paint
variable (P : Paint G r U Z c)
include P

theorem unique (hr : Function.Injective r) {v : Fin n} {s t : ℕ}
    (h : Mark (under G (U.image r)) r c v s)
    (l : Mark (under G (U.image r)) r c v t) : s = t := by
  obtain ⟨i,hi,rfl,e|⟨hv,wi⟩⟩ := h
  · subst v
    exact (markAt hr l).2
  obtain ⟨j,hj,rfl,e|⟨_,wj⟩⟩ := l
  · exact (hv j e).elim
  exact P.pair i j ⟨v,hv,wi.restore.1,wj.restore.1⟩ hi hj

theorem parent {v u : Fin n} {t : ℕ}
    (h : Mark (under G (U.image r)) r c v t) (e : u ∈ under G (U.image r) v) :
    ∃ s, Mark (under G (U.image r)) r c u s ∧ (u ∉ Z.image r → s = t) := by
  obtain ⟨j,hj,rfl,hv⟩ := h
  have w : Wire (under G (U.image r)) r u (r j) := by
    rcases hv with rfl|⟨hh,p⟩
    · exact .edge e
    · exact p.prepend hh e
  by_cases hu : Hidden r u
  · exact ⟨c j,⟨j,hj,rfl,Or.inr ⟨hu,w⟩⟩,fun _ => rfl⟩
  · obtain ⟨i,rfl⟩ := Net.seen hu
    obtain ⟨hd,hno⟩ := w.restore
    have hp := P.arr i j hd (fun hi => hno (mem_image_of_mem r hi)) hj
    exact ⟨c i,markRole _ hp.1,fun h => hp.2 (fun hi => h (mem_image_of_mem r hi))⟩

theorem active {A : Finset (Fin n)}
    (h : ∀ v ∈ A, ∃ t, Mark (under G (U.image r)) r c v t) :
    ∀ v ∈ ancestors (under G (U.image r)) A, ∃ t, Mark (under G (U.image r)) r c v t := by
  unfold ancestors
  generalize Fintype.card (Fin n) = l
  induction l with
  | zero => exact h
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    intro v hv
    rcases mem_union.mp hv with a|a
    · exact ih v a
    simp only [mem_filter] at a
    obtain ⟨u,hu,e⟩ := a.2
    obtain ⟨t,ht⟩ := ih u hu
    obtain ⟨s,hs,_⟩ := P.parent ht e
    exact ⟨s,hs⟩

theorem noAncestor {i j : R} (hr : Function.Injective r) (hi : c i = 0) (hj : c j ≠ 0) :
    r i ∉ ancestors (under G (U.image r)) {r j} := by
  intro ha
  obtain ⟨t,ht⟩ := P.active (A := {r j}) (by
    intro v hv
    rw [mem_singleton.mp hv]
    exact ⟨_,markRole _ hj⟩) _ ha
  exact (markAt hr ht).1 hi

theorem moral (hr : Function.Injective r) {A : Finset (Fin n)}
    (ha : ∀ v ∈ A, ∃ t, Mark (under G (U.image r)) r c v t)
    {i j : Fin n} {s : ℕ} (hi : i ∉ Z.image r) (hj : j ∉ Z.image r)
    (h : Mark (under G (U.image r)) r c i s)
    (e : moralAdj (under G (U.image r)) A i j) :
    Mark (under G (U.image r)) r c j s := by
  rcases e.2.2 with edge|edge|⟨k,hk,ik,jk⟩
  · obtain ⟨t,ht,eq⟩ := P.parent h edge
    rwa [← eq hj]
  · obtain ⟨t,ht⟩ := ha j e.2.1
    obtain ⟨u,hu,eq⟩ := P.parent ht edge
    rwa [(P.unique hr h hu).trans (eq hi)]
  · obtain ⟨t,ht⟩ := ha k hk
    obtain ⟨u,hu,eu⟩ := P.parent ht ik
    obtain ⟨v,hv,ev⟩ := P.parent ht jk
    rwa [(P.unique hr h hu).trans (eu hi),← ev hj]

theorem sepDir {i j : R} (hr : Function.Injective r) (hi : c i ≠ 0) (hj : c j ≠ 0)
    (hne : c i ≠ c j) (hz : ∀ k ∈ Z, c k ≠ 0) :
    DSepDir (under G (U.image r)) {r i} {r j} (Z.image r) := by
  let H := under G (U.image r)
  let A := ancestors H ({r i} ∪ {r j} ∪ Z.image r)
  have ha : ∀ v ∈ A, ∃ t, Mark H r c v t := by
    apply P.active
    intro v hv
    simp only [mem_union,mem_singleton,mem_image] at hv
    rcases hv with (rfl|rfl)|⟨k,hk,rfl⟩
    · exact ⟨_,markRole _ hi⟩
    · exact ⟨_,markRole _ hj⟩
    · exact ⟨_,markRole _ (hz k hk)⟩
  have reach (l : ℕ) : ∀ v ∈ (addNeighbours H A (Z.image r))^[l] ({r i} \ Z.image r),
      v ∉ Z.image r ∧ Mark H r c v (c i) := by
    induction l with
    | zero =>
      intro v hv
      obtain ⟨e,hn⟩ := mem_sdiff.mp hv
      exact ⟨hn,by rw [mem_singleton.mp e]; exact markRole _ hi⟩
    | succ l ih =>
      rw [Function.iterate_succ_apply']
      intro v hv
      rcases mem_union.mp hv with h|h
      · exact ih v h
      simp only [mem_filter] at h
      obtain ⟨hn,u,hu,e⟩ := h.2
      exact ⟨hn,P.moral hr ha (ih u hu).1 hn (ih u hu).2 e⟩
  apply disjoint_left.mpr
  intro v hv h
  have hm := (reach (Fintype.card (Fin n)) v hv).2
  rw [mem_singleton.mp (mem_sdiff.mp h).1] at hm
  exact hne (markAt hr hm).2.symm

theorem sep {i j : R} (hr : Function.Injective r) (hi : c i ≠ 0) (hj : c j ≠ 0)
    (hne : c i ≠ c j) (hz : ∀ k ∈ Z, c k ≠ 0) :
    DSep (under G (U.image r)) {r i} {r j} (Z.image r) :=
  ⟨P.sepDir hr hi hj hne hz,P.sepDir hr hj hi hne.symm hz⟩

end Paint

end

/-! Individual cuts. Each palette lists colors in order T, Y, A, B.
The two checks for each palette prove the directed and fork conditions
for arbitrary pairs of roles. -/

section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}


def palette (a b c d : ℕ) (i : R) := if i == 0 then a else if i == 1 then b else if i == 2 then c else d
theorem swapFork {i j : R} (h : Fork G r i j) : Fork G r j i := by
  obtain ⟨v,hv,hi,hj⟩ := h
  exact ⟨v,hv,hj,hi⟩

theorem cut0 (hr : Function.Injective r)
    (n0 : ¬ Dir G r 0 1) (n2 : ¬ Dir G r 0 3) (n9 : ¬ Dir G r 3 0) (n11 : ¬ Dir G r 3 2) (n12 : ¬ Fork G r 0 1) (n14 : ¬ Fork G r 0 3) (n15 : ¬ Fork G r 1 2) (n17 : ¬ Fork G r 2 3) :
    DSep G {r 0} {r 3} {r 2,r 1} := by
  have hp : Paint G r ∅ {2,1} (palette 1 2 1 2) := by
    constructor
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun h => (n0 h).elim
      · exact fun _ => by decide
      · exact fun h => (n2 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n9 h).elim
      · exact fun _ => by decide
      · exact fun h => (n11 h).elim
      · exact fun _ => by decide
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun h => (n12 h).elim
      · exact fun _ => by decide
      · exact fun h => (n14 h).elim
      · exact fun h => (n12 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun h => (n15 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n15 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun h => (n17 h).elim
      · exact fun h => (n14 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun h => (n17 (swapFork h)).elim
      · exact fun _ => by decide
  simpa only [image_insert,image_singleton,image_empty,under_empty] using
    hp.sep (i := 0) (j := 3) hr (by decide) (by decide) (by decide) (by decide)

theorem cut1 (hr : Function.Injective r)
    (n1 : ¬ Dir G r 0 2) (n2 : ¬ Dir G r 0 3) (n9 : ¬ Dir G r 3 0) (n10 : ¬ Dir G r 3 1) (n13 : ¬ Fork G r 0 2) (n14 : ¬ Fork G r 0 3) (n15 : ¬ Fork G r 1 2) (n16 : ¬ Fork G r 1 3) :
    DSep G {r 0} {r 3} {r 2,r 1} := by
  have hp : Paint G r ∅ {2,1} (palette 1 1 2 2) := by
    constructor
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n1 h).elim
      · exact fun h => (n2 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n9 h).elim
      · exact fun h => (n10 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n13 h).elim
      · exact fun h => (n14 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n15 h).elim
      · exact fun h => (n16 h).elim
      · exact fun h => (n13 (swapFork h)).elim
      · exact fun h => (n15 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n14 (swapFork h)).elim
      · exact fun h => (n16 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
  simpa only [image_insert,image_singleton,image_empty,under_empty] using
    hp.sep (i := 0) (j := 3) hr (by decide) (by decide) (by decide) (by decide)

theorem cut2 (hr : Function.Injective r)
    (n2 : ¬ Dir G r 0 3) (n9 : ¬ Dir G r 3 0) (n10 : ¬ Dir G r 3 1) (n11 : ¬ Dir G r 3 2) (n14 : ¬ Fork G r 0 3) (n16 : ¬ Fork G r 1 3) (n17 : ¬ Fork G r 2 3) :
    DSep G {r 0} {r 3} {r 2,r 1} := by
  have hp : Paint G r ∅ {2,1} (palette 1 1 1 2) := by
    constructor
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n2 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n9 h).elim
      · exact fun h => (n10 h).elim
      · exact fun h => (n11 h).elim
      · exact fun _ => by decide
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n14 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n16 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n17 h).elim
      · exact fun h => (n14 (swapFork h)).elim
      · exact fun h => (n16 (swapFork h)).elim
      · exact fun h => (n17 (swapFork h)).elim
      · exact fun _ => by decide
  simpa only [image_insert,image_singleton,image_empty,under_empty] using
    hp.sep (i := 0) (j := 3) hr (by decide) (by decide) (by decide) (by decide)

theorem cut3 (hr : Function.Injective r)
    (n0 : ¬ Dir G r 0 1) (n1 : ¬ Dir G r 0 2) (n2 : ¬ Dir G r 0 3) (n3 : ¬ Dir G r 1 0) (n9 : ¬ Dir G r 3 0) (n12 : ¬ Fork G r 0 1) (n13 : ¬ Fork G r 0 2) (n14 : ¬ Fork G r 0 3) :
    DSep G {r 0} {r 1} {r 2} := by
  have hp : Paint G r ∅ {2} (palette 1 2 2 2) := by
    constructor
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun h => (n0 h).elim
      · exact fun h => (n1 h).elim
      · exact fun h => (n2 h).elim
      · exact fun h => (n3 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n9 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun h => (n12 h).elim
      · exact fun h => (n13 h).elim
      · exact fun h => (n14 h).elim
      · exact fun h => (n12 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n13 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n14 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
  simpa only [image_insert,image_singleton,image_empty,under_empty] using
    hp.sep (i := 0) (j := 1) hr (by decide) (by decide) (by decide) (by decide)

theorem cut4 (hr : Function.Injective r)
    (n0 : ¬ Dir G r 0 1) (n1 : ¬ Dir G r 0 2) (n3 : ¬ Dir G r 1 0) (n5 : ¬ Dir G r 1 3) (n10 : ¬ Dir G r 3 1) (n11 : ¬ Dir G r 3 2) (n12 : ¬ Fork G r 0 1) (n13 : ¬ Fork G r 0 2) (n16 : ¬ Fork G r 1 3) (n17 : ¬ Fork G r 2 3) :
    DSep G {r 0} {r 1} {r 2} := by
  have hp : Paint G r ∅ {2} (palette 1 2 2 1) := by
    constructor
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun h => (n0 h).elim
      · exact fun h => (n1 h).elim
      · exact fun _ => by decide
      · exact fun h => (n3 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n5 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n10 h).elim
      · exact fun h => (n11 h).elim
      · exact fun _ => by decide
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun h => (n12 h).elim
      · exact fun h => (n13 h).elim
      · exact fun _ => by decide
      · exact fun h => (n12 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n16 h).elim
      · exact fun h => (n13 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n17 h).elim
      · exact fun _ => by decide
      · exact fun h => (n16 (swapFork h)).elim
      · exact fun h => (n17 (swapFork h)).elim
      · exact fun _ => by decide
  simpa only [image_insert,image_singleton,image_empty,under_empty] using
    hp.sep (i := 0) (j := 1) hr (by decide) (by decide) (by decide) (by decide)

theorem cut5 (hr : Function.Injective r)
    (n0 : ¬ Dir G r 0 1) (n1 : ¬ Dir G r 0 2) (n3 : ¬ Dir G r 1 0) (n9 : ¬ Dir G r 3 0) (n10 : ¬ Dir G r 3 1) (n11 : ¬ Dir G r 3 2) (n12 : ¬ Fork G r 0 1) (n13 : ¬ Fork G r 0 2) :
    DSep G {r 0} {r 1} {r 2} := by
  have hp : Paint G r ∅ {2} (palette 1 2 2 0) := by
    constructor
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun h => (n0 h).elim
      · exact fun h => (n1 h).elim
      · exact fun _ => by decide
      · exact fun h => (n3 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n9 h).elim
      · exact fun h => (n10 h).elim
      · exact fun h => (n11 h).elim
      · exact fun _ => by decide
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun h => (n12 h).elim
      · exact fun h => (n13 h).elim
      · exact fun _ => by decide
      · exact fun h => (n12 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n13 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
  simpa only [image_insert,image_singleton,image_empty,under_empty] using
    hp.sep (i := 0) (j := 1) hr (by decide) (by decide) (by decide) (by decide)

theorem cut6 (hr : Function.Injective r)
    (n0 : ¬ Dir G r 0 1) (n2 : ¬ Dir G r 0 3) (n3 : ¬ Dir G r 1 0) (n4 : ¬ Dir G r 1 2) (n9 : ¬ Dir G r 3 0) (n11 : ¬ Dir G r 3 2) (n12 : ¬ Fork G r 0 1) (n14 : ¬ Fork G r 0 3) (n15 : ¬ Fork G r 1 2) (n17 : ¬ Fork G r 2 3) :
    DSep G {r 0} {r 1} {r 2} := by
  have hp : Paint G r ∅ {2} (palette 1 2 1 2) := by
    constructor
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun h => (n0 h).elim
      · exact fun _ => by decide
      · exact fun h => (n2 h).elim
      · exact fun h => (n3 h).elim
      · exact fun _ => by decide
      · exact fun h => (n4 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n9 h).elim
      · exact fun _ => by decide
      · exact fun h => (n11 h).elim
      · exact fun _ => by decide
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun h => (n12 h).elim
      · exact fun _ => by decide
      · exact fun h => (n14 h).elim
      · exact fun h => (n12 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun h => (n15 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n15 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun h => (n17 h).elim
      · exact fun h => (n14 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun h => (n17 (swapFork h)).elim
      · exact fun _ => by decide
  simpa only [image_insert,image_singleton,image_empty,under_empty] using
    hp.sep (i := 0) (j := 1) hr (by decide) (by decide) (by decide) (by decide)

theorem cut7 (hr : Function.Injective r)
    (n0 : ¬ Dir G r 0 1) (n3 : ¬ Dir G r 1 0) (n4 : ¬ Dir G r 1 2) (n5 : ¬ Dir G r 1 3) (n10 : ¬ Dir G r 3 1) (n12 : ¬ Fork G r 0 1) (n15 : ¬ Fork G r 1 2) (n16 : ¬ Fork G r 1 3) :
    DSep G {r 0} {r 1} {r 2} := by
  have hp : Paint G r ∅ {2} (palette 1 2 1 1) := by
    constructor
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun h => (n0 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n3 h).elim
      · exact fun _ => by decide
      · exact fun h => (n4 h).elim
      · exact fun h => (n5 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n10 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun h => (n12 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n12 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun h => (n15 h).elim
      · exact fun h => (n16 h).elim
      · exact fun _ => by decide
      · exact fun h => (n15 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n16 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
  simpa only [image_insert,image_singleton,image_empty,under_empty] using
    hp.sep (i := 0) (j := 1) hr (by decide) (by decide) (by decide) (by decide)

theorem cut8 (hr : Function.Injective r)
    (n0 : ¬ Dir G r 0 1) (n3 : ¬ Dir G r 1 0) (n4 : ¬ Dir G r 1 2) (n9 : ¬ Dir G r 3 0) (n10 : ¬ Dir G r 3 1) (n11 : ¬ Dir G r 3 2) (n12 : ¬ Fork G r 0 1) (n15 : ¬ Fork G r 1 2) :
    DSep G {r 0} {r 1} {r 2} := by
  have hp : Paint G r ∅ {2} (palette 1 2 1 0) := by
    constructor
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun h => (n0 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n3 h).elim
      · exact fun _ => by decide
      · exact fun h => (n4 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n9 h).elim
      · exact fun h => (n10 h).elim
      · exact fun h => (n11 h).elim
      · exact fun _ => by decide
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun h => (n12 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n12 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun h => (n15 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n15 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
  simpa only [image_insert,image_singleton,image_empty,under_empty] using
    hp.sep (i := 0) (j := 1) hr (by decide) (by decide) (by decide) (by decide)

theorem cut9 (hr : Function.Injective r)
    (n0 : ¬ Dir G r 0 1) (n3 : ¬ Dir G r 1 0) (n4 : ¬ Dir G r 1 2) (n5 : ¬ Dir G r 1 3) (n12 : ¬ Fork G r 0 1) (n15 : ¬ Fork G r 1 2) (n16 : ¬ Fork G r 1 3) :
    DSep G {r 0} {r 1} {r 2,r 3} := by
  have hp : Paint G r ∅ {2,3} (palette 1 2 1 1) := by
    constructor
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun h => (n0 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n3 h).elim
      · exact fun _ => by decide
      · exact fun h => (n4 h).elim
      · exact fun h => (n5 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun h => (n12 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n12 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun h => (n15 h).elim
      · exact fun h => (n16 h).elim
      · exact fun _ => by decide
      · exact fun h => (n15 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n16 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
  simpa only [image_insert,image_singleton,image_empty,under_empty] using
    hp.sep (i := 0) (j := 1) hr (by decide) (by decide) (by decide) (by decide)

theorem cut10 (hr : Function.Injective r)
    (n3 : ¬ Dir G r 1 0) (n5 : ¬ Dir G r 1 3) (n6 : ¬ Dir G r 2 0) (n8 : ¬ Dir G r 2 3) (n12 : ¬ Fork G r 0 1) (n13 : ¬ Fork G r 0 2) (n16 : ¬ Fork G r 1 3) (n17 : ¬ Fork G r 2 3) :
    DSep (under G {r 0}) {r 0} {r 1} {r 3} := by
  have hp : Paint G r {0} {3} (palette 1 2 2 1) := by
    constructor
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n3 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n5 h).elim
      · exact fun h => (n6 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n8 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun h => (n12 h).elim
      · exact fun h => (n13 h).elim
      · exact fun _ => by decide
      · exact fun h => (n12 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n16 h).elim
      · exact fun h => (n13 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n17 h).elim
      · exact fun _ => by decide
      · exact fun h => (n16 (swapFork h)).elim
      · exact fun h => (n17 (swapFork h)).elim
      · exact fun _ => by decide
  simpa only [image_insert,image_singleton,image_empty,under_empty] using
    hp.sep (i := 0) (j := 1) hr (by decide) (by decide) (by decide) (by decide)

theorem cut11 (hr : Function.Injective r)
    (n3 : ¬ Dir G r 1 0) (n6 : ¬ Dir G r 2 0) (n7 : ¬ Dir G r 2 1) (n8 : ¬ Dir G r 2 3) (n12 : ¬ Fork G r 0 1) (n14 : ¬ Fork G r 0 3) :
    DSep (under G {r 0}) {r 0} {r 1} {r 3} := by
  have hp : Paint G r {0} {3} (palette 1 2 0 2) := by
    constructor
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n3 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n6 h).elim
      · exact fun h => (n7 h).elim
      · exact fun _ => by decide
      · exact fun h => (n8 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun h => (n12 h).elim
      · exact fun _ => by decide
      · exact fun h => (n14 h).elim
      · exact fun h => (n12 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n14 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
  simpa only [image_insert,image_singleton,image_empty,under_empty] using
    hp.sep (i := 0) (j := 1) hr (by decide) (by decide) (by decide) (by decide)

theorem cut12 (hr : Function.Injective r)
    (n3 : ¬ Dir G r 1 0) (n6 : ¬ Dir G r 2 0) (n12 : ¬ Fork G r 0 1) (n13 : ¬ Fork G r 0 2) (n14 : ¬ Fork G r 0 3) :
    DSep (under G {r 0}) {r 0} {r 1} {r 3} := by
  have hp : Paint G r {0} {3} (palette 1 2 2 2) := by
    constructor
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n3 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n6 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun h => (n12 h).elim
      · exact fun h => (n13 h).elim
      · exact fun h => (n14 h).elim
      · exact fun h => (n12 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n13 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n14 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
  simpa only [image_insert,image_singleton,image_empty,under_empty] using
    hp.sep (i := 0) (j := 1) hr (by decide) (by decide) (by decide) (by decide)

theorem cut13 (hr : Function.Injective r)
    (n0 : ¬ Dir G r 0 1) (n2 : ¬ Dir G r 0 3) (n7 : ¬ Dir G r 2 1) (n8 : ¬ Dir G r 2 3) :
    ¬ r 0 ∈ ancestors G {r 3} := by
  have hp : Paint G r ∅ ∅ (palette 0 1 0 1) := by
    constructor
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun h => (n0 h).elim
      · exact fun _ => by decide
      · exact fun h => (n2 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n7 h).elim
      · exact fun _ => by decide
      · exact fun h => (n8 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
  simpa only [image_insert,image_singleton,image_empty,under_empty] using
    hp.noAncestor (i := 0) (j := 3) hr (by decide) (by decide)

theorem cut14 (hr : Function.Injective r)
    (n1 : ¬ Dir G r 0 2) (n2 : ¬ Dir G r 0 3) (n4 : ¬ Dir G r 1 2) (n5 : ¬ Dir G r 1 3) :
    ¬ r 0 ∈ ancestors G {r 3} := by
  have hp : Paint G r ∅ ∅ (palette 0 0 1 1) := by
    constructor
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n1 h).elim
      · exact fun h => (n2 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n4 h).elim
      · exact fun h => (n5 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
  simpa only [image_insert,image_singleton,image_empty,under_empty] using
    hp.noAncestor (i := 0) (j := 3) hr (by decide) (by decide)

theorem cut15 (hr : Function.Injective r)
    (n2 : ¬ Dir G r 0 3) (n5 : ¬ Dir G r 1 3) (n8 : ¬ Dir G r 2 3) :
    ¬ r 0 ∈ ancestors G {r 3} := by
  have hp : Paint G r ∅ ∅ (palette 0 0 0 1) := by
    constructor
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n2 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n5 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n8 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
  simpa only [image_insert,image_singleton,image_empty,under_empty] using
    hp.noAncestor (i := 0) (j := 3) hr (by decide) (by decide)

theorem cut16 (hr : Function.Injective r)
    (n3 : ¬ Dir G r 1 0) (n4 : ¬ Dir G r 1 2) (n5 : ¬ Dir G r 1 3) (n7 : ¬ Dir G r 2 1) (n10 : ¬ Dir G r 3 1) (n12 : ¬ Fork G r 0 1) (n15 : ¬ Fork G r 1 2) (n16 : ¬ Fork G r 1 3) :
    DSep (under G {r 0}) {r 0} {r 1} ∅ := by
  have hp : Paint G r {0} ∅ (palette 1 2 1 1) := by
    constructor
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n3 h).elim
      · exact fun _ => by decide
      · exact fun h => (n4 h).elim
      · exact fun h => (n5 h).elim
      · exact fun _ => by decide
      · exact fun h => (n7 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n10 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun h => (n12 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n12 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun h => (n15 h).elim
      · exact fun h => (n16 h).elim
      · exact fun _ => by decide
      · exact fun h => (n15 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n16 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
  simpa only [image_insert,image_singleton,image_empty,under_empty] using
    hp.sep (i := 0) (j := 1) hr (by decide) (by decide) (by decide) (by decide)

theorem cut17 (hr : Function.Injective r)
    (n3 : ¬ Dir G r 1 0) (n5 : ¬ Dir G r 1 3) (n6 : ¬ Dir G r 2 0) (n8 : ¬ Dir G r 2 3) (n10 : ¬ Dir G r 3 1) (n11 : ¬ Dir G r 3 2) (n12 : ¬ Fork G r 0 1) (n13 : ¬ Fork G r 0 2) (n16 : ¬ Fork G r 1 3) (n17 : ¬ Fork G r 2 3) :
    DSep (under G {r 0}) {r 0} {r 1} ∅ := by
  have hp : Paint G r {0} ∅ (palette 1 2 2 1) := by
    constructor
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n3 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n5 h).elim
      · exact fun h => (n6 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n8 h).elim
      · exact fun _ => by decide
      · exact fun h => (n10 h).elim
      · exact fun h => (n11 h).elim
      · exact fun _ => by decide
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun h => (n12 h).elim
      · exact fun h => (n13 h).elim
      · exact fun _ => by decide
      · exact fun h => (n12 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n16 h).elim
      · exact fun h => (n13 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n17 h).elim
      · exact fun _ => by decide
      · exact fun h => (n16 (swapFork h)).elim
      · exact fun h => (n17 (swapFork h)).elim
      · exact fun _ => by decide
  simpa only [image_insert,image_singleton,image_empty,under_empty] using
    hp.sep (i := 0) (j := 1) hr (by decide) (by decide) (by decide) (by decide)

theorem cut18 (hr : Function.Injective r)
    (n3 : ¬ Dir G r 1 0) (n6 : ¬ Dir G r 2 0) (n7 : ¬ Dir G r 2 1) (n8 : ¬ Dir G r 2 3) (n9 : ¬ Dir G r 3 0) (n12 : ¬ Fork G r 0 1) (n14 : ¬ Fork G r 0 3) :
    DSep (under G {r 0}) {r 0} {r 1} ∅ := by
  have hp : Paint G r {0} ∅ (palette 1 2 0 2) := by
    constructor
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n3 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n6 h).elim
      · exact fun h => (n7 h).elim
      · exact fun _ => by decide
      · exact fun h => (n8 h).elim
      · exact fun h => (n9 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun h => (n12 h).elim
      · exact fun _ => by decide
      · exact fun h => (n14 h).elim
      · exact fun h => (n12 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n14 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
  simpa only [image_insert,image_singleton,image_empty,under_empty] using
    hp.sep (i := 0) (j := 1) hr (by decide) (by decide) (by decide) (by decide)

theorem cut19 (hr : Function.Injective r)
    (n3 : ¬ Dir G r 1 0) (n6 : ¬ Dir G r 2 0) (n9 : ¬ Dir G r 3 0) (n12 : ¬ Fork G r 0 1) (n13 : ¬ Fork G r 0 2) (n14 : ¬ Fork G r 0 3) :
    DSep (under G {r 0}) {r 0} {r 1} ∅ := by
  have hp : Paint G r {0} ∅ (palette 1 2 2 2) := by
    constructor
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n3 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n6 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n9 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun h => (n12 h).elim
      · exact fun h => (n13 h).elim
      · exact fun h => (n14 h).elim
      · exact fun h => (n12 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n13 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n14 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
  simpa only [image_insert,image_singleton,image_empty,under_empty] using
    hp.sep (i := 0) (j := 1) hr (by decide) (by decide) (by decide) (by decide)

theorem cut20 (hr : Function.Injective r)
    (n3 : ¬ Dir G r 1 0) (n4 : ¬ Dir G r 1 2) (n5 : ¬ Dir G r 1 3) (n7 : ¬ Dir G r 2 1) (n10 : ¬ Dir G r 3 1) (n12 : ¬ Fork G r 0 1) (n15 : ¬ Fork G r 1 2) (n16 : ¬ Fork G r 1 3) :
    DSep G {r 3} {r 1} {r 0} := by
  have hp : Paint G r ∅ {0} (palette 1 2 1 1) := by
    constructor
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n3 h).elim
      · exact fun _ => by decide
      · exact fun h => (n4 h).elim
      · exact fun h => (n5 h).elim
      · exact fun _ => by decide
      · exact fun h => (n7 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n10 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun h => (n12 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n12 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun h => (n15 h).elim
      · exact fun h => (n16 h).elim
      · exact fun _ => by decide
      · exact fun h => (n15 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n16 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
  simpa only [image_insert,image_singleton,image_empty,under_empty] using
    hp.sep (i := 3) (j := 1) hr (by decide) (by decide) (by decide) (by decide)

theorem cut21 (hr : Function.Injective r)
    (n3 : ¬ Dir G r 1 0) (n5 : ¬ Dir G r 1 3) (n6 : ¬ Dir G r 2 0) (n8 : ¬ Dir G r 2 3) (n10 : ¬ Dir G r 3 1) (n11 : ¬ Dir G r 3 2) (n12 : ¬ Fork G r 0 1) (n13 : ¬ Fork G r 0 2) (n16 : ¬ Fork G r 1 3) (n17 : ¬ Fork G r 2 3) :
    DSep G {r 3} {r 1} {r 0} := by
  have hp : Paint G r ∅ {0} (palette 1 2 2 1) := by
    constructor
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n3 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n5 h).elim
      · exact fun h => (n6 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n8 h).elim
      · exact fun _ => by decide
      · exact fun h => (n10 h).elim
      · exact fun h => (n11 h).elim
      · exact fun _ => by decide
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun h => (n12 h).elim
      · exact fun h => (n13 h).elim
      · exact fun _ => by decide
      · exact fun h => (n12 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n16 h).elim
      · exact fun h => (n13 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n17 h).elim
      · exact fun _ => by decide
      · exact fun h => (n16 (swapFork h)).elim
      · exact fun h => (n17 (swapFork h)).elim
      · exact fun _ => by decide
  simpa only [image_insert,image_singleton,image_empty,under_empty] using
    hp.sep (i := 3) (j := 1) hr (by decide) (by decide) (by decide) (by decide)

theorem cut22 (hr : Function.Injective r)
    (n5 : ¬ Dir G r 1 3) (n8 : ¬ Dir G r 2 3) (n9 : ¬ Dir G r 3 0) (n10 : ¬ Dir G r 3 1) (n11 : ¬ Dir G r 3 2) (n14 : ¬ Fork G r 0 3) (n16 : ¬ Fork G r 1 3) (n17 : ¬ Fork G r 2 3) :
    DSep G {r 3} {r 1} {r 0} := by
  have hp : Paint G r ∅ {0} (palette 2 2 2 1) := by
    constructor
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n5 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n8 h).elim
      · exact fun h => (n9 h).elim
      · exact fun h => (n10 h).elim
      · exact fun h => (n11 h).elim
      · exact fun _ => by decide
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n14 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n16 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n17 h).elim
      · exact fun h => (n14 (swapFork h)).elim
      · exact fun h => (n16 (swapFork h)).elim
      · exact fun h => (n17 (swapFork h)).elim
      · exact fun _ => by decide
  simpa only [image_insert,image_singleton,image_empty,under_empty] using
    hp.sep (i := 3) (j := 1) hr (by decide) (by decide) (by decide) (by decide)

theorem cut23 (hr : Function.Injective r)
    (n0 : ¬ Dir G r 0 1) (n1 : ¬ Dir G r 0 2) (n2 : ¬ Dir G r 0 3) :
    ¬ r 0 ∈ ancestors G {r 1} := by
  have hp : Paint G r ∅ ∅ (palette 0 1 1 1) := by
    constructor
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun h => (n0 h).elim
      · exact fun h => (n1 h).elim
      · exact fun h => (n2 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
  simpa only [image_insert,image_singleton,image_empty,under_empty] using
    hp.noAncestor (i := 0) (j := 1) hr (by decide) (by decide)

theorem cut24 (hr : Function.Injective r)
    (n0 : ¬ Dir G r 0 1) (n1 : ¬ Dir G r 0 2) (n10 : ¬ Dir G r 3 1) (n11 : ¬ Dir G r 3 2) :
    ¬ r 0 ∈ ancestors G {r 1} := by
  have hp : Paint G r ∅ ∅ (palette 0 1 1 0) := by
    constructor
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun h => (n0 h).elim
      · exact fun h => (n1 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n10 h).elim
      · exact fun h => (n11 h).elim
      · exact fun _ => by decide
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
  simpa only [image_insert,image_singleton,image_empty,under_empty] using
    hp.noAncestor (i := 0) (j := 1) hr (by decide) (by decide)

theorem cut25 (hr : Function.Injective r)
    (n0 : ¬ Dir G r 0 1) (n2 : ¬ Dir G r 0 3) (n7 : ¬ Dir G r 2 1) (n8 : ¬ Dir G r 2 3) :
    ¬ r 0 ∈ ancestors G {r 1} := by
  have hp : Paint G r ∅ ∅ (palette 0 1 0 1) := by
    constructor
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun h => (n0 h).elim
      · exact fun _ => by decide
      · exact fun h => (n2 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n7 h).elim
      · exact fun _ => by decide
      · exact fun h => (n8 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
  simpa only [image_insert,image_singleton,image_empty,under_empty] using
    hp.noAncestor (i := 0) (j := 1) hr (by decide) (by decide)

theorem cut26 (hr : Function.Injective r)
    (n0 : ¬ Dir G r 0 1) (n7 : ¬ Dir G r 2 1) (n10 : ¬ Dir G r 3 1) :
    ¬ r 0 ∈ ancestors G {r 1} := by
  have hp : Paint G r ∅ ∅ (palette 0 1 0 0) := by
    constructor
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun h => (n0 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n7 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n10 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
  simpa only [image_insert,image_singleton,image_empty,under_empty] using
    hp.noAncestor (i := 0) (j := 1) hr (by decide) (by decide)

theorem cut27 (hr : Function.Injective r)
    (n0 : ¬ Dir G r 0 1) (n1 : ¬ Dir G r 0 2) (n2 : ¬ Dir G r 0 3) (n3 : ¬ Dir G r 1 0) (n6 : ¬ Dir G r 2 0) (n12 : ¬ Fork G r 0 1) (n13 : ¬ Fork G r 0 2) (n14 : ¬ Fork G r 0 3) :
    DSep G {r 0} {r 2} {r 3} := by
  have hp : Paint G r ∅ {3} (palette 1 2 2 2) := by
    constructor
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun h => (n0 h).elim
      · exact fun h => (n1 h).elim
      · exact fun h => (n2 h).elim
      · exact fun h => (n3 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n6 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun h => (n12 h).elim
      · exact fun h => (n13 h).elim
      · exact fun h => (n14 h).elim
      · exact fun h => (n12 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n13 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n14 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
  simpa only [image_insert,image_singleton,image_empty,under_empty] using
    hp.sep (i := 0) (j := 2) hr (by decide) (by decide) (by decide) (by decide)

theorem cut28 (hr : Function.Injective r)
    (n0 : ¬ Dir G r 0 1) (n1 : ¬ Dir G r 0 2) (n3 : ¬ Dir G r 1 0) (n5 : ¬ Dir G r 1 3) (n6 : ¬ Dir G r 2 0) (n8 : ¬ Dir G r 2 3) (n12 : ¬ Fork G r 0 1) (n13 : ¬ Fork G r 0 2) (n16 : ¬ Fork G r 1 3) (n17 : ¬ Fork G r 2 3) :
    DSep G {r 0} {r 2} {r 3} := by
  have hp : Paint G r ∅ {3} (palette 1 2 2 1) := by
    constructor
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun h => (n0 h).elim
      · exact fun h => (n1 h).elim
      · exact fun _ => by decide
      · exact fun h => (n3 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n5 h).elim
      · exact fun h => (n6 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n8 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun h => (n12 h).elim
      · exact fun h => (n13 h).elim
      · exact fun _ => by decide
      · exact fun h => (n12 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n16 h).elim
      · exact fun h => (n13 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n17 h).elim
      · exact fun _ => by decide
      · exact fun h => (n16 (swapFork h)).elim
      · exact fun h => (n17 (swapFork h)).elim
      · exact fun _ => by decide
  simpa only [image_insert,image_singleton,image_empty,under_empty] using
    hp.sep (i := 0) (j := 2) hr (by decide) (by decide) (by decide) (by decide)

theorem cut29 (hr : Function.Injective r)
    (n1 : ¬ Dir G r 0 2) (n3 : ¬ Dir G r 1 0) (n4 : ¬ Dir G r 1 2) (n5 : ¬ Dir G r 1 3) (n6 : ¬ Dir G r 2 0) (n8 : ¬ Dir G r 2 3) (n13 : ¬ Fork G r 0 2) (n17 : ¬ Fork G r 2 3) :
    DSep G {r 0} {r 2} {r 3} := by
  have hp : Paint G r ∅ {3} (palette 1 0 2 1) := by
    constructor
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n1 h).elim
      · exact fun _ => by decide
      · exact fun h => (n3 h).elim
      · exact fun _ => by decide
      · exact fun h => (n4 h).elim
      · exact fun h => (n5 h).elim
      · exact fun h => (n6 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n8 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n13 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n13 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n17 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n17 (swapFork h)).elim
      · exact fun _ => by decide
  simpa only [image_insert,image_singleton,image_empty,under_empty] using
    hp.sep (i := 0) (j := 2) hr (by decide) (by decide) (by decide) (by decide)

theorem cut30 (hr : Function.Injective r)
    (n0 : ¬ Dir G r 0 1) (n1 : ¬ Dir G r 0 2) (n2 : ¬ Dir G r 0 3) (n4 : ¬ Dir G r 1 2) (n7 : ¬ Dir G r 2 1) (n8 : ¬ Dir G r 2 3) (n15 : ¬ Fork G r 1 2) (n17 : ¬ Fork G r 2 3) :
    DSep G {r 1} {r 2} {r 3} := by
  have hp : Paint G r ∅ {3} (palette 0 1 2 1) := by
    constructor
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun h => (n0 h).elim
      · exact fun h => (n1 h).elim
      · exact fun h => (n2 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n4 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n7 h).elim
      · exact fun _ => by decide
      · exact fun h => (n8 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n15 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n15 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun h => (n17 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n17 (swapFork h)).elim
      · exact fun _ => by decide
  simpa only [image_insert,image_singleton,image_empty,under_empty] using
    hp.sep (i := 1) (j := 2) hr (by decide) (by decide) (by decide) (by decide)

theorem cut31 (hr : Function.Injective r)
    (n0 : ¬ Dir G r 0 1) (n2 : ¬ Dir G r 0 3) (n3 : ¬ Dir G r 1 0) (n4 : ¬ Dir G r 1 2) (n7 : ¬ Dir G r 2 1) (n8 : ¬ Dir G r 2 3) (n12 : ¬ Fork G r 0 1) (n14 : ¬ Fork G r 0 3) (n15 : ¬ Fork G r 1 2) (n17 : ¬ Fork G r 2 3) :
    DSep G {r 1} {r 2} {r 3} := by
  have hp : Paint G r ∅ {3} (palette 2 1 2 1) := by
    constructor
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun h => (n0 h).elim
      · exact fun _ => by decide
      · exact fun h => (n2 h).elim
      · exact fun h => (n3 h).elim
      · exact fun _ => by decide
      · exact fun h => (n4 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n7 h).elim
      · exact fun _ => by decide
      · exact fun h => (n8 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun h => (n12 h).elim
      · exact fun _ => by decide
      · exact fun h => (n14 h).elim
      · exact fun h => (n12 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun h => (n15 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n15 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun h => (n17 h).elim
      · exact fun h => (n14 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun h => (n17 (swapFork h)).elim
      · exact fun _ => by decide
  simpa only [image_insert,image_singleton,image_empty,under_empty] using
    hp.sep (i := 1) (j := 2) hr (by decide) (by decide) (by decide) (by decide)

theorem cut32 (hr : Function.Injective r)
    (n0 : ¬ Dir G r 0 1) (n3 : ¬ Dir G r 1 0) (n4 : ¬ Dir G r 1 2) (n5 : ¬ Dir G r 1 3) (n7 : ¬ Dir G r 2 1) (n12 : ¬ Fork G r 0 1) (n15 : ¬ Fork G r 1 2) (n16 : ¬ Fork G r 1 3) :
    DSep G {r 1} {r 2} {r 3} := by
  have hp : Paint G r ∅ {3} (palette 2 1 2 2) := by
    constructor
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun h => (n0 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n3 h).elim
      · exact fun _ => by decide
      · exact fun h => (n4 h).elim
      · exact fun h => (n5 h).elim
      · exact fun _ => by decide
      · exact fun h => (n7 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun h => (n12 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n12 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun h => (n15 h).elim
      · exact fun h => (n16 h).elim
      · exact fun _ => by decide
      · exact fun h => (n15 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n16 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
  simpa only [image_insert,image_singleton,image_empty,under_empty] using
    hp.sep (i := 1) (j := 2) hr (by decide) (by decide) (by decide) (by decide)

theorem cut33 (hr : Function.Injective r)
    (n1 : ¬ Dir G r 0 2) (n4 : ¬ Dir G r 1 2) (n6 : ¬ Dir G r 2 0) (n7 : ¬ Dir G r 2 1) (n8 : ¬ Dir G r 2 3) (n13 : ¬ Fork G r 0 2) (n15 : ¬ Fork G r 1 2) (n17 : ¬ Fork G r 2 3) :
    DSep G {r 1} {r 2} {r 3} := by
  have hp : Paint G r ∅ {3} (palette 1 1 2 1) := by
    constructor
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n1 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n4 h).elim
      · exact fun _ => by decide
      · exact fun h => (n6 h).elim
      · exact fun h => (n7 h).elim
      · exact fun _ => by decide
      · exact fun h => (n8 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
    · apply four <;> apply four
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n13 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n15 h).elim
      · exact fun _ => by decide
      · exact fun h => (n13 (swapFork h)).elim
      · exact fun h => (n15 (swapFork h)).elim
      · exact fun _ => by decide
      · exact fun h => (n17 h).elim
      · exact fun _ => by decide
      · exact fun _ => by decide
      · exact fun h => (n17 (swapFork h)).elim
      · exact fun _ => by decide
  simpa only [image_insert,image_singleton,image_empty,under_empty] using
    hp.sep (i := 1) (j := 2) hr (by decide) (by decide) (by decide) (by decide)

end

/-! Combine cuts to prove the criterion. The last proof splits only on the
existence of particular paths. Each branch uses the obstruction lemmas to
exclude more paths until one of the combinations of cuts applies. -/

section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}


theorem good0 (hr : Function.Injective r)
    (n2 : ¬ Dir G r 0 3) (n3 : ¬ Dir G r 1 0) (n5 : ¬ Dir G r 1 3) (n6 : ¬ Dir G r 2 0) (n7 : ¬ Dir G r 2 1) (n8 : ¬ Dir G r 2 3) (n9 : ¬ Dir G r 3 0) (n10 : ¬ Dir G r 3 1) (n11 : ¬ Dir G r 3 2) (n12 : ¬ Fork G r 0 1) (n14 : ¬ Fork G r 0 3) (n16 : ¬ Fork G r 1 3) (n17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty,insert_empty_eq]
  exact Or.inl ⟨Or.inl (cut2 hr n2 n9 n10 n11 n14 n16 n17),
    Or.inr ⟨cut18 hr n3 n6 n7 n8 n9 n12 n14, cut22 hr n5 n8 n9 n10 n11 n14 n16 n17⟩⟩

theorem good1 (hr : Function.Injective r)
    (n0 : ¬ Dir G r 0 1) (n2 : ¬ Dir G r 0 3) (n3 : ¬ Dir G r 1 0) (n6 : ¬ Dir G r 2 0) (n7 : ¬ Dir G r 2 1) (n8 : ¬ Dir G r 2 3) (n9 : ¬ Dir G r 3 0) (n10 : ¬ Dir G r 3 1) (n11 : ¬ Dir G r 3 2) (n12 : ¬ Fork G r 0 1) (n14 : ¬ Fork G r 0 3) (n16 : ¬ Fork G r 1 3) (n17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty,insert_empty_eq]
  exact Or.inl ⟨Or.inl (cut2 hr n2 n9 n10 n11 n14 n16 n17),
    Or.inl ⟨cut11 hr n3 n6 n7 n8 n12 n14, cut13 hr n0 n2 n7 n8⟩⟩

theorem good2 (hr : Function.Injective r)
    (n2 : ¬ Dir G r 0 3) (n3 : ¬ Dir G r 1 0) (n5 : ¬ Dir G r 1 3) (n6 : ¬ Dir G r 2 0) (n8 : ¬ Dir G r 2 3) (n9 : ¬ Dir G r 3 0) (n10 : ¬ Dir G r 3 1) (n11 : ¬ Dir G r 3 2) (n12 : ¬ Fork G r 0 1) (n13 : ¬ Fork G r 0 2) (n14 : ¬ Fork G r 0 3) (n16 : ¬ Fork G r 1 3) (n17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty,insert_empty_eq]
  exact Or.inl ⟨Or.inl (cut2 hr n2 n9 n10 n11 n14 n16 n17),
    Or.inr ⟨cut19 hr n3 n6 n9 n12 n13 n14, cut22 hr n5 n8 n9 n10 n11 n14 n16 n17⟩⟩

theorem good3 (hr : Function.Injective r)
    (n1 : ¬ Dir G r 0 2) (n2 : ¬ Dir G r 0 3) (n3 : ¬ Dir G r 1 0) (n4 : ¬ Dir G r 1 2) (n5 : ¬ Dir G r 1 3) (n6 : ¬ Dir G r 2 0) (n9 : ¬ Dir G r 3 0) (n10 : ¬ Dir G r 3 1) (n11 : ¬ Dir G r 3 2) (n12 : ¬ Fork G r 0 1) (n13 : ¬ Fork G r 0 2) (n14 : ¬ Fork G r 0 3) (n16 : ¬ Fork G r 1 3) (n17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty,insert_empty_eq]
  exact Or.inl ⟨Or.inl (cut2 hr n2 n9 n10 n11 n14 n16 n17),
    Or.inl ⟨cut12 hr n3 n6 n12 n13 n14, cut14 hr n1 n2 n4 n5⟩⟩

theorem good4 (hr : Function.Injective r)
    (n1 : ¬ Dir G r 0 2) (n2 : ¬ Dir G r 0 3) (n3 : ¬ Dir G r 1 0) (n4 : ¬ Dir G r 1 2) (n5 : ¬ Dir G r 1 3) (n7 : ¬ Dir G r 2 1) (n9 : ¬ Dir G r 3 0) (n10 : ¬ Dir G r 3 1) (n12 : ¬ Fork G r 0 1) (n13 : ¬ Fork G r 0 2) (n14 : ¬ Fork G r 0 3) (n15 : ¬ Fork G r 1 2) (n16 : ¬ Fork G r 1 3) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty,insert_empty_eq]
  exact Or.inl ⟨Or.inl (cut1 hr n1 n2 n9 n10 n13 n14 n15 n16),
    Or.inr ⟨cut16 hr n3 n4 n5 n7 n10 n12 n15 n16, cut20 hr n3 n4 n5 n7 n10 n12 n15 n16⟩⟩

theorem good5 (hr : Function.Injective r)
    (n1 : ¬ Dir G r 0 2) (n2 : ¬ Dir G r 0 3) (n3 : ¬ Dir G r 1 0) (n5 : ¬ Dir G r 1 3) (n6 : ¬ Dir G r 2 0) (n8 : ¬ Dir G r 2 3) (n9 : ¬ Dir G r 3 0) (n10 : ¬ Dir G r 3 1) (n12 : ¬ Fork G r 0 1) (n13 : ¬ Fork G r 0 2) (n14 : ¬ Fork G r 0 3) (n15 : ¬ Fork G r 1 2) (n16 : ¬ Fork G r 1 3) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty,insert_empty_eq]
  exact Or.inl ⟨Or.inl (cut1 hr n1 n2 n9 n10 n13 n14 n15 n16),
    Or.inl ⟨cut12 hr n3 n6 n12 n13 n14, cut15 hr n2 n5 n8⟩⟩

theorem good6 (hr : Function.Injective r)
    (n1 : ¬ Dir G r 0 2) (n2 : ¬ Dir G r 0 3) (n3 : ¬ Dir G r 1 0) (n4 : ¬ Dir G r 1 2) (n5 : ¬ Dir G r 1 3) (n6 : ¬ Dir G r 2 0) (n9 : ¬ Dir G r 3 0) (n10 : ¬ Dir G r 3 1) (n12 : ¬ Fork G r 0 1) (n13 : ¬ Fork G r 0 2) (n14 : ¬ Fork G r 0 3) (n15 : ¬ Fork G r 1 2) (n16 : ¬ Fork G r 1 3) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty,insert_empty_eq]
  exact Or.inl ⟨Or.inl (cut1 hr n1 n2 n9 n10 n13 n14 n15 n16),
    Or.inl ⟨cut12 hr n3 n6 n12 n13 n14, cut14 hr n1 n2 n4 n5⟩⟩

theorem good7 (hr : Function.Injective r)
    (n0 : ¬ Dir G r 0 1) (n2 : ¬ Dir G r 0 3) (n3 : ¬ Dir G r 1 0) (n6 : ¬ Dir G r 2 0) (n7 : ¬ Dir G r 2 1) (n8 : ¬ Dir G r 2 3) (n9 : ¬ Dir G r 3 0) (n11 : ¬ Dir G r 3 2) (n12 : ¬ Fork G r 0 1) (n14 : ¬ Fork G r 0 3) (n15 : ¬ Fork G r 1 2) (n17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty,insert_empty_eq]
  exact Or.inl ⟨Or.inl (cut0 hr n0 n2 n9 n11 n12 n14 n15 n17),
    Or.inl ⟨cut11 hr n3 n6 n7 n8 n12 n14, cut13 hr n0 n2 n7 n8⟩⟩

theorem good8 (hr : Function.Injective r)
    (n0 : ¬ Dir G r 0 1) (n1 : ¬ Dir G r 0 2) (n2 : ¬ Dir G r 0 3) (n3 : ¬ Dir G r 1 0) (n4 : ¬ Dir G r 1 2) (n5 : ¬ Dir G r 1 3) (n7 : ¬ Dir G r 2 1) (n9 : ¬ Dir G r 3 0) (n11 : ¬ Dir G r 3 2) (n12 : ¬ Fork G r 0 1) (n14 : ¬ Fork G r 0 3) (n15 : ¬ Fork G r 1 2) (n16 : ¬ Fork G r 1 3) (n17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty,insert_empty_eq]
  exact Or.inr ⟨cut23 hr n0 n1 n2, cut6 hr n0 n2 n3 n4 n9 n11 n12 n14 n15 n17, Or.inr (cut32 hr n0 n3 n4 n5 n7 n12 n15 n16)⟩

theorem good9 (hr : Function.Injective r)
    (n0 : ¬ Dir G r 0 1) (n2 : ¬ Dir G r 0 3) (n3 : ¬ Dir G r 1 0) (n4 : ¬ Dir G r 1 2) (n7 : ¬ Dir G r 2 1) (n8 : ¬ Dir G r 2 3) (n9 : ¬ Dir G r 3 0) (n11 : ¬ Dir G r 3 2) (n12 : ¬ Fork G r 0 1) (n14 : ¬ Fork G r 0 3) (n15 : ¬ Fork G r 1 2) (n17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty,insert_empty_eq]
  exact Or.inr ⟨cut25 hr n0 n2 n7 n8, cut6 hr n0 n2 n3 n4 n9 n11 n12 n14 n15 n17, Or.inr (cut31 hr n0 n2 n3 n4 n7 n8 n12 n14 n15 n17)⟩

theorem good10 (hr : Function.Injective r)
    (n0 : ¬ Dir G r 0 1) (n2 : ¬ Dir G r 0 3) (n3 : ¬ Dir G r 1 0) (n5 : ¬ Dir G r 1 3) (n6 : ¬ Dir G r 2 0) (n8 : ¬ Dir G r 2 3) (n9 : ¬ Dir G r 3 0) (n11 : ¬ Dir G r 3 2) (n12 : ¬ Fork G r 0 1) (n13 : ¬ Fork G r 0 2) (n14 : ¬ Fork G r 0 3) (n15 : ¬ Fork G r 1 2) (n17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty,insert_empty_eq]
  exact Or.inl ⟨Or.inl (cut0 hr n0 n2 n9 n11 n12 n14 n15 n17),
    Or.inl ⟨cut12 hr n3 n6 n12 n13 n14, cut15 hr n2 n5 n8⟩⟩

theorem good11 (hr : Function.Injective r)
    (n0 : ¬ Dir G r 0 1) (n1 : ¬ Dir G r 0 2) (n2 : ¬ Dir G r 0 3) (n3 : ¬ Dir G r 1 0) (n4 : ¬ Dir G r 1 2) (n5 : ¬ Dir G r 1 3) (n7 : ¬ Dir G r 2 1) (n9 : ¬ Dir G r 3 0) (n12 : ¬ Fork G r 0 1) (n13 : ¬ Fork G r 0 2) (n14 : ¬ Fork G r 0 3) (n15 : ¬ Fork G r 1 2) (n16 : ¬ Fork G r 1 3) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty,insert_empty_eq]
  exact Or.inr ⟨cut23 hr n0 n1 n2, cut3 hr n0 n1 n2 n3 n9 n12 n13 n14, Or.inr (cut32 hr n0 n3 n4 n5 n7 n12 n15 n16)⟩

theorem good12 (hr : Function.Injective r)
    (n0 : ¬ Dir G r 0 1) (n1 : ¬ Dir G r 0 2) (n2 : ¬ Dir G r 0 3) (n3 : ¬ Dir G r 1 0) (n4 : ¬ Dir G r 1 2) (n7 : ¬ Dir G r 2 1) (n8 : ¬ Dir G r 2 3) (n9 : ¬ Dir G r 3 0) (n12 : ¬ Fork G r 0 1) (n13 : ¬ Fork G r 0 2) (n14 : ¬ Fork G r 0 3) (n15 : ¬ Fork G r 1 2) (n17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty,insert_empty_eq]
  exact Or.inr ⟨cut23 hr n0 n1 n2, cut3 hr n0 n1 n2 n3 n9 n12 n13 n14, Or.inr (cut31 hr n0 n2 n3 n4 n7 n8 n12 n14 n15 n17)⟩

theorem good13 (hr : Function.Injective r)
    (n0 : ¬ Dir G r 0 1) (n1 : ¬ Dir G r 0 2) (n2 : ¬ Dir G r 0 3) (n3 : ¬ Dir G r 1 0) (n6 : ¬ Dir G r 2 0) (n9 : ¬ Dir G r 3 0) (n12 : ¬ Fork G r 0 1) (n13 : ¬ Fork G r 0 2) (n14 : ¬ Fork G r 0 3) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty,insert_empty_eq]
  exact Or.inr ⟨cut23 hr n0 n1 n2, cut3 hr n0 n1 n2 n3 n9 n12 n13 n14, Or.inl (cut27 hr n0 n1 n2 n3 n6 n12 n13 n14)⟩

theorem good14 (hr : Function.Injective r)
    (n0 : ¬ Dir G r 0 1) (n2 : ¬ Dir G r 0 3) (n3 : ¬ Dir G r 1 0) (n4 : ¬ Dir G r 1 2) (n5 : ¬ Dir G r 1 3) (n6 : ¬ Dir G r 2 0) (n8 : ¬ Dir G r 2 3) (n10 : ¬ Dir G r 3 1) (n12 : ¬ Fork G r 0 1) (n13 : ¬ Fork G r 0 2) (n15 : ¬ Fork G r 1 2) (n16 : ¬ Fork G r 1 3) (n17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty,insert_empty_eq]
  exact Or.inl ⟨Or.inr ⟨cut7 hr n0 n3 n4 n5 n10 n12 n15 n16, cut9 hr n0 n3 n4 n5 n12 n15 n16⟩,
    Or.inl ⟨cut10 hr n3 n5 n6 n8 n12 n13 n16 n17, cut15 hr n2 n5 n8⟩⟩

theorem good15 (hr : Function.Injective r)
    (n0 : ¬ Dir G r 0 1) (n2 : ¬ Dir G r 0 3) (n3 : ¬ Dir G r 1 0) (n4 : ¬ Dir G r 1 2) (n5 : ¬ Dir G r 1 3) (n6 : ¬ Dir G r 2 0) (n8 : ¬ Dir G r 2 3) (n10 : ¬ Dir G r 3 1) (n12 : ¬ Fork G r 0 1) (n13 : ¬ Fork G r 0 2) (n14 : ¬ Fork G r 0 3) (n15 : ¬ Fork G r 1 2) (n16 : ¬ Fork G r 1 3) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty,insert_empty_eq]
  exact Or.inl ⟨Or.inr ⟨cut7 hr n0 n3 n4 n5 n10 n12 n15 n16, cut9 hr n0 n3 n4 n5 n12 n15 n16⟩,
    Or.inl ⟨cut12 hr n3 n6 n12 n13 n14, cut15 hr n2 n5 n8⟩⟩

theorem good16 (hr : Function.Injective r)
    (n0 : ¬ Dir G r 0 1) (n1 : ¬ Dir G r 0 2) (n2 : ¬ Dir G r 0 3) (n3 : ¬ Dir G r 1 0) (n4 : ¬ Dir G r 1 2) (n5 : ¬ Dir G r 1 3) (n6 : ¬ Dir G r 2 0) (n10 : ¬ Dir G r 3 1) (n12 : ¬ Fork G r 0 1) (n13 : ¬ Fork G r 0 2) (n14 : ¬ Fork G r 0 3) (n15 : ¬ Fork G r 1 2) (n16 : ¬ Fork G r 1 3) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty,insert_empty_eq]
  exact Or.inr ⟨cut23 hr n0 n1 n2, cut7 hr n0 n3 n4 n5 n10 n12 n15 n16, Or.inl (cut27 hr n0 n1 n2 n3 n6 n12 n13 n14)⟩

theorem good17 (hr : Function.Injective r)
    (n0 : ¬ Dir G r 0 1) (n1 : ¬ Dir G r 0 2) (n2 : ¬ Dir G r 0 3) (n3 : ¬ Dir G r 1 0) (n5 : ¬ Dir G r 1 3) (n6 : ¬ Dir G r 2 0) (n10 : ¬ Dir G r 3 1) (n11 : ¬ Dir G r 3 2) (n12 : ¬ Fork G r 0 1) (n13 : ¬ Fork G r 0 2) (n14 : ¬ Fork G r 0 3) (n16 : ¬ Fork G r 1 3) (n17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty,insert_empty_eq]
  exact Or.inr ⟨cut23 hr n0 n1 n2, cut4 hr n0 n1 n3 n5 n10 n11 n12 n13 n16 n17, Or.inl (cut27 hr n0 n1 n2 n3 n6 n12 n13 n14)⟩

theorem good18 (hr : Function.Injective r)
    (n2 : ¬ Dir G r 0 3) (n3 : ¬ Dir G r 1 0) (n4 : ¬ Dir G r 1 2) (n5 : ¬ Dir G r 1 3) (n7 : ¬ Dir G r 2 1) (n9 : ¬ Dir G r 3 0) (n10 : ¬ Dir G r 3 1) (n11 : ¬ Dir G r 3 2) (n12 : ¬ Fork G r 0 1) (n14 : ¬ Fork G r 0 3) (n15 : ¬ Fork G r 1 2) (n16 : ¬ Fork G r 1 3) (n17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty,insert_empty_eq]
  exact Or.inl ⟨Or.inl (cut2 hr n2 n9 n10 n11 n14 n16 n17),
    Or.inr ⟨cut16 hr n3 n4 n5 n7 n10 n12 n15 n16, cut20 hr n3 n4 n5 n7 n10 n12 n15 n16⟩⟩

theorem good19 (hr : Function.Injective r)
    (n0 : ¬ Dir G r 0 1) (n3 : ¬ Dir G r 1 0) (n4 : ¬ Dir G r 1 2) (n5 : ¬ Dir G r 1 3) (n7 : ¬ Dir G r 2 1) (n10 : ¬ Dir G r 3 1) (n12 : ¬ Fork G r 0 1) (n15 : ¬ Fork G r 1 2) (n16 : ¬ Fork G r 1 3) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty,insert_empty_eq]
  exact Or.inr ⟨cut26 hr n0 n7 n10, cut7 hr n0 n3 n4 n5 n10 n12 n15 n16, Or.inr (cut32 hr n0 n3 n4 n5 n7 n12 n15 n16)⟩

theorem good20 (hr : Function.Injective r)
    (n0 : ¬ Dir G r 0 1) (n3 : ¬ Dir G r 1 0) (n4 : ¬ Dir G r 1 2) (n5 : ¬ Dir G r 1 3) (n6 : ¬ Dir G r 2 0) (n8 : ¬ Dir G r 2 3) (n10 : ¬ Dir G r 3 1) (n11 : ¬ Dir G r 3 2) (n12 : ¬ Fork G r 0 1) (n13 : ¬ Fork G r 0 2) (n15 : ¬ Fork G r 1 2) (n16 : ¬ Fork G r 1 3) (n17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty,insert_empty_eq]
  exact Or.inl ⟨Or.inr ⟨cut7 hr n0 n3 n4 n5 n10 n12 n15 n16, cut9 hr n0 n3 n4 n5 n12 n15 n16⟩,
    Or.inr ⟨cut17 hr n3 n5 n6 n8 n10 n11 n12 n13 n16 n17, cut21 hr n3 n5 n6 n8 n10 n11 n12 n13 n16 n17⟩⟩

theorem good21 (hr : Function.Injective r)
    (n0 : ¬ Dir G r 0 1) (n1 : ¬ Dir G r 0 2) (n3 : ¬ Dir G r 1 0) (n5 : ¬ Dir G r 1 3) (n6 : ¬ Dir G r 2 0) (n8 : ¬ Dir G r 2 3) (n10 : ¬ Dir G r 3 1) (n11 : ¬ Dir G r 3 2) (n12 : ¬ Fork G r 0 1) (n13 : ¬ Fork G r 0 2) (n16 : ¬ Fork G r 1 3) (n17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty,insert_empty_eq]
  exact Or.inr ⟨cut24 hr n0 n1 n10 n11, cut4 hr n0 n1 n3 n5 n10 n11 n12 n13 n16 n17, Or.inl (cut28 hr n0 n1 n3 n5 n6 n8 n12 n13 n16 n17)⟩

theorem good22 (hr : Function.Injective r)
    (n0 : ¬ Dir G r 0 1) (n1 : ¬ Dir G r 0 2) (n3 : ¬ Dir G r 1 0) (n4 : ¬ Dir G r 1 2) (n6 : ¬ Dir G r 2 0) (n7 : ¬ Dir G r 2 1) (n8 : ¬ Dir G r 2 3) (n9 : ¬ Dir G r 3 0) (n10 : ¬ Dir G r 3 1) (n11 : ¬ Dir G r 3 2) (n12 : ¬ Fork G r 0 1) (n13 : ¬ Fork G r 0 2) (n15 : ¬ Fork G r 1 2) (n17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty,insert_empty_eq]
  exact Or.inr ⟨cut24 hr n0 n1 n10 n11, cut5 hr n0 n1 n3 n9 n10 n11 n12 n13, Or.inr (cut33 hr n1 n4 n6 n7 n8 n13 n15 n17)⟩

theorem good23 (hr : Function.Injective r)
    (n0 : ¬ Dir G r 0 1) (n1 : ¬ Dir G r 0 2) (n3 : ¬ Dir G r 1 0) (n4 : ¬ Dir G r 1 2) (n5 : ¬ Dir G r 1 3) (n6 : ¬ Dir G r 2 0) (n8 : ¬ Dir G r 2 3) (n9 : ¬ Dir G r 3 0) (n10 : ¬ Dir G r 3 1) (n11 : ¬ Dir G r 3 2) (n12 : ¬ Fork G r 0 1) (n13 : ¬ Fork G r 0 2) (n17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty,insert_empty_eq]
  exact Or.inr ⟨cut24 hr n0 n1 n10 n11, cut5 hr n0 n1 n3 n9 n10 n11 n12 n13, Or.inl (cut29 hr n1 n3 n4 n5 n6 n8 n13 n17)⟩

theorem good24 (hr : Function.Injective r)
    (n0 : ¬ Dir G r 0 1) (n1 : ¬ Dir G r 0 2) (n2 : ¬ Dir G r 0 3) (n3 : ¬ Dir G r 1 0) (n4 : ¬ Dir G r 1 2) (n7 : ¬ Dir G r 2 1) (n8 : ¬ Dir G r 2 3) (n9 : ¬ Dir G r 3 0) (n10 : ¬ Dir G r 3 1) (n11 : ¬ Dir G r 3 2) (n12 : ¬ Fork G r 0 1) (n15 : ¬ Fork G r 1 2) (n17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty,insert_empty_eq]
  exact Or.inr ⟨cut23 hr n0 n1 n2, cut8 hr n0 n3 n4 n9 n10 n11 n12 n15, Or.inr (cut30 hr n0 n1 n2 n4 n7 n8 n15 n17)⟩

theorem necessary : Formula.Necessary F C := by
  intro n G hG r hr hv
  have n3 : ¬ Dir G r 1 0 := fun h3 => bad0 hG hr hv h3
  have n12 : ¬ Fork G r 0 1 := fun h12 => bad1 hG hr hv h12
  refine Classical.byCases (p := Dir G r 0 3) (fun h2 => ?_) (fun n2 => ?_)
  · have n0 : ¬ Dir G r 0 1 := fun h0 => bad2 hG hr hv h0 h2
    have n10 : ¬ Dir G r 3 1 := fun h10 => bad8 hG hr hv h2 h10
    refine Classical.byCases (p := Dir G r 1 3) (fun h5 => ?_) (fun n5 => ?_)
    · have n9 : ¬ Dir G r 3 0 := fun h9 => bad10 hG hr hv h5 h9
      have n1 : ¬ Dir G r 0 2 := fun h1 => bad25 hG hr hv h1 h2 h5
      have n4 : ¬ Dir G r 1 2 := fun h4 => bad53 hG hr hv h2 h4 h5
      have n6 : ¬ Dir G r 2 0 := fun h6 => bad59 hG hr hv h2 h5 h6
      have n7 : ¬ Dir G r 2 1 := fun h7 => bad60 hG hr hv h2 h5 h7
      have n8 : ¬ Dir G r 2 3 := fun h8 => bad61 hG hr hv h2 h5 h8
      have n11 : ¬ Dir G r 3 2 := fun h11 => bad62 hG hr hv h2 h5 h11
      have n13 : ¬ Fork G r 0 2 := fun h13 => bad63 hG hr hv h2 h5 h13
      have n15 : ¬ Fork G r 1 2 := fun h15 => bad64 hG hr hv h2 h5 h15
      have n17 : ¬ Fork G r 2 3 := fun h17 => bad65 hG hr hv h2 h5 h17
      exact good22 hr n0 n1 n3 n4 n6 n7 n8 n9 n10 n11 n12 n13 n15 n17
    refine Classical.byCases (p := Dir G r 1 2) (fun h4 => ?_) (fun n4 => ?_)
    · have n6 : ¬ Dir G r 2 0 := fun h6 => bad9 hG hr hv h4 h6
      have n1 : ¬ Dir G r 0 2 := fun h1 => bad24 hG hr hv h1 h2 h4
      have n8 : ¬ Dir G r 2 3 := fun h8 => bad54 hG hr hv h2 h4 h8
      have n11 : ¬ Dir G r 3 2 := fun h11 => bad55 hG hr hv h2 h4 h11
      have n13 : ¬ Fork G r 0 2 := fun h13 => bad56 hG hr hv h2 h4 h13
      have n16 : ¬ Fork G r 1 3 := fun h16 => bad57 hG hr hv h2 h4 h16
      have n17 : ¬ Fork G r 2 3 := fun h17 => bad58 hG hr hv h2 h4 h17
      exact good21 hr n0 n1 n3 n5 n6 n8 n10 n11 n12 n13 n16 n17
    refine Classical.byCases (p := Fork G r 1 3) (fun h16 => ?_) (fun n16 => ?_)
    · have n9 : ¬ Dir G r 3 0 := fun h9 => bad15 hG hr hv h9 h16
      have n1 : ¬ Dir G r 0 2 := fun h1 => bad27 hG hr hv h1 h2 h16
      have n6 : ¬ Dir G r 2 0 := fun h6 => bad66 hG hr hv h2 h6 h16
      have n8 : ¬ Dir G r 2 3 := fun h8 => bad71 hG hr hv h2 h8 h16
      have n11 : ¬ Dir G r 3 2 := fun h11 => bad73 hG hr hv h2 h11 h16
      have n13 : ¬ Fork G r 0 2 := fun h13 => bad75 hG hr hv h2 h13 h16
      have n17 : ¬ Fork G r 2 3 := fun h17 => bad77 hG hr hv h2 h16 h17
      exact good23 hr n0 n1 n3 n4 n5 n6 n8 n9 n10 n11 n12 n13 n17
    refine Classical.byCases (p := Fork G r 1 2) (fun h15 => ?_) (fun n15 => ?_)
    · have n6 : ¬ Dir G r 2 0 := fun h6 => bad12 hG hr hv h6 h15
      have n1 : ¬ Dir G r 0 2 := fun h1 => bad26 hG hr hv h1 h2 h15
      have n8 : ¬ Dir G r 2 3 := fun h8 => bad70 hG hr hv h2 h8 h15
      have n11 : ¬ Dir G r 3 2 := fun h11 => bad72 hG hr hv h2 h11 h15
      have n13 : ¬ Fork G r 0 2 := fun h13 => bad74 hG hr hv h2 h13 h15
      have n17 : ¬ Fork G r 2 3 := fun h17 => bad76 hG hr hv h2 h15 h17
      exact good21 hr n0 n1 n3 n5 n6 n8 n10 n11 n12 n13 n16 n17
    refine Classical.byCases (p := Dir G r 2 1) (fun h7 => ?_) (fun n7 => ?_)
    · have n6 : ¬ Dir G r 2 0 := fun h6 => bad11 hG hr hv h6 h7
      have n13 : ¬ Fork G r 0 2 := fun h13 => bad13 hG hr hv h7 h13
      have n8 : ¬ Dir G r 2 3 := fun h8 => bad67 hG hr hv h2 h7 h8
      have n11 : ¬ Dir G r 3 2 := fun h11 => bad68 hG hr hv h2 h7 h11
      have n17 : ¬ Fork G r 2 3 := fun h17 => bad69 hG hr hv h2 h7 h17
      exact good20 hr n0 n3 n4 n5 n6 n8 n10 n11 n12 n13 n15 n16 n17
    exact good19 hr n0 n3 n4 n5 n7 n10 n12 n15 n16
  refine Classical.byCases (p := Fork G r 0 3) (fun h14 => ?_) (fun n14 => ?_)
  · have n0 : ¬ Dir G r 0 1 := fun h0 => bad6 hG hr hv h0 h14
    have n10 : ¬ Dir G r 3 1 := fun h10 => bad16 hG hr hv h10 h14
    refine Classical.byCases (p := Dir G r 1 2) (fun h4 => ?_) (fun n4 => ?_)
    · have n6 : ¬ Dir G r 2 0 := fun h6 => bad9 hG hr hv h4 h6
      have n1 : ¬ Dir G r 0 2 := fun h1 => bad31 hG hr hv h1 h4 h14
      have n5 : ¬ Dir G r 1 3 := fun h5 => bad78 hG hr hv h4 h5 h14
      have n8 : ¬ Dir G r 2 3 := fun h8 => bad80 hG hr hv h4 h8 h14
      have n11 : ¬ Dir G r 3 2 := fun h11 => bad85 hG hr hv h4 h11 h14
      have n13 : ¬ Fork G r 0 2 := fun h13 => bad86 hG hr hv h4 h13 h14
      have n16 : ¬ Fork G r 1 3 := fun h16 => bad88 hG hr hv h4 h14 h16
      have n17 : ¬ Fork G r 2 3 := fun h17 => bad89 hG hr hv h4 h14 h17
      exact good21 hr n0 n1 n3 n5 n6 n8 n10 n11 n12 n13 n16 n17
    refine Classical.byCases (p := Fork G r 1 2) (fun h15 => ?_) (fun n15 => ?_)
    · have n6 : ¬ Dir G r 2 0 := fun h6 => bad12 hG hr hv h6 h15
      have n1 : ¬ Dir G r 0 2 := fun h1 => bad48 hG hr hv h1 h14 h15
      have n5 : ¬ Dir G r 1 3 := fun h5 => bad98 hG hr hv h5 h14 h15
      have n8 : ¬ Dir G r 2 3 := fun h8 => bad106 hG hr hv h8 h14 h15
      have n11 : ¬ Dir G r 3 2 := fun h11 => bad116 hG hr hv h11 h14 h15
      have n13 : ¬ Fork G r 0 2 := fun h13 => bad118 hG hr hv h13 h14 h15
      have n17 : ¬ Fork G r 2 3 := fun h17 => bad122 hG hr hv h14 h15 h17
      refine Classical.byCases (p := Fork G r 1 3) (fun h16 => ?_) (fun n16 => ?_)
      · have n9 : ¬ Dir G r 3 0 := fun h9 => bad15 hG hr hv h9 h16
        exact good23 hr n0 n1 n3 n4 n5 n6 n8 n9 n10 n11 n12 n13 n17
      exact good21 hr n0 n1 n3 n5 n6 n8 n10 n11 n12 n13 n16 n17
    refine Classical.byCases (p := Dir G r 1 3) (fun h5 => ?_) (fun n5 => ?_)
    · have n9 : ¬ Dir G r 3 0 := fun h9 => bad10 hG hr hv h5 h9
      have n1 : ¬ Dir G r 0 2 := fun h1 => bad36 hG hr hv h1 h5 h14
      have n7 : ¬ Dir G r 2 1 := fun h7 => bad92 hG hr hv h5 h7 h14
      have n8 : ¬ Dir G r 2 3 := fun h8 => bad94 hG hr hv h5 h8 h14
      have n11 : ¬ Dir G r 3 2 := fun h11 => bad96 hG hr hv h5 h11 h14
      have n17 : ¬ Fork G r 2 3 := fun h17 => bad99 hG hr hv h5 h14 h17
      exact good24 hr n0 n1 n2 n3 n4 n7 n8 n9 n10 n11 n12 n15 n17
    refine Classical.byCases (p := Fork G r 1 3) (fun h16 => ?_) (fun n16 => ?_)
    · have n9 : ¬ Dir G r 3 0 := fun h9 => bad15 hG hr hv h9 h16
      have n1 : ¬ Dir G r 0 2 := fun h1 => bad49 hG hr hv h1 h14 h16
      have n8 : ¬ Dir G r 2 3 := fun h8 => bad107 hG hr hv h8 h14 h16
      have n11 : ¬ Dir G r 3 2 := fun h11 => bad117 hG hr hv h11 h14 h16
      have n17 : ¬ Fork G r 2 3 := fun h17 => bad123 hG hr hv h14 h16 h17
      refine Classical.byCases (p := Dir G r 2 1) (fun h7 => ?_) (fun n7 => ?_)
      · have n6 : ¬ Dir G r 2 0 := fun h6 => bad11 hG hr hv h6 h7
        have n13 : ¬ Fork G r 0 2 := fun h13 => bad13 hG hr hv h7 h13
        exact good23 hr n0 n1 n3 n4 n5 n6 n8 n9 n10 n11 n12 n13 n17
      exact good24 hr n0 n1 n2 n3 n4 n7 n8 n9 n10 n11 n12 n15 n17
    refine Classical.byCases (p := Dir G r 2 1) (fun h7 => ?_) (fun n7 => ?_)
    · have n6 : ¬ Dir G r 2 0 := fun h6 => bad11 hG hr hv h6 h7
      have n13 : ¬ Fork G r 0 2 := fun h13 => bad13 hG hr hv h7 h13
      have n8 : ¬ Dir G r 2 3 := fun h8 => bad102 hG hr hv h7 h8 h14
      have n17 : ¬ Fork G r 2 3 := fun h17 => bad103 hG hr hv h7 h14 h17
      exact good14 hr n0 n2 n3 n4 n5 n6 n8 n10 n12 n13 n15 n16 n17
    exact good19 hr n0 n3 n4 n5 n7 n10 n12 n15 n16
  refine Classical.byCases (p := Fork G r 0 2) (fun h13 => ?_) (fun n13 => ?_)
  · have n7 : ¬ Dir G r 2 1 := fun h7 => bad13 hG hr hv h7 h13
    refine Classical.byCases (p := Fork G r 1 2) (fun h15 => ?_) (fun n15 => ?_)
    · have n6 : ¬ Dir G r 2 0 := fun h6 => bad12 hG hr hv h6 h15
      have n8 : ¬ Dir G r 2 3 := fun h8 => bad104 hG hr hv h8 h13 h15
      have n9 : ¬ Dir G r 3 0 := fun h9 => bad109 hG hr hv h9 h13 h15
      have n10 : ¬ Dir G r 3 1 := fun h10 => bad112 hG hr hv h10 h13 h15
      have n11 : ¬ Dir G r 3 2 := fun h11 => bad114 hG hr hv h11 h13 h15
      have n16 : ¬ Fork G r 1 3 := fun h16 => bad119 hG hr hv h13 h15 h16
      have n17 : ¬ Fork G r 2 3 := fun h17 => bad120 hG hr hv h13 h15 h17
      refine Classical.byCases (p := Dir G r 0 1) (fun h0 => ?_) (fun n0 => ?_)
      · have n5 : ¬ Dir G r 1 3 := fun h5 => bad3 hG hr hv h0 h5
        exact good0 hr n2 n3 n5 n6 n7 n8 n9 n10 n11 n12 n14 n16 n17
      exact good1 hr n0 n2 n3 n6 n7 n8 n9 n10 n11 n12 n14 n16 n17
    refine Classical.byCases (p := Fork G r 2 3) (fun h17 => ?_) (fun n17 => ?_)
    · have n0 : ¬ Dir G r 0 1 := fun h0 => bad22 hG hr hv h0 h13 h17
      have n4 : ¬ Dir G r 1 2 := fun h4 => bad87 hG hr hv h4 h13 h17
      have n5 : ¬ Dir G r 1 3 := fun h5 => bad97 hG hr hv h5 h13 h17
      have n10 : ¬ Dir G r 3 1 := fun h10 => bad113 hG hr hv h10 h13 h17
      have n16 : ¬ Fork G r 1 3 := fun h16 => bad121 hG hr hv h13 h16 h17
      exact good19 hr n0 n3 n4 n5 n7 n10 n12 n15 n16
    refine Classical.byCases (p := Dir G r 3 2) (fun h11 => ?_) (fun n11 => ?_)
    · have n0 : ¬ Dir G r 0 1 := fun h0 => bad20 hG hr hv h0 h11 h13
      have n4 : ¬ Dir G r 1 2 := fun h4 => bad84 hG hr hv h4 h11 h13
      have n5 : ¬ Dir G r 1 3 := fun h5 => bad95 hG hr hv h5 h11 h13
      have n10 : ¬ Dir G r 3 1 := fun h10 => bad111 hG hr hv h10 h11 h13
      have n16 : ¬ Fork G r 1 3 := fun h16 => bad115 hG hr hv h11 h13 h16
      exact good19 hr n0 n3 n4 n5 n7 n10 n12 n15 n16
    refine Classical.byCases (p := Dir G r 3 0) (fun h9 => ?_) (fun n9 => ?_)
    · have n0 : ¬ Dir G r 0 1 := fun h0 => bad4 hG hr hv h0 h9
      have n5 : ¬ Dir G r 1 3 := fun h5 => bad10 hG hr hv h5 h9
      have n10 : ¬ Dir G r 3 1 := fun h10 => bad14 hG hr hv h9 h10
      have n16 : ¬ Fork G r 1 3 := fun h16 => bad15 hG hr hv h9 h16
      have n4 : ¬ Dir G r 1 2 := fun h4 => bad82 hG hr hv h4 h9 h13
      exact good19 hr n0 n3 n4 n5 n7 n10 n12 n15 n16
    refine Classical.byCases (p := Dir G r 2 3) (fun h8 => ?_) (fun n8 => ?_)
    · have n4 : ¬ Dir G r 1 2 := fun h4 => bad79 hG hr hv h4 h8 h13
      have n5 : ¬ Dir G r 1 3 := fun h5 => bad93 hG hr hv h5 h8 h13
      have n16 : ¬ Fork G r 1 3 := fun h16 => bad105 hG hr hv h8 h13 h16
      refine Classical.byCases (p := Dir G r 3 1) (fun h10 => ?_) (fun n10 => ?_)
      · have n0 : ¬ Dir G r 0 1 := fun h0 => bad5 hG hr hv h0 h10
        have n1 : ¬ Dir G r 0 2 := fun h1 => bad39 hG hr hv h1 h8 h10
        exact good8 hr n0 n1 n2 n3 n4 n5 n7 n9 n11 n12 n14 n15 n16 n17
      exact good18 hr n2 n3 n4 n5 n7 n9 n10 n11 n12 n14 n15 n16 n17
    refine Classical.byCases (p := Dir G r 0 1) (fun h0 => ?_) (fun n0 => ?_)
    · have n5 : ¬ Dir G r 1 3 := fun h5 => bad3 hG hr hv h0 h5
      have n10 : ¬ Dir G r 3 1 := fun h10 => bad5 hG hr hv h0 h10
      have n16 : ¬ Fork G r 1 3 := fun h16 => bad7 hG hr hv h0 h16
      refine Classical.byCases (p := Dir G r 1 2) (fun h4 => ?_) (fun n4 => ?_)
      · have n6 : ¬ Dir G r 2 0 := fun h6 => bad9 hG hr hv h4 h6
        exact good0 hr n2 n3 n5 n6 n7 n8 n9 n10 n11 n12 n14 n16 n17
      exact good18 hr n2 n3 n4 n5 n7 n9 n10 n11 n12 n14 n15 n16 n17
    refine Classical.byCases (p := Dir G r 1 2) (fun h4 => ?_) (fun n4 => ?_)
    · have n6 : ¬ Dir G r 2 0 := fun h6 => bad9 hG hr hv h4 h6
      exact good7 hr n0 n2 n3 n6 n7 n8 n9 n11 n12 n14 n15 n17
    exact good9 hr n0 n2 n3 n4 n7 n8 n9 n11 n12 n14 n15 n17
  refine Classical.byCases (p := Dir G r 0 2) (fun h1 => ?_) (fun n1 => ?_)
  · refine Classical.byCases (p := Fork G r 1 2) (fun h15 => ?_) (fun n15 => ?_)
    · have n6 : ¬ Dir G r 2 0 := fun h6 => bad12 hG hr hv h6 h15
      have n8 : ¬ Dir G r 2 3 := fun h8 => bad40 hG hr hv h1 h8 h15
      have n9 : ¬ Dir G r 3 0 := fun h9 => bad42 hG hr hv h1 h9 h15
      have n10 : ¬ Dir G r 3 1 := fun h10 => bad44 hG hr hv h1 h10 h15
      have n11 : ¬ Dir G r 3 2 := fun h11 => bad46 hG hr hv h1 h11 h15
      have n16 : ¬ Fork G r 1 3 := fun h16 => bad50 hG hr hv h1 h15 h16
      have n17 : ¬ Fork G r 2 3 := fun h17 => bad51 hG hr hv h1 h15 h17
      refine Classical.byCases (p := Dir G r 1 3) (fun h5 => ?_) (fun n5 => ?_)
      · have n0 : ¬ Dir G r 0 1 := fun h0 => bad3 hG hr hv h0 h5
        have n7 : ¬ Dir G r 2 1 := fun h7 => bad33 hG hr hv h1 h5 h7
        exact good1 hr n0 n2 n3 n6 n7 n8 n9 n10 n11 n12 n14 n16 n17
      exact good2 hr n2 n3 n5 n6 n8 n9 n10 n11 n12 n13 n14 n16 n17
    refine Classical.byCases (p := Dir G r 1 3) (fun h5 => ?_) (fun n5 => ?_)
    · have n0 : ¬ Dir G r 0 1 := fun h0 => bad3 hG hr hv h0 h5
      have n9 : ¬ Dir G r 3 0 := fun h9 => bad10 hG hr hv h5 h9
      have n7 : ¬ Dir G r 2 1 := fun h7 => bad33 hG hr hv h1 h5 h7
      have n8 : ¬ Dir G r 2 3 := fun h8 => bad34 hG hr hv h1 h5 h8
      have n11 : ¬ Dir G r 3 2 := fun h11 => bad35 hG hr hv h1 h5 h11
      have n17 : ¬ Fork G r 2 3 := fun h17 => bad37 hG hr hv h1 h5 h17
      refine Classical.byCases (p := Dir G r 2 0) (fun h6 => ?_) (fun n6 => ?_)
      · have n4 : ¬ Dir G r 1 2 := fun h4 => bad9 hG hr hv h4 h6
        exact good9 hr n0 n2 n3 n4 n7 n8 n9 n11 n12 n14 n15 n17
      exact good7 hr n0 n2 n3 n6 n7 n8 n9 n11 n12 n14 n15 n17
    refine Classical.byCases (p := Fork G r 1 3) (fun h16 => ?_) (fun n16 => ?_)
    · have n0 : ¬ Dir G r 0 1 := fun h0 => bad7 hG hr hv h0 h16
      have n9 : ¬ Dir G r 3 0 := fun h9 => bad15 hG hr hv h9 h16
      have n8 : ¬ Dir G r 2 3 := fun h8 => bad41 hG hr hv h1 h8 h16
      have n11 : ¬ Dir G r 3 2 := fun h11 => bad47 hG hr hv h1 h11 h16
      have n17 : ¬ Fork G r 2 3 := fun h17 => bad52 hG hr hv h1 h16 h17
      refine Classical.byCases (p := Dir G r 2 0) (fun h6 => ?_) (fun n6 => ?_)
      · have n4 : ¬ Dir G r 1 2 := fun h4 => bad9 hG hr hv h4 h6
        have n7 : ¬ Dir G r 2 1 := fun h7 => bad11 hG hr hv h6 h7
        exact good9 hr n0 n2 n3 n4 n7 n8 n9 n11 n12 n14 n15 n17
      exact good10 hr n0 n2 n3 n5 n6 n8 n9 n11 n12 n13 n14 n15 n17
    refine Classical.byCases (p := Dir G r 1 2) (fun h4 => ?_) (fun n4 => ?_)
    · have n6 : ¬ Dir G r 2 0 := fun h6 => bad9 hG hr hv h4 h6
      have n8 : ¬ Dir G r 2 3 := fun h8 => bad28 hG hr hv h1 h4 h8
      have n9 : ¬ Dir G r 3 0 := fun h9 => bad29 hG hr hv h1 h4 h9
      have n11 : ¬ Dir G r 3 2 := fun h11 => bad30 hG hr hv h1 h4 h11
      have n17 : ¬ Fork G r 2 3 := fun h17 => bad32 hG hr hv h1 h4 h17
      refine Classical.byCases (p := Dir G r 0 1) (fun h0 => ?_) (fun n0 => ?_)
      · have n10 : ¬ Dir G r 3 1 := fun h10 => bad5 hG hr hv h0 h10
        exact good2 hr n2 n3 n5 n6 n8 n9 n10 n11 n12 n13 n14 n16 n17
      exact good10 hr n0 n2 n3 n5 n6 n8 n9 n11 n12 n13 n14 n15 n17
    refine Classical.byCases (p := Dir G r 3 1) (fun h10 => ?_) (fun n10 => ?_)
    · have n0 : ¬ Dir G r 0 1 := fun h0 => bad5 hG hr hv h0 h10
      have n9 : ¬ Dir G r 3 0 := fun h9 => bad14 hG hr hv h9 h10
      have n8 : ¬ Dir G r 2 3 := fun h8 => bad39 hG hr hv h1 h8 h10
      have n11 : ¬ Dir G r 3 2 := fun h11 => bad43 hG hr hv h1 h10 h11
      have n17 : ¬ Fork G r 2 3 := fun h17 => bad45 hG hr hv h1 h10 h17
      refine Classical.byCases (p := Dir G r 2 0) (fun h6 => ?_) (fun n6 => ?_)
      · have n7 : ¬ Dir G r 2 1 := fun h7 => bad11 hG hr hv h6 h7
        exact good9 hr n0 n2 n3 n4 n7 n8 n9 n11 n12 n14 n15 n17
      exact good10 hr n0 n2 n3 n5 n6 n8 n9 n11 n12 n13 n14 n15 n17
    refine Classical.byCases (p := Dir G r 0 1) (fun h0 => ?_) (fun n0 => ?_)
    · have n9 : ¬ Dir G r 3 0 := fun h9 => bad4 hG hr hv h0 h9
      have n11 : ¬ Dir G r 3 2 := fun h11 => bad17 hG hr hv h0 h1 h11
      have n17 : ¬ Fork G r 2 3 := fun h17 => bad18 hG hr hv h0 h1 h17
      refine Classical.byCases (p := Dir G r 2 1) (fun h7 => ?_) (fun n7 => ?_)
      · have n6 : ¬ Dir G r 2 0 := fun h6 => bad11 hG hr hv h6 h7
        have n8 : ¬ Dir G r 2 3 := fun h8 => bad38 hG hr hv h1 h7 h8
        exact good2 hr n2 n3 n5 n6 n8 n9 n10 n11 n12 n13 n14 n16 n17
      exact good18 hr n2 n3 n4 n5 n7 n9 n10 n11 n12 n14 n15 n16 n17
    refine Classical.byCases (p := Dir G r 2 1) (fun h7 => ?_) (fun n7 => ?_)
    · have n6 : ¬ Dir G r 2 0 := fun h6 => bad11 hG hr hv h6 h7
      have n8 : ¬ Dir G r 2 3 := fun h8 => bad38 hG hr hv h1 h7 h8
      exact good15 hr n0 n2 n3 n4 n5 n6 n8 n10 n12 n13 n14 n15 n16
    exact good19 hr n0 n3 n4 n5 n7 n10 n12 n15 n16
  refine Classical.byCases (p := Dir G r 3 0) (fun h9 => ?_) (fun n9 => ?_)
  · have n0 : ¬ Dir G r 0 1 := fun h0 => bad4 hG hr hv h0 h9
    have n5 : ¬ Dir G r 1 3 := fun h5 => bad10 hG hr hv h5 h9
    have n10 : ¬ Dir G r 3 1 := fun h10 => bad14 hG hr hv h9 h10
    have n16 : ¬ Fork G r 1 3 := fun h16 => bad15 hG hr hv h9 h16
    refine Classical.byCases (p := Dir G r 2 0) (fun h6 => ?_) (fun n6 => ?_)
    · have n4 : ¬ Dir G r 1 2 := fun h4 => bad9 hG hr hv h4 h6
      have n7 : ¬ Dir G r 2 1 := fun h7 => bad11 hG hr hv h6 h7
      have n15 : ¬ Fork G r 1 2 := fun h15 => bad12 hG hr hv h6 h15
      exact good19 hr n0 n3 n4 n5 n7 n10 n12 n15 n16
    refine Classical.byCases (p := Dir G r 1 2) (fun h4 => ?_) (fun n4 => ?_)
    · have n11 : ¬ Dir G r 3 2 := fun h11 => bad81 hG hr hv h4 h9 h11
      have n17 : ¬ Fork G r 2 3 := fun h17 => bad83 hG hr hv h4 h9 h17
      exact good17 hr n0 n1 n2 n3 n5 n6 n10 n11 n12 n13 n14 n16 n17
    refine Classical.byCases (p := Fork G r 1 2) (fun h15 => ?_) (fun n15 => ?_)
    · have n11 : ¬ Dir G r 3 2 := fun h11 => bad108 hG hr hv h9 h11 h15
      have n17 : ¬ Fork G r 2 3 := fun h17 => bad110 hG hr hv h9 h15 h17
      exact good17 hr n0 n1 n2 n3 n5 n6 n10 n11 n12 n13 n14 n16 n17
    exact good16 hr n0 n1 n2 n3 n4 n5 n6 n10 n12 n13 n14 n15 n16
  refine Classical.byCases (p := Dir G r 2 0) (fun h6 => ?_) (fun n6 => ?_)
  · have n4 : ¬ Dir G r 1 2 := fun h4 => bad9 hG hr hv h4 h6
    have n7 : ¬ Dir G r 2 1 := fun h7 => bad11 hG hr hv h6 h7
    have n15 : ¬ Fork G r 1 2 := fun h15 => bad12 hG hr hv h6 h15
    refine Classical.byCases (p := Dir G r 0 1) (fun h0 => ?_) (fun n0 => ?_)
    · have n5 : ¬ Dir G r 1 3 := fun h5 => bad3 hG hr hv h0 h5
      have n10 : ¬ Dir G r 3 1 := fun h10 => bad5 hG hr hv h0 h10
      have n16 : ¬ Fork G r 1 3 := fun h16 => bad7 hG hr hv h0 h16
      exact good4 hr n1 n2 n3 n4 n5 n7 n9 n10 n12 n13 n14 n15 n16
    refine Classical.byCases (p := Dir G r 1 3) (fun h5 => ?_) (fun n5 => ?_)
    · have n8 : ¬ Dir G r 2 3 := fun h8 => bad90 hG hr hv h5 h6 h8
      have n17 : ¬ Fork G r 2 3 := fun h17 => bad91 hG hr hv h5 h6 h17
      exact good12 hr n0 n1 n2 n3 n4 n7 n8 n9 n12 n13 n14 n15 n17
    refine Classical.byCases (p := Fork G r 1 3) (fun h16 => ?_) (fun n16 => ?_)
    · have n8 : ¬ Dir G r 2 3 := fun h8 => bad100 hG hr hv h6 h8 h16
      have n17 : ¬ Fork G r 2 3 := fun h17 => bad101 hG hr hv h6 h16 h17
      exact good12 hr n0 n1 n2 n3 n4 n7 n8 n9 n12 n13 n14 n15 n17
    exact good11 hr n0 n1 n2 n3 n4 n5 n7 n9 n12 n13 n14 n15 n16
  refine Classical.byCases (p := Dir G r 0 1) (fun h0 => ?_) (fun n0 => ?_)
  · have n5 : ¬ Dir G r 1 3 := fun h5 => bad3 hG hr hv h0 h5
    have n10 : ¬ Dir G r 3 1 := fun h10 => bad5 hG hr hv h0 h10
    have n16 : ¬ Fork G r 1 3 := fun h16 => bad7 hG hr hv h0 h16
    refine Classical.byCases (p := Fork G r 1 2) (fun h15 => ?_) (fun n15 => ?_)
    · have n11 : ¬ Dir G r 3 2 := fun h11 => bad21 hG hr hv h0 h11 h15
      have n17 : ¬ Fork G r 2 3 := fun h17 => bad23 hG hr hv h0 h15 h17
      refine Classical.byCases (p := Dir G r 2 3) (fun h8 => ?_) (fun n8 => ?_)
      · have n4 : ¬ Dir G r 1 2 := fun h4 => bad19 hG hr hv h0 h4 h8
        exact good3 hr n1 n2 n3 n4 n5 n6 n9 n10 n11 n12 n13 n14 n16 n17
      exact good2 hr n2 n3 n5 n6 n8 n9 n10 n11 n12 n13 n14 n16 n17
    refine Classical.byCases (p := Dir G r 1 2) (fun h4 => ?_) (fun n4 => ?_)
    · have n8 : ¬ Dir G r 2 3 := fun h8 => bad19 hG hr hv h0 h4 h8
      exact good5 hr n1 n2 n3 n5 n6 n8 n9 n10 n12 n13 n14 n15 n16
    exact good6 hr n1 n2 n3 n4 n5 n6 n9 n10 n12 n13 n14 n15 n16
  exact good13 hr n0 n1 n2 n3 n6 n9 n12 n13 n14

end


end IdTheory.Discovered.Shape67

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape67.F IdTheory.Discovered.Shape67.C :=
  IdTheory.Discovered.Shape67.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape67.F IdTheory.Discovered.Shape67.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape67.necessary

#print axioms IdTheory.Discovered.Shape67.necessary
