import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape54

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b) (P(t | b, y) P(y | a, b)) / ((sum_{y} P(t | b, y) P(y | a, b)))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.div (.mul (.prob 0 {1, 3}) (.prob 1 {2, 3})) (.sum {1} (.mul (.prob 0 {1, 3}) (.prob 1 {2, 3})))))))

/-- The criterion: (((¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({Y} ⊥ {B} | {T} in G))) ∧ (({T} ⊥ {A} | {B, Y} in G) ∨ ({A} ⊥ {Y} | {B} in G))). -/
def C : Crit 4 := (.and (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [1] [3] [0]))) (.or (.dsep ⟨[], []⟩ [0] [2] [3, 1]) (.dsep ⟨[], []⟩ [2] [1] [3])))
/-
We use three independent binary signals to test consequences of
universal validity. Each signal either transmits a role value along a
directed path, or originates at a hidden vertex and reaches two roles.
Intermediate vertices can relay all signals simultaneously, so neither
disjoint paths nor distinct origins are needed.

The proof proceeds in three stages.
* Pass validity to nonnegative tables whose four-role marginal is
  positive, by mixing each local table with the uniform table.
* Realize a family of small rational tests on the actual DAG, and
  exclude specified conjunctions of paths and forks.
* Turn the exclusions into cuts of the ancestral moral graphs. The
  labels in these cuts are assigned to incoming families so that a
  conditioned child still joins its parents.
-/
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

-- Right limits at zero, to allow deterministic relays at unobserved nodes.
def Lim (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, 0 < x → x < δ → |f x - a| < ε

namespace Lim
variable {f g : ℝ → ℝ} {a b : ℝ}

theorem const (a : ℝ) : Lim (fun _ => a) a :=
  fun _ h => ⟨1, one_pos, fun _ _ _ => by simpa using h⟩

theorem id : Lim (fun x => x) 0 :=
  fun ε h => ⟨ε,h,fun _ hx he => by simpa [abs_of_pos hx] using he⟩

theorem add (hf : Lim f a) (hg : Lim g b) : Lim (fun x => f x + g x) (a+b) := by
  intro ε he
  obtain ⟨u,hu,h⟩ := hf (ε/2) (half_pos he)
  obtain ⟨v,hv,k⟩ := hg (ε/2) (half_pos he)
  refine ⟨min u v, lt_min hu hv, fun x hx hl => ?_⟩
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans_lt ((add_lt_add (h x hx (lt_min_iff.mp hl).1)
    (k x hx (lt_min_iff.mp hl).2)).trans_eq (add_halves ε))

theorem mul (hf : Lim f a) (hg : Lim g b) : Lim (fun x => f x * g x) (a*b) := by
  intro ε he
  have ha := add_pos_of_nonneg_of_pos (abs_nonneg a) (show (0:ℝ)<1 by exact one_pos)
  have hb := add_pos_of_nonneg_of_pos (abs_nonneg b) (show (0:ℝ)<1 by exact one_pos)
  obtain ⟨u,hu,h⟩ := hf (ε/2/(|b|+1)) (div_pos (half_pos he) hb)
  obtain ⟨v,hv,k⟩ := hg (min 1 (ε/2/(|a|+1))) (lt_min one_pos (div_pos (half_pos he) ha))
  refine ⟨min u v, lt_min hu hv, fun x hx hl => ?_⟩
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hl
  obtain ⟨h3,h4⟩ := lt_min_iff.mp (k x hx h2)
  have h5 : |g x| ≤ |b| + 1 := by linarith [abs_sub_abs_le_abs_sub (g x) b]
  rw [show f x*g x-a*b = (f x-a)*g x + (g x-b)*a by ring]
  apply (abs_add_le _ _).trans_lt
  rw [abs_mul, abs_mul]
  exact (add_lt_add ((mul_le_mul_of_nonneg_left h5 (abs_nonneg _)).trans_lt
    ((lt_div_iff₀ hb).mp (h x hx h1))) ((mul_le_mul_of_nonneg_left
    (show |a| ≤ |a|+1 by linarith) (abs_nonneg _)).trans_lt
      ((lt_div_iff₀ ha).mp h4))).trans_eq (add_halves ε)

theorem inv (hf : Lim f a) (ha : 0 < a) : Lim (fun x => (f x)⁻¹) a⁻¹ := by
  intro ε he
  obtain ⟨u,hu,h⟩ := hf (min (a/2) (ε*(a/2*a)))
    (lt_min (half_pos ha) (mul_pos he (mul_pos (half_pos ha) ha)))
  refine ⟨u,hu,fun x hx hl => ?_⟩
  obtain ⟨h1,h2⟩ := lt_min_iff.mp (h x hx hl)
  have h3 : a/2 < f x := by linarith [(abs_lt.mp h1).1]
  have h4 := (half_pos ha).trans h3
  change |(f x)⁻¹ - a⁻¹| < ε
  rw [← one_div, ← one_div, div_sub_div _ _ h4.ne' ha.ne', one_mul, mul_one,
    abs_div, abs_sub_comm, abs_of_pos (mul_pos h4 ha)]
  exact (div_lt_iff₀ (mul_pos h4 ha)).mpr (h2.trans
    (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h3 ha) he))

theorem div (hf : Lim f a) (hg : Lim g b) (hb : 0 < b) :
    Lim (fun x => f x / g x) (a/b) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hb)

theorem eq (hf : Lim f a) (hg : Lim g b) (e : ∀ x, 0 < x → x < 1 → f x = g x) :
    a = b := by
  by_contra hn
  have h0 := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨u,hu,h⟩ := hf _ (half_pos h0)
  obtain ⟨v,hv,k⟩ := hg _ (half_pos h0)
  obtain ⟨x,hx,hl⟩ := exists_between (lt_min one_pos (lt_min hu hv))
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hl
  obtain ⟨h3,h4⟩ := lt_min_iff.mp h2
  have m := h x hx h3
  rw [e x hx h1,abs_sub_comm (g x)] at m
  linarith [abs_add_le (a-g x) (g x-b), k x hx h4, show a-g x+(g x-b) = a-b by ring,
    show |a-g x+(g x-b)| = |a-b| by congr 1; ring]

theorem sum {ι : Type} (s : Finset ι) {f : ℝ → ι → ℝ} {a : ι → ℝ}
    (h : ∀ i, Lim (fun x => f x i) (a i)) :
    Lim (fun x => ∑ i ∈ s, f x i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using const 0
  | @insert i s hi ih => simpa only [sum_insert hi] using (h i).add ih

theorem prod {ι : Type} (s : Finset ι) {f : ℝ → ι → ℝ} {a : ι → ℝ}
    (h : ∀ i, Lim (fun x => f x i) (a i)) :
    Lim (fun x => ∏ i ∈ s, f x i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using const 1
  | @insert i s hi ih => simpa only [prod_insert hi] using (h i).mul ih
end Lim

abbrev R := Fin 4
abbrev Q := R → Bool
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

abbrev Asn (V : Fin n → Type) := ∀ i, V i
abbrev Table (V : Fin n → Type) := ∀ i, Asn V → V i → ℝ

def obs (o : ∀ a, V (r a) ≃ Bool) (x : Asn V) : Q := fun a => o a (x (r a))

def push (o : ∀ a, V (r a) ≃ Bool) (p : Asn V → ℝ) (q : Q) :=
  ∑ x with obs o x = q, p x

attribute [local instance high] Fintype.decidableForallFintype

theorem map_marg (o : ∀ a, V (r a) ≃ Bool) (p : Asn V → ℝ) (S : Finset R) (x : Asn V) :
    marg p (S.image r) x = marg (push o p) S (obs o x) := by
  unfold marg push
  rw [← sum_fiberwise _ (obs o) p]
  symm
  rw [sum_filter]
  refine sum_congr rfl fun q _ => ?_
  by_cases e : ∀ i ∈ S, q i = obs o x i
  · rw [ite_eq_left e]
    congr 1
    ext z
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun h => ⟨?_,h⟩,And.right⟩
    intro j hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    exact (o a).injective ((congrFun h a).trans (e a ha))
  · rw [ite_eq_right e]
    symm
    apply sum_eq_zero
    intro z hz
    obtain ⟨hz,h⟩ := mem_filter.mp hz
    exact (e fun a ha => (congrFun h.symm a).trans
      (congrArg (o a) ((mem_filter.mp hz).2 _ (mem_image_of_mem r ha)))).elim

theorem map_eval (hr : Function.Injective r) (o : ∀ a, V (r a) ≃ Bool) (p : Asn V → ℝ)
    (f : Formula R) (x : Asn V) :
    (f.map r).eval p x = f.eval (push o p) (obs o x) := by
  induction f generalizing x with
  | prob v S =>
    simp only [Formula.map, Formula.eval_prob, cond, ← image_singleton, ← image_union]
    rw [map_marg o, map_marg o]
  | mul f g hf hg => simp only [Formula.map, Formula.eval_mul, hf, hg]
  | div f g hf hg => simp only [Formula.map, Formula.eval_div, hf, hg]
  | sum S f ih =>
    simp only [Formula.map, Formula.eval_sum, ih]
    apply sum_bij (fun z _ => obs o z)
    · intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz ⊢
      intro a ha
      exact congrArg (o a) (hz _ (by simpa [hr.eq_iff] using ha))
    · intro z hz w hw h
      funext i
      by_cases hi : i ∈ S.image r
      · obtain ⟨a,_,rfl⟩ := mem_image.mp hi
        exact (o a).injective (congrFun h a)
      · exact ((mem_filter.mp hz).2 i hi).trans ((mem_filter.mp hw).2 i hi).symm
    · intro q hq
      classical
      let z : Asn V := fun i => if h : ∃ a ∈ S, r a = i then
        h.choose_spec.2 ▸ (o h.choose).symm (q h.choose) else x i
      refine ⟨z, mem_filter.mpr ⟨mem_univ _, fun i hi => dite_eq_right (mt mem_image.mpr hi)⟩, ?_⟩
      funext a
      unfold obs z
      split
      next h =>
        suffices ∀ (b : R) (e : r b = r a), o a (e ▸ (o b).symm (q b)) = q a from
          this _ h.choose_spec.2
        intro b e
        cases hr e
        simp
      next h => exact ((mem_filter.mp hq).2 a (fun ha => h ⟨a,ha,rfl⟩)).symm
    · intros; rfl

theorem eval_lim (_hr : Function.Injective r) (o : ∀ a, V (r a) ≃ Bool)
    {p : ℝ → Asn V → ℝ} {P : Asn V → ℝ} (hp : ∀ z, Lim (fun u => p u z) (P z))
    (hpos : ∀ q, 0 < push o P q) (f : Formula R) (x : Asn V) :
    Lim (fun u => (f.map r).eval (p u) x) ((f.map r).eval P x) ∧ 0 < (f.map r).eval P x := by
  induction f generalizing x with
  | prob v S =>
    have h (D : Finset R) : 0 < marg P (D.image r) x := by
      rw [map_marg o]
      exact marg_pos (fun q => (hpos q).le) _ (hpos _)
    simp only [Formula.map, Formula.eval_prob, cond, ← insert_eq, ← image_insert]
    exact ⟨(Lim.sum _ hp).div (Lim.sum _ hp) (h S),div_pos (h _) (h _)⟩
  | mul f g hf hg =>
    exact ⟨(hf x).1.mul (hg x).1, mul_pos (hf x).2 (hg x).2⟩
  | div f g hf hg =>
    exact ⟨(hf x).1.div (hg x).1 (hg x).2, div_pos (hf x).2 (hg x).2⟩
  | sum S f ih =>
    simp only [Formula.map, Formula.eval_sum]
    exact ⟨Lim.sum _ fun i => (ih i).1, sum_pos (fun i _ => (ih i).2) ⟨x, by simp⟩⟩

def law (t : Table V) (I : Finset (Fin n)) (x : Asn V) :=
  ∏ i, if i ∈ I then 1 else t i x (x i)

theorem law_eff (M : Model G V) (T Y : Fin n) (x : Asn V) :
    marg (law M.cpt {T}) {T,Y} x = M.effect T Y x := by
  unfold Model.effect Model.doJoint marg law
  simp only [sum_filter, mem_singleton, forall_eq, Finset.mem_insert, or_imp,
    forall_and, prod_ite, prod_const_one, one_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [show (univ.filter fun i => i ≠ T) = (univ \ {T}) by ext; simp]
  split_ifs <;> grind

structure Weak (G : Graph (Fin n)) (V : Fin n → Type) [∀ i, Fintype (V i)] where
  t : Table V
  loc : ∀ i x y, (∀ j ∈ G i, x j = y j) → t i x = t i y
  nn : ∀ i x v, 0 ≤ t i x v
  norm : ∀ i x, ∑ v, t i x v = 1

def mix (W : Weak G V) (u : ℝ) : Table V := fun i x v =>
  (1 + (-1)*u) * W.t i x v + u * (Fintype.card (V i) : ℝ)⁻¹

theorem weak_eq (W : Weak G V) (hr : Function.Injective r)
    (o : ∀ a, V (r a) ≃ Bool) (P D : Q → ℝ)
    (hp : push o (law W.t ∅) = P) (hd : push o (law W.t {r 0}) = D)
    (hpos : ∀ q, 0 < P q) (hv : Formula.Valid G V (F.map r) (r 0) (r 1)) (q : Q) :
    F.eval P q = marg D {0,1} q := by
  have hq := hpos q
  rw [← hp,push] at hq
  obtain ⟨x,hx⟩ := nonempty_of_sum_ne_zero hq.ne'
  have ho := (mem_filter.mp hx).2
  have hlim (I : Finset (Fin n)) (z : Asn V) :
      Lim (fun u => law (mix W u) I z) (law W.t I z) := by
    apply Lim.prod
    intro i
    by_cases hi : i ∈ I
    · simp only [hi, ↓reduceIte]; exact Lim.const _
    simp only [hi, ↓reduceIte, mix]
    simpa using (((Lim.const 1).add ((Lim.const (-1)).mul Lim.id)).mul
      (Lim.const (W.t i z (z i)))).add
        (Lim.id.mul (Lim.const (Fintype.card (V i) : ℝ)⁻¹))
  rw [← hp, ← hd, ← ho, ← map_eval hr, ← map_marg]
  apply (eval_lim hr o (hlim ∅) (by rw [hp]; exact hpos) F x).1.eq
    (Lim.sum _ (hlim {r 0}))
  intro u hu hu'
  have hcard (i : Fin n) : (0:ℝ) < Fintype.card (V i) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x i⟩)
  let M : Model G V := {
    cpt := mix W u
    local_ := fun i z z' h => by funext v; simp only [mix,W.loc i z z' h]
    pos := fun i z v => add_pos_of_nonneg_of_pos
      (mul_nonneg (by linarith) (W.nn _ _ _)) (mul_pos hu (inv_pos.mpr (hcard i)))
    norm := fun i z => by
      simp only [mix, sum_add_distrib, ← mul_sum, W.norm, sum_const, card_univ, nsmul_eq_mul]
      rw [mul_inv_cancel₀ (hcard i).ne']
      ring }
  have e : law (mix W u) ∅ = M.joint := by funext z; simp [law, Model.joint,M]
  rw [e, hv M, ← law_eff, image_insert, image_singleton]; rfl

-- Three independent signals. A directed signal carries its source value.
-- A fork carries one fair bit to both destinations.
abbrev J := Fin 3
abbrev Bits := J → Bool

structure Signal where
  a : R
  b : R
  fork : Bool
abbrev Net := J → Signal

def Signal.feeds (s : Signal) (v : R) : Bool :=
  (s.b == v) || (s.fork && s.a == v)

def Signal.get (s : Signal) (q : Q) (u : Bool) :=
  if s.fork then u else q s.a

def sign (b : Bool) : ℚ := if b then 1 else -1

def vote (s : Signal) (v : R) (b : Bool) : ℚ :=
  if s.feeds v then sign b else 0

def kernel (N : Net) (v : R) (z : Bits) (b : Bool) : ℚ :=
  (4 + sign b * (vote (N 0) v (z 0) + vote (N 1) v (z 1) + vote (N 2) v (z 2))) / 8

def small (N : Net) (I : Finset R) (q : Q) : ℚ :=
  (∑ u : Bits, ∏ a : R, if a ∈ I then 1 else
    kernel N a (fun j => (N j).get q (u j)) (q a)) / 8

def tri {α : Type} (x y z : α) : J → α :=
  fun i => if i.val = 0 then x else if i.val = 1 then y else z

def dir (a b : R) : Signal := ⟨a,b,false⟩
def fork (a b : R) : Signal := ⟨a,b,true⟩

def bad (N : Net) := F.eval (small N ∅) (fun _ => true) ≠
    marg (small N {0}) {0,1} (fun _ => true)


theorem kpos (N : Net) (a : R) (z : Bits) (b : Bool) :
    0 < (kernel N a z b : ℝ) := by
  have hb (j : J) : -1 ≤ vote (N j) a (z j) ∧ vote (N j) a (z j) ≤ 1 := by
    unfold vote sign; split_ifs <;> norm_num
  suffices 0 < kernel N a z b by exact_mod_cast this
  unfold kernel
  cases b <;> simp only [sign, Bool.false_eq_true, ↓reduceIte] <;>
    linarith [(hb 0).1,(hb 0).2,(hb 1).1,(hb 1).2,(hb 2).1,(hb 2).2]

theorem knorm (N : Net) (a : R) (z : Bits) : (∑ b, (kernel N a z b : ℝ)) = 1 := by
  rw [Fintype.sum_bool]
  simp [kernel,sign]
  ring

theorem kcongr (N : Net) (a : R) {z z' : Bits}
    (h : ∀ j, (N j).feeds a → z j = z' j) : kernel N a z = kernel N a z' := by
  have e (j : J) : vote (N j) a (z j) = vote (N j) a (z' j) := by
    by_cases b : (N j).feeds a
    · rw [h j b]
    · simp [vote,b]
  funext b
  unfold kernel
  rw [e,e,e]

def Seen (r : R → Fin n) (i : Fin n) := ∃ a, r a = i
inductive Path (G : Graph (Fin n)) (r : R → Fin n) (s : Fin n) : Fin n → Prop
  | edge {i} (e : s ∈ G i) : Path G r s i
  | step {i j} (p : Path G r s i) (hi : ¬Seen r i) (e : i ∈ G j) : Path G r s j

def D (G : Graph (Fin n)) (r : R → Fin n) (a b : R) := Path G r (r a) (r b)
def H (G : Graph (Fin n)) (r : R → Fin n) (a b : R) :=
  ∃ i, ¬Seen r i ∧ Path G r i (r a) ∧ Path G r i (r b)

def Has (G : Graph (Fin n)) (r : R → Fin n) (s : Signal) :=
  if s.fork then H G r s.a s.b else D G r s.a s.b

variable {N : Net}

structure Plan (G : Graph (Fin n)) (r : R → Fin n) (N : Net) where
  src : J → Fin n
  root : ∀ j, if (N j).fork then ¬Seen r (src j) else src j = r (N j).a
  reach : ∀ j a, (N j).feeds a → Path G r (src j) (r a)

theorem plan_of (h : ∀ j, Has G r (N j)) : Nonempty (Plan G r N) := by
  have aux (j : J) : ∃ s, (if (N j).fork then ¬Seen r s else s = r (N j).a) ∧
      ∀ a, (N j).feeds a → Path G r s (r a) := by
    have hh := h j
    unfold Has at hh
    split at hh
    next e =>
      obtain ⟨s,hs,h1,h2⟩ := hh
      refine ⟨s, by simpa [e], fun a ha => ?_⟩
      simp [Signal.feeds,e] at ha
      rcases ha with rfl|rfl
      · exact h2
      · exact h1
    next e =>
      refine ⟨r (N j).a, by simp [e], fun a ha => ?_⟩
      simp [Signal.feeds,e] at ha
      rw [← ha]
      exact hh
  choose s h1 h2 using aux
  exact ⟨⟨s,h1,h2⟩⟩

structure Code (r : R → Fin n) (V : Fin n → Type) where
  vis : ∀ i, Seen r i → V i ≃ Bool
  hid : ∀ i, ¬Seen r i → V i ≃ Bits

theorem code_ex (r : R → Fin n) :
    ∃ k : Fin n → ℕ, Nonempty (Code r fun i => Fin (k i)) := by
  classical
  refine ⟨fun i => if Seen r i then Fintype.card Bool else Fintype.card Bits,
    ⟨⟨fun i hi => (Fintype.equivFinOfCardEq (by simp [hi])).symm,
      fun i hi => (Fintype.equivFinOfCardEq (by simp [hi])).symm⟩⟩⟩

def Code.o (c : Code r V) (a : R) := c.vis (r a) ⟨a,rfl⟩

def Code.bit (c : Code r V) (i : Fin n) (x : V i) (j : J) : Bool := by
  classical
  exact if h : Seen r i then c.vis i h x else c.hid i h x j

theorem lastEdge {s i : Fin n} (p : Path G r s i) :
    ∃ k ∈ G i, k = s ∨ (¬Seen r k ∧ Path G r s k) := by
  cases p with
  | edge e => exact ⟨_,e,.inl rfl⟩
  | step p h e => exact ⟨_,e,.inr ⟨h,p⟩⟩

namespace Plan
variable (p : Plan G r N) (c : Code r V)

def readIn (i : Fin n) (x : Asn V) (j : J) : Bool := by
  classical
  exact if h : Path G r (p.src j) i then
    c.bit (lastEdge h).choose (x (lastEdge h).choose) j else false

omit [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem readLoc (i : Fin n) (x y : Asn V) (e : ∀ k ∈ G i, x k = y k) :
    p.readIn c i x = p.readIn c i y := by
  funext j
  unfold readIn
  split
  next h => rw [e _ (lastEdge h).choose_spec.1]
  rfl

def relay (i : Fin n) (x : Asn V) (u : Bits) : Bits :=
  fun j => if i = p.src j then u j else p.readIn c i x j

def factor (i : Fin n) (x : Asn V) (u : Bits) (v : V i) : ℝ := by
  classical
  exact if h : Seen r i then
    (kernel N h.choose (p.readIn c i x) (c.vis i h v) : ℝ)
  else if c.hid i h v = p.relay c i x u then 1 else 0

omit [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem factor_loc (i : Fin n) (x y : Asn V) (e : ∀ k ∈ G i, x k = y k) :
    p.factor c i x = p.factor c i y := by
  funext u v
  unfold factor relay
  rw [p.readLoc c i x y e]

omit [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem factor_nn (i : Fin n) (x : Asn V) (u : Bits) (v : V i) :
    0 ≤ p.factor c i x u v := by
  unfold factor
  split
  · exact (kpos _ _ _ _).le
  split <;> norm_num

omit [∀ i, DecidableEq (V i)] in
theorem factor_norm (i : Fin n) (x : Asn V) (u : Bits) :
    ∑ v, p.factor c i x u v = 1 := by
  by_cases h : Seen r i
  · simp only [factor,h,↓reduceDIte]
    exact ((c.vis i h).sum_comp (fun b => (kernel N h.choose (p.readIn c i x) b : ℝ))).trans
      (knorm _ _ _)
  · simp only [factor,h,↓reduceDIte]
    rw [(c.hid i h).sum_comp (fun z => if z = p.relay c i x u then (1:ℝ) else 0)]
    simp

def weak : Weak G V where
  t i x v := (∑ u, p.factor c i x u v) / 8
  loc i x y h := by funext v; rw [p.factor_loc c i x y h]
  nn i x v := div_nonneg (sum_nonneg fun _ _ => p.factor_nn c i x _ v) (by norm_num)
  norm i x := by
    rw [← sum_div, sum_comm]
    simp [p.factor_norm, Bits, J]

def realize (q : Q) (u : Fin n → Bits) : Asn V := by
  classical
  exact fun i => if h : Seen r i then (c.vis i h).symm (q h.choose) else
    (c.hid i h).symm (fun j => if i = p.src j then u i j else
      if Path G r (p.src j) i then (N j).get q (u (p.src j) j) else false)

omit [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem realized (hr : Function.Injective r) (q : Q) (u : Fin n → Bits) :
    obs c.o (p.realize c q u) = q := by
  funext a
  have h : Seen r (r a) := ⟨a,rfl⟩
  simp [obs,Code.o,realize,h,hr h.choose_spec]

omit [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem incoming (hr : Function.Injective r) (q : Q) (u : Fin n → Bits)
    (i : Fin n) (j : J) (e : Path G r (p.src j) i) :
    p.readIn c i (p.realize c q u) j = (N j).get q (u (p.src j) j) := by
  classical
  simp only [readIn, e, ↓reduceDIte]
  suffices ∀ k, k = p.src j ∨ (¬Seen r k ∧ Path G r (p.src j) k) →
      c.bit k (p.realize c q u k) j = (N j).get q (u (p.src j) j) from
    this _ (lastEdge e).choose_spec.2
  intro k hk
  have h := p.root j
  by_cases hs : k = p.src j
  · subst k
    split at h
    next hf => simp [Code.bit,realize,h,Signal.get,hf]
    next hf =>
      have hv : Seen r (r (N j).a) := ⟨_,rfl⟩
      simp [h,Code.bit,realize,hv,hr hv.choose_spec,Signal.get,hf]
  obtain ⟨hn,hp⟩ := hk.resolve_left hs
  simp [Code.bit,realize,hn,hp,hs]

omit [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem hidden_ok (hr : Function.Injective r) (q : Q) (u : Fin n → Bits)
    (i : Fin n) (h : ¬Seen r i) :
    c.hid i h (p.realize c q u i) = p.relay c i (p.realize c q u) (u i) := by
  classical
  simp only [realize,h,↓reduceDIte,Equiv.apply_symm_apply]
  funext j
  unfold relay
  split
  · rfl
  by_cases e : Path G r (p.src j) i
  · rw [ite_eq_left e]
    exact (p.incoming c hr q u i j e).symm
  · simp [readIn,e]

omit [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem unique (hG : Acyclic G) (hr : Function.Injective r) (q : Q) (u : Fin n → Bits)
    (x : Asn V) (hx : obs c.o x = q)
    (he : ∀ i (h : ¬Seen r i), c.hid i h (x i) = p.relay c i x (u i)) :
    x = p.realize c q u := by
  obtain ⟨d,hd⟩ := hG
  funext i
  induction i using (measure d).wf.induction with
  | h i ih =>
    by_cases h : Seen r i
    · obtain ⟨a,rfl⟩ := h
      exact (c.o a).injective (congrFun (hx.trans (p.realized c hr q u).symm) a)
    apply (c.hid i h).injective
    rw [he i h,p.hidden_ok c hr q u i h]
    unfold relay
    rw [p.readLoc c i x (p.realize c q u) (fun k hk => ih k (hd i k hk))]

def trial (I : Finset R) (x : Asn V) (u : Fin n → Bits) :=
  ∏ i, if i ∈ I.image r then 1 else p.factor c i x (u i) (x i)

def weight (N : Net) (I : Finset R) (q : Q) (z : Bits) : ℝ :=
  ∏ a, if a ∈ I then 1 else (kernel N a (fun j => (N j).get q (z j)) (q a) : ℝ)

theorem single (hG : Acyclic G) (hr : Function.Injective r) (I : Finset R)
    (q : Q) (u : Fin n → Bits) :
    (∑ x with obs c.o x = q, p.trial c I x u) =
    weight N I q (fun j => u (p.src j) j) := by
  classical
  let x := p.realize c q u
  rw [sum_eq_single_of_mem x (mem_filter.mpr ⟨mem_univ _,p.realized c hr q u⟩)]
  · unfold trial
    rw [← prod_sdiff (subset_univ (univ.image r))]
    have hh (i : Fin n) (hi : i ∈ univ \ univ.image r) : ¬Seen r i :=
      fun ⟨a,e⟩ => (mem_sdiff.mp hi).2 (mem_image.mpr ⟨a,mem_univ _,e⟩)
    rw [prod_eq_one (s := univ \ univ.image r) (fun i hi => by
      have h := hh i hi
      have e := p.hidden_ok c hr q u i h
      simp only [factor,h,↓reduceDIte, x, e, ↓reduceIte, ite_self]), one_mul,
      prod_image hr.injOn]
    refine prod_congr rfl fun a _ => ?_
    have h : Seen r (r a) := ⟨a,rfl⟩
    have e : c.vis (r a) h (x (r a)) = q a := congrFun (p.realized c hr q u) a
    have f : kernel N a (p.readIn c (r a) x) =
        kernel N a (fun j => (N j).get q (u (p.src j) j)) :=
      kcongr _ _ fun j hj => p.incoming c hr q u _ _ (p.reach j a hj)
    simp [factor, h, e, hr.eq_iff, f]
  · intro y hy hn
    by_contra hne
    apply hn
    apply p.unique c hG hr q u y (mem_filter.mp hy).2
    intro i h
    have hi : i ∉ I.image r := fun hi =>
      h (let ⟨a,_,e⟩ := mem_image.mp hi; ⟨a,e⟩)
    by_contra e
    exact hne (prod_eq_zero (mem_univ i) (by simp [hi,factor,h,e]))

-- Exchange the three selected coins with a fresh independent triple.
def exch (s : J → Fin n) (w : (Fin n → Bits) × Bits) : (Fin n → Bits) × Bits :=
  (fun i j => if i = s j then w.2 j else w.1 i j, fun j => w.1 (s j) j)

theorem exch_sq (s : J → Fin n) : Function.Involutive (exch s) := by
  intro w
  apply Prod.ext
  · funext i j
    by_cases e : i = s j <;> simp [exch,e]
  · funext j; simp [exch]

theorem avg (s : J → Fin n) (f : Bits → ℝ) :
    (∑ u : Fin n → Bits, f (fun j => u (s j) j)) / 8^n = (∑ z, f z) / 8 := by
  have e := Equiv.sum_comp (show ((Fin n → Bits) × Bits) ≃ _ from
    ⟨exch s, exch s, exch_sq s, exch_sq s⟩)
    (fun w => f w.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at e
  change (∑ u : Fin n → Bits, ∑ _z : Bits, f (fun j => u (s j) j)) =
    ∑ _u : Fin n → Bits, ∑ z, f z at e
  have hc : Fintype.card Bits = 8 := by simp [Bits,J]
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, hc, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, ← mul_sum] at e
  rw [div_eq_div_iff (pow_ne_zero _ (by norm_num)) (by norm_num),mul_comm,mul_comm _ (8^n)]
  exact e

theorem expand (I : Finset R) (x : Asn V) :
    law (p.weak c).t (I.image r) x = (∑ u, p.trial c I x u) / 8^n := by
  let m (i : Fin n) (b : Bits) :=
    if i ∈ I.image r then (1:ℝ) else p.factor c i x b (x i)
  calc
    _ = ∏ i, (∑ b, m i b) / 8 := by
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ I.image r
      · simp only [m,hi,↓reduceIte]
        simp [Bits,J]
      · simp only [m,hi,↓reduceIte,weak]
    _ = _ := by
      rw [prod_div_distrib,prod_const,card_univ,Fintype.card_fin,Fintype.prod_sum]
      rfl

theorem push_eq (hG : Acyclic G) (hr : Function.Injective r) (I : Finset R) :
    push c.o (law (p.weak c).t (I.image r)) = fun q => (small N I q : ℝ) := by
  funext q
  unfold push
  simp only [p.expand, ← sum_div]
  rw [sum_comm]
  simp only [p.single c hG hr]
  rw [avg]
  simp [small,weight,apply_ite Rat.cast]

end Plan

theorem small_pos (N : Net) (q : Q) : 0 < (small N ∅ q : ℝ) := by
  simp [small]
  exact sum_pos (fun _ _ => prod_pos fun _ _ => kpos _ _ _ _) univ_nonempty

theorem exclude (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) (hb : bad N)
    (h : ∀ j, Has G r (N j)) : False := by
  obtain ⟨p⟩ := plan_of h
  obtain ⟨k,⟨c⟩⟩ := code_ex r
  have e := weak_eq (p.weak c) hr c.o (fun q => (small N ∅ q : ℝ))
    (fun q => (small N {0} q : ℝ)) (by simpa using p.push_eq c hG hr ∅)
    (by simpa using p.push_eq c hG hr {0}) (small_pos N) (hv k) (fun _ => true)
  rw [Formula.eval_cast,marg_cast] at e
  exact hb (Rat.cast_injective e)

theorem exclude3 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) {x y z : Signal}
    (hb : bad (tri x y z)) : Has G r x → Has G r y → Has G r z → False := by
  intro hx hy hz
  apply exclude hG hr hv hb
  simp [J, Fin.forall_fin_succ,tri,hx,hy,hz]

-- Reason on the original graph. A path between roles may have any
-- number of intermediate vertices outside the image of the binding.
theorem Path.prepend {s i j : Fin n} (h : Path G r i j) (hi : ¬Seen r i) (e : s ∈ G i) :
    Path G r s j := by
  induction h with
  | edge e' => exact .step (.edge e) hi e'
  | step _ hv e' ih => exact .step ih hv e'

theorem H.flip {a b : R} (h : H G r a b) : H G r b a :=
  let ⟨s,hs,h1,h2⟩ := h; ⟨s,hs,h2,h1⟩

theorem closed_anc {g : Graph (Fin n)} {S : Finset (Fin n)} {P : Fin n → Prop}
    (base : ∀ i ∈ S, P i) (step : ∀ i, P i → ∀ j ∈ g i, P j) :
    ∀ i ∈ ancestors g S, P i := by
  unfold ancestors
  generalize Fintype.card (Fin n) = m
  induction m with
  | zero => exact base
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact ih _ h
    simp only [mem_filter] at h
    obtain ⟨j,hj,e⟩ := h.2
    exact step _ (ih _ hj) _ e

-- Colors label the incoming family of a role. Zero omits a role from
-- the ancestral superset. Equal nonzero colors may be connected.
def Label (G : Graph (Fin n)) (r : R → Fin n) (c : R → ℕ) (i : Fin n) (a : R) :=
  c a ≠ 0 ∧ (r a = i ∨ (¬Seen r i ∧ Path G r i (r a)))

def Good (G : Graph (Fin n)) (r : R → Fin n) (U Z : Finset R) (c : R → ℕ) :=
  (∀ a b, a ∉ U → c b ≠ 0 → D G r a b → c a ≠ 0 ∧ (a ∉ Z → c a = c b)) ∧
  (∀ a b, c a ≠ 0 → c b ≠ 0 → H G r a b → c a = c b)

variable {U Z : Finset R} {c : R → ℕ} {i j : Fin n} {a b : R}

theorem Label.seen (hr : Function.Injective r) (h : Label G r c (r a) b) :
    b = a := hr (h.2.resolve_right (fun k => k.1 ⟨_,rfl⟩))

theorem Label.agree (hr : Function.Injective r) (ok : Good G r U Z c)
    (h : Label G r c i a) (k : Label G r c i b) : c a = c b := by
  by_cases hi : Seen r i
  · obtain ⟨x,rfl⟩ := hi
    rw [h.seen hr,k.seen hr]
  exact ok.2 a b h.1 k.1 ⟨i,hi,(h.2.resolve_left fun e => hi ⟨_,e⟩).2,
    (k.2.resolve_left fun e => hi ⟨_,e⟩).2⟩

theorem Label.parent (ok : Good G r U Z c)
    (h : Label G r c i a) (e : j ∈ under G (U.image r) i) :
    ∃ b, Label G r c j b ∧ (j ∉ Z.image r → c b = c a) := by
  obtain ⟨ej,hj⟩ := mem_sdiff.mp e
  have p : Path G r j (r a) := by
    rcases h.2 with rfl|⟨hi,hp⟩
    · exact .edge ej
    exact hp.prepend hi ej
  by_cases v : Seen r j
  · obtain ⟨b,rfl⟩ := v
    have k := ok.1 b a (fun hb => hj (mem_image_of_mem r hb)) h.1 p
    exact ⟨b,⟨k.1,.inl rfl⟩,fun hz => k.2 (fun hb => hz (mem_image_of_mem r hb))⟩
  exact ⟨a,⟨h.1,.inr ⟨v,p⟩⟩,fun _ => rfl⟩

theorem labels (ok : Good G r U Z c) {S : Finset (Fin n)}
    (base : ∀ i ∈ S, ∃ a, Label G r c i a) :
    ∀ i ∈ ancestors (under G (U.image r)) S, ∃ a, Label G r c i a := by
  apply closed_anc base
  rintro i ⟨a,h⟩ j e
  obtain ⟨b,k,_⟩ := h.parent ok e
  exact ⟨b,k⟩

theorem notAnc (hr : Function.Injective r) (c : R → ℕ) (h₀ : c 0 = 0) (h₃ : c 3 ≠ 0)
    (ok : Good G r ∅ ∅ c) : r 0 ∉ ancestors G {r 3} := by
  have e := labels ok (S := {r 3}) (by
    intro i hi; rw [mem_singleton.mp hi]; exact ⟨3,h₃,.inl rfl⟩)
  simp only [image_empty,under_empty] at e
  intro h
  obtain ⟨a,k⟩ := e _ h
  exact k.1 ((congrArg c (k.seen hr)).trans h₀)

theorem Label.adj (hr : Function.Injective r) (ok : Good G r U Z c)
    {S : Finset (Fin n)} (all : ∀ i ∈ S, ∃ a, Label G r c i a)
    (h : Label G r c i a) (k : Label G r c j b)
    (hi : i ∉ Z.image r) (hj : j ∉ Z.image r)
    (m : moralAdj (under G (U.image r)) S i j) : c a = c b := by
  have aux {x y : Fin n} {s t : R} (l : Label G r c x s) (v : Label G r c y t)
      (hx : x ∉ Z.image r) (e : x ∈ under G (U.image r) y) : c s = c t := by
    obtain ⟨w,hw,he⟩ := v.parent ok e
    exact (l.agree hr ok hw).trans (he hx)
  rcases m.2.2 with e|e|⟨x,hx,e₁,e₂⟩
  · exact (aux k h hj e).symm
  · exact aux h k hi e
  obtain ⟨w,l⟩ := all x hx
  exact (aux h l hi e₁).trans (aux k l hj e₂).symm

theorem sepDir (hr : Function.Injective r) (ok : Good G r U Z c)
    (ha : c a ≠ 0) (hb : c b ≠ 0) (hz : ∀ v ∈ Z, c v ≠ 0) (hne : c a ≠ c b) :
    DSepDir (under G (U.image r)) {r a} {r b} (Z.image r) := by
  let g := under G (U.image r)
  let A := ancestors g ({r a} ∪ {r b} ∪ Z.image r)
  have all : ∀ i ∈ A, ∃ t, Label G r c i t := by
    apply labels ok
    intro i hi
    simp only [mem_union,mem_singleton,mem_image] at hi
    rcases hi with (rfl|rfl)|⟨v,hv,rfl⟩
    · exact ⟨a,ha,.inl rfl⟩
    · exact ⟨b,hb,.inl rfl⟩
    · exact ⟨v,hz v hv,.inl rfl⟩
  have reach (d : ℕ) :
      ∀ i ∈ (addNeighbours g A (Z.image r))^[d] ({r a} \ Z.image r),
      i ∉ Z.image r ∧ ∃ t, Label G r c i t ∧ c a = c t := by
    induction d with
    | zero =>
      intro i hi
      obtain ⟨h,k⟩ := mem_sdiff.mp hi
      rw [mem_singleton.mp h] at *
      exact ⟨k,a,⟨ha,.inl rfl⟩,rfl⟩
    | succ d ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with h|h
      · exact ih _ h
      simp only [mem_filter] at h
      obtain ⟨hj,i,hi,m⟩ := h.2
      obtain ⟨hn,t,ht,he⟩ := ih _ hi
      obtain ⟨s,hs⟩ := all j m.2.1
      exact ⟨hj,s,hs,he.trans (ht.adj hr ok all hs hn hj m)⟩
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨_,t,ht,he⟩ := reach _ _ hi
  have e := mem_singleton.mp (mem_sdiff.mp hj).1
  subst i
  exact hne (he.trans (congrArg c (ht.seen hr)))

theorem sep (hr : Function.Injective r) (U Z : Finset R) (a b : R) (c : R → ℕ)
    (ha : c a ≠ 0) (hb : c b ≠ 0) (hz : ∀ v ∈ Z, c v ≠ 0) (hne : c a ≠ c b)
    (ok : Good G r U Z c) :
    DSep (under G (U.image r)) {r a} {r b} (Z.image r) :=
  ⟨sepDir hr ok ha hb hz hne, sepDir hr ok hb ha hz (Ne.symm hne)⟩

def paint (t y a b : ℕ) : R → ℕ :=
  fun i => if i = 0 then t else if i = 1 then y else if i = 2 then a else b

theorem allR (P : R → Prop) : (∀ a, P a) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  simp only [R, Fin.forall_fin_succ]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩,
    fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2, fun i => Fin.elim0 i⟩⟩

-- Each disjunct specifies absent paths and forks. These bounds leave
-- all remaining connections and all unbound vertices unrestricted.
def Cuts (G : Graph (Fin n)) (r : R → Fin n) : Prop :=
    (¬D G r 0 1 ∧ ¬D G r 0 2 ∧ ¬D G r 0 3 ∧ ¬D G r 1 0 ∧ ¬D G r 1 2 ∧ ¬D G r 1 3 ∧ ¬D G r 2 1 ∧ ¬H G r 0 1 ∧ ¬H G r 1 2 ∧ ¬H G r 1 3) ∨
    (¬D G r 0 1 ∧ ¬D G r 1 0 ∧ ¬D G r 1 2 ∧ ¬D G r 1 3 ∧ ¬D G r 2 1 ∧ ¬D G r 3 1 ∧ ¬H G r 0 1 ∧ ¬H G r 1 2 ∧ ¬H G r 1 3) ∨
    (¬D G r 0 1 ∧ ¬D G r 0 2 ∧ ¬D G r 0 3 ∧ ¬D G r 1 0 ∧ ¬D G r 2 0 ∧ ¬H G r 0 1 ∧ ¬H G r 0 2 ∧ ¬H G r 0 3) ∨
    (¬D G r 0 2 ∧ ¬D G r 0 3 ∧ ¬D G r 1 0 ∧ ¬D G r 1 2 ∧ ¬D G r 1 3 ∧ ¬D G r 2 0 ∧ ¬D G r 2 1 ∧ ¬H G r 0 1 ∧ ¬H G r 0 2 ∧ ¬H G r 0 3 ∧ ¬H G r 1 2 ∧ ¬H G r 1 3) ∨
    (¬D G r 0 1 ∧ ¬D G r 0 3 ∧ ¬D G r 1 0 ∧ ¬D G r 1 2 ∧ ¬D G r 1 3 ∧ ¬D G r 2 1 ∧ ¬D G r 2 3 ∧ ¬H G r 0 1 ∧ ¬H G r 1 2 ∧ ¬H G r 1 3) ∨
    (¬D G r 0 1 ∧ ¬D G r 0 3 ∧ ¬D G r 1 0 ∧ ¬D G r 1 2 ∧ ¬D G r 2 1 ∧ ¬D G r 2 3 ∧ ¬H G r 0 1 ∧ ¬H G r 0 3 ∧ ¬H G r 1 2 ∧ ¬H G r 2 3) ∨
    (¬D G r 0 1 ∧ ¬D G r 0 2 ∧ ¬D G r 0 3 ∧ ¬D G r 1 0 ∧ ¬D G r 1 3 ∧ ¬D G r 2 0 ∧ ¬D G r 2 3 ∧ ¬H G r 0 1 ∧ ¬H G r 0 2 ∧ ¬H G r 1 3 ∧ ¬H G r 2 3) ∨
    (¬D G r 0 1 ∧ ¬D G r 0 2 ∧ ¬D G r 1 0 ∧ ¬D G r 1 3 ∧ ¬D G r 2 0 ∧ ¬D G r 2 3 ∧ ¬D G r 3 1 ∧ ¬D G r 3 2 ∧ ¬H G r 0 1 ∧ ¬H G r 0 2 ∧ ¬H G r 1 3 ∧ ¬H G r 2 3) ∨
    (¬D G r 0 2 ∧ ¬D G r 0 3 ∧ ¬D G r 1 0 ∧ ¬D G r 1 3 ∧ ¬D G r 2 0 ∧ ¬D G r 2 1 ∧ ¬D G r 2 3 ∧ ¬H G r 0 1 ∧ ¬H G r 0 2 ∧ ¬H G r 0 3 ∧ ¬H G r 1 2 ∧ ¬H G r 1 3) ∨
    (¬D G r 0 2 ∧ ¬D G r 0 3 ∧ ¬D G r 1 0 ∧ ¬D G r 1 3 ∧ ¬D G r 2 0 ∧ ¬D G r 2 1 ∧ ¬D G r 2 3 ∧ ¬H G r 0 1 ∧ ¬H G r 0 2 ∧ ¬H G r 1 2 ∧ ¬H G r 1 3 ∧ ¬H G r 2 3) ∨
    (¬D G r 0 2 ∧ ¬D G r 0 3 ∧ ¬D G r 1 0 ∧ ¬D G r 1 3 ∧ ¬D G r 2 0 ∧ ¬D G r 2 1 ∧ ¬D G r 2 3 ∧ ¬H G r 0 1 ∧ ¬H G r 0 2 ∧ ¬H G r 0 3 ∧ ¬H G r 1 2 ∧ ¬H G r 2 3) ∨
    (¬D G r 0 2 ∧ ¬D G r 1 0 ∧ ¬D G r 1 3 ∧ ¬D G r 2 0 ∧ ¬D G r 2 1 ∧ ¬D G r 2 3 ∧ ¬D G r 3 1 ∧ ¬H G r 0 1 ∧ ¬H G r 0 2 ∧ ¬H G r 1 2 ∧ ¬H G r 1 3 ∧ ¬H G r 2 3) ∨
    (¬D G r 0 1 ∧ ¬D G r 0 2 ∧ ¬D G r 1 0 ∧ ¬D G r 1 3 ∧ ¬D G r 2 0 ∧ ¬D G r 2 1 ∧ ¬D G r 2 3 ∧ ¬D G r 3 1 ∧ ¬H G r 0 1 ∧ ¬H G r 0 2 ∧ ¬H G r 1 3 ∧ ¬H G r 2 3)
theorem combine
    (p0 : D G r 1 0 → D G r 1 0 → D G r 1 0 → False)
    (p1 : H G r 0 1 → H G r 0 1 → H G r 0 1 → False)
    (p2 : D G r 0 1 → D G r 0 2 → D G r 0 1 → False)
    (p3 : D G r 0 1 → D G r 1 3 → D G r 0 1 → False)
    (p4 : D G r 0 1 → D G r 2 0 → D G r 0 1 → False)
    (p5 : D G r 0 1 → D G r 2 1 → D G r 0 1 → False)
    (p6 : D G r 0 1 → H G r 0 2 → D G r 0 1 → False)
    (p7 : D G r 0 1 → H G r 1 2 → D G r 0 1 → False)
    (p8 : D G r 0 2 → D G r 1 2 → D G r 0 2 → False)
    (p9 : D G r 0 2 → D G r 2 1 → D G r 0 2 → False)
    (p10 : D G r 0 2 → H G r 1 2 → D G r 0 2 → False)
    (p11 : D G r 0 3 → D G r 1 3 → D G r 0 3 → False)
    (p12 : D G r 0 3 → D G r 3 1 → D G r 0 3 → False)
    (p13 : D G r 0 3 → H G r 1 3 → D G r 0 3 → False)
    (p14 : D G r 1 2 → D G r 2 0 → D G r 1 2 → False)
    (p15 : D G r 1 2 → H G r 0 2 → D G r 1 2 → False)
    (p16 : D G r 1 3 → H G r 0 3 → D G r 1 3 → False)
    (p17 : D G r 2 0 → D G r 2 1 → D G r 2 0 → False)
    (p18 : D G r 2 0 → H G r 1 2 → D G r 2 0 → False)
    (p19 : D G r 2 1 → H G r 0 2 → D G r 2 1 → False)
    (p20 : H G r 0 2 → H G r 1 2 → H G r 0 2 → False)
    (p21 : H G r 0 3 → H G r 1 3 → H G r 0 3 → False)
    (p22 : D G r 0 1 → D G r 0 3 → D G r 2 3 → False)
    (p23 : D G r 0 1 → D G r 0 3 → H G r 2 3 → False)
    (p24 : D G r 0 1 → D G r 1 2 → D G r 2 3 → False)
    (p25 : D G r 0 1 → D G r 2 3 → H G r 0 3 → False)
    (p26 : D G r 0 1 → D G r 2 3 → H G r 1 3 → False)
    (p27 : D G r 0 1 → H G r 0 3 → H G r 2 3 → False)
    (p28 : D G r 0 1 → H G r 1 3 → H G r 2 3 → False)
    (p29 : D G r 0 2 → D G r 1 3 → D G r 2 3 → False)
    (p30 : D G r 0 2 → D G r 1 3 → H G r 2 3 → False)
    (p31 : D G r 0 2 → D G r 2 3 → D G r 3 1 → False)
    (p32 : D G r 0 2 → D G r 2 3 → H G r 1 3 → False)
    (p33 : D G r 0 2 → H G r 1 3 → H G r 2 3 → False)
    (p34 : D G r 0 3 → D G r 1 2 → D G r 2 3 → False)
    (p35 : D G r 0 3 → D G r 1 2 → H G r 2 3 → False)
    (p36 : D G r 0 3 → D G r 2 1 → D G r 2 3 → False)
    (p37 : D G r 0 3 → D G r 2 1 → D G r 3 2 → False)
    (p38 : D G r 0 3 → D G r 2 1 → H G r 2 3 → False)
    (p39 : D G r 0 3 → D G r 2 3 → H G r 1 2 → False)
    (p40 : D G r 0 3 → H G r 1 2 → H G r 2 3 → False)
    (p41 : D G r 1 2 → D G r 2 3 → H G r 0 3 → False)
    (p42 : D G r 1 2 → H G r 0 3 → H G r 2 3 → False)
    (p43 : D G r 1 3 → D G r 2 0 → D G r 2 3 → False)
    (p44 : D G r 1 3 → D G r 2 0 → H G r 2 3 → False)
    (p45 : D G r 1 3 → D G r 2 3 → H G r 0 2 → False)
    (p46 : D G r 1 3 → H G r 0 2 → H G r 2 3 → False)
    (p47 : D G r 2 0 → D G r 2 3 → H G r 1 3 → False)
    (p48 : D G r 2 0 → H G r 1 3 → H G r 2 3 → False)
    (p49 : D G r 2 1 → D G r 2 3 → H G r 0 3 → False)
    (p50 : D G r 2 1 → H G r 0 3 → H G r 2 3 → False)
    (p51 : D G r 2 3 → H G r 0 2 → H G r 1 3 → False)
    (p52 : D G r 2 3 → H G r 0 3 → H G r 1 2 → False)
    (p53 : H G r 0 2 → H G r 1 3 → H G r 2 3 → False)
    (p54 : H G r 0 3 → H G r 1 2 → H G r 2 3 → False)
    : Cuts G r := by
  unfold Cuts
  by_cases h_ty : D G r 0 1
  · by_cases h_ab : D G r 2 3
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(fun x => p2 h_ty x h_ty),
        (fun x => p22 h_ty x h_ab),
        (fun x => p0 x x x),
        (fun x => p24 h_ty x h_ab),
        (fun x => p3 h_ty x h_ty),
        (fun x => p4 h_ty x h_ty),
        (fun x => p5 h_ty x h_ty),
        (fun x => p1 x x x),
        (fun x => p6 h_ty x h_ty),
        (fun x => p25 h_ty h_ab x),
        (fun x => p7 h_ty x h_ty),
        (fun x => p26 h_ty h_ab x)⟩)))
    · by_cases h_ahb : H G r 2 3
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(fun x => p2 h_ty x h_ty),
          (fun x => p23 h_ty x h_ahb),
          (fun x => p0 x x x),
          (fun x => p3 h_ty x h_ty),
          (fun x => p4 h_ty x h_ty),
          (fun x => p5 h_ty x h_ty),
          h_ab,
          (fun x => p1 x x x),
          (fun x => p6 h_ty x h_ty),
          (fun x => p27 h_ty x h_ahb),
          (fun x => p7 h_ty x h_ty),
          (fun x => p28 h_ty x h_ahb)⟩))))))))
      · by_cases h_tb : D G r 0 3
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(fun x => p2 h_ty x h_ty),
            (fun x => p0 x x x),
            (fun x => p11 h_tb x h_tb),
            (fun x => p4 h_ty x h_ty),
            (fun x => p5 h_ty x h_ty),
            h_ab,
            (fun x => p12 h_tb x h_tb),
            (fun x => p1 x x x),
            (fun x => p6 h_ty x h_ty),
            (fun x => p7 h_ty x h_ty),
            (fun x => p13 h_tb x h_tb),
            h_ahb⟩)))))))))))
        · by_cases h_thb : H G r 0 3
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(fun x => p2 h_ty x h_ty),
              h_tb,
              (fun x => p0 x x x),
              (fun x => p16 x h_thb x),
              (fun x => p4 h_ty x h_ty),
              (fun x => p5 h_ty x h_ty),
              h_ab,
              (fun x => p1 x x x),
              (fun x => p6 h_ty x h_ty),
              (fun x => p7 h_ty x h_ty),
              (fun x => p21 h_thb x h_thb),
              h_ahb⟩)))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(fun x => p2 h_ty x h_ty),
              h_tb,
              (fun x => p0 x x x),
              (fun x => p3 h_ty x h_ty),
              (fun x => p4 h_ty x h_ty),
              (fun x => p5 h_ty x h_ty),
              h_ab,
              (fun x => p1 x x x),
              (fun x => p6 h_ty x h_ty),
              h_thb,
              (fun x => p7 h_ty x h_ty),
              h_ahb⟩))))))))))
  · by_cases h_tb : D G r 0 3
    · by_cases h_ay : D G r 2 1
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h_ty,
          (fun x => p9 x h_ay x),
          (fun x => p0 x x x),
          (fun x => p11 h_tb x h_tb),
          (fun x => p17 x h_ay x),
          (fun x => p36 h_tb h_ay x),
          (fun x => p12 h_tb x h_tb),
          (fun x => p37 h_tb h_ay x),
          (fun x => p1 x x x),
          (fun x => p19 h_ay x h_ay),
          (fun x => p13 h_tb x h_tb),
          (fun x => p38 h_tb h_ay x)⟩)))))))
      · by_cases h_ya : D G r 1 2
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨h_ty,
            (fun x => p8 x h_ya x),
            (fun x => p0 x x x),
            (fun x => p11 h_tb x h_tb),
            (fun x => p14 h_ya x h_ya),
            h_ay,
            (fun x => p34 h_tb h_ya x),
            (fun x => p12 h_tb x h_tb),
            (fun x => p1 x x x),
            (fun x => p15 h_ya x h_ya),
            (fun x => p13 h_tb x h_tb),
            (fun x => p35 h_tb h_ya x)⟩))))))))))))
        · by_cases h_yha : H G r 1 2
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨h_ty,
              (fun x => p10 x h_yha x),
              (fun x => p0 x x x),
              (fun x => p11 h_tb x h_tb),
              (fun x => p18 x h_yha x),
              h_ay,
              (fun x => p39 h_tb x h_yha),
              (fun x => p12 h_tb x h_tb),
              (fun x => p1 x x x),
              (fun x => p20 x h_yha x),
              (fun x => p13 h_tb x h_tb),
              (fun x => p40 h_tb h_yha x)⟩))))))))))))
          · exact Or.inr (Or.inl ⟨h_ty,
              (fun x => p0 x x x),
              h_ya,
              (fun x => p11 h_tb x h_tb),
              h_ay,
              (fun x => p12 h_tb x h_tb),
              (fun x => p1 x x x),
              h_yha,
              (fun x => p13 h_tb x h_tb)⟩)
    · by_cases h_ta : D G r 0 2
      · by_cases h_ab : D G r 2 3
        · exact Or.inr (Or.inl ⟨h_ty,
            (fun x => p0 x x x),
            (fun x => p8 h_ta x h_ta),
            (fun x => p29 h_ta x h_ab),
            (fun x => p9 h_ta x h_ta),
            (fun x => p31 h_ta h_ab x),
            (fun x => p1 x x x),
            (fun x => p10 h_ta x h_ta),
            (fun x => p32 h_ta h_ab x)⟩)
        · by_cases h_ahb : H G r 2 3
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h_ty,
              h_tb,
              (fun x => p0 x x x),
              (fun x => p8 h_ta x h_ta),
              (fun x => p30 h_ta x h_ahb),
              (fun x => p9 h_ta x h_ta),
              h_ab,
              (fun x => p1 x x x),
              (fun x => p10 h_ta x h_ta),
              (fun x => p33 h_ta x h_ahb)⟩))))
          · by_cases h_thb : H G r 0 3
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h_ty,
                h_tb,
                (fun x => p0 x x x),
                (fun x => p8 h_ta x h_ta),
                (fun x => p16 x h_thb x),
                (fun x => p9 h_ta x h_ta),
                h_ab,
                (fun x => p1 x x x),
                (fun x => p10 h_ta x h_ta),
                (fun x => p21 h_thb x h_thb)⟩))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h_ty,
                h_tb,
                (fun x => p0 x x x),
                (fun x => p8 h_ta x h_ta),
                (fun x => p9 h_ta x h_ta),
                h_ab,
                (fun x => p1 x x x),
                h_thb,
                (fun x => p10 h_ta x h_ta),
                h_ahb⟩)))))
      · by_cases h_at : D G r 2 0
        · by_cases h_yb : D G r 1 3
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h_ty,
              h_tb,
              (fun x => p0 x x x),
              (fun x => p14 x h_at x),
              (fun x => p17 h_at x h_at),
              (fun x => p43 h_yb h_at x),
              (fun x => p1 x x x),
              (fun x => p16 h_yb x h_yb),
              (fun x => p18 h_at x h_at),
              (fun x => p44 h_yb h_at x)⟩)))))
          · by_cases h_yhb : H G r 1 3
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h_ty,
                h_tb,
                (fun x => p0 x x x),
                (fun x => p14 x h_at x),
                (fun x => p17 h_at x h_at),
                (fun x => p47 h_at x h_yhb),
                (fun x => p1 x x x),
                (fun x => p21 x h_yhb x),
                (fun x => p18 h_at x h_at),
                (fun x => p48 h_at h_yhb x)⟩)))))
            · exact Or.inl ⟨h_ty,
                h_ta,
                h_tb,
                (fun x => p0 x x x),
                (fun x => p14 x h_at x),
                h_yb,
                (fun x => p17 h_at x h_at),
                (fun x => p1 x x x),
                (fun x => p18 h_at x h_at),
                h_yhb⟩
        · by_cases h_tha : H G r 0 2
          · by_cases h_yb : D G r 1 3
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h_ty,
                h_tb,
                (fun x => p0 x x x),
                (fun x => p15 x h_tha x),
                (fun x => p19 x h_tha x),
                (fun x => p45 h_yb x h_tha),
                (fun x => p1 x x x),
                (fun x => p16 h_yb x h_yb),
                (fun x => p20 h_tha x h_tha),
                (fun x => p46 h_yb h_tha x)⟩)))))
            · by_cases h_yhb : H G r 1 3
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h_ty,
                  h_tb,
                  (fun x => p0 x x x),
                  (fun x => p15 x h_tha x),
                  (fun x => p19 x h_tha x),
                  (fun x => p51 x h_tha h_yhb),
                  (fun x => p1 x x x),
                  (fun x => p21 x h_yhb x),
                  (fun x => p20 h_tha x h_tha),
                  (fun x => p53 h_tha h_yhb x)⟩)))))
              · exact Or.inl ⟨h_ty,
                  h_ta,
                  h_tb,
                  (fun x => p0 x x x),
                  (fun x => p15 x h_tha x),
                  h_yb,
                  (fun x => p19 x h_tha x),
                  (fun x => p1 x x x),
                  (fun x => p20 h_tha x h_tha),
                  h_yhb⟩
          · by_cases h_thb : H G r 0 3
            · by_cases h_ab : D G r 2 3
              · exact Or.inl ⟨h_ty,
                  h_ta,
                  h_tb,
                  (fun x => p0 x x x),
                  (fun x => p41 x h_ab h_thb),
                  (fun x => p16 x h_thb x),
                  (fun x => p49 x h_ab h_thb),
                  (fun x => p1 x x x),
                  (fun x => p52 h_ab h_thb x),
                  (fun x => p21 h_thb x h_thb)⟩
              · by_cases h_ahb : H G r 2 3
                · exact Or.inl ⟨h_ty,
                    h_ta,
                    h_tb,
                    (fun x => p0 x x x),
                    (fun x => p42 x h_thb h_ahb),
                    (fun x => p16 x h_thb x),
                    (fun x => p50 x h_thb h_ahb),
                    (fun x => p1 x x x),
                    (fun x => p54 h_thb x h_ahb),
                    (fun x => p21 h_thb x h_thb)⟩
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h_ty,
                    h_ta,
                    h_tb,
                    (fun x => p0 x x x),
                    (fun x => p16 x h_thb x),
                    h_at,
                    h_ab,
                    (fun x => p1 x x x),
                    h_tha,
                    (fun x => p21 h_thb x h_thb),
                    h_ahb⟩))))))
            · exact Or.inr (Or.inr (Or.inl ⟨h_ty,
                h_ta,
                h_tb,
                (fun x => p0 x x x),
                h_at,
                (fun x => p1 x x x),
                h_tha,
                h_thb⟩))

theorem criterion (hr : Function.Injective r) (h : Cuts G r) : C.Holds G r := by
  simp [C,Crit.Holds,Mut.graph]
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h
  ·
    have h1 : Good G r ∅ ∅ (paint 0 0 1 1) := by
      simp +decide [Good,allR,paint]
      grind only [H.flip]
    have h2 : Good G r {0} {3} (paint 1 2 1 1) := by
      simp +decide [Good,allR,paint]
      grind only [H.flip]
    have h3 : Good G r ∅ {3} (paint 0 2 1 1) := by
      simp +decide [Good,allR,paint]
      grind only [H.flip]
    exact ⟨.inl ⟨(notAnc hr (paint 0 0 1 1) (by decide) (by decide) h1),
      (by simpa using sep hr {0} {3} 0 1 (paint 1 2 1 1) (by decide) (by decide) (by decide) (by decide) h2)⟩,
      .inr (by simpa using sep hr ∅ {3} 2 1 (paint 0 2 1 1) (by decide) (by decide) (by decide) (by decide) h3)⟩
  ·
    have h1 : Good G r {0} ∅ (paint 1 2 1 1) := by
      simp +decide [Good,allR,paint]
      grind only [H.flip]
    have h2 : Good G r ∅ {0} (paint 2 1 2 2) := by
      simp +decide [Good,allR,paint]
      grind only [H.flip]
    have h3 : Good G r ∅ {3} (paint 1 2 1 1) := by
      simp +decide [Good,allR,paint]
      grind only [H.flip]
    exact ⟨.inr ⟨(by simpa using sep hr {0} ∅ 0 1 (paint 1 2 1 1) (by decide) (by decide) (by decide) (by decide) h1),
      (by simpa using sep hr ∅ {0} 1 3 (paint 2 1 2 2) (by decide) (by decide) (by decide) (by decide) h2)⟩,
      .inr (by simpa using sep hr ∅ {3} 2 1 (paint 1 2 1 1) (by decide) (by decide) (by decide) (by decide) h3)⟩
  ·
    have h1 : Good G r ∅ ∅ (paint 0 1 1 1) := by
      simp +decide [Good,allR,paint]
      grind only [H.flip]
    have h2 : Good G r {0} {3} (paint 1 2 2 2) := by
      simp +decide [Good,allR,paint]
      grind only [H.flip]
    have h3 : Good G r ∅ {3,1} (paint 1 2 2 2) := by
      simp +decide [Good,allR,paint]
      grind only [H.flip]
    exact ⟨.inl ⟨(notAnc hr (paint 0 1 1 1) (by decide) (by decide) h1),
      (by simpa using sep hr {0} {3} 0 1 (paint 1 2 2 2) (by decide) (by decide) (by decide) (by decide) h2)⟩,
      .inl (by simpa using sep hr ∅ {3,1} 0 2 (paint 1 2 2 2) (by decide) (by decide) (by decide) (by decide) h3)⟩
  ·
    have h1 : Good G r ∅ ∅ (paint 0 0 1 1) := by
      simp +decide [Good,allR,paint]
      grind only [H.flip]
    have h2 : Good G r {0} {3} (paint 1 2 1 1) := by
      simp +decide [Good,allR,paint]
      grind only [H.flip]
    have h3 : Good G r ∅ {3,1} (paint 1 1 2 2) := by
      simp +decide [Good,allR,paint]
      grind only [H.flip]
    exact ⟨.inl ⟨(notAnc hr (paint 0 0 1 1) (by decide) (by decide) h1),
      (by simpa using sep hr {0} {3} 0 1 (paint 1 2 1 1) (by decide) (by decide) (by decide) (by decide) h2)⟩,
      .inl (by simpa using sep hr ∅ {3,1} 0 2 (paint 1 1 2 2) (by decide) (by decide) (by decide) (by decide) h3)⟩
  ·
    have h1 : Good G r ∅ ∅ (paint 0 0 0 1) := by
      simp +decide [Good,allR,paint]
      grind only [H.flip]
    have h2 : Good G r {0} {3} (paint 1 2 1 1) := by
      simp +decide [Good,allR,paint]
      grind only [H.flip]
    have h3 : Good G r ∅ {3} (paint 1 2 1 1) := by
      simp +decide [Good,allR,paint]
      grind only [H.flip]
    exact ⟨.inl ⟨(notAnc hr (paint 0 0 0 1) (by decide) (by decide) h1),
      (by simpa using sep hr {0} {3} 0 1 (paint 1 2 1 1) (by decide) (by decide) (by decide) (by decide) h2)⟩,
      .inr (by simpa using sep hr ∅ {3} 2 1 (paint 1 2 1 1) (by decide) (by decide) (by decide) (by decide) h3)⟩
  ·
    have h1 : Good G r ∅ ∅ (paint 0 1 0 1) := by
      simp +decide [Good,allR,paint]
      grind only [H.flip]
    have h2 : Good G r {0} {3} (paint 1 2 1 2) := by
      simp +decide [Good,allR,paint]
      grind only [H.flip]
    have h3 : Good G r ∅ {3} (paint 1 2 1 2) := by
      simp +decide [Good,allR,paint]
      grind only [H.flip]
    exact ⟨.inl ⟨(notAnc hr (paint 0 1 0 1) (by decide) (by decide) h1),
      (by simpa using sep hr {0} {3} 0 1 (paint 1 2 1 2) (by decide) (by decide) (by decide) (by decide) h2)⟩,
      .inr (by simpa using sep hr ∅ {3} 2 1 (paint 1 2 1 2) (by decide) (by decide) (by decide) (by decide) h3)⟩
  ·
    have h1 : Good G r ∅ ∅ (paint 0 0 0 1) := by
      simp +decide [Good,allR,paint]
      grind only [H.flip]
    have h2 : Good G r {0} {3} (paint 1 2 2 1) := by
      simp +decide [Good,allR,paint]
      grind only [H.flip]
    have h3 : Good G r ∅ {3,1} (paint 1 2 2 1) := by
      simp +decide [Good,allR,paint]
      grind only [H.flip]
    exact ⟨.inl ⟨(notAnc hr (paint 0 0 0 1) (by decide) (by decide) h1),
      (by simpa using sep hr {0} {3} 0 1 (paint 1 2 2 1) (by decide) (by decide) (by decide) (by decide) h2)⟩,
      .inl (by simpa using sep hr ∅ {3,1} 0 2 (paint 1 2 2 1) (by decide) (by decide) (by decide) (by decide) h3)⟩
  ·
    have h1 : Good G r {0} ∅ (paint 1 2 2 1) := by
      simp +decide [Good,allR,paint]
      grind only [H.flip]
    have h2 : Good G r ∅ {0} (paint 2 1 1 2) := by
      simp +decide [Good,allR,paint]
      grind only [H.flip]
    have h3 : Good G r ∅ {3,1} (paint 1 2 2 1) := by
      simp +decide [Good,allR,paint]
      grind only [H.flip]
    exact ⟨.inr ⟨(by simpa using sep hr {0} ∅ 0 1 (paint 1 2 2 1) (by decide) (by decide) (by decide) (by decide) h1),
      (by simpa using sep hr ∅ {0} 1 3 (paint 2 1 1 2) (by decide) (by decide) (by decide) (by decide) h2)⟩,
      .inl (by simpa using sep hr ∅ {3,1} 0 2 (paint 1 2 2 1) (by decide) (by decide) (by decide) (by decide) h3)⟩
  ·
    have h1 : Good G r ∅ ∅ (paint 0 0 0 1) := by
      simp +decide [Good,allR,paint]
      grind only [H.flip]
    have h2 : Good G r {0} {3} (paint 1 2 0 1) := by
      simp +decide [Good,allR,paint]
      grind only [H.flip]
    have h3 : Good G r ∅ {3,1} (paint 1 1 2 2) := by
      simp +decide [Good,allR,paint]
      grind only [H.flip]
    exact ⟨.inl ⟨(notAnc hr (paint 0 0 0 1) (by decide) (by decide) h1),
      (by simpa using sep hr {0} {3} 0 1 (paint 1 2 0 1) (by decide) (by decide) (by decide) (by decide) h2)⟩,
      .inl (by simpa using sep hr ∅ {3,1} 0 2 (paint 1 1 2 2) (by decide) (by decide) (by decide) (by decide) h3)⟩
  ·
    have h1 : Good G r ∅ ∅ (paint 0 0 0 1) := by
      simp +decide [Good,allR,paint]
      grind only [H.flip]
    have h2 : Good G r {0} {3} (paint 1 2 0 1) := by
      simp +decide [Good,allR,paint]
      grind only [H.flip]
    have h3 : Good G r ∅ {3,1} (paint 1 1 2 1) := by
      simp +decide [Good,allR,paint]
      grind only [H.flip]
    exact ⟨.inl ⟨(notAnc hr (paint 0 0 0 1) (by decide) (by decide) h1),
      (by simpa using sep hr {0} {3} 0 1 (paint 1 2 0 1) (by decide) (by decide) (by decide) (by decide) h2)⟩,
      .inl (by simpa using sep hr ∅ {3,1} 0 2 (paint 1 1 2 1) (by decide) (by decide) (by decide) (by decide) h3)⟩
  ·
    have h1 : Good G r ∅ ∅ (paint 0 0 0 1) := by
      simp +decide [Good,allR,paint]
      grind only [H.flip]
    have h2 : Good G r {0} {3} (paint 1 2 0 2) := by
      simp +decide [Good,allR,paint]
      grind only [H.flip]
    have h3 : Good G r ∅ {3,1} (paint 1 1 2 1) := by
      simp +decide [Good,allR,paint]
      grind only [H.flip]
    exact ⟨.inl ⟨(notAnc hr (paint 0 0 0 1) (by decide) (by decide) h1),
      (by simpa using sep hr {0} {3} 0 1 (paint 1 2 0 2) (by decide) (by decide) (by decide) (by decide) h2)⟩,
      .inl (by simpa using sep hr ∅ {3,1} 0 2 (paint 1 1 2 1) (by decide) (by decide) (by decide) (by decide) h3)⟩
  ·
    have h1 : Good G r {0} ∅ (paint 1 2 0 1) := by
      simp +decide [Good,allR,paint]
      grind only [H.flip]
    have h2 : Good G r ∅ {0} (paint 2 1 0 2) := by
      simp +decide [Good,allR,paint]
      grind only [H.flip]
    have h3 : Good G r ∅ {3,1} (paint 1 1 2 1) := by
      simp +decide [Good,allR,paint]
      grind only [H.flip]
    exact ⟨.inr ⟨(by simpa using sep hr {0} ∅ 0 1 (paint 1 2 0 1) (by decide) (by decide) (by decide) (by decide) h1),
      (by simpa using sep hr ∅ {0} 1 3 (paint 2 1 0 2) (by decide) (by decide) (by decide) (by decide) h2)⟩,
      .inl (by simpa using sep hr ∅ {3,1} 0 2 (paint 1 1 2 1) (by decide) (by decide) (by decide) (by decide) h3)⟩
  ·
    have h1 : Good G r {0} ∅ (paint 1 2 0 1) := by
      simp +decide [Good,allR,paint]
      grind only [H.flip]
    have h2 : Good G r ∅ {0} (paint 2 1 0 2) := by
      simp +decide [Good,allR,paint]
      grind only [H.flip]
    have h3 : Good G r ∅ {3,1} (paint 1 2 2 1) := by
      simp +decide [Good,allR,paint]
      grind only [H.flip]
    exact ⟨.inr ⟨(by simpa using sep hr {0} ∅ 0 1 (paint 1 2 0 1) (by decide) (by decide) (by decide) (by decide) h1),
      (by simpa using sep hr ∅ {0} 1 3 (paint 2 1 0 2) (by decide) (by decide) (by decide) (by decide) h2)⟩,
      .inl (by simpa using sep hr ∅ {3,1} 0 2 (paint 1 2 2 1) (by decide) (by decide) (by decide) (by decide) h3)⟩
-- Each test compares exact rational probabilities at T = Y = true.
-- Repeating a directed signal just increases its weight. Repeating a
-- fork uses another independent bit at the same permitted origin.
theorem test0 : bad (tri (dir 1 0) (dir 1 0) (dir 1 0)) := by unfold bad; decide +kernel
theorem test1 : bad (tri (fork 0 1) (fork 0 1) (fork 0 1)) := by unfold bad; decide +kernel
theorem test2 : bad (tri (dir 0 1) (dir 0 2) (dir 0 1)) := by unfold bad; decide +kernel
theorem test3 : bad (tri (dir 0 1) (dir 1 3) (dir 0 1)) := by unfold bad; decide +kernel
theorem test4 : bad (tri (dir 0 1) (dir 2 0) (dir 0 1)) := by unfold bad; decide +kernel
theorem test5 : bad (tri (dir 0 1) (dir 2 1) (dir 0 1)) := by unfold bad; decide +kernel
theorem test6 : bad (tri (dir 0 1) (fork 0 2) (dir 0 1)) := by unfold bad; decide +kernel
theorem test7 : bad (tri (dir 0 1) (fork 1 2) (dir 0 1)) := by unfold bad; decide +kernel
theorem test8 : bad (tri (dir 0 2) (dir 1 2) (dir 0 2)) := by unfold bad; decide +kernel
theorem test9 : bad (tri (dir 0 2) (dir 2 1) (dir 0 2)) := by unfold bad; decide +kernel
theorem test10 : bad (tri (dir 0 2) (fork 1 2) (dir 0 2)) := by unfold bad; decide +kernel
theorem test11 : bad (tri (dir 0 3) (dir 1 3) (dir 0 3)) := by unfold bad; decide +kernel
theorem test12 : bad (tri (dir 0 3) (dir 3 1) (dir 0 3)) := by unfold bad; decide +kernel
theorem test13 : bad (tri (dir 0 3) (fork 1 3) (dir 0 3)) := by unfold bad; decide +kernel
theorem test14 : bad (tri (dir 1 2) (dir 2 0) (dir 1 2)) := by unfold bad; decide +kernel
theorem test15 : bad (tri (dir 1 2) (fork 0 2) (dir 1 2)) := by unfold bad; decide +kernel
theorem test16 : bad (tri (dir 1 3) (fork 0 3) (dir 1 3)) := by unfold bad; decide +kernel
theorem test17 : bad (tri (dir 2 0) (dir 2 1) (dir 2 0)) := by unfold bad; decide +kernel
theorem test18 : bad (tri (dir 2 0) (fork 1 2) (dir 2 0)) := by unfold bad; decide +kernel
theorem test19 : bad (tri (dir 2 1) (fork 0 2) (dir 2 1)) := by unfold bad; decide +kernel
theorem test20 : bad (tri (fork 0 2) (fork 1 2) (fork 0 2)) := by unfold bad; decide +kernel
theorem test21 : bad (tri (fork 0 3) (fork 1 3) (fork 0 3)) := by unfold bad; decide +kernel
theorem test22 : bad (tri (dir 0 1) (dir 0 3) (dir 2 3)) := by unfold bad; decide +kernel
theorem test23 : bad (tri (dir 0 1) (dir 0 3) (fork 2 3)) := by unfold bad; decide +kernel
theorem test24 : bad (tri (dir 0 1) (dir 1 2) (dir 2 3)) := by unfold bad; decide +kernel
theorem test25 : bad (tri (dir 0 1) (dir 2 3) (fork 0 3)) := by unfold bad; decide +kernel
theorem test26 : bad (tri (dir 0 1) (dir 2 3) (fork 1 3)) := by unfold bad; decide +kernel
theorem test27 : bad (tri (dir 0 1) (fork 0 3) (fork 2 3)) := by unfold bad; decide +kernel
theorem test28 : bad (tri (dir 0 1) (fork 1 3) (fork 2 3)) := by unfold bad; decide +kernel
theorem test29 : bad (tri (dir 0 2) (dir 1 3) (dir 2 3)) := by unfold bad; decide +kernel
theorem test30 : bad (tri (dir 0 2) (dir 1 3) (fork 2 3)) := by unfold bad; decide +kernel
theorem test31 : bad (tri (dir 0 2) (dir 2 3) (dir 3 1)) := by unfold bad; decide +kernel
theorem test32 : bad (tri (dir 0 2) (dir 2 3) (fork 1 3)) := by unfold bad; decide +kernel
theorem test33 : bad (tri (dir 0 2) (fork 1 3) (fork 2 3)) := by unfold bad; decide +kernel
theorem test34 : bad (tri (dir 0 3) (dir 1 2) (dir 2 3)) := by unfold bad; decide +kernel
theorem test35 : bad (tri (dir 0 3) (dir 1 2) (fork 2 3)) := by unfold bad; decide +kernel
theorem test36 : bad (tri (dir 0 3) (dir 2 1) (dir 2 3)) := by unfold bad; decide +kernel
theorem test37 : bad (tri (dir 0 3) (dir 2 1) (dir 3 2)) := by unfold bad; decide +kernel
theorem test38 : bad (tri (dir 0 3) (dir 2 1) (fork 2 3)) := by unfold bad; decide +kernel
theorem test39 : bad (tri (dir 0 3) (dir 2 3) (fork 1 2)) := by unfold bad; decide +kernel
theorem test40 : bad (tri (dir 0 3) (fork 1 2) (fork 2 3)) := by unfold bad; decide +kernel
theorem test41 : bad (tri (dir 1 2) (dir 2 3) (fork 0 3)) := by unfold bad; decide +kernel
theorem test42 : bad (tri (dir 1 2) (fork 0 3) (fork 2 3)) := by unfold bad; decide +kernel
theorem test43 : bad (tri (dir 1 3) (dir 2 0) (dir 2 3)) := by unfold bad; decide +kernel
theorem test44 : bad (tri (dir 1 3) (dir 2 0) (fork 2 3)) := by unfold bad; decide +kernel
theorem test45 : bad (tri (dir 1 3) (dir 2 3) (fork 0 2)) := by unfold bad; decide +kernel
theorem test46 : bad (tri (dir 1 3) (fork 0 2) (fork 2 3)) := by unfold bad; decide +kernel
theorem test47 : bad (tri (dir 2 0) (dir 2 3) (fork 1 3)) := by unfold bad; decide +kernel
theorem test48 : bad (tri (dir 2 0) (fork 1 3) (fork 2 3)) := by unfold bad; decide +kernel
theorem test49 : bad (tri (dir 2 1) (dir 2 3) (fork 0 3)) := by unfold bad; decide +kernel
theorem test50 : bad (tri (dir 2 1) (fork 0 3) (fork 2 3)) := by unfold bad; decide +kernel
theorem test51 : bad (tri (dir 2 3) (fork 0 2) (fork 1 3)) := by unfold bad; decide +kernel
theorem test52 : bad (tri (dir 2 3) (fork 0 3) (fork 1 2)) := by unfold bad; decide +kernel
theorem test53 : bad (tri (fork 0 2) (fork 1 3) (fork 2 3)) := by unfold bad; decide +kernel
theorem test54 : bad (tri (fork 0 3) (fork 1 2) (fork 2 3)) := by unfold bad; decide +kernel

theorem necessary : Formula.Necessary F C := by
  intro n G hG r hr hv
  apply criterion hr
  exact combine
    (exclude3 hG hr hv test0)
    (exclude3 hG hr hv test1)
    (exclude3 hG hr hv test2)
    (exclude3 hG hr hv test3)
    (exclude3 hG hr hv test4)
    (exclude3 hG hr hv test5)
    (exclude3 hG hr hv test6)
    (exclude3 hG hr hv test7)
    (exclude3 hG hr hv test8)
    (exclude3 hG hr hv test9)
    (exclude3 hG hr hv test10)
    (exclude3 hG hr hv test11)
    (exclude3 hG hr hv test12)
    (exclude3 hG hr hv test13)
    (exclude3 hG hr hv test14)
    (exclude3 hG hr hv test15)
    (exclude3 hG hr hv test16)
    (exclude3 hG hr hv test17)
    (exclude3 hG hr hv test18)
    (exclude3 hG hr hv test19)
    (exclude3 hG hr hv test20)
    (exclude3 hG hr hv test21)
    (exclude3 hG hr hv test22)
    (exclude3 hG hr hv test23)
    (exclude3 hG hr hv test24)
    (exclude3 hG hr hv test25)
    (exclude3 hG hr hv test26)
    (exclude3 hG hr hv test27)
    (exclude3 hG hr hv test28)
    (exclude3 hG hr hv test29)
    (exclude3 hG hr hv test30)
    (exclude3 hG hr hv test31)
    (exclude3 hG hr hv test32)
    (exclude3 hG hr hv test33)
    (exclude3 hG hr hv test34)
    (exclude3 hG hr hv test35)
    (exclude3 hG hr hv test36)
    (exclude3 hG hr hv test37)
    (exclude3 hG hr hv test38)
    (exclude3 hG hr hv test39)
    (exclude3 hG hr hv test40)
    (exclude3 hG hr hv test41)
    (exclude3 hG hr hv test42)
    (exclude3 hG hr hv test43)
    (exclude3 hG hr hv test44)
    (exclude3 hG hr hv test45)
    (exclude3 hG hr hv test46)
    (exclude3 hG hr hv test47)
    (exclude3 hG hr hv test48)
    (exclude3 hG hr hv test49)
    (exclude3 hG hr hv test50)
    (exclude3 hG hr hv test51)
    (exclude3 hG hr hv test52)
    (exclude3 hG hr hv test53)
    (exclude3 hG hr hv test54)

end

end IdTheory.Discovered.Shape54

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape54.F IdTheory.Discovered.Shape54.C :=
  IdTheory.Discovered.Shape54.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape54.F IdTheory.Discovered.Shape54.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape54.necessary

#print axioms IdTheory.Discovered.Shape54.necessary
