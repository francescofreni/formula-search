import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape55

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b) (P(t | a, b, y) P(y | b)) / ((sum_{y} P(t | a, b, y) P(y | b)))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 ∅) (.div (.mul (.prob 0 {1, 2, 3}) (.prob 1 {3})) (.sum {1} (.mul (.prob 0 {1, 2, 3}) (.prob 1 {3})))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ (({T} ⊥ {A} | {B, Y} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (({T} ⊥ {A} | {B, Y} in G) ∧ ({B} ⊥ {Y} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [1] [2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [2] [3, 1]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))) (.and (.dsep ⟨[], []⟩ [0] [2] [3, 1]) (.and (.dsep ⟨[], []⟩ [3] [1] [0]) (.dsep ⟨[], [0]⟩ [0] [1] [])))))
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

abbrev R := Fin 4
abbrev Bits (k : ℕ) := Fin k → Bool
abbrev Obs := Bits 4

variable {n k : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

-- A nonempty directed path whose internal vertices are outside the roles.
inductive Path (G : Graph (Fin n)) (r : R → Fin n) : Fin n → Fin n → Prop
  | edge {i j} : i ∈ G j → Path G r i j
  | more {i j l} : Path G r i j → j ∉ Set.range r → j ∈ G l → Path G r i l

-- D records a projected directed edge. B records a pair of paths
-- from a common hidden source. The paths may share vertices.
def D (G : Graph (Fin n)) (r : R → Fin n) (i j : R) := Path G r (r i) (r j)
def B (G : Graph (Fin n)) (r : R → Fin n) (i j : R) :=
  ∃ u, u ∉ Set.range r ∧ Path G r u (r i) ∧ Path G r u (r j)

abbrev Space {n : ℕ} (d : Fin n → ℕ) := ∀ i, Fin (d i)
abbrev Table {n : ℕ} (d : Fin n → ℕ) := ∀ i, Space d → Fin (d i) → ℝ
variable {d : Fin n → ℕ}

def law (q : Table d) (cut : Bool) (t : Fin n) (z : Space d) (x : Space d) : ℝ :=
  ∏ i, if cut = true ∧ i = t then (if x i = z i then 1 else 0) else q i x (x i)

theorem law_do (m : Model G (fun i => Fin (d i))) (t : Fin n) (z : Space d) :
    law m.cpt true t z = m.doJoint {t} z := by
  funext x
  unfold law Model.doJoint
  rw [← mul_prod_erase _ _ (mem_univ t)]
  simp only [true_and, ite_true, mem_singleton, forall_eq]
  have h : univ \ ({t} : Finset (Fin n)) = univ.erase t := by ext; simp
  rw [h]
  split
  · rw [one_mul]
    refine prod_congr rfl fun i hi => ?_
    simp [(mem_erase.mp hi).1]
  · simp

def GoodMarg (P : Space d → ℝ) (r : R → Fin n) :=
  ∀ S : Finset R, ∀ x, 0 < marg P (S.image r) x


-- Right continuity at zero suffices to pass from strictly positive
-- conditional tables to deterministic relays. The only inverses needed
-- in this step have strictly positive denominators at zero.
def Near (f : ℝ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℝ, 0 < a → a < δ → |f a - f 0| < ε

namespace Near

variable {f g : ℝ → ℝ}

theorem const (x : ℝ) : Near (fun _ => x) :=
  fun ε he => ⟨1,zero_lt_one,fun _ _ _ => by simpa using he⟩

theorem linear (x y : ℝ) : Near (fun a => (1-a) * x + a / y) := by
  intro ε he
  have hp := add_pos_of_nonneg_of_pos (abs_nonneg (1/y - x)) zero_lt_one
  refine ⟨ε / (|1/y - x| + 1),div_pos he hp,fun a ha h => ?_⟩
  rw [show (1-a)*x+a/y-((1-0)*x+0/y) = a*(1/y-x) by ring, abs_mul, abs_of_pos ha]
  exact lt_trans (mul_lt_mul_of_pos_left (lt_add_one _) ha) ((lt_div_iff₀ hp).mp h)

theorem add (hf : Near f) (hg : Near g) : Near (fun a => f a + g a) := by
  intro ε he
  obtain ⟨d,hd,u⟩ := hf _ (half_pos he)
  obtain ⟨e,he',v⟩ := hg _ (half_pos he)
  refine ⟨min d e,lt_min hd he',fun a ha h => ?_⟩
  obtain ⟨hd',he''⟩ := lt_min_iff.mp h
  rw [show f a + g a - (f 0 + g 0) = (f a - f 0) + (g a - g 0) by ring]
  exact lt_of_le_of_lt (abs_add_le _ _)
    ((add_lt_add (u a ha hd') (v a ha he'')).trans_eq (add_halves _))

theorem mul (hf : Near f) (hg : Near g) : Near (fun a => f a * g a) := by
  intro ε he
  have pf := add_pos_of_nonneg_of_pos (abs_nonneg (f 0)) zero_lt_one
  have pg := add_pos_of_nonneg_of_pos (abs_nonneg (g 0)) zero_lt_one
  obtain ⟨d,hd,u⟩ := hf _ (lt_min zero_lt_one (div_pos (half_pos he) pg))
  obtain ⟨e,he',v⟩ := hg _ (div_pos (half_pos he) pf)
  refine ⟨min d e,lt_min hd he',fun a ha h => ?_⟩
  obtain ⟨hd',he''⟩ := lt_min_iff.mp h
  obtain ⟨h1,h2⟩ := lt_min_iff.mp (u a ha hd')
  have hf' : |f a| ≤ |f 0| + 1 := by
    have u' := abs_add_le (f a - f 0) (f 0)
    rw [sub_add_cancel] at u'
    linarith
  rw [show f a*g a - f 0*g 0 = (g a - g 0)*f a + (f a - f 0)*g 0 by ring]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul, abs_mul]
  have l := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hf' (abs_nonneg _))
    ((lt_div_iff₀ pf).mp (v a ha he''))
  have r := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (lt_add_one |g 0|).le (abs_nonneg _))
    ((lt_div_iff₀ pg).mp h2)
  exact (add_lt_add l r).trans_eq (add_halves _)

theorem inv (hf : Near f) (h0 : 0 < f 0) : Near (fun a => 1 / f a) := by
  intro ε he
  have hh := half_pos h0
  obtain ⟨d,hd,u⟩ := hf _ (lt_min hh (mul_pos he (mul_pos hh h0)))
  refine ⟨d,hd,fun a ha h => ?_⟩
  obtain ⟨l,r⟩ := lt_min_iff.mp (u a ha h)
  have lo : f 0 / 2 < f a := by linarith [(abs_lt.mp l).1]
  have pa := hh.trans lo
  rw [div_sub_div _ _ pa.ne' h0.ne', one_mul, mul_one, abs_div,
    abs_of_pos (mul_pos pa h0), abs_sub_comm]
  exact (div_lt_iff₀ (mul_pos pa h0)).mpr
    (r.trans (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right lo h0) he))

theorem div (hf : Near f) (hg : Near g) (h0 : 0 < g 0) : Near (fun a => f a / g a) := by
  simpa only [div_eq_mul_inv, one_mul] using hf.mul (hg.inv h0)

theorem sum {α : Type} (S : Finset α) {p : ℝ → α → ℝ}
    (hp : ∀ i ∈ S, Near (fun a => p a i)) : Near (fun a => ∑ i ∈ S, p a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (hp _ (mem_insert_self ..)).add (ih fun j hj => hp j (mem_insert_of_mem hj))

theorem prod {α : Type} (S : Finset α) {p : ℝ → α → ℝ}
    (hp : ∀ i ∈ S, Near (fun a => p a i)) : Near (fun a => ∏ i ∈ S, p a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using const 1
  | @insert i S hi ih =>
    simp only [prod_insert hi]
    exact (hp _ (mem_insert_self ..)).mul (ih fun j hj => hp j (mem_insert_of_mem hj))

theorem agree (hf : Near f) (hg : Near g) (eq : ∀ a : ℝ, 0 < a ∧ a < 1 → f a = g a) :
    f 0 = g 0 := by
  by_contra h
  have hp := half_pos (abs_pos.mpr (sub_ne_zero.mpr h))
  obtain ⟨d,hd,u⟩ := hf _ hp
  obtain ⟨e,he,v⟩ := hg _ hp
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min (lt_min hd he) zero_lt_one)
  obtain ⟨hde,h1⟩ := lt_min_iff.mp ha'
  obtain ⟨hd',he'⟩ := lt_min_iff.mp hde
  have hlt := add_lt_add (u a ha hd') (v a ha he')
  rw [abs_sub_comm (f a), eq a ⟨ha,h1⟩, add_halves] at hlt
  exact (abs_sub_le _ _ _).not_gt hlt

end Near

theorem eval_lim (P : ℝ → Space d → ℝ)
    (hp : ∀ x, Near (fun a => P a x)) (hg : GoodMarg (P 0) r)
    (f : Formula R) (z : Space d) :
    Near (fun a => (f.map r).eval (P a) z) ∧ 0 < (f.map r).eval (P 0) z := by
  induction f generalizing z with
  | prob v S =>
    have hm (U : Finset R) : Near (fun a => marg (P a) (U.image r) z) := by
      exact Near.sum _ (fun i _ => (hp i))
    simp only [Formula.map, Formula.eval_prob, cond, ← image_singleton, ← image_union]
    exact ⟨(hm _).div (hm _) (hg _ _), div_pos (hg _ _) (hg _ _)⟩
  | mul f g h j => exact ⟨(h z).1.mul (j z).1, mul_pos (h z).2 (j z).2⟩
  | div f g h j => exact ⟨(h z).1.div (j z).1 (j z).2, div_pos (h z).2 (j z).2⟩
  | sum S f h =>
    simp only [Formula.map, Formula.eval_sum]
    exact ⟨Near.sum _ (fun i _ => (h i).1),
      sum_pos (fun i _ => (h i).2) ⟨z, by simp⟩⟩

-- Mix each table with a uniform table of weight a. Positivity of the
-- role margins makes the entire nested expression continuous at a = 0.
theorem extend_valid (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (q : Table d)
    (hl : ∀ i x x', (∀ j ∈ G i, x j = x' j) → q i x = q i x')
    (hp : ∀ i x v, 0 ≤ q i x v) (hn : ∀ i x, ∑ v, q i x v = 1)
    (z : Space d) (hg : GoodMarg (law q false (r 0) z) r) :
    (F.map r).eval (law q false (r 0) z) z = marg (law q true (r 0) z) {r 1} z := by
  let w : ℝ → Table d := fun a i x v => (1-a) * q i x v + a / d i
  have w0 : w 0 = q := by funext i x v; simp [w]
  have c (b : Bool) (x : Space d) :
      Near (fun a => law (w a) b (r 0) z x) := by
    unfold law
    apply Near.prod
    intro i _
    by_cases e : b = true ∧ i = r 0
    · simp only [ite_eq_left e]; exact Near.const _
    simp only [ite_eq_right e]
    exact Near.linear _ _
  have leval := (eval_lim (fun a => law (w a) false (r 0) z) (c false)
    (r := r) (by rw [w0]; exact hg) F z).1
  have leff : Near (fun a => marg (law (w a) true (r 0) z) {r 1} z) :=
    Near.sum _ (fun i _ => (c true i))
  rw [← w0]
  apply Near.agree leval leff
  intro a ha
  have hd (i : Fin n) : (0:ℝ) < d i := by exact_mod_cast (z i).pos
  let m : Model G (fun i => Fin (d i)) := {
    cpt := w a
    local_ := by intro i x y he; funext v; simp only [w, hl i x y he]
    pos := fun i x v => add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr ha.2.le) (hp i x v)) (div_pos ha.1 (hd i))
    norm := by
      intro i x
      simp only [w, sum_add_distrib, ← mul_sum, hn, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ (hd i).ne']
      ring }
  have hm := hv d m z
  rw [Model.effect, ← law_do] at hm
  have hj : law (w a) false (r 0) z = m.joint := by
    funext x
    unfold law Model.joint
    simp only [Bool.false_eq_true, false_and, ite_false]
    rfl
  rw [hj]
  exact hm

-- A packet records the four role values and k independent source bits.
-- Each role stores only its own bit. Each hidden vertex stores the
-- coordinates whose sources can reach it without crossing a role.
abbrev Packet (k : ℕ) := Obs × Bits k
variable {s : Fin k → Fin n}

def Sees (G : Graph (Fin n)) (r : R → Fin n) (u i : Fin n) :=
  u = i ∨ (i ∉ Set.range r ∧ Path G r u i)

def mask (G : Graph (Fin n)) (r : R → Fin n) (s : Fin k → Fin n)
    (i : Fin n) (p : Packet k) : Packet k := by
  classical
  exact (fun j => if Sees G r (r j) i then p.1 j else false,
    fun j => if Sees G r (s j) i then p.2 j else false)

structure Code (G : Graph (Fin n)) (r : R → Fin n) (s : Fin k → Fin n)
    (d : Fin n → ℕ) where
  role : ∀ j, Fin (d (r j)) ≃ Bool
  put : Packet k → Space d
  read : ∀ p j, role j (put p (r j)) = p.1 j
  same : ∀ p q i, put p i = put q i ↔ mask G r s i p = mask G r s i q

theorem code_exists (hr : Function.Injective r) (hs : ∀ j, s j ∉ Set.range r) (G : Graph (Fin n)) :
    ∃ d, Nonempty (Code G r s d) := by
  classical
  let d := fun i => if i ∈ Set.range r then Fintype.card Bool else Fintype.card (Packet k)
  let e : ∀ i, i ∈ Set.range r → Fin (d i) ≃ Bool :=
    fun i h => (finCongr (ite_eq_left h : d i = _)).trans (Fintype.equivFin _).symm
  let f : ∀ i, i ∉ Set.range r → Packet k ≃ Fin (d i) :=
    fun i h => (Fintype.equivFin _).trans (finCongr (ite_eq_right h : d i = _).symm)
  let put : Packet k → Space d := fun p i =>
    if h : i ∈ Set.range r then (e i h).symm (p.1 h.choose)
    else (f i h) (mask G r s i p)
  have read (p : Packet k) (j : R) :
      e (r j) (Set.mem_range_self j) (put p (r j)) = p.1 j := by
    have h : r j ∈ Set.range r := Set.mem_range_self j
    simp only [put, dite_eq_left h, Equiv.apply_symm_apply, hr h.choose_spec]
  refine ⟨d, ⟨fun j => e (r j) (Set.mem_range_self j), put, read, ?_⟩⟩
  intro p q i
  by_cases h : i ∈ Set.range r
  · obtain ⟨j,rfl⟩ := h
    have h : r j ∈ Set.range r := Set.mem_range_self j
    rw [← (e (r j) h).injective.eq_iff, read, read]
    constructor
    · intro a
      apply Prod.ext
      · funext l
        simp only [mask, Sees, h, not_true_eq_false, false_and, or_false, hr.eq_iff]
        split
        · subst l; exact a
        · rfl
      · funext l
        have ne : s l ≠ r j := fun e => hs l ⟨j,e.symm⟩
        simp [mask, Sees, h, ne]
    · intro a
      simpa [mask, Sees] using congrArg (fun w : Packet k => w.1 j) a
  · simp only [put, dite_eq_right h, Equiv.apply_eq_iff_eq]

variable (c : Code G r s d)

def Code.get (x : Space d) : Obs := fun i => c.role i (x (r i))

@[simp] theorem Code.get_put (p : Packet k) : c.get (c.put p) = p.1 := funext (c.read p)

theorem Code.info {p q : Packet k} {i u : Fin n} (a : Path G r u i)
    (h : ∀ j ∈ G i, c.put p j = c.put q j) :
    (∀ l, r l = u → p.1 l = q.1 l) ∧ (∀ l, s l = u → p.2 l = q.2 l) := by
  obtain ⟨j,hj,v⟩ : ∃ j ∈ G i, Sees G r u j := by
    cases a with
    | edge e => exact ⟨_,e,.inl rfl⟩
    | more a b e => exact ⟨_,e,.inr ⟨b,a⟩⟩
  have eq := (c.same p q j).mp (h j hj)
  constructor
  · intro l el
    simpa [mask, el, v] using congrArg (fun w : Packet k => w.1 l) eq
  · intro l el
    simpa [mask, el, v] using congrArg (fun w : Packet k => w.2 l) eq

abbrev Seed (s : Fin k → Fin n) (i : Fin n) := {j // s j = i} → Bool

-- Group the random bits by their source vertex. This also handles
-- several projected edges witnessed by the same hidden vertex.
def seeds (s : Fin k → Fin n) : Bits k ≃ (∀ i, Seed s i) where
  toFun z _ j := z j.val
  invFun z j := z (s j) ⟨j,rfl⟩
  left_inv _ := rfl
  right_inv z := by funext i j; rcases j with ⟨j,rfl⟩; rfl

def fits (i : Fin n) (x : Space d) (a : Seed s i) (p : Packet k) :=
  (∀ j ∈ G i, c.put p j = x j) ∧ seeds s p.2 i = a

def pick (f : Packet k → Prop) : Packet k := by
  classical
  exact if h : ∃ p, f p then h.choose else (fun _ => true, fun _ => true)

-- Choose any packet compatible with the parent values and the fresh
-- bits at this vertex. All such packets agree on the coordinates used
-- here. Incompatible inputs still receive a normalized table.
def guess (i : Fin n) (x : Space d) (a : Seed s i) := pick (fits c i x a)

theorem guess_eq (i : Fin n) (x y : Space d) (h : ∀ j ∈ G i, x j = y j) :
    guess c i x = guess c i y := by
  have e : fits c i x = fits c i y := by
    funext a p
    unfold fits
    rw [show (∀ j ∈ G i, c.put p j = x j) ↔ (∀ j ∈ G i, c.put p j = y j) from
      forall₂_congr fun j hj => by rw [h j hj]]
  funext a
  unfold guess
  simp only [e]

theorem guess_spec (i : Fin n) (p : Packet k) :
    fits c i (c.put p) (seeds s p.2 i) (guess c i (c.put p) (seeds s p.2 i)) := by
  have h : ∃ q, fits c i (c.put p) (seeds s p.2 i) q := ⟨p,fun _ _ => rfl,rfl⟩
  simp only [guess, pick, dite_eq_left h]
  exact h.choose_spec

theorem hidden_guess (i : Fin n) (hi : i ∉ Set.range r) (p : Packet k) :
    c.put (guess c i (c.put p) (seeds s p.2 i)) i = c.put p i := by
  have h := guess_spec c i p
  apply (c.same _ _ _).mpr
  apply Prod.ext
  · funext j
    simp only [mask]
    split
    next hv =>
      rcases hv with he | ⟨_,a⟩
      · exact (hi ⟨j,he⟩).elim
      · exact (c.info a h.1).1 j rfl
    rfl
  · funext j
    simp only [mask]
    split
    next hv =>
      rcases hv with he | ⟨_,a⟩
      · exact congrFun h.2 ⟨j,he⟩
      · exact (c.info a h.1).2 j rfl
    rfl

-- The entry at a role is four times its probability of returning true.
abbrev Net (k : ℕ) := R → Packet k → ℕ
def weight (a : ℕ) (b : Bool) := if b then a else 4-a

structure Sound (G : Graph (Fin n)) (r : R → Fin n) (s : Fin k → Fin n) (w : Net k) : Prop where
  bound : ∀ i p, 0 < w i p ∧ w i p < 4
  loc : ∀ i p q, (∀ j, D G r j i → p.1 j = q.1 j) →
    (∀ j, Path G r (s j) (r i) → p.2 j = q.2 j) → w i p = w i q

variable (w : Net k)

def output (j : R) (p : Packet k) (v : Fin (d (r j))) : ℝ :=
  (weight (w j p) (c.role j v) : ℝ) / 4

def channel (i : Fin n) (p : Packet k) (v : Fin (d i)) : ℝ := by
  classical
  exact if h : i ∈ Set.range r then
    (h.choose_spec ▸ output c w h.choose p : Fin (d i) → ℝ) v
    else if v = c.put p i then 1 else 0

theorem channel_hidden (i : Fin n) (hi : i ∉ Set.range r) (p : Packet k) (v : Fin (d i)) :
    channel c w i p v = if v = c.put p i then 1 else 0 := by
  simp only [channel, dite_eq_right hi]

theorem channel_role (hr : Function.Injective r) (j : R) (p : Packet k) :
    channel c w (r j) p = output c w j p := by
  have h : r j ∈ Set.range r := Set.mem_range_self _
  funext v
  simp only [channel, dite_eq_left h]
  have aux (l : R) (e : r l = r j) :
      (e ▸ output c w l p : Fin (d (r j)) → ℝ) = output c w j p := by
    have := hr e
    subst l
    rfl
  rw [aux]

def mean {α : Type} [Fintype α] (f : α → ℝ) := (∑ i, f i) / Fintype.card α

def table : Table d := fun i x v =>
  mean fun a : Seed s i => channel c w i (guess c i x a) v

theorem table_loc (i : Fin n) (x y : Space d) (h : ∀ j ∈ G i, x j = y j) :
    table c w i x = table c w i y := by funext v; unfold table; rw [guess_eq c i x y h]

theorem table_nn (i : Fin n) (x : Space d) (v : Fin (d i)) : 0 ≤ table c w i x v := by
  unfold table mean
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg
  intro a _
  unfold channel
  split
  next h =>
    generalize guess c i x a = p
    obtain ⟨l,e⟩ := (show ∃ l, r l = i from h)
    subst i
    have hh (j : R) (e : r j = r l) (v : Fin (d (r l))) :
        0 ≤ (e ▸ output c w j p : Fin (d (r l)) → ℝ) v := by
      generalize r l = u at e v ⊢
      subst u
      exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
    apply hh
  · split <;> norm_num

theorem table_norm (hr : Function.Injective r) (hw : Sound G r s w) (i : Fin n) (x : Space d) :
    ∑ v, table c w i x v = 1 := by
  have cc (p : Packet k) : ∑ v, channel c w i p v = 1 := by
    by_cases hi : i ∈ Set.range r
    · obtain ⟨j,rfl⟩ := hi
      rw [channel_role c w hr]
      unfold output
      rw [(c.role j).sum_comp (fun b => (weight (w j p) b : ℝ) / 4), Fintype.sum_bool]
      simp only [weight, ite_true, Bool.false_eq_true, ite_false,
        Nat.cast_sub (hw.bound j p).2.le, Nat.cast_ofNat]
      ring
    · simp [channel_hidden c w i hi]
  unfold table mean
  rw [← sum_div, sum_comm]
  simp only [cc, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact div_self (by exact_mod_cast (Fintype.card_pos (α := Seed s i)).ne')

def piece (cut : Bool) (z x : Space d) (i : Fin n) (a : Seed s i) :=
  if cut = true ∧ i = r 0 then (if x i = z i then (1:ℝ) else 0)
  else channel c w i (guess c i x a) (x i)

-- Expand the product of local averages into one average over all bits.
theorem expand (cut : Bool) (z x : Space d) :
    law (table c w) cut (r 0) z x =
      mean fun u : Bits k => ∏ i, piece c w cut z x i (seeds s u i) := by
  have e (i : Fin n) :
      (if cut = true ∧ i = r 0 then (if x i = z i then (1:ℝ) else 0)
       else table c w i x (x i)) = mean (piece c w cut z x i) := by
    unfold table piece mean
    split
    next h =>
      simp only [sum_const, card_univ, nsmul_eq_mul]
      rw [mul_div_cancel_left₀ _ (by exact_mod_cast (Fintype.card_pos (α := Seed s i)).ne')]
    next h => rfl
  unfold law
  simp only [e, mean, prod_div_distrib, Fintype.prod_sum, ← Nat.cast_prod,
    ← Fintype.card_pi, Fintype.card_congr (seeds s)]
  rw [(seeds s).sum_comp (fun u => ∏ i, piece c w cut z x i (u i))]

def unitW (cut : Bool) (p : Packet k) (i : R) :=
  if cut = true ∧ i = 0 then (if p.1 i = true then 4 else 0)
  else weight (w i p) (p.1 i)

theorem reduced (hr : Function.Injective r) (hw : Sound G r s w)
    (cut : Bool) (z : Space d) (hz : c.get z 0 = true) (p : Packet k) :
    (∏ i, piece c w cut z (c.put p) i (seeds s p.2 i)) =
      ∏ j, (unitW w cut p j : ℝ) / 4 := by
  symm
  apply Fintype.prod_of_injective r hr
  · intro i hi
    have ne : i ≠ r 0 := fun h => hi ⟨0,h.symm⟩
    simp [piece, ne, channel_hidden c w i hi, hidden_guess c i hi p]
  intro j
  have h := guess_spec c (r j) p
  have e := hw.loc j _ p (fun l a => (c.info a h.1).1 l rfl)
    (fun l a => (c.info a h.1).2 l rfl)
  simp only [piece, unitW, hr.eq_iff, channel_role c w hr, output, c.read, e]
  split
  next hc =>
    obtain rfl := hc.2
    change c.role 0 (z (r 0)) = true at hz
    simp only [← (c.role 0).injective.eq_iff, c.read, hz]
    split <;> norm_num
  rfl

-- With the source bits fixed, acyclicity forces every assignment of
-- nonzero weight to be the encoding of its own role values.
theorem outside (ha : Acyclic G) (cut : Bool) (z x : Space d) (u : Bits k)
    (hx : x ∉ Set.range (fun y => c.put (y,u))) :
    (∏ i, piece c w cut z x i (seeds s u i)) = 0 := by
  by_contra h
  obtain ⟨f,hf⟩ := ha
  let p : Packet k := (c.get x,u)
  apply hx
  refine ⟨c.get x, ?_⟩
  change c.put p = x
  funext i
  induction i using (measure f).wf.induction with
  | h i ih =>
    by_cases hi : i ∈ Set.range r
    · obtain ⟨j,rfl⟩ := hi
      apply (c.role j).injective
      rw [c.read]; rfl
    have ne : i ≠ r 0 := fun a => hi ⟨0,a.symm⟩
    have hn : piece c w cut z x i (seeds s p.2 i) ≠ 0 :=
      fun e => h (prod_eq_zero (mem_univ i) e)
    have eq := guess_eq c i x (c.put p) fun j hj => (ih j (hf i j hj)).symm
    simp [piece, ne, channel_hidden c w i hi, eq, hidden_guess c i hi p] at hn
    exact hn.symm

def mass (cut : Bool) (y : Obs) : ℕ :=
  ∑ u : Bits k, ∏ j, unitW w cut (y,u) j

def scale (k : ℕ) : ℕ := 4^4 * Fintype.card (Bits k)
def dist (cut : Bool) (y : Obs) : ℝ := (mass w cut y : ℝ) / scale k

theorem mass_pos (hw : Sound G r s w) (y : Obs) : 0 < dist w false y := by
  have hm : 0 < mass w false y := by
    apply sum_pos _ univ_nonempty
    intro u _
    apply prod_pos
    intro j _
    have hu := hw.bound j (y,u)
    simp only [unitW, Bool.false_eq_true, false_and, ite_false, weight]
    split <;> omega
  have hd : 0 < scale k := Nat.mul_pos (by decide) Fintype.card_pos
  exact div_pos (by exact_mod_cast hm) (by exact_mod_cast hd)

theorem fiber (ha : Acyclic G) (hr : Function.Injective r) (hw : Sound G r s w)
    (cut : Bool) (z : Space d) (hz : c.get z 0 = true) (y : Obs) :
    (∑ x : Space d, if c.get x = y then law (table c w) cut (r 0) z x else 0) = dist w cut y := by
  have step (x : Space d) :
      (if c.get x = y then law (table c w) cut (r 0) z x else 0) =
      (∑ u : Bits k, if c.get x = y then ∏ i, piece c w cut z x i (seeds s u i) else 0) /
        Fintype.card (Bits k) := by
    rw [expand]; unfold mean
    by_cases h : c.get x = y <;> simp [h]
  simp only [step, ← sum_div]
  rw [sum_comm]
  have one (u : Bits k) :
      (∑ x : Space d, if c.get x = y then ∏ i, piece c w cut z x i (seeds s u i) else 0) =
        ((∏ j, unitW w cut (y,u) j : ℕ) : ℝ) / 4^4 := by
    rw [sum_eq_single (c.put (y,u))]
    · simp only [Code.get_put, ite_true]
      rw [reduced c w hr hw cut z hz (y,u), prod_div_distrib, prod_const,
        card_univ, Fintype.card_fin, Nat.cast_prod]
    · intro x _ hx
      split
      next e =>
        apply outside c w ha
        rintro ⟨y',rfl⟩
        simp only [Code.get_put] at e
        exact hx (by rw [e])
      rfl
    · simp
  simp only [one, ← sum_div, dist, mass, scale, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum]
  ring

theorem margin (ha : Acyclic G) (hr : Function.Injective r) (hw : Sound G r s w)
    (cut : Bool) (z : Space d) (hz : c.get z 0 = true) (S : Finset R) (x : Space d) :
    marg (law (table c w) cut (r 0) z) (S.image r) x = marg (V := fun _ => Bool)
      (dist w cut) S (c.get x) := by
  unfold marg
  rw [← sum_fiberwise _ c.get]
  conv_rhs => rw [sum_filter]
  refine sum_congr rfl fun y _ => ?_
  rw [← fiber c w ha hr hw cut z hz, ← sum_filter]
  have e (a : Space d) : (∀ i ∈ S.image r, a i = x i) ↔ (∀ j ∈ S, c.get a j = c.get x j) := by
    simp [Code.get]
  split
  next h =>
    congr 1
    ext a
    simp only [mem_filter, mem_univ, true_and, e]
    exact and_iff_right_of_imp (fun eq => by rw [eq]; exact h)
  next h =>
    apply sum_eq_zero
    intro a ha'
    simp only [mem_filter,mem_univ,true_and] at ha'
    obtain ⟨hu,he⟩ := ha'
    exact (h (he ▸ (e a).mp hu)).elim

-- Transport a nested expression by a bijection on the assignments
-- summed at each binder. The other coordinates remain fixed.
theorem projected (hr : Function.Injective r) (P : Space d → ℝ) (Q : Obs → ℝ)
    (hm : ∀ S : Finset R, ∀ x, marg P (S.image r) x =
      marg (V := fun _ => Bool) Q S (c.get x))
    (f : Formula R) (x : Space d) :
    (f.map r).eval P x = f.eval (V := fun _ => Bool) Q (c.get x) := by
  classical
  induction f generalizing x with
  | prob v S =>
    simp only [Formula.map, Formula.eval_prob, cond, ← image_singleton, ← image_union, hm]
  | mul f g h j => exact congrArg₂ (· * ·) (h x) (j x)
  | div f g h j => exact congrArg₂ (· / ·) (h x) (j x)
  | sum S f h =>
    simp only [Formula.map, Formula.eval_sum]
    refine sum_bij (fun a _ => c.get a) ?_ ?_ ?_ (fun a _ => h a)
    · intro a ha
      simp only [mem_filter,mem_univ,true_and] at ha ⊢
      intro i hi
      exact congrArg (c.role i) (ha _ (by simp [hr.eq_iff, hi]))
    · intro a ha b hb e
      simp only [mem_filter,mem_univ,true_and] at ha hb
      funext i
      by_cases hi : i ∈ S.image r
      · obtain ⟨j,_,rfl⟩ := mem_image.mp hi
        exact (c.role j).injective (congrFun e j)
      · exact (ha i hi).trans (hb i hi).symm
    · intro b hb
      simp only [mem_filter,mem_univ,true_and] at hb ⊢
      let y := c.put (b, fun _ => true)
      let a : Space d := fun i => if i ∈ S.image r then y i else x i
      refine ⟨a,fun i hi => ite_eq_right hi,?_⟩
      funext j
      by_cases hj : j ∈ S
      · simp only [Code.get, a, ite_eq_left (mem_image_of_mem r hj), y, c.read]
      · have e : r j ∉ S.image r := by simp [hr.eq_iff, hj]
        exact (congrArg (c.role j) (ite_eq_right e : a (r j) = x (r j))).trans
          (hb j hj).symm

def ones : Obs := fun _ => true

theorem test_net (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) (hs : ∀ j, s j ∉ Set.range r)
    (hw : Sound G r s w) :
    F.eval (V := fun _ => Bool) (dist w false) ones =
      marg (V := fun _ => Bool) (dist w true) {1} ones := by
  obtain ⟨d,⟨c⟩⟩ := code_exists hr hs G
  let z := c.put (ones, fun _ => true)
  have hz : c.get z = ones := c.get_put _
  have hm := fun cut => margin c w ha hr hw cut z (by rw [hz]; rfl)
  have hg : GoodMarg (law (table c w) false (r 0) z) r := by
    intro S x
    rw [hm]
    exact marg_pos (fun a => (mass_pos w hw a).le) _ (mass_pos w hw _)
  have e := extend_valid hv _ (table_loc c w) (table_nn c w) (table_norm c w hr hw) z hg
  rw [projected c hr _ _ (hm false), ← image_singleton, hm true, hz] at e
  exact e

-- Evaluate the small binary distributions with natural counts and
-- rational probabilities. Only bit values are enumerated here.
def joinBit (b : Bool) (u : Bits k) : Bits (k+1) := Fin.cons (α := fun _ => Bool) b u

def foldB : ∀ k, (Bits k → ℕ) → ℕ
  | 0, f => f (fun _ => false)
  | k+1, f => foldB k (fun p => f (joinBit true p)) + foldB k (fun p => f (joinBit false p))

theorem sum_bits {M : Type} [AddCommMonoid M] (f : Bits (k+1) → M) :
    (∑ p, f p) = (∑ p : Bits k, f (joinBit true p)) + ∑ p : Bits k, f (joinBit false p) := by
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => Bool)).sum_comp f, Fintype.sum_prod_type,
    Fintype.sum_bool]
  rfl

theorem sum_nil {M : Type} [AddCommMonoid M] (f : Bits 0 → M) :
    (∑ p, f p) = f (fun _ => false) := by
  rw [Fintype.sum_unique]; congr 1; exact Subsingleton.elim _ _

theorem sum_fold (f : Bits k → ℕ) : (∑ p, f p) = foldB k f := by
  induction k with
  | zero => exact sum_nil _
  | succ k ih => rw [sum_bits, ih, ih, foldB]

def quad (t y a b : Bool) : Obs :=
  joinBit t (joinBit y (joinBit a (joinBit b (fun _ => false))))

def fast (cut : Bool) (y : Obs) :=
  foldB k fun u => unitW w cut (y,u) 0 * unitW w cut (y,u) 1 *
    unitW w cut (y,u) 2 * unitW w cut (y,u) 3

theorem mass_fast (cut : Bool) (y : Obs) : mass w cut y = fast w cut y := by
  simp only [mass, sum_fold, Fin.prod_univ_four, fast]

abbrev Matrix4 (α : Type) := Bool → Bool → Bool → Bool → α

def at4 (P : Obs → ℝ) : Matrix4 ℝ := fun t y a b => P (quad t y a b)

section
variable {α : Type} [Field α]
def pair (f : Bool → α) := f true + f false
def fA (p : Matrix4 α) (a : Bool) := pair fun y => pair (p true y a)
def fB (p : Matrix4 α) (b : Bool) := pair fun t => pair fun y => pair fun a => p t y a b
def fY (p : Matrix4 α) (y b : Bool) := pair fun t => pair fun a => p t y a b
def total (p : Matrix4 α) := pair fun t => pair fun y => pair fun a => pair (p t y a)
def term (p : Matrix4 α) (y a b : Bool) :=
  p true y a b / (p true y a b + p false y a b) * (fY p y b / fB p b)
def answer (p : Matrix4 α) := pair fun b => pair fun a =>
  fA p a / (pair fun y => pair fun a => pair (p true y a)) *
    (fB p b / total p * (term p true a b / pair fun y => term p y a b))
def effect4 (p : Matrix4 α) := pair fun t => pair fun a => pair (p t true a)
end

theorem quad0 (t y a b : Bool) : quad t y a b 0 = t := rfl
theorem quad1 (t y a b : Bool) : quad t y a b 1 = y := rfl
theorem quad2 (t y a b : Bool) : quad t y a b 2 = a := rfl
theorem quad3 (t y a b : Bool) : quad t y a b 3 = b := rfl
theorem sum4 (f : Obs → ℝ) :
    (∑ p, f p) = pair fun t => pair fun y => pair fun a => pair fun b => f (quad t y a b) := by
  simp only [sum_bits, sum_nil, pair, quad]

theorem sum_off4 (P : Obs → ℝ) (S : Finset R) (f : Formula R) (x : Obs) :
    (Formula.sum S f).eval (V := fun _ => Bool) P x = ∑ z ∈ off (V := fun _ => Bool) S x, f.eval (V := fun _ => Bool) P z := rfl

theorem answer_eq (P : Obs → ℝ) :
    F.eval (V := fun _ => Bool) P ones = answer (at4 P) := by
  simp only [F, sum_off4, Formula.eval_mul, Formula.eval_prob, Formula.eval_div]
  rw [sum_off_insert (show (2:R) ∉ ({3}:Finset R) by decide), show ({3} : Finset R) = insert 3 ∅ from rfl,
    sum_off_insert (by simp), off_empty, sum_singleton]
  simp only [show ({1} : Finset R) = insert 1 ∅ from rfl, sum_off_insert (notMem_empty _),
    off_empty, sum_singleton, Fintype.sum_bool]
  simp [cond, sum_filter, marg, sum4, pair, quad0, quad1, quad2, quad3,
    Function.update, ones, answer, fA, fB, fY, total, term, at4]

theorem effect_eq (P : Obs → ℝ) :
    marg (V := fun _ => Bool) P {1} ones = effect4 (at4 P) := by
  simp [marg, sum_filter, sum4, pair, quad1, ones, effect4, at4]

def vals (cut : Bool) : Matrix4 ℚ := fun t y a b =>
  (fast w cut (quad t y a b) : ℚ) / (4^4 * 2^k)

theorem vals_cast (cut : Bool) (t y a b : Bool) :
    at4 (dist w cut) t y a b = ((vals w cut t y a b : ℚ) : ℝ) := by
  have h (x : ℚ) (m : ℕ) : ((x^m : ℚ) : ℝ) = (x : ℝ)^m :=
    map_pow (Rat.castHom ℝ) x m
  simp [at4, dist, vals, scale, mass_fast, Bits, h]
  norm_num

theorem check_net (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) (hs : ∀ j, s j ∉ Set.range r)
    (hw : Sound G r s w) :
    answer (vals w false) = effect4 (vals w true) := by
  have h := test_net w ha hr hv hs hw
  rw [answer_eq, effect_eq] at h
  apply Rat.cast_injective (α := ℝ)
  simp only [answer, effect4, pair, term, total, fY, fA, fB, Rat.cast_add, Rat.cast_div,
    Rat.cast_mul, vals_cast] at h ⊢
  exact h

def num (b : Bool) := if b then 1 else 0
def solo (b : Bool) := if b then 3 else 1
def dual (b a : Bool) := 1 + num b + num a

theorem four {P : R → Prop} (p0 : P 0) (p1 : P 1) (p2 : P 2) (p3 : P 3) : ∀ i, P i := by
  intro i
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  rcases this with rfl|rfl|rfl|rfl <;> assumption

def N4 (t y a b : Packet k → ℕ) : Net k :=
  fun i => if i = 0 then t else if i = 1 then y else if i = 2 then a else b

def Legal (G : Graph (Fin n)) (r : R → Fin n) (s : Fin k → Fin n)
    (i : R) (f : Packet k → ℕ) : Prop :=
  (∀ p, 0 < f p ∧ f p < 4) ∧
  ∀ p q, (∀ j, D G r j i → p.1 j = q.1 j) →
    (∀ j, Path G r (s j) (r i) → p.2 j = q.2 j) → f p = f q

def Reads (G : Graph (Fin n)) (r : R → Fin n) (s : Fin k → Fin n)
    (i : R) (f : Packet k → Bool) : Prop :=
  ∀ p q, (∀ j, D G r j i → p.1 j = q.1 j) →
    (∀ j, Path G r (s j) (r i) → p.2 j = q.2 j) → f p = f q

variable {i j : R}
theorem obsIn (j : R) (h : D G r j i) : Reads G r s i (fun p => p.1 j) :=
  fun _ _ a _ => a j h
theorem latIn (l : Fin k) (h : Path G r (s l) (r i)) : Reads G r s i (fun p => p.2 l) :=
  fun _ _ _ b => b l h

theorem fair : Legal G r s i (fun _ => 2) :=
  ⟨fun _ => (by decide : 0 < 2 ∧ 2 < (4:ℕ)), fun _ _ _ _ => rfl⟩

theorem oneIn {f : Packet k → Bool} (h : Reads G r s i f) :
    Legal G r s i (fun p => solo (f p)) := by
  refine ⟨fun p => ?_, fun p q a b => congrArg solo (h p q a b)⟩
  dsimp only
  cases f p <;> decide

theorem twoIn {f g : Packet k → Bool} (h : Reads G r s i f) (l : Reads G r s i g) :
    Legal G r s i (fun p => dual (f p) (g p)) := by
  refine ⟨fun p => ?_, fun p q a b => congrArg₂ dual (h p q a b) (l p q a b)⟩
  dsimp only
  cases f p <;> cases g p <;> decide

structure ValidGraph (G : Graph (Fin n)) (r : R → Fin n) : Prop where
  ac : Acyclic G
  inj : Function.Injective r
  hv : Formula.ValidAll G (F.map r) (r 0) (r 1)

theorem refuteNet (v : ValidGraph G r) (s : Fin k → Fin n)
    (hs : ∀ l, s l ∉ Set.range r)
    {t y a b : Packet k → ℕ} (ht : Legal G r s 0 t) (hy : Legal G r s 1 y)
    (ha : Legal G r s 2 a) (hb : Legal G r s 3 b)
    (ne : answer (vals (N4 t y a b) false) ≠ effect4 (vals (N4 t y a b) true)) : False := by
  have h : ∀ i, Legal G r s i (N4 t y a b i) := four ht hy ha hb
  exact ne (check_net _ v.ac v.inj v.hv hs ⟨fun i => (h i).1,fun i => (h i).2⟩)

theorem B.flip (e : B G r i j) : B G r j i := by
  obtain ⟨u,h,a,b⟩ := e
  exact ⟨u,h,b,a⟩

def Head (G : Graph (Fin n)) (r : R → Fin n) (i j : R) := D G r i j ∨ B G r i j

namespace ValidGraph
variable (v : ValidGraph G r)
include v

-- Each forbidden pattern supplies local tables. The kernel checks
-- the inequality at t = y = true after the symbolic lifting argument.
theorem back (h0 : D G r 1 0) : False := by
  · refine refuteNet v (Fin.elim0 : Fin 0 → Fin n) (fun i => Fin.elim0 i)
      (oneIn (obsIn 1 h0)) fair fair fair ?_
    decide +kernel

theorem common (h0 : B G r 0 1) : False := by
  · obtain ⟨u0,e0,l0,m0⟩ := h0
    refine refuteNet v (fun _ : Fin 1 => u0) (fun _ => e0)
      (oneIn (latIn 0 l0)) (oneIn (latIn 0 m0)) fair fair ?_
    decide +kernel

theorem collA (h0 : Head G r 0 2) (h1 : Head G r 1 2) : False := by
  rcases h0 with h0|h0
  all_goals rcases h1 with h1|h1
  · refine refuteNet v (Fin.elim0 : Fin 0 → Fin n) (fun i => Fin.elim0 i)
      fair fair (twoIn (obsIn 0 h0) (obsIn 1 h1)) fair ?_
    decide +kernel
  · obtain ⟨u0,e0,l0,m0⟩ := h1
    refine refuteNet v (fun _ : Fin 1 => u0) (fun _ => e0)
      fair (oneIn (latIn 0 l0)) (twoIn (obsIn 0 h0) (latIn 0 m0)) fair ?_
    decide +kernel
  · obtain ⟨u0,e0,l0,m0⟩ := h0
    refine refuteNet v (fun _ : Fin 1 => u0) (fun _ => e0)
      (oneIn (latIn 0 l0)) fair (twoIn (latIn 0 m0) (obsIn 1 h1)) fair ?_
    decide +kernel
  · obtain ⟨u0,e0,l0,m0⟩ := h0
    obtain ⟨u1,e1,l1,m1⟩ := h1
    refine refuteNet v (fun i : Fin 2 => if i = 0 then u0 else u1) (by intro i; split <;> assumption)
      (oneIn (latIn 0 l0)) (oneIn (latIn 1 l1)) (twoIn (latIn 0 m0) (latIn 1 m1)) fair ?_
    decide +kernel

theorem collB (h0 : Head G r 0 3) (h1 : Head G r 1 3) : False := by
  rcases h0 with h0|h0
  all_goals rcases h1 with h1|h1
  · refine refuteNet v (Fin.elim0 : Fin 0 → Fin n) (fun i => Fin.elim0 i)
      fair fair fair (twoIn (obsIn 0 h0) (obsIn 1 h1)) ?_
    decide +kernel
  · obtain ⟨u0,e0,l0,m0⟩ := h1
    refine refuteNet v (fun _ : Fin 1 => u0) (fun _ => e0)
      fair (oneIn (latIn 0 l0)) fair (twoIn (obsIn 0 h0) (latIn 0 m0)) ?_
    decide +kernel
  · obtain ⟨u0,e0,l0,m0⟩ := h0
    refine refuteNet v (fun _ : Fin 1 => u0) (fun _ => e0)
      (oneIn (latIn 0 l0)) fair fair (twoIn (latIn 0 m0) (obsIn 1 h1)) ?_
    decide +kernel
  · obtain ⟨u0,e0,l0,m0⟩ := h0
    obtain ⟨u1,e1,l1,m1⟩ := h1
    refine refuteNet v (fun i : Fin 2 => if i = 0 then u0 else u1) (by intro i; split <;> assumption)
      (oneIn (latIn 0 l0)) (oneIn (latIn 1 l1)) fair (twoIn (latIn 0 m0) (latIn 1 m1)) ?_
    decide +kernel

theorem collAB (h0 : Head G r 0 2) (h1 : B G r 2 3) (h2 : Head G r 1 3) : False := by
  rcases h0 with h0|h0
  all_goals rcases h2 with h2|h2
  · obtain ⟨u0,e0,l0,m0⟩ := h1
    refine refuteNet v (fun _ : Fin 1 => u0) (fun _ => e0)
      fair fair (twoIn (obsIn 0 h0) (latIn 0 l0)) (twoIn (latIn 0 m0) (obsIn 1 h2)) ?_
    decide +kernel
  · obtain ⟨u0,e0,l0,m0⟩ := h1
    obtain ⟨u1,e1,l1,m1⟩ := h2
    refine refuteNet v (fun i : Fin 2 => if i = 0 then u0 else u1) (by intro i; split <;> assumption)
      fair (oneIn (latIn 1 l1)) (twoIn (obsIn 0 h0) (latIn 0 l0)) (twoIn (latIn 0 m0) (latIn 1 m1)) ?_
    decide +kernel
  · obtain ⟨u0,e0,l0,m0⟩ := h0
    obtain ⟨u1,e1,l1,m1⟩ := h1
    refine refuteNet v (fun i : Fin 2 => if i = 0 then u0 else u1) (by intro i; split <;> assumption)
      (oneIn (latIn 0 l0)) fair (twoIn (latIn 0 m0) (latIn 1 l1)) (twoIn (latIn 1 m1) (obsIn 1 h2)) ?_
    decide +kernel
  · obtain ⟨u0,e0,l0,m0⟩ := h0
    obtain ⟨u1,e1,l1,m1⟩ := h1
    obtain ⟨u2,e2,l2,m2⟩ := h2
    refine refuteNet v (fun i : Fin 3 => if i = 0 then u0 else if i = 1 then u1 else u2) (by intro i; split_ifs <;> assumption)
      (oneIn (latIn 0 l0)) (oneIn (latIn 2 l2)) (twoIn (latIn 0 m0) (latIn 1 l1)) (twoIn (latIn 1 m1) (latIn 2 m2)) ?_
    decide +kernel

theorem collBA (h0 : Head G r 0 3) (h1 : B G r 2 3) (h2 : Head G r 1 2) : False := by
  rcases h0 with h0|h0
  all_goals rcases h2 with h2|h2
  · obtain ⟨u0,e0,l0,m0⟩ := h1
    refine refuteNet v (fun _ : Fin 1 => u0) (fun _ => e0)
      fair fair (twoIn (latIn 0 l0) (obsIn 1 h2)) (twoIn (obsIn 0 h0) (latIn 0 m0)) ?_
    decide +kernel
  · obtain ⟨u0,e0,l0,m0⟩ := h1
    obtain ⟨u1,e1,l1,m1⟩ := h2
    refine refuteNet v (fun i : Fin 2 => if i = 0 then u0 else u1) (by intro i; split <;> assumption)
      fair (oneIn (latIn 1 l1)) (twoIn (latIn 0 l0) (latIn 1 m1)) (twoIn (obsIn 0 h0) (latIn 0 m0)) ?_
    decide +kernel
  · obtain ⟨u0,e0,l0,m0⟩ := h0
    obtain ⟨u1,e1,l1,m1⟩ := h1
    refine refuteNet v (fun i : Fin 2 => if i = 0 then u0 else u1) (by intro i; split <;> assumption)
      (oneIn (latIn 0 l0)) fair (twoIn (latIn 1 l1) (obsIn 1 h2)) (twoIn (latIn 0 m0) (latIn 1 m1)) ?_
    decide +kernel
  · obtain ⟨u0,e0,l0,m0⟩ := h0
    obtain ⟨u1,e1,l1,m1⟩ := h1
    obtain ⟨u2,e2,l2,m2⟩ := h2
    refine refuteNet v (fun i : Fin 3 => if i = 0 then u0 else if i = 1 then u1 else u2) (by intro i; split_ifs <;> assumption)
      (oneIn (latIn 0 l0)) (oneIn (latIn 2 l2)) (twoIn (latIn 1 l1) (latIn 2 m2)) (twoIn (latIn 0 m0) (latIn 1 m1)) ?_
    decide +kernel

theorem viaA (h0 : D G r 0 2) (h1 : D G r 2 1) : False := by
  · refine refuteNet v (Fin.elim0 : Fin 0 → Fin n) (fun i => Fin.elim0 i)
      fair (oneIn (obsIn 2 h1)) (oneIn (obsIn 0 h0)) fair ?_
    decide +kernel

theorem viaB (h0 : D G r 0 3) (h1 : D G r 3 1) : False := by
  · refine refuteNet v (Fin.elim0 : Fin 0 → Fin n) (fun i => Fin.elim0 i)
      fair (oneIn (obsIn 3 h1)) fair (oneIn (obsIn 0 h0)) ?_
    decide +kernel

theorem viaAB (h0 : D G r 0 2) (h1 : D G r 2 3) (h2 : D G r 3 1) : False := by
  · refine refuteNet v (Fin.elim0 : Fin 0 → Fin n) (fun i => Fin.elim0 i)
      fair (oneIn (obsIn 3 h2)) (oneIn (obsIn 0 h0)) (oneIn (obsIn 2 h1)) ?_
    decide +kernel

theorem viaBA (h0 : D G r 0 3) (h1 : D G r 3 2) (h2 : D G r 2 1) : False := by
  · refine refuteNet v (Fin.elim0 : Fin 0 → Fin n) (fun i => Fin.elim0 i)
      fair (oneIn (obsIn 2 h2)) (oneIn (obsIn 3 h1)) (oneIn (obsIn 0 h0)) ?_
    decide +kernel

theorem toA (h0 : D G r 0 1) (h1 : Head G r 0 2) : False := by
  rcases h1 with h1|h1
  · refine refuteNet v (Fin.elim0 : Fin 0 → Fin n) (fun i => Fin.elim0 i)
      fair (oneIn (obsIn 0 h0)) (oneIn (obsIn 0 h1)) fair ?_
    decide +kernel
  · obtain ⟨u0,e0,l0,m0⟩ := h1
    refine refuteNet v (fun _ : Fin 1 => u0) (fun _ => e0)
      (oneIn (latIn 0 l0)) (oneIn (obsIn 0 h0)) (oneIn (latIn 0 m0)) fair ?_
    decide +kernel

theorem fromA (h0 : D G r 0 1) (h1 : D G r 2 0) : False := by
  · refine refuteNet v (Fin.elim0 : Fin 0 → Fin n) (fun i => Fin.elim0 i)
      (oneIn (obsIn 2 h1)) (oneIn (obsIn 0 h0)) fair fair ?_
    decide +kernel

theorem intoY (h0 : D G r 0 1) (h1 : Head G r 2 1) : False := by
  rcases h1 with h1|h1
  · refine refuteNet v (Fin.elim0 : Fin 0 → Fin n) (fun i => Fin.elim0 i)
      fair (twoIn (obsIn 0 h0) (obsIn 2 h1)) fair fair ?_
    decide +kernel
  · obtain ⟨u0,e0,l0,m0⟩ := h1
    refine refuteNet v (fun _ : Fin 1 => u0) (fun _ => e0)
      fair (twoIn (obsIn 0 h0) (latIn 0 m0)) (oneIn (latIn 0 l0)) fair ?_
    decide +kernel

theorem meetB (h0 : D G r 0 1) (h1 : Head G r 0 3) (h2 : Head G r 2 3) : False := by
  rcases h1 with h1|h1
  all_goals rcases h2 with h2|h2
  · refine refuteNet v (Fin.elim0 : Fin 0 → Fin n) (fun i => Fin.elim0 i)
      fair (oneIn (obsIn 0 h0)) fair (twoIn (obsIn 0 h1) (obsIn 2 h2)) ?_
    decide +kernel
  · obtain ⟨u0,e0,l0,m0⟩ := h2
    refine refuteNet v (fun _ : Fin 1 => u0) (fun _ => e0)
      fair (oneIn (obsIn 0 h0)) (oneIn (latIn 0 l0)) (twoIn (obsIn 0 h1) (latIn 0 m0)) ?_
    decide +kernel
  · obtain ⟨u0,e0,l0,m0⟩ := h1
    refine refuteNet v (fun _ : Fin 1 => u0) (fun _ => e0)
      (oneIn (latIn 0 l0)) (oneIn (obsIn 0 h0)) fair (twoIn (latIn 0 m0) (obsIn 2 h2)) ?_
    decide +kernel
  · obtain ⟨u0,e0,l0,m0⟩ := h1
    obtain ⟨u1,e1,l1,m1⟩ := h2
    refine refuteNet v (fun i : Fin 2 => if i = 0 then u0 else u1) (by intro i; split <;> assumption)
      (oneIn (latIn 0 l0)) (oneIn (obsIn 0 h0)) (oneIn (latIn 1 l1)) (twoIn (latIn 0 m0) (latIn 1 m1)) ?_
    decide +kernel

theorem forkB (h0 : D G r 0 1) (h1 : B G r 1 3) (h2 : Head G r 2 3) : False := by
  rcases h2 with h2|h2
  · obtain ⟨u0,e0,l0,m0⟩ := h1
    refine refuteNet v (fun _ : Fin 1 => u0) (fun _ => e0)
      fair (twoIn (obsIn 0 h0) (latIn 0 l0)) fair (twoIn (latIn 0 m0) (obsIn 2 h2)) ?_
    decide +kernel
  · obtain ⟨u0,e0,l0,m0⟩ := h1
    obtain ⟨u1,e1,l1,m1⟩ := h2
    refine refuteNet v (fun i : Fin 2 => if i = 0 then u0 else u1) (by intro i; split <;> assumption)
      fair (twoIn (obsIn 0 h0) (latIn 0 l0)) (oneIn (latIn 1 l1)) (twoIn (latIn 0 m0) (latIn 1 m1)) ?_
    decide +kernel

theorem outY (h0 : D G r 0 1) (h1 : D G r 1 3) : False := by
  · refine refuteNet v (Fin.elim0 : Fin 0 → Fin n) (fun i => Fin.elim0 i)
      fair (oneIn (obsIn 0 h0)) fair (oneIn (obsIn 1 h1)) ?_
    decide +kernel

theorem outYA (h0 : D G r 0 1) (h1 : D G r 1 2) (h2 : D G r 2 3) : False := by
  · refine refuteNet v (Fin.elim0 : Fin 0 → Fin n) (fun i => Fin.elim0 i)
      fair (oneIn (obsIn 0 h0)) (oneIn (obsIn 1 h1)) (oneIn (obsIn 2 h2)) ?_
    decide +kernel

end ValidGraph

-- The family of a role includes any hidden node feeding it through hidden nodes.
def Family (G : Graph (Fin n)) (r : R → Fin n) (i : Fin n) (a : R) :=
  i = r a ∨ (i ∉ Set.range r ∧ Path G r i (r a))

variable {i j l : Fin n} {x y : R} {K col : R → Prop} {Z : Finset R}

theorem Path.prepend (h : Path G r j l) (e : i ∈ G j) (hj : j ∉ Set.range r) :
    Path G r i l := by
  induction h with
  | edge u => exact .more (.edge e) hj u
  | more _ v u ih => exact .more ih v u

theorem Family.parent (h : Family G r j y) (e : i ∈ G j) : Path G r i (r y) := by
  rcases h with rfl|⟨a,b⟩
  · exact .edge e
  · exact b.prepend e a

theorem Family.role (hr : Function.Injective r) (h : Family G r (r x) y) : x = y :=
  h.elim (fun e => hr e) (fun e => (e.1 (Set.mem_range_self x)).elim)

def ClosedR (G : Graph (Fin n)) (r : R → Fin n) (K : R → Prop) :=
  ∀ i j, D G r i j → K j → K i

theorem cover (cl : ClosedR G r K) {U : Finset (Fin n)}
    (hu : ∀ i ∈ U, ∃ a, K a ∧ i = r a) :
    ∀ i ∈ ancestors G U, ∃ a, K a ∧ Family G r i a := by
  unfold ancestors
  generalize Fintype.card (Fin n) = m
  induction m with
  | zero =>
    intro i h
    obtain ⟨a,k,e⟩ := hu i h
    exact ⟨a,k,.inl e⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact ih i h
    simp only [mem_filter, mem_univ, true_and] at h
    obtain ⟨j,hj,e⟩ := h
    obtain ⟨a,k,f⟩ := ih j hj
    by_cases h' : i ∈ Set.range r
    · obtain ⟨b,rfl⟩ := h'
      exact ⟨b,cl b a (f.parent e) k,.inl rfl⟩
    · exact ⟨a,k,.inr ⟨h',f.parent e⟩⟩

theorem notAncestor (hr : Function.Injective r) (cl : ClosedR G r K)
    (hx : ¬ K x) (hy : K y) : r x ∉ ancestors G {r y} := by
  intro h
  obtain ⟨j,k,a⟩ := cover cl (U := {r y}) (fun i hi => ⟨y,hy,mem_singleton.mp hi⟩) _ h
  exact hx ((a.role hr).symm ▸ k)

-- A two-coloring of the families in an ancestral set. Conditioned parents
-- need not share their children's color.
structure Paint (G : Graph (Fin n)) (r : R → Fin n) (K col : R → Prop) (Z : Finset R) : Prop where
  cl : ClosedR G r K
  di : ∀ a b, D G r a b → K b → a ∉ Z → (col a ↔ col b)
  bi : ∀ a b, B G r a b → K a → K b → (col a ↔ col b)

namespace Paint

variable (g : Paint G r K col Z) (hr : Function.Injective r)
include g hr

theorem unique (ka : K x) (kb : K y) (a : Family G r i x) (b : Family G r i y) :
    col x ↔ col y := by
  rcases a with rfl|⟨h,e⟩
  · rw [b.role hr]
  rcases b with rfl|⟨_,d⟩
  · exact (h (Set.mem_range_self y)).elim
  exact g.bi x y ⟨i,h,e,d⟩ ka kb

theorem parent (ka : K x) (kb : K y) (a : Family G r i x) (b : Family G r j y)
    (hi : i ∉ Z.image r) (e : i ∈ G j) : col x ↔ col y := by
  by_cases h : i ∈ Set.range r
  · obtain ⟨c,rfl⟩ := h
    rw [← a.role hr]
    exact g.di c y (b.parent e) kb (fun h => hi (mem_image_of_mem r h))
  exact g.unique hr ka kb a (.inr ⟨h,b.parent e⟩)

theorem dir (hx : K x) (hy : K y) (hz : ∀ a ∈ Z, K a) (ne : ¬(col x ↔ col y)) :
    DSepDir G {r x} {r y} (Z.image r) := by
  let U := ({r x} : Finset _) ∪ {r y} ∪ Z.image r
  let A := ancestors G U
  have hu : ∀ i ∈ U, ∃ a, K a ∧ i = r a := by
    intro i h
    simp only [U, mem_union, mem_singleton, mem_image] at h
    rcases h with (e|e)|⟨a,ha,e⟩
    · exact ⟨x,hx,e⟩
    · exact ⟨y,hy,e⟩
    · exact ⟨a,hz a ha,e.symm⟩
  have reach (m : ℕ) : ∀ i ∈ (addNeighbours G A (Z.image r))^[m] ({r x} \ Z.image r),
      i ∉ Z.image r ∧ ∃ a, K a ∧ Family G r i a ∧ (col x ↔ col a) := by
    induction m with
    | zero =>
      intro i hi
      obtain ⟨e,u⟩ := mem_sdiff.mp hi
      exact ⟨u,x,hx,.inl (mem_singleton.mp e),Iff.rfl⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with h|h
      · exact ih j h
      simp only [mem_filter, mem_univ, true_and] at h
      obtain ⟨nj,i,hi,_,aj,e⟩ := h
      obtain ⟨ni,a,ka,fa,ca⟩ := ih i hi
      obtain ⟨b,kb,fb⟩ := cover g.cl hu j aj
      refine ⟨nj,b,kb,fb,ca.trans ?_⟩
      rcases e with e|e|⟨t,ht,u,v⟩
      · exact (g.parent hr kb ka fb fa nj e).symm
      · exact g.parent hr ka kb fa fb ni e
      obtain ⟨c,kc,fc⟩ := cover g.cl hu t ht
      exact (g.parent hr ka kc fa fc ni u).trans (g.parent hr kb kc fb fc nj v).symm
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨_,a,ka,fa,e⟩ := reach _ i hi
  have he := mem_singleton.mp (mem_sdiff.mp hj).1
  subst i
  exact ne (e.trans (g.unique hr ka hy fa (.inl rfl)))

theorem sep (hx : K x) (hy : K y) (hz : ∀ a ∈ Z, K a) (cx : col x) (cy : ¬col y) :
    DSep G {r x} {r y} (Z.image r) :=
  ⟨g.dir hr hx hy hz (fun e => cy (e.mp cx)), g.dir hr hy hx hz (fun e => cy (e.mpr cx))⟩

end Paint

theorem Path.cut {u : Fin n} (h : Path (under G {u}) r i j) :
    Path G r i j ∧ i ≠ u := by
  induction h with
  | edge e =>
    obtain ⟨a,b⟩ := mem_sdiff.mp e
    exact ⟨.edge a, fun h => b (mem_singleton.mpr h)⟩
  | more _ a e ih => exact ⟨.more ih.1 a (mem_sdiff.mp e).1,ih.2⟩

theorem Path.lt {f : Fin n → ℕ} (hf : ∀ i, ∀ j ∈ G i, f j < f i)
    (e : Path G r i j) : f i < f j := by
  induction e with
  | edge e => exact hf _ _ e
  | more _ _ e ih => exact lt_trans ih (hf _ _ e)

theorem cutPaint
    (cl : ∀ a b, D G r a b → a ≠ 0 → K b → K a)
    (di : ∀ a b, D G r a b → a ≠ 0 → K b → a ∉ Z → (col a ↔ col b))
    (bi : ∀ a b, B G r a b → K a → K b → (col a ↔ col b)) :
    Paint (under G {r 0}) r K col Z := by
  constructor
  · intro a b e
    obtain ⟨h,ne⟩ := Path.cut e
    exact cl a b h (fun eq => ne (congrArg r eq))
  · intro a b e
    obtain ⟨h,ne⟩ := Path.cut e
    exact di a b h (fun eq => ne (congrArg r eq))
  · rintro a b ⟨u,hu,h,e⟩
    exact bi a b ⟨u,hu,h.cut.1,e.cut.1⟩

theorem all_four {P : R → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h => ⟨h 0,h 1,h 2,h 3⟩,fun h => four h.1 h.2.1 h.2.2.1 h.2.2.2⟩

namespace ValidGraph
variable (v : ValidGraph G r)
include v

-- Without a projected T → Y, the longer directed paths are also
-- excluded. Color the families reachable from T through colliders.
theorem noY (hd : ¬ D G r 0 1) : r 0 ∉ ancestors G {r 1} := by
  let K := fun i : R => i = 1 ∨
    (i = 2 ∧ (D G r 2 1 ∨ D G r 2 3 ∧ D G r 3 1)) ∨
    (i = 3 ∧ (D G r 3 1 ∨ D G r 3 2 ∧ D G r 2 1))
  have hc : ClosedR G r K := by
    have a := v.viaA
    have b := v.viaB
    have ab := v.viaAB
    have ba := v.viaBA
    simp [ClosedR, all_four, K]
    grind
  exact notAncestor v.inj hc (by simp [K]) (by simp [K])

theorem sepY (hd : ¬ D G r 0 1) : DSep G {r 0} {r 1} {r 2,r 3} := by
  let col := fun i : R => i = 0 ∨
    (i = 2 ∧ (Head G r 0 2 ∨ Head G r 0 3 ∧ B G r 2 3)) ∨
    (i = 3 ∧ (Head G r 0 3 ∨ Head G r 0 2 ∧ B G r 2 3))
  have h : Paint G r (fun _ => True) col {2,3} := by
    have h0 := v.back
    have h1 := v.common
    have a := v.collA
    have b := v.collB
    have ab := v.collAB
    have ba := v.collBA
    unfold Head at a b ab ba
    refine ⟨fun _ _ _ _ => trivial,?_,?_⟩
    · simp [all_four, col, Head]
      grind
    · simp [all_four, col, Head]
      grind [B.flip]
  simpa using h.sep (x := 0) (y := 1) v.inj trivial trivial (fun _ _ => trivial)
    (by simp [col]) (by simp [col])

-- With T → Y present, the extra exclusions separate T from A given
-- B and Y. The remaining split depends on the projected edge T → B.
theorem sepA (hd : D G r 0 1) : DSep G {r 0} {r 2} {r 3,r 1} := by
  let col := fun i : R => i = 0 ∨ i = 1 ∨ (i = 3 ∧ (Head G r 0 3 ∨ B G r 1 3))
  have h : Paint G r (fun _ => True) col {3,1} := by
    have h0 := v.toA hd
    have h1 := v.fromA hd
    have h2 := v.intoY hd
    have h3 := v.meetB hd
    have h4 := v.forkB hd
    unfold Head at h0 h2 h3 h4
    refine ⟨fun _ _ _ _ => trivial,?_,?_⟩
    · simp [all_four, col, Head]
      grind
    · simp [all_four, col, Head]
      grind [B.flip]
  simpa using h.sep (x := 0) (y := 2) v.inj trivial trivial (fun _ _ => trivial)
    (by simp [col]) (by simp [col])

theorem noB (hd : D G r 0 1) (nb : ¬ D G r 0 3) : r 0 ∉ ancestors G {r 3} := by
  let K := fun i : R => i = 3 ∨ (i = 2 ∧ D G r 2 3)
  have hc : ClosedR G r K := by
    have a := v.toA hd
    have b := v.outY hd
    have ab := v.outYA hd
    unfold Head at a
    simp [ClosedR, all_four, K]
    grind
  exact notAncestor v.inj hc (by simp [K]) (by simp [K])

theorem cutB (hd : D G r 0 1) :
    DSep (under G {r 0}) {r 0} {r 1} {r 3} := by
  let K := fun i : R => i ≠ 2 ∨ ¬ Head G r 0 3
  let col := fun i : R => i = 0 ∨ (i = 3 ∧ Head G r 0 3)
  have h : Paint (under G {r 0}) r K col {3} := by
    have h0 := v.back
    have h1 := v.common
    have h2 := v.fromA hd
    have h3 := v.intoY hd
    have h4 := v.toA hd
    have h5 := v.meetB hd
    have h6 := v.collB
    unfold Head at h3 h4 h5 h6
    apply cutPaint
    · simp [all_four, K, Head]
      grind
    · simp [all_four, K, col, Head]
      grind
    · simp [all_four, K, col, Head]
      grind [B.flip]
  simpa using h.sep (x := 0) (y := 1) v.inj (by simp [K]) (by simp [K])
    (by simp [K]) (by simp [col]) (by simp [col])

theorem sepB (hd : D G r 0 1) (db : D G r 0 3) : DSep G {r 3} {r 1} {r 0} := by
  let K := fun i : R => i ≠ 2
  let col := fun i : R => i ≠ 1
  have h : Paint G r K col {0} := by
    have h0 := v.back
    have h1 := v.common
    have h2 := v.fromA hd
    have h3 := v.intoY hd
    have h4 := v.viaB db
    have h5 := v.meetB hd (.inl db)
    have h6 := v.collB (.inl db)
    unfold Head at h3 h5 h6
    constructor
    · simp [ClosedR, all_four, K]
      grind
    · simp [all_four, K, col]
      grind
    · simp [all_four, K, col]
      grind [B.flip]
  simpa using h.sep (x := 3) (y := 1) v.inj (by simp [K]) (by simp [K])
    (by simp [K]) (by simp [col]) (by simp [col])

theorem cutEmpty (hd : D G r 0 1) (db : D G r 0 3) :
    DSep (under G {r 0}) {r 0} {r 1} ∅ := by
  let K := fun i : R => i = 0 ∨ i = 1
  let col := fun i : R => i = 0
  have h : Paint (under G {r 0}) r K col ∅ := by
    have h0 := v.back
    have h1 := v.common
    have h2 := v.fromA hd
    have h3 := v.intoY hd
    have h4 := v.viaB db
    have h5 : ¬ D G r 3 0 := by
      obtain ⟨f,hf⟩ := v.ac
      exact fun a => (Path.lt hf db).asymm (Path.lt hf a)
    unfold Head at h3
    apply cutPaint
    · simp [all_four, K]
      grind
    · simp [all_four, K, col]
      grind
    · simp [all_four, K, col]
      grind [B.flip]
  simpa using h.sep (x := 0) (y := 1) v.inj (by simp [K]) (by simp [K])
    (by simp) (by simp [col]) (by simp [col])

end ValidGraph

theorem necessary : Formula.Necessary F C := by
  intro n G ha r hr hv
  have v : ValidGraph G r := ⟨ha,hr,hv⟩
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil,
    bar_empty, under_empty, insert_empty_eq]
  by_cases hy : D G r 0 1
  · right
    by_cases hb : D G r 0 3
    · exact .inr ⟨v.sepA hy,v.sepB hy hb,v.cutEmpty hy hb⟩
    · exact .inl ⟨v.sepA hy,v.noB hy hb,v.cutB hy⟩
  · exact .inl ⟨v.noY hy,v.sepY hy⟩

end

end IdTheory.Discovered.Shape55

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape55.F IdTheory.Discovered.Shape55.C :=
  IdTheory.Discovered.Shape55.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape55.F IdTheory.Discovered.Shape55.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape55.necessary

#print axioms IdTheory.Discovered.Shape55.necessary
