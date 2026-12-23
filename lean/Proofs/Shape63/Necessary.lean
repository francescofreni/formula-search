import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape63

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a) P(b) (P(t | a, y) P(y | a, b)) / ((sum_{y} P(t | a, y) P(y | a, b)))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 ∅) (.mul (.prob 3 ∅) (.div (.mul (.prob 0 {1, 2}) (.prob 1 {2, 3})) (.sum {1} (.mul (.prob 0 {1, 2}) (.prob 1 {2, 3})))))))

/-- The criterion: ((({B} ⊥ {Y} | {A} in G) ∧ ((¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G[under T])) ∨ (({Y} ⊥ {A} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])))) ∨ (¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {A} in G) ∧ (({A} ⊥ {B} | {} in G) ∨ ({A} ⊥ {Y} | {B} in G)))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [3] [1] [2]) (.or (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [0] [1] [2])) (.and (.dsep ⟨[], []⟩ [1] [2] [0]) (.dsep ⟨[], [0]⟩ [0] [1] [])))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [0] [1] [2]) (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [2] [1] [3])))))
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

noncomputable section

/-!
The proof uses directed paths with no internal role (D), and pairs of
such paths from a common non-role source (U). All path statements refer
to the given DAG, with no restriction on its size.

1. A finite vector of bits lets each non-role vertex relay all required
   signals, even when paths overlap. We derive the induced distribution
   on the roles, both with and without the treatment intervention.
2. Mixing each table with the uniform law gives positive models. Taking
   the mixing weight to zero transfers validity to the relay calculation.
3. Integer arithmetic rules out small conjunctions of D and U facts.
4. Cuts closed under parents certify separation in the original DAG.
   Propositional reasoning combines these certificates with the exclusions.
-/

abbrev R := Fin 4
abbrev Bits (m : ℕ) := Fin m → Bool
abbrev Wire (m : ℕ) := R ⊕ Fin m
abbrev Gate (m : ℕ) := R → (Wire m → Bool) → ℕ

variable {n m : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

def Hidden (r : R → Fin n) (i : Fin n) := ∀ a, r a ≠ i

inductive Link (G : Graph (Fin n)) (r : R → Fin n) (i : Fin n) : Fin n → Prop
  | edge {j} : i ∈ G j → Link G r i j
  | step {p j} : Link G r i p → Hidden r p → p ∈ G j → Link G r i j

def D (G : Graph (Fin n)) (r : R → Fin n) (a b : R) := Link G r (r a) (r b)
def U (G : Graph (Fin n)) (r : R → Fin n) (a b : R) :=
  ∃ i, Hidden r i ∧ Link G r i (r a) ∧ Link G r i (r b)

theorem U.flip {a b : R} (h : U G r a b) : U G r b a := by
  obtain ⟨i, hi, ha, hb⟩ := h
  exact ⟨i, hi, hb, ha⟩

theorem isRole (r : R → Fin n) (a : R) : ¬ Hidden r (r a) := fun h => h a rfl

-- A role's probability of true is level(k) / 13, where k counts
-- the true input bits selected by its gate.
def level (k : ℕ) : ℕ := if k = 0 then 1 else if k = 1 then 3 else if k = 2 then 6 else 11
def wt (k : ℕ) (b : Bool) : ℕ := if b then level k else 13 - level k

theorem wt_pos (k : ℕ) (b : Bool) : 0 < wt k b := by
  unfold wt level
  split_ifs <;> decide

def chance (k : ℕ) (b : Bool) : ℝ := (wt k b : ℝ) / 13

theorem chance_norm (k : ℕ) : ∑ b, chance k b = 1 := by
  rw [Fintype.sum_bool]
  have h : wt k true + wt k false = 13 := by
    simp only [wt, Bool.false_eq_true, ↓reduceIte]
    unfold level
    split_ifs <;> decide
  unfold chance
  rw [← add_div, ← Nat.cast_add, h]
  norm_num

-- A fork has its own coordinate j. Distinct coordinates may be
-- generated at the same vertex top j.
structure Net (G : Graph (Fin n)) (r : R → Fin n) (m : ℕ) where
  inj : Function.Injective r
  top : Fin m → Fin n
  hid : ∀ j, Hidden r (top j)
  gate : Gate m
  reads : ∀ a x y,
    (∀ j, D G r j a → x (.inl j) = y (.inl j)) →
    (∀ j, Link G r (top j) (r a) → x (.inr j) = y (.inr j)) →
    gate a x = gate a y

-- Intermediate tables permit zero entries.
structure Table (G : Graph (Fin n)) (c : Fin n → ℕ) where
  f : ∀ i, (∀ j, Fin (c j)) → Fin (c i) → ℝ
  loc : ∀ i x y, (∀ j ∈ G i, x j = y j) → f i x = f i y
  nn : ∀ i x v, 0 ≤ f i x v
  norm : ∀ i x, ∑ v, f i x v = 1
  live : ∀ i, 0 < c i

abbrev Val (c : Fin n → ℕ) := ∀ i, Fin (c i)

def law {c : Fin n → ℕ} (f : ∀ i, Val c → Fin (c i) → ℝ) (T : Fin n)
    (doT : Bool) (z x : Val c) : ℝ :=
  ∏ i, if doT = true ∧ i = T then (if x i = z i then 1 else 0) else f i x (x i)

namespace Net
variable (N : Net G r m)

open scoped Classical

def src : Wire m → Fin n := Sum.elim r N.top

def size (r : R → Fin n) (m : ℕ) (i : Fin n) : ℕ :=
  if Hidden r i then Fintype.card (Wire m → Bool) else 2

abbrev State (r : R → Fin n) (m : ℕ) := Val (size r m)

def he (m : ℕ) (i : Fin n) (h : Hidden r i) :
    Fin (size r m i) ≃ (Wire m → Bool) :=
  (Fintype.equivFinOfCardEq (by simp [size, h])).symm

def re (m : ℕ) (i : Fin n) (h : ¬ Hidden r i) : Fin (size r m i) ≃ Bool :=
  (Fintype.equivFinOfCardEq (by simp [size, h])).symm

def read (x : State r m) (i : Fin n) (s : Wire m) : Bool :=
  if h : Hidden r i then he m i h (x i) s else re m i h (x i)

def obs (x : State r m) (a : R) := re m (r a) (isRole r a) (x (r a))

def noise (x : State r m) (j : Fin m) := read x (N.top j) (.inr j)

theorem last {i j : Fin n} (h : Link G r i j) :
    ∃ p ∈ G j, p = i ∨ (Hidden r p ∧ Link G r i p) := by
  cases h with
  | edge e => exact ⟨_, e, .inl rfl⟩
  | step l u e => exact ⟨_, e, .inr ⟨u,l⟩⟩

-- For each available signal choose one incoming edge delivering it.
def input (i : Fin n) (x : State r m) (s : Wire m) : Bool :=
  if h : Link G r (N.src s) i then read x (last h).choose s else false

theorem input_loc (i : Fin n) (x y : State r m) (h : ∀ j ∈ G i, x j = y j) :
    N.input i x = N.input i y := by
  funext s
  unfold input
  split
  next l => unfold read; rw [h _ (last l).choose_spec.1]
  rfl

def vals (w : Bits 4) (u : Bits m) : Wire m → Bool := Sum.elim w u

def payload (i : Fin n) (w : Bits 4) (u : Bits m) (s : Wire m) :=
  if N.src s = i ∨ Link G r (N.src s) i then vals w u s else false

-- The assignment determined by the four role bits and the m fork bits.
def code (w : Bits 4) (u : Bits m) : State r m := fun i =>
  if h : Hidden r i then (he m i h).symm (N.payload i w u)
  else (re m i h).symm (w (Function.invFun r i))

@[simp] theorem obs_code (w : Bits 4) (u : Bits m) : obs (N.code w u) = w := by
  funext a
  simp [obs, code, isRole, Function.leftInverse_invFun N.inj a]

theorem read_code (w : Bits 4) (u : Bits m) (i : Fin n) (h : Hidden r i) (s : Wire m) :
    read (N.code w u) i s = N.payload i w u s := by simp [read, code, h]

@[simp] theorem noise_code (w : Bits 4) (u : Bits m) : N.noise (N.code w u) = u := by
  funext j
  rw [noise, N.read_code _ _ _ (N.hid j)]
  simp [payload, src, vals]

theorem at_src (x : State r m) (s : Wire m) :
    read x (N.src s) s = vals (obs x) (N.noise x) s := by
  cases s with
  | inl a => simp [src, read, isRole, vals, obs]; rfl
  | inr j => rfl

theorem input_code (w : Bits 4) (u : Bits m) (i : Fin n) (s : Wire m)
    (h : Link G r (N.src s) i) : N.input i (N.code w u) s = vals w u s := by
  rw [input, dite_eq_left h]
  rcases (last h).choose_spec.2 with e | ⟨hi,li⟩
  · rw [e, N.at_src, N.obs_code, N.noise_code]
  · rw [N.read_code _ _ _ hi, payload, ite_eq_left (.inr li)]

def coord (i : Fin n) (x : State r m) (s : Wire m) (b : Bool) : ℝ :=
  if N.src s = i then 1/2 else if b = N.input i x s then 1 else 0

def kernel (i : Fin n) (x : State r m) (v : Fin (size r m i)) : ℝ :=
  if h : Hidden r i then ∏ s, N.coord i x s (he m i h v s)
  else chance (N.gate (Function.invFun r i) (N.input i x)) (re m i h v)

def table : Table G (size r m) where
  f := N.kernel
  loc i x y e := by
    funext v
    simp only [kernel, coord, N.input_loc i x y e]
  nn i x v := by
    unfold kernel
    split
    · apply prod_nonneg
      intro s _
      unfold coord
      split_ifs <;> norm_num
    · exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
  norm i x := by
    unfold kernel
    by_cases h : Hidden r i
    · simp only [dite_eq_left h]
      rw [(he m i h).sum_comp (fun v => ∏ s, N.coord i x s (v s)), ← Fintype.prod_sum]
      apply prod_eq_one
      intro s _
      unfold coord
      by_cases e : N.src s = i
      · norm_num [e, Fintype.sum_bool]
      · simp [e]
    · simp only [dite_eq_right h]
      rw [(re m i h).sum_comp (chance _), chance_norm]
  live i := by
    unfold size
    split
    · exact Fintype.card_pos
    · decide

def point := N.code (fun _ => true) (fun _ => true)

def factor (doT : Bool) (x : State r m) (i : Fin n) : ℝ :=
  if doT = true ∧ i = r 0 then (if x i = N.point i then 1 else 0) else N.kernel i x (x i)

-- Every assignment of nonzero weight is the encoding of its own
-- role and fork values. Acyclicity supplies the induction order.
theorem encode_of_ne (ac : Acyclic G) (d : Bool) (x : State r m)
    (h : law N.kernel (r 0) d N.point x ≠ 0) : N.code (obs x) (N.noise x) = x := by
  obtain ⟨rank,hr⟩ := ac
  have ok (i : Fin n) (hi : Hidden r i) (s : Wire m) (ne : N.src s ≠ i) :
      read x i s = N.input i x s := by
    have h1 : N.factor d x i ≠ 0 := (prod_ne_zero_iff.mp h) i (mem_univ i)
    rw [factor, ite_eq_right (fun e => hi 0 e.2.symm), kernel, dite_eq_left hi] at h1
    have h2 := prod_ne_zero_iff.mp h1 s (mem_univ s)
    rw [coord, ite_eq_right ne] at h2
    rw [read, dite_eq_left hi]
    split at h2
    · assumption
    · exact (h2 rfl).elim
  have claim (i : Fin n) (hi : Hidden r i) (s : Wire m) :
      read x i s = N.payload i (obs x) (N.noise x) s := by
    induction i using (measure rank).wf.induction with
    | h i ih =>
      by_cases e : N.src s = i
      · rw [payload, ite_eq_left (.inl e), ← e, N.at_src]
      rw [ok i hi s e, payload, input]
      by_cases l : Link G r (N.src s) i
      · rw [ite_eq_left (.inr l), dite_eq_left l]
        rcases (last l).choose_spec.2 with eq | ⟨hp,lp⟩
        · rw [eq, N.at_src]
        · rw [ih _ (hr i _ (last l).choose_spec.1) hp, payload, ite_eq_left (.inr lp)]
      · simp [e, l]
  funext i
  by_cases hi : Hidden r i
  · rw [code, dite_eq_left hi, Equiv.symm_apply_eq]
    funext s
    exact (claim i hi s).symm.trans (by rw [read, dite_eq_left hi])
  · unfold Hidden at hi
    push Not at hi
    obtain ⟨a,rfl⟩ := hi
    rw [code, dite_eq_right (isRole r a), Function.leftInverse_invFun N.inj a, obs, Equiv.symm_apply_apply]

theorem hidden_prod (w : Bits 4) (u : Bits m) (d : Bool) :
    (∏ i ∈ univ \ univ.image r, N.factor d (N.code w u) i) = (1/2 : ℝ)^m := by
  have mem (i : Fin n) : i ∈ univ \ univ.image r ↔ Hidden r i := by simp [Hidden]
  let f := fun (i : Fin n) (s : Wire m) => if N.src s = i then (1/2 : ℝ) else 1
  have e (i) (h : i ∈ univ \ univ.image r) : N.factor d (N.code w u) i = ∏ s, f i s := by
    have hi := (mem i).mp h
    rw [factor, ite_eq_right (fun e => hi 0 e.2.symm), kernel, dite_eq_left hi]
    apply prod_congr rfl
    intro s _
    have eq := N.read_code w u i hi s
    rw [read, dite_eq_left hi] at eq
    rw [eq]
    unfold coord f
    split
    · rfl
    next ne =>
      by_cases l : Link G r (N.src s) i
      · simp [N.input_code _ _ _ _ l, payload, l]
      · simp [payload, ne, l, input]
  rw [prod_congr rfl e, prod_comm]
  simp only [f, Finset.prod_ite_eq _ _ (fun _ => (1 / 2 : ℝ)), mem]
  rw [Fintype.prod_sum_type]
  simp [src, isRole, N.hid]

-- Under intervention, a factor of 13 preserves the common denominator.
def unitWt (g : Gate m) (d : Bool) (w : Bits 4) (u : Bits m) (a : R) :=
  if d = true ∧ a = 0 then (if w a then 13 else 0) else wt (g a (vals w u)) (w a)

def raw (g : Gate m) (d : Bool) (w : Bits 4) (u : Bits m) : ℕ :=
  unitWt g d w u 0 * unitWt g d w u 1 * unitWt g d w u 2 * unitWt g d w u 3

def denom (m : ℕ) : ℕ := 2^m * 13^4

theorem role_factor (w : Bits 4) (u : Bits m) (d : Bool) (a : R) :
    N.factor d (N.code w u) (r a) = (unitWt N.gate d w u a : ℝ) / 13 := by
  have e : N.gate a (N.input (r a) (N.code w u)) = N.gate a (vals w u) :=
    N.reads a _ _ (fun j l => N.input_code _ _ _ (.inl j) l)
      (fun j l => N.input_code _ _ _ (.inr j) l)
  have e1 : re m (r a) (isRole r a) (N.code w u (r a)) = w a :=
    congrFun (N.obs_code w u) a
  have e2 : N.code w u (r a) = N.point (r a) ↔ w a = true := by
    rw [← (re m (r a) (isRole r a)).injective.eq_iff, e1]
    have e3 : re m (r a) (isRole r a) (N.point (r a)) = true :=
      congrFun (N.obs_code (fun _ => true) (fun _ => true)) a
    rw [e3]
  simp only [factor, unitWt, N.inj.eq_iff, e2]
  split
  · split <;> norm_num
  · rw [kernel, dite_eq_right (isRole r a), Function.leftInverse_invFun N.inj a, e, e1]
    rfl

theorem law_code (w : Bits 4) (u : Bits m) (d : Bool) :
    law N.kernel (r 0) d N.point (N.code w u) =
      (raw N.gate d w u : ℝ) / (denom m : ℝ) := by
  change (∏ i, N.factor d (N.code w u) i) = _
  rw [← prod_sdiff (subset_univ (univ.image r)), N.hidden_prod, prod_image N.inj.injOn]
  simp only [N.role_factor, Fin.prod_univ_four, raw, denom, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, div_eq_mul_inv, mul_inv_rev, one_mul, inv_pow]
  ring

-- Change variables in the full sum, discarding only zero terms.
theorem sum_law (ac : Acyclic G) (d : Bool) (f : Bits 4 → ℝ) :
    (∑ x, f (obs x) * law N.kernel (r 0) d N.point x) =
      ∑ w, ∑ u, f w * ((raw N.gate d w u : ℝ) / (denom m : ℝ)) := by
  let E := fun p : Bits 4 × Bits m => N.code p.1 p.2
  have inj : Function.Injective E := by
    intro p q eq
    exact Prod.ext (by simpa [E] using congrArg obs eq)
      (by simpa [E] using congrArg N.noise eq)
  rw [← sum_subset (subset_univ (univ.image E)) (by
    intro x _ hx
    have eq : law N.kernel (r 0) d N.point x = 0 := by
      by_contra h
      exact hx (mem_image.mpr ⟨(obs x,N.noise x), mem_univ _, N.encode_of_ne ac d x h⟩)
    rw [eq,mul_zero]), sum_image inj.injOn, Fintype.sum_prod_type]
  simp only [E, N.obs_code, N.law_code]

end Net

-- Right limits at zero. Only finite sums, products and quotients with
-- nonzero limiting denominator are needed for the smoothing argument.
def Lim (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ → |f t - x| < ε

namespace Lim
variable {f g : ℝ → ℝ} {x y : ℝ}

theorem const {x : ℝ} : Lim (fun _ => x) x :=
  fun _ h => ⟨1,zero_lt_one,fun _ _ _ => by simpa using h⟩

theorem ident : Lim (fun t => t) 0 :=
  fun ε h => ⟨ε,h,fun t ht e => by simpa [abs_of_pos ht] using e⟩

theorem unique (a : Lim f x) (b : Lim g y)
    (eq : ∀ t, 0 < t → t < 1 → f t = g t) : x = y := by
  by_contra hn
  have h := half_pos (abs_sub_pos.mpr hn)
  obtain ⟨u,hu,pu⟩ := a _ h
  obtain ⟨v,hv,pv⟩ := b _ h
  obtain ⟨t,ht,e⟩ := exists_between (lt_min (lt_min hu hv) (zero_lt_one' ℝ))
  obtain ⟨h1,h2⟩ := lt_min_iff.mp e
  obtain ⟨e1,e2⟩ := lt_min_iff.mp h1
  have l := pu t ht e1
  rw [eq t ht h2, abs_sub_comm] at l
  have bad := (abs_sub_le x (g t) y).trans_lt (add_lt_add l (pv t ht e2))
  rw [add_halves] at bad
  exact lt_irrefl _ bad

theorem add (a : Lim f x) (b : Lim g y) : Lim (fun t => f t + g t) (x+y) := by
  intro ε he
  obtain ⟨u,hu,pu⟩ := a _ (half_pos he)
  obtain ⟨v,hv,pv⟩ := b _ (half_pos he)
  refine ⟨min u v, lt_min hu hv, ?_⟩
  intro t ht e
  obtain ⟨e1,e2⟩ := lt_min_iff.mp e
  rw [show f t + g t - (x + y) = (f t - x) + (g t - y) by ring]
  exact (abs_add_le _ _).trans_lt ((add_lt_add (pu t ht e1) (pv t ht e2)).trans_eq
    (add_halves ε))

theorem sub (a : Lim f x) (b : Lim g y) : Lim (fun t => f t - g t) (x-y) := by
  have neg : Lim (fun t => -g t) (-y) := by
    intro ε he
    obtain ⟨v,hv,pv⟩ := b ε he
    exact ⟨v,hv,fun t ht e => by rw [neg_sub_neg, abs_sub_comm]; exact pv t ht e⟩
  exact a.add neg

theorem mul (a : Lim f x) (b : Lim g y) : Lim (fun t => f t * g t) (x*y) := by
  intro ε he
  have px : 0 < |x|+1 := by positivity
  have py : 0 < |y|+1 := by positivity
  obtain ⟨u,hu,pu⟩ := a _ (div_pos (half_pos he) py)
  obtain ⟨v,hv,pv⟩ := b _ (lt_min zero_lt_one (div_pos (half_pos he) px))
  refine ⟨min u v, lt_min hu hv, ?_⟩
  intro t ht e
  obtain ⟨e1,e2⟩ := lt_min_iff.mp e
  obtain ⟨g1,g2⟩ := lt_min_iff.mp (pv t ht e2)
  have gb : |g t| ≤ |y|+1 := by linarith [abs_sub_abs_le_abs_sub (g t) y]
  have l : |(f t-x) * g t| < ε/2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left gb (abs_nonneg _)).trans_lt
      ((lt_div_iff₀ py).mp (pu t ht e1))
  have r : |(g t-y) * x| < ε/2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (abs_nonneg _)).trans_lt ((lt_div_iff₀ px).mp g2)
  rw [show f t * g t - x*y = (f t-x) * g t + (g t-y) * x by ring]
  exact (abs_add_le _ _).trans_lt ((add_lt_add l r).trans_eq (add_halves ε))

theorem inv (b : Lim g y) (n : y ≠ 0) : Lim (fun t => (g t)⁻¹) y⁻¹ := by
  intro ε he
  have p := abs_pos.mpr n
  obtain ⟨v,hv,pv⟩ := b _ (lt_min (half_pos p) (mul_pos he (mul_pos (half_pos p) p)))
  refine ⟨v,hv,?_⟩
  intro t ht e
  obtain ⟨h1,h2⟩ := lt_min_iff.mp (pv t ht e)
  have gl : |y|/2 < |g t| := by
    rw [abs_sub_comm] at h1
    linarith [abs_sub_abs_le_abs_sub y (g t)]
  have q := (half_pos p).trans gl
  rw [inv_sub_inv (abs_pos.mp q) n, abs_div, abs_mul, abs_sub_comm,
    div_lt_iff₀ (mul_pos q p)]
  exact h2.trans (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right gl p) he)

theorem div (a : Lim f x) (b : Lim g y) (n : y ≠ 0) :
    Lim (fun t => f t / g t) (x/y) := by
  simp only [div_eq_mul_inv]
  exact a.mul (b.inv n)

variable {ι : Type} {w : ι → ℝ → ℝ} {z : ι → ℝ}

theorem sum (S : Finset ι) (h : ∀ i ∈ S, Lim (w i) (z i)) :
    Lim (fun t => ∑ i ∈ S, w i t) (∑ i ∈ S, z i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const
  | insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem prod (S : Finset ι) (h : ∀ i ∈ S, Lim (w i) (z i)) :
    Lim (fun t => ∏ i ∈ S, w i t) (∏ i ∈ S, z i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty]; exact const
  | insert i S hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

end Lim

namespace Table

variable {c : Fin n → ℕ} (A : Table G c)

def mix (t : ℝ) (i : Fin n) (x : Val c) (v : Fin (c i)) :=
  (1 - t) * A.f i x v + t / (c i : ℝ)

def positive (t : ℝ) (ht : 0 < t) (hu : t < 1) : Model G (fun i => Fin (c i)) where
  cpt := A.mix t
  local_ i x y h := by unfold mix; rw [A.loc i x y h]
  pos i x v := add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr hu.le) (A.nn i x v)) (div_pos ht (by exact_mod_cast A.live i))
  norm i x := by
    have ne : (c i : ℝ) ≠ 0 := by exact_mod_cast (A.live i).ne'
    simp only [mix, sum_add_distrib, ← mul_sum, A.norm, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, mul_div_cancel₀ _ ne]
    ring

theorem mix_law (t : ℝ) (ht : 0 < t) (hu : t < 1) (T : Fin n) (z : Val c) :
    law (A.mix t) T true z = (A.positive t ht hu).doJoint {T} z := by
  funext x
  unfold law Model.doJoint
  simp only [true_and, mem_singleton, forall_eq, sdiff_singleton_eq_erase]
  rw [← mul_prod_erase _ _ (mem_univ T)]
  simp only [↓reduceIte]
  split
  · rw [one_mul]
    apply prod_congr rfl
    intro i hi
    rw [ite_eq_right (mem_erase.mp hi).1]
    rfl
  · simp

theorem tends (T : Fin n) (d : Bool) (z : Val c) (S : Finset (Fin n)) (x : Val c) :
    Lim (fun t => marg (law (A.mix t) T d z) S x)
      (marg (law A.f T d z) S x) := by
  have e := Lim.ident
  unfold marg
  apply Lim.sum
  intro y _
  unfold law
  apply Lim.prod
  intro i _
  by_cases h : d = true ∧ i = T
  · simp only [h]; exact Lim.const
  simp only [h, ↓reduceIte, mix]
  have p : Lim (fun t => t / (c i : ℝ)) (0 / (c i : ℝ)) :=
    e.div Lim.const (by exact_mod_cast (A.live i).ne')
  simpa only [sub_zero, one_mul, zero_div, add_zero] using
    (((Lim.const (x := (1:ℝ))).sub e).mul
      (Lim.const (x := A.f i y (y i)))).add p

end Table

theorem eval_pos {p : Bits 4 → ℝ} (hp : ∀ x, 0 < p x) (f : Formula R) (x : Bits 4) :
    0 < f.eval p x := by
  induction f generalizing x with
  | prob v S =>
    exact div_pos (marg_pos (fun i => (hp i).le) _ (hp x))
      (marg_pos (fun i => (hp i).le) _ (hp x))
  | mul f g a b => exact mul_pos (a x) (b x)
  | div f g a b => exact div_pos (a x) (b x)
  | sum S f h => exact sum_pos (fun y _ => h y) ⟨x, by simp⟩

namespace Net
variable (N : Net G r m)

def mass (g : Gate m) (d : Bool) (w : Bits 4) : ℝ :=
  ∑ u, (raw g d w u : ℝ) / (denom m : ℝ)

theorem mass_pos (g : Gate m) (w : Bits 4) : 0 < mass g false w := by
  apply sum_pos _ univ_nonempty
  intro u _
  apply div_pos
  · apply Nat.cast_pos.mpr
    simp only [raw, unitWt, Bool.false_eq_true, false_and, ↓reduceIte]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (wt_pos _ _) (wt_pos _ _))
      (wt_pos _ _)) (wt_pos _ _)
  · unfold denom
    positivity

theorem marg_code (ac : Acyclic G) (d : Bool) (S : Finset R) (x : State r m) :
    marg (law N.kernel (r 0) d N.point) (S.image r) x =
      marg (mass N.gate d) S (obs x) := by
  let f := fun w : Bits 4 => if ∀ i ∈ S, w i = obs x i then (1:ℝ) else 0
  have eq (y : State r m) :
      (∀ j ∈ S.image r, y j = x j) ↔ ∀ i ∈ S, obs y i = obs x i := by
    simp only [forall_mem_image, obs, Equiv.apply_eq_iff_eq]
  rw [marg, marg, sum_filter, sum_filter]
  have h := N.sum_law ac d f
  simp only [← mul_sum] at h
  simp only [f, ite_mul, one_mul, zero_mul] at h
  simp only [eq, mass]
  refine h.trans (sum_congr rfl ?_)
  intro w _
  split <;> rfl

theorem tends_marg (ac : Acyclic G) (d : Bool) (S : Finset R) (x : State r m) :
    Lim (fun t => marg (law (N.table.mix t) (r 0) d N.point) (S.image r) x)
      (marg (mass N.gate d) S (obs x)) := by
  rw [← N.marg_code ac]
  exact N.table.tends _ _ _ _ _

-- Rebinding just the roles in S is a bijection on the corresponding
-- sets of assignments, since all other coordinates stay fixed.
theorem rebind (hr : Function.Injective r) (S : Finset R) (x : State r m)
    (f : Bits 4 → ℝ) :
    ∑ y ∈ off (S.image r) x, f (obs y) = ∑ w ∈ off S (obs x), f w := by
  classical
  apply sum_bij (fun y _ => obs y)
  · intro y h
    simp only [off, mem_filter, mem_univ, true_and] at *
    intro i hi
    rw [obs, obs, h (r i) (by simpa [hr.eq_iff])]
  · intro y hy z hz e
    simp only [off, mem_filter, mem_univ, true_and] at hy hz
    funext i
    by_cases hi : i ∈ S.image r
    · obtain ⟨a,_,rfl⟩ := mem_image.mp hi
      exact (re m _ (isRole r a)).injective (congrFun e a)
    · rw [hy i hi, hz i hi]
  · intro w hw
    simp only [off, mem_filter, mem_univ, true_and] at hw
    let y : State r m := fun i =>
      if h : Hidden r i then x i else (re m i h).symm (w (Function.invFun r i))
    refine ⟨y, ?_, ?_⟩
    · simp only [off, mem_filter, mem_univ, true_and]
      intro i hi
      unfold y
      split
      · rfl
      next h =>
        unfold Hidden at h
        push Not at h
        obtain ⟨a,rfl⟩ := h
        rw [Function.leftInverse_invFun hr a, hw a (fun h => hi (mem_image_of_mem r h))]
        exact Equiv.symm_apply_apply _ _
    · funext a
      simp [obs, y, isRole, Function.leftInverse_invFun hr a]
  · intros; rfl

theorem tends_eval (ac : Acyclic G) (f : Formula R) (x : State r m) :
    Lim (fun t => (f.map r).eval (law (N.table.mix t) (r 0) false N.point) x)
      (f.eval (mass N.gate false) (obs x)) := by
  induction f generalizing x with
  | prob a S =>
    simp only [Formula.map, Formula.eval_prob, cond, ← image_singleton, ← image_union]
    exact (N.tends_marg ac false _ x).div (N.tends_marg ac false _ x)
      (marg_pos (fun w => (mass_pos _ w).le) _ (mass_pos _ _)).ne'
  | mul f g hf hg => exact (hf x).mul (hg x)
  | div f g hf hg => exact (hf x).div (hg x) (eval_pos (mass_pos _) _ _).ne'
  | sum S f ih =>
    change Lim (fun t => ∑ y ∈ off (S.image r) x,
      (f.map r).eval (law (N.table.mix t) (r 0) false N.point) y)
        (∑ w ∈ off S (obs x), f.eval (mass N.gate false) w)
    rw [← rebind N.inj S x]
    exact Lim.sum _ (fun y _ => ih y)

-- The observed four-role law stays positive at the limit. Thus every
-- denominator used by the formula has a nonzero limit.
theorem forced (ac : Acyclic G) (valid : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    F.eval (mass N.gate false) (fun _ => true) =
      marg (mass N.gate true) {1} (fun _ => true) := by
  have a := N.tends_eval ac F N.point
  have b := N.tends_marg ac true {1} N.point
  simp only [point, obs_code, image_singleton] at a b
  refine a.unique b ?_
  intro t h1 h2
  have eq : law (N.table.mix t) (r 0) false N.point =
      (N.table.positive t h1 h2).joint := by
    funext x
    simp only [law, Bool.false_eq_true, false_and, ↓reduceIte]
    rfl
  change (F.map r).eval (law (N.table.mix t) (r 0) false N.point) N.point =
    marg (law (N.table.mix t) (r 0) true N.point) {r 1} N.point
  rw [eq, N.table.mix_law t h1 h2]
  exact valid _ _ _

end Net

open Net

-- Compute sums over binary assignments by recursion on their length.
def foldBits {α : Type} (add : α → α → α) : ∀ k, (Bits k → α) → α
  | 0, f => f (fun _ => false)
  | k+1, f =>
    add (foldBits add k fun w => f (Fin.cons true w))
        (foldBits add k fun w => f (Fin.cons false w))

theorem foldBits_sum {α : Type} [AddCommMonoid α] (k : ℕ) (f : Bits k → α) :
    foldBits (· + ·) k f = ∑ w, f w := by
  induction k with
  | zero => exact (Fintype.sum_subsingleton _ (fun _ => false)).symm
  | succ k h =>
    rw [← (Fin.consEquiv (fun _ : Fin (k+1) => Bool)).sum_comp f,
      Fintype.sum_prod_type, Fintype.sum_bool]
    rw [foldBits, h, h]
    rfl

def count (g : Gate m) (d : Bool) (S : Finset R) (x : Bits 4) :=
  foldBits (· + ·) 4 fun w =>
    if ∀ i ∈ S, w i = x i then foldBits (· + ·) m (raw g d w) else 0

theorem marg_count (g : Gate m) (d : Bool) (S : Finset R) (x : Bits 4) :
    marg (mass g d) S x = (count g d S x : ℝ) / denom m := by
  unfold count marg mass
  rw [foldBits_sum, Nat.cast_sum, sum_div, sum_filter]
  apply sum_congr rfl
  intro w _
  by_cases e : ∀ i ∈ S, w i = x i
  · rw [ite_eq_left e, ite_eq_left e, foldBits_sum, Nat.cast_sum, sum_div]
  · simp [e]

theorem den_pos (m : ℕ) : 0 < (denom m : ℝ) := by
  unfold denom
  positivity

-- Unreduced fractions keep the numerical checks entirely in ℕ.
-- Rep certifies both positivity conditions and the interpretation in ℝ.
structure Fr where
  num : ℕ
  den : ℕ

namespace Fr
def add (a b : Fr) := Fr.mk (a.num*b.den+a.den*b.num) (a.den*b.den)
def mul (a b : Fr) := Fr.mk (a.num*b.num) (a.den*b.den)
def div (a b : Fr) := Fr.mk (a.num*b.den) (a.den*b.num)
def Rep (a : Fr) (x : ℝ) : Prop :=
  (a.num : ℝ) ≠ 0 ∧ (a.den : ℝ) ≠ 0 ∧ x = (a.num : ℝ) / a.den

variable {a b : Fr} {x y : ℝ}
theorem Rep.add (h : a.Rep x) (k : b.Rep y) : (a.add b).Rep (x+y) := by
  simp only [Rep, Fr.add, Nat.cast_mul, Nat.cast_add, h.2.2, k.2.2,
    div_add_div _ _ h.2.1 k.2.1]
  have ha := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h.1)
  have hb := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm k.2.1)
  exact ⟨(add_pos_of_pos_of_nonneg (mul_pos ha hb) (by positivity)).ne',
    mul_ne_zero h.2.1 k.2.1, trivial⟩

theorem Rep.mul (h : a.Rep x) (k : b.Rep y) : (a.mul b).Rep (x*y) := by
  refine ⟨?_,?_,?_⟩
  · simpa only [Fr.mul, Nat.cast_mul] using mul_ne_zero h.1 k.1
  · simpa only [Fr.mul, Nat.cast_mul] using mul_ne_zero h.2.1 k.2.1
  · simp only [Fr.mul, h.2.2, k.2.2, Nat.cast_mul, div_mul_div_comm]

theorem Rep.div (h : a.Rep x) (k : b.Rep y) : (a.div b).Rep (x/y) := by
  refine ⟨?_,?_,?_⟩
  · simpa only [Fr.div, Nat.cast_mul] using mul_ne_zero h.1 k.2.1
  · simpa only [Fr.div, Nat.cast_mul] using mul_ne_zero h.2.1 k.1
  · simp only [Fr.div, h.2.2, k.2.2, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring

end Fr

def freq (g : Gate m) (S : Finset R) (w : Bits 4) := Fr.mk (count g false S w) (denom m)

theorem freq_rep (g : Gate m) (S : Finset R) (w : Bits 4) :
    (freq g S w).Rep (marg (mass g false) S w) := by
  have hp := marg_pos (fun z => (mass_pos g z).le) S (mass_pos g w)
  rw [marg_count] at hp
  exact ⟨fun e => hp.ne' (by change (count g false S w : ℝ) = 0 at e; rw [e, zero_div]),
    (den_pos m).ne', marg_count _ _ _ _⟩

def cp (g : Gate m) (a : R) (S : Finset R) (w : Bits 4) :=
  (freq g ({a} ∪ S) w).div (freq g S w)

theorem cp_rep (g : Gate m) (a : R) (S : Finset R) (w : Bits 4) :
    (cp g a S w).Rep (cond (mass g false) {a} S w) :=
  (freq_rep _ _ _).div (freq_rep _ _ _)

def pairQ (g : Gate m) (w : Bits 4) :=
  (cp g 0 {1,2} w).mul (cp g 1 {2,3} w)

def termF (g : Gate m) (w : Bits 4) :=
  (cp g 2 ∅ w).mul ((cp g 3 ∅ w).mul ((pairQ g w).div
    ((pairQ g (Function.update w 1 true)).add (pairQ g (Function.update w 1 false)))))

def oneW : Bits 4 := fun _ => true
def twoW (a b : Bool) : Bits 4 := Function.update (Function.update oneW 3 b) 2 a

def calcF (g : Gate m) :=
  ((termF g (twoW true true)).add (termF g (twoW false true))).add
    ((termF g (twoW true false)).add (termF g (twoW false false)))

theorem evalRep (g : Gate m) : (calcF g).Rep (F.eval (mass g false) oneW) := by
  have so (S : Finset R) (f : Formula R) (x : Bits 4) :
      (Formula.sum S f).eval (mass g false) x = ∑ z ∈ off S x, f.eval (mass g false) z := rfl
  have single (a : R) (x : Bits 4) (f : Bits 4 → ℝ) :
      (∑ z ∈ off {a} x, f z)
        = f (Function.update x a true) + f (Function.update x a false) := by
    change (∑ z ∈ off (insert a ∅) x, f z) = _
    rw [sum_off_insert (notMem_empty a), off_empty, sum_singleton, Fintype.sum_bool]
  have both (f : Bits 4 → ℝ) :
      (∑ z ∈ off {2,3} oneW, f z)
        = (f (twoW true true) + f (twoW false true)) +
          (f (twoW true false) + f (twoW false false)) := by
    change (∑ z ∈ off (insert 2 (insert 3 ∅)) oneW, f z) = _
    rw [sum_off_insert (by decide : (2:R) ∉ insert 3 (∅ : Finset R)),
      sum_off_insert (notMem_empty 3), off_empty, sum_singleton]
    simp only [Fintype.sum_bool, twoW]
  unfold F
  simp only [so, both, Formula.eval_mul, Formula.eval_div, single,
    Formula.eval_prob]
  have q (x : Bits 4) := (cp_rep g 0 {1,2} x).mul (cp_rep g 1 {2,3} x)
  have t (x : Bits 4) := (cp_rep g 2 ∅ x).mul ((cp_rep g 3 ∅ x).mul
    ((q x).div ((q (Function.update x 1 true)).add (q (Function.update x 1 false)))))
  exact ((t (twoW true true)).add (t (twoW false true))).add
    ((t (twoW true false)).add (t (twoW false false)))

def differs (g : Gate m) :=
  (calcF g).num * denom m ≠ count g true {1} oneW * (calcF g).den

theorem impossible (N : Net G r m) (ac : Acyclic G)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) (dif : differs N.gate) : False := by
  have h := N.forced ac hv
  have e := evalRep N.gate
  change F.eval _ oneW = marg _ _ oneW at h
  rw [e.2.2, marg_count, div_eq_div_iff e.2.1 (den_pos _).ne'] at h
  apply dif
  exact_mod_cast h

-- Extend a cut on the four roles through all internal vertices.
theorem Link.prepend {i j k : Fin n} (e : i ∈ G j) (h : Hidden r j)
    (l : Link G r j k) : Link G r i k := by
  induction l with
  | edge a => exact .step (.edge e) h a
  | step _ u a ih => exact .step ih u a

def Paint (G : Graph (Fin n)) (r : R → Fin n) (L : R → Prop) (i : Fin n) :=
  ∃ a, L a ∧ (r a = i ∨ (Hidden r i ∧ Link G r i (r a)))

theorem painted {L : R → Prop} {a : R} (h : L a) : Paint G r L (r a) :=
  ⟨a,h,.inl rfl⟩

theorem hue {L : R → Prop} {a : R} (hr : Function.Injective r)
    (h : Paint G r L (r a)) : L a := by
  obtain ⟨b,hb,e | ⟨u,_⟩⟩ := h
  · exact hr e ▸ hb
  · exact (isRole r a u).elim

theorem paintDisjoint (hr : Function.Injective r) {L M : R → Prop}
    (dis : ∀ a, L a → M a → False) (fork : ∀ a b, L a → M b → U G r a b → False)
    (i : Fin n) (hi : Paint G r L i) (hj : Paint G r M i) : False := by
  obtain ⟨a,ha,e | ⟨h,l⟩⟩ := hi
  · subst i
    exact dis a ha (hue hr hj)
  obtain ⟨b,hb,e | ⟨_,k⟩⟩ := hj
  · exact h b e
  · exact fork a b ha hb ⟨i,h,l,k⟩

def ClosedUp (H : Graph (Fin n)) (Z : Finset (Fin n)) (P : Fin n → Prop) :=
  ∀ i j, j ∈ H i → j ∉ Z → P i → P j

theorem paintUp {L : R → Prop} {Z T : Finset R}
    (h : ∀ a b, a ∉ Z → a ∉ T → L b → D G r a b → L a) :
    ClosedUp (under G (T.image r)) (Z.image r) (Paint G r L) := by
  rintro i j e hz ⟨b,hb,u⟩
  obtain ⟨e,ht⟩ := mem_sdiff.mp e
  have link : Link G r j (r b) := by
    rcases u with eq | ⟨hi,li⟩
    · subst i; exact .edge e
    · exact li.prepend e hi
  by_cases v : Hidden r j
  · exact ⟨b,hb,.inr ⟨v,link⟩⟩
  · unfold Hidden at v
    push Not at v
    obtain ⟨a,rfl⟩ := v
    exact painted (h a b (fun ha => hz (mem_image_of_mem r ha))
      (fun ha => ht (mem_image_of_mem r ha)) hb link)

theorem keep {s : Finset (Fin n)} {f : Finset (Fin n) → Finset (Fin n)}
    {p : Fin n → Prop} (hs : ∀ i ∈ s, p i)
    (step : ∀ t, (∀ i ∈ t, p i) → ∀ i ∈ f t, p i) (k : ℕ) :
    ∀ i ∈ f^[k] s, p i := by
  induction k with
  | zero => exact hs
  | succ k ih => rw [Function.iterate_succ_apply']; exact step _ ih

theorem upAnc {p : Fin n → Prop} {s : Finset (Fin n)} (hs : ∀ i ∈ s, p i)
    (step : ∀ i j, j ∈ G i → p i → p j) : ∀ i ∈ ancestors G s, p i := by
  apply keep hs
  intro t ht i hi
  rcases mem_union.mp hi with h | h
  · exact ht i h
  · simp only [mem_filter, mem_univ, true_and] at h
    obtain ⟨j,hj,e⟩ := h
    exact step _ _ e (ht j hj)

theorem noAnc (hr : Function.Injective r) {L : R → Prop} {a b : R}
    (na : ¬ L a) (lb : L b) (cl : ∀ i j, L j → D G r i j → L i) :
    r a ∉ ancestors G {r b} := by
  have h := paintUp (Z := ∅) (T := ∅) (fun i j _ _ => cl i j)
  simp only [image_empty, under_empty, ClosedUp, notMem_empty, not_false_eq_true, true_implies] at h
  intro e
  exact na (hue hr (upAnc (p := Paint G r L) (s := {r b}) (by
    intro i hi; rw [mem_singleton.mp hi]; exact painted lb) h _ e))

-- Outside Z, every moral edge in the ancestral set preserves the
-- side of the cut. In particular, parents of a common child inherit
-- the child's side even when that child is in Z.
theorem cutDir {x y : Fin n} {Z : Finset (Fin n)} {P Q : Fin n → Prop}
    (px : P x) (qy : Q y) (cover : ∀ i ∈ Z, P i ∨ Q i)
    (sep : ∀ i, P i → Q i → False) (cp : ClosedUp G Z P) (cq : ClosedUp G Z Q) :
    DSepDir G {x} {y} Z := by
  let A := ancestors G ({x} ∪ {y} ∪ Z)
  have col : ∀ i ∈ A, P i ∨ Q i := by
    apply upAnc
    · intro i hi
      simp only [mem_union, mem_singleton] at hi
      rcases hi with (rfl|rfl) | h
      · exact .inl px
      · exact .inr qy
      · exact cover i h
    · intro i j e h
      by_cases hj : j ∈ Z
      · exact cover j hj
      exact h.imp (cp i j e hj) (cq i j e hj)
  have same (i j) (e : j ∈ G i) (hi : i ∈ A) (hj : j ∉ Z) (pj : P j) : P i :=
    (col i hi).resolve_right fun qi => sep j pj (cq i j e hj qi)
  have step (i j) (pi : P i) (ni : i ∉ Z) (nj : j ∉ Z) (e : moralAdj G A i j) : P j := by
    rcases e with ⟨_,h,e | e | ⟨k,hk,ik,jk⟩⟩
    · exact cp _ _ e nj pi
    · exact same _ _ e h ni pi
    · exact cp _ _ jk nj (same _ _ ik hk ni pi)
  have reach : ∀ k, ∀ i ∈ (addNeighbours G A Z)^[k] ({x} \ Z), P i ∧ i ∉ Z := by
    intro k
    apply keep
    · intro i h
      obtain ⟨h,ni⟩ := mem_sdiff.mp h
      exact ⟨(mem_singleton.mp h).symm ▸ px, ni⟩
    · intro t ht j h
      rcases mem_union.mp h with h | h
      · exact ht _ h
      simp only [mem_filter, mem_univ, true_and] at h
      obtain ⟨nj,i,hi,e⟩ := h
      exact ⟨step _ _ (ht i hi).1 (ht i hi).2 nj e, nj⟩
  apply disjoint_left.mpr
  intro i hi hy
  obtain rfl := mem_singleton.mp (mem_sdiff.mp hy).1
  exact sep i (reach _ i hi).1 qy

theorem cut (hr : Function.Injective r) {x y : R} {Z T : Finset R} (P Q : R → Prop)
    (px : P x) (qy : Q y) (cover : ∀ i ∈ Z, P i ∨ Q i)
    (sep : ∀ i, P i → Q i → False)
    (cp : ∀ i j, i ∉ Z → i ∉ T → P j → D G r i j → P i)
    (cq : ∀ i j, i ∉ Z → i ∉ T → Q j → D G r i j → Q i)
    (fork : ∀ i j, P i → Q j → U G r i j → False) :
    DSep (under G (T.image r)) {r x} {r y} (Z.image r) := by
  have z : ∀ i ∈ Z.image r, Paint G r P i ∨ Paint G r Q i := by
    intro i h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact (cover j hj).imp painted painted
  have d := paintDisjoint hr sep fork
  exact ⟨cutDir (painted px) (painted qy) z d (paintUp cp) (paintUp cq),
    cutDir (painted qy) (painted px) (fun i h => (z i h).symm)
      (fun i q p => d i p q) (paintUp cq) (paintUp cp)⟩

-- Each certificate records the two sides of a cut as predicates on R.
-- The four digits after the underscore label T,Y,A,B in that order.
-- A digit of 1 or 2 denotes its side, and 0 leaves the role uncolored.
-- For a non-ancestry certificate only the second side is needed.
theorem cut0_0211 (hr : Function.Injective r)
    (nd01 : ¬ D G r 0 1) (nd02 : ¬ D G r 0 2) (nd03 : ¬ D G r 0 3) (nd12 : ¬ D G r 1 2)
    (nd13 : ¬ D G r 1 3) (nd31 : ¬ D G r 3 1) (nu12 : ¬ U G r 1 2) (nu13 : ¬ U G r 1 3) :
    DSep G {r 3} {r 1} {r 2} := by
  have h := cut (G := G) (x := 3) (y := 1) (Z := {2}) (T := ∅) hr
    ![False, False, True, True] ![False, True, False, False] trivial trivial
    (by intro j hj; obtain rfl := mem_singleton.mp hj; exact Or.inl trivial)
    (by simp [Fin.forall_fin_succ])
    (by simp [Fin.forall_fin_succ, nd02, nd03, nd12, nd13])
    (by simp [Fin.forall_fin_succ, nd01, nd31])
    (by simp [Fin.forall_fin_succ]; grind only [U.flip])
  simpa only [image_empty, image_singleton, under_empty] using h

theorem cut0_1221 (hr : Function.Injective r)
    (nd01 : ¬ D G r 0 1) (nd02 : ¬ D G r 0 2) (nd10 : ¬ D G r 1 0) (nd13 : ¬ D G r 1 3)
    (nd31 : ¬ D G r 3 1) (nd32 : ¬ D G r 3 2) (nu01 : ¬ U G r 0 1) (nu02 : ¬ U G r 0 2)
    (nu13 : ¬ U G r 1 3) (nu23 : ¬ U G r 2 3) :
    DSep G {r 3} {r 1} {r 2} := by
  have h := cut (G := G) (x := 3) (y := 1) (Z := {2}) (T := ∅) hr
    ![True, False, False, True] ![False, True, True, False] trivial trivial
    (by intro j hj; obtain rfl := mem_singleton.mp hj; exact Or.inr trivial)
    (by simp [Fin.forall_fin_succ])
    (by simp [Fin.forall_fin_succ, nd10, nd13])
    (by simp [Fin.forall_fin_succ, nd01, nd02, nd31, nd32])
    (by simp [Fin.forall_fin_succ]; grind only [U.flip])
  simpa only [image_empty, image_singleton, under_empty] using h

theorem cut0_1211 (hr : Function.Injective r)
    (nd01 : ¬ D G r 0 1) (nd10 : ¬ D G r 1 0) (nd12 : ¬ D G r 1 2) (nd13 : ¬ D G r 1 3)
    (nd31 : ¬ D G r 3 1) (nu01 : ¬ U G r 0 1) (nu12 : ¬ U G r 1 2) (nu13 : ¬ U G r 1 3) :
    DSep G {r 3} {r 1} {r 2} := by
  have h := cut (G := G) (x := 3) (y := 1) (Z := {2}) (T := ∅) hr
    ![True, False, True, True] ![False, True, False, False] trivial trivial
    (by intro j hj; obtain rfl := mem_singleton.mp hj; exact Or.inl trivial)
    (by simp [Fin.forall_fin_succ])
    (by simp [Fin.forall_fin_succ, nd10, nd12, nd13])
    (by simp [Fin.forall_fin_succ, nd01, nd31])
    (by simp [Fin.forall_fin_succ]; grind only [U.flip])
  simpa only [image_empty, image_singleton, under_empty] using h

theorem cut0_2211 (hr : Function.Injective r)
    (nd02 : ¬ D G r 0 2) (nd03 : ¬ D G r 0 3) (nd12 : ¬ D G r 1 2) (nd13 : ¬ D G r 1 3)
    (nd30 : ¬ D G r 3 0) (nd31 : ¬ D G r 3 1) (nu02 : ¬ U G r 0 2) (nu03 : ¬ U G r 0 3)
    (nu12 : ¬ U G r 1 2) (nu13 : ¬ U G r 1 3) :
    DSep G {r 3} {r 1} {r 2} := by
  have h := cut (G := G) (x := 3) (y := 1) (Z := {2}) (T := ∅) hr
    ![False, False, True, True] ![True, True, False, False] trivial trivial
    (by intro j hj; obtain rfl := mem_singleton.mp hj; exact Or.inl trivial)
    (by simp [Fin.forall_fin_succ])
    (by simp [Fin.forall_fin_succ, nd02, nd03, nd12, nd13])
    (by simp [Fin.forall_fin_succ, nd30, nd31])
    (by simp [Fin.forall_fin_succ]; grind only [U.flip])
  simpa only [image_empty, image_singleton, under_empty] using h

theorem cut0_2221 (hr : Function.Injective r)
    (nd03 : ¬ D G r 0 3) (nd13 : ¬ D G r 1 3) (nd30 : ¬ D G r 3 0) (nd31 : ¬ D G r 3 1)
    (nd32 : ¬ D G r 3 2) (nu03 : ¬ U G r 0 3) (nu13 : ¬ U G r 1 3) (nu23 : ¬ U G r 2 3) :
    DSep G {r 3} {r 1} {r 2} := by
  have h := cut (G := G) (x := 3) (y := 1) (Z := {2}) (T := ∅) hr
    ![False, False, False, True] ![True, True, True, False] trivial trivial
    (by intro j hj; obtain rfl := mem_singleton.mp hj; exact Or.inr trivial)
    (by simp [Fin.forall_fin_succ])
    (by simp [Fin.forall_fin_succ, nd03, nd13])
    (by simp [Fin.forall_fin_succ, nd30, nd31, nd32])
    (by simp [Fin.forall_fin_succ]; grind only [U.flip])
  simpa only [image_empty, image_singleton, under_empty] using h

theorem cut1_0220 (hr : Function.Injective r)
    (nd01 : ¬ D G r 0 1) (nd02 : ¬ D G r 0 2) (nd31 : ¬ D G r 3 1) (nd32 : ¬ D G r 3 2) :
    r 0 ∉ ancestors G {r 2} := by
  refine noAnc (L := ![False, True, True, False]) hr (fun a => a) trivial ?_
  simp [Fin.forall_fin_succ, nd01, nd02, nd31, nd32]

theorem cut1_0022 (hr : Function.Injective r)
    (nd02 : ¬ D G r 0 2) (nd03 : ¬ D G r 0 3) (nd12 : ¬ D G r 1 2) (nd13 : ¬ D G r 1 3) :
    r 0 ∉ ancestors G {r 2} := by
  refine noAnc (L := ![False, False, True, True]) hr (fun a => a) trivial ?_
  simp [Fin.forall_fin_succ, nd02, nd03, nd12, nd13]

theorem cut1_0020 (hr : Function.Injective r)
    (nd02 : ¬ D G r 0 2) (nd12 : ¬ D G r 1 2) (nd32 : ¬ D G r 3 2) :
    r 0 ∉ ancestors G {r 2} := by
  refine noAnc (L := ![False, False, True, False]) hr (fun a => a) trivial ?_
  simp [Fin.forall_fin_succ, nd02, nd12, nd32]

theorem cut2_1211 (hr : Function.Injective r)
    (nd10 : ¬ D G r 1 0) (nd12 : ¬ D G r 1 2) (nd13 : ¬ D G r 1 3) (nd31 : ¬ D G r 3 1)
    (nu01 : ¬ U G r 0 1) (nu12 : ¬ U G r 1 2) (nu13 : ¬ U G r 1 3) :
    DSep (under G {r 0}) {r 0} {r 1} {r 2} := by
  have h := cut (G := G) (x := 0) (y := 1) (Z := {2}) (T := {0}) hr
    ![True, False, True, True] ![False, True, False, False] trivial trivial
    (by intro j hj; obtain rfl := mem_singleton.mp hj; exact Or.inl trivial)
    (by simp [Fin.forall_fin_succ])
    (by simp [Fin.forall_fin_succ, nd10, nd12, nd13])
    (by simp [Fin.forall_fin_succ, nd31])
    (by simp [Fin.forall_fin_succ]; grind only [U.flip])
  simpa only [image_empty, image_singleton, under_empty] using h

theorem cut2_1210 (hr : Function.Injective r)
    (nd10 : ¬ D G r 1 0) (nd12 : ¬ D G r 1 2) (nd30 : ¬ D G r 3 0) (nd31 : ¬ D G r 3 1)
    (nd32 : ¬ D G r 3 2) (nu01 : ¬ U G r 0 1) (nu12 : ¬ U G r 1 2) :
    DSep (under G {r 0}) {r 0} {r 1} {r 2} := by
  have h := cut (G := G) (x := 0) (y := 1) (Z := {2}) (T := {0}) hr
    ![True, False, True, False] ![False, True, False, False] trivial trivial
    (by intro j hj; obtain rfl := mem_singleton.mp hj; exact Or.inl trivial)
    (by simp [Fin.forall_fin_succ])
    (by simp [Fin.forall_fin_succ, nd10, nd12, nd30, nd32])
    (by simp [Fin.forall_fin_succ, nd31])
    (by simp [Fin.forall_fin_succ]; grind only [U.flip])
  simpa only [image_empty, image_singleton, under_empty] using h

theorem cut2_1221 (hr : Function.Injective r)
    (nd10 : ¬ D G r 1 0) (nd13 : ¬ D G r 1 3) (nd31 : ¬ D G r 3 1) (nd32 : ¬ D G r 3 2)
    (nu01 : ¬ U G r 0 1) (nu02 : ¬ U G r 0 2) (nu13 : ¬ U G r 1 3) (nu23 : ¬ U G r 2 3) :
    DSep (under G {r 0}) {r 0} {r 1} {r 2} := by
  have h := cut (G := G) (x := 0) (y := 1) (Z := {2}) (T := {0}) hr
    ![True, False, False, True] ![False, True, True, False] trivial trivial
    (by intro j hj; obtain rfl := mem_singleton.mp hj; exact Or.inr trivial)
    (by simp [Fin.forall_fin_succ])
    (by simp [Fin.forall_fin_succ, nd10, nd13])
    (by simp [Fin.forall_fin_succ, nd31, nd32])
    (by simp [Fin.forall_fin_succ]; grind only [U.flip])
  simpa only [image_empty, image_singleton, under_empty] using h

theorem cut2_1220 (hr : Function.Injective r)
    (nd10 : ¬ D G r 1 0) (nd30 : ¬ D G r 3 0) (nd31 : ¬ D G r 3 1) (nd32 : ¬ D G r 3 2)
    (nu01 : ¬ U G r 0 1) (nu02 : ¬ U G r 0 2) :
    DSep (under G {r 0}) {r 0} {r 1} {r 2} := by
  have h := cut (G := G) (x := 0) (y := 1) (Z := {2}) (T := {0}) hr
    ![True, False, False, False] ![False, True, True, False] trivial trivial
    (by intro j hj; obtain rfl := mem_singleton.mp hj; exact Or.inr trivial)
    (by simp [Fin.forall_fin_succ])
    (by simp [Fin.forall_fin_succ, nd10, nd30])
    (by simp [Fin.forall_fin_succ, nd31, nd32])
    (by simp [Fin.forall_fin_succ]; grind only [U.flip])
  simpa only [image_empty, image_singleton, under_empty] using h

theorem cut3_2122 (hr : Function.Injective r)
    (nd10 : ¬ D G r 1 0) (nd12 : ¬ D G r 1 2) (nd13 : ¬ D G r 1 3) (nd21 : ¬ D G r 2 1)
    (nd31 : ¬ D G r 3 1) (nu01 : ¬ U G r 0 1) (nu12 : ¬ U G r 1 2) (nu13 : ¬ U G r 1 3) :
    DSep G {r 1} {r 2} {r 0} := by
  have h := cut (G := G) (x := 1) (y := 2) (Z := {0}) (T := ∅) hr
    ![False, True, False, False] ![True, False, True, True] trivial trivial
    (by intro j hj; obtain rfl := mem_singleton.mp hj; exact Or.inr trivial)
    (by simp [Fin.forall_fin_succ])
    (by simp [Fin.forall_fin_succ, nd21, nd31])
    (by simp [Fin.forall_fin_succ, nd10, nd12, nd13])
    (by simp [Fin.forall_fin_succ]; grind only [U.flip])
  simpa only [image_empty, image_singleton, under_empty] using h

theorem cut3_2120 (hr : Function.Injective r)
    (nd10 : ¬ D G r 1 0) (nd12 : ¬ D G r 1 2) (nd21 : ¬ D G r 2 1) (nd30 : ¬ D G r 3 0)
    (nd31 : ¬ D G r 3 1) (nd32 : ¬ D G r 3 2) (nu01 : ¬ U G r 0 1) (nu12 : ¬ U G r 1 2) :
    DSep G {r 1} {r 2} {r 0} := by
  have h := cut (G := G) (x := 1) (y := 2) (Z := {0}) (T := ∅) hr
    ![False, True, False, False] ![True, False, True, False] trivial trivial
    (by intro j hj; obtain rfl := mem_singleton.mp hj; exact Or.inr trivial)
    (by simp [Fin.forall_fin_succ])
    (by simp [Fin.forall_fin_succ, nd21, nd31])
    (by simp [Fin.forall_fin_succ, nd10, nd12, nd30, nd32])
    (by simp [Fin.forall_fin_succ]; grind only [U.flip])
  simpa only [image_empty, image_singleton, under_empty] using h

theorem cut4_1211 (hr : Function.Injective r)
    (nd10 : ¬ D G r 1 0) (nd12 : ¬ D G r 1 2) (nd13 : ¬ D G r 1 3) (nd21 : ¬ D G r 2 1)
    (nd31 : ¬ D G r 3 1) (nu01 : ¬ U G r 0 1) (nu12 : ¬ U G r 1 2) (nu13 : ¬ U G r 1 3) :
    DSep (under G {r 0}) {r 0} {r 1} ∅ := by
  have h := cut (G := G) (x := 0) (y := 1) (Z := ∅) (T := {0}) hr
    ![True, False, True, True] ![False, True, False, False] trivial trivial
    (by simp)
    (by simp [Fin.forall_fin_succ])
    (by simp [Fin.forall_fin_succ, nd10, nd12, nd13])
    (by simp [Fin.forall_fin_succ, nd21, nd31])
    (by simp [Fin.forall_fin_succ]; grind only [U.flip])
  simpa only [image_empty, image_singleton, under_empty] using h

theorem cut4_1210 (hr : Function.Injective r)
    (nd10 : ¬ D G r 1 0) (nd12 : ¬ D G r 1 2) (nd21 : ¬ D G r 2 1) (nd30 : ¬ D G r 3 0)
    (nd31 : ¬ D G r 3 1) (nd32 : ¬ D G r 3 2) (nu01 : ¬ U G r 0 1) (nu12 : ¬ U G r 1 2) :
    DSep (under G {r 0}) {r 0} {r 1} ∅ := by
  have h := cut (G := G) (x := 0) (y := 1) (Z := ∅) (T := {0}) hr
    ![True, False, True, False] ![False, True, False, False] trivial trivial
    (by simp)
    (by simp [Fin.forall_fin_succ])
    (by simp [Fin.forall_fin_succ, nd10, nd12, nd30, nd32])
    (by simp [Fin.forall_fin_succ, nd21, nd31])
    (by simp [Fin.forall_fin_succ]; grind only [U.flip])
  simpa only [image_empty, image_singleton, under_empty] using h

theorem cut5_0222 (hr : Function.Injective r)
    (nd01 : ¬ D G r 0 1) (nd02 : ¬ D G r 0 2) (nd03 : ¬ D G r 0 3) :
    r 0 ∉ ancestors G {r 1} := by
  refine noAnc (L := ![False, True, True, True]) hr (fun a => a) trivial ?_
  simp [Fin.forall_fin_succ, nd01, nd02, nd03]

theorem cut5_0220 (hr : Function.Injective r)
    (nd01 : ¬ D G r 0 1) (nd02 : ¬ D G r 0 2) (nd31 : ¬ D G r 3 1) (nd32 : ¬ D G r 3 2) :
    r 0 ∉ ancestors G {r 1} := by
  refine noAnc (L := ![False, True, True, False]) hr (fun a => a) trivial ?_
  simp [Fin.forall_fin_succ, nd01, nd02, nd31, nd32]

theorem cut5_0202 (hr : Function.Injective r)
    (nd01 : ¬ D G r 0 1) (nd03 : ¬ D G r 0 3) (nd21 : ¬ D G r 2 1) (nd23 : ¬ D G r 2 3) :
    r 0 ∉ ancestors G {r 1} := by
  refine noAnc (L := ![False, True, False, True]) hr (fun a => a) trivial ?_
  simp [Fin.forall_fin_succ, nd01, nd03, nd21, nd23]

theorem cut5_0200 (hr : Function.Injective r)
    (nd01 : ¬ D G r 0 1) (nd21 : ¬ D G r 2 1) (nd31 : ¬ D G r 3 1) :
    r 0 ∉ ancestors G {r 1} := by
  refine noAnc (L := ![False, True, False, False]) hr (fun a => a) trivial ?_
  simp [Fin.forall_fin_succ, nd01, nd21, nd31]

theorem cut6_1222 (hr : Function.Injective r)
    (nd01 : ¬ D G r 0 1) (nd02 : ¬ D G r 0 2) (nd03 : ¬ D G r 0 3) (nd10 : ¬ D G r 1 0)
    (nd30 : ¬ D G r 3 0) (nu01 : ¬ U G r 0 1) (nu02 : ¬ U G r 0 2) (nu03 : ¬ U G r 0 3) :
    DSep G {r 0} {r 1} {r 2} := by
  have h := cut (G := G) (x := 0) (y := 1) (Z := {2}) (T := ∅) hr
    ![True, False, False, False] ![False, True, True, True] trivial trivial
    (by intro j hj; obtain rfl := mem_singleton.mp hj; exact Or.inr trivial)
    (by simp [Fin.forall_fin_succ])
    (by simp [Fin.forall_fin_succ, nd10, nd30])
    (by simp [Fin.forall_fin_succ, nd01, nd02, nd03])
    (by simp [Fin.forall_fin_succ]; grind only [U.flip])
  simpa only [image_empty, image_singleton, under_empty] using h

theorem cut6_1220 (hr : Function.Injective r)
    (nd01 : ¬ D G r 0 1) (nd02 : ¬ D G r 0 2) (nd10 : ¬ D G r 1 0) (nd30 : ¬ D G r 3 0)
    (nd31 : ¬ D G r 3 1) (nd32 : ¬ D G r 3 2) (nu01 : ¬ U G r 0 1) (nu02 : ¬ U G r 0 2) :
    DSep G {r 0} {r 1} {r 2} := by
  have h := cut (G := G) (x := 0) (y := 1) (Z := {2}) (T := ∅) hr
    ![True, False, False, False] ![False, True, True, False] trivial trivial
    (by intro j hj; obtain rfl := mem_singleton.mp hj; exact Or.inr trivial)
    (by simp [Fin.forall_fin_succ])
    (by simp [Fin.forall_fin_succ, nd10, nd30])
    (by simp [Fin.forall_fin_succ, nd01, nd02, nd31, nd32])
    (by simp [Fin.forall_fin_succ]; grind only [U.flip])
  simpa only [image_empty, image_singleton, under_empty] using h

theorem cut6_1212 (hr : Function.Injective r)
    (nd01 : ¬ D G r 0 1) (nd03 : ¬ D G r 0 3) (nd10 : ¬ D G r 1 0) (nd12 : ¬ D G r 1 2)
    (nd30 : ¬ D G r 3 0) (nd32 : ¬ D G r 3 2) (nu01 : ¬ U G r 0 1) (nu03 : ¬ U G r 0 3)
    (nu12 : ¬ U G r 1 2) (nu23 : ¬ U G r 2 3) :
    DSep G {r 0} {r 1} {r 2} := by
  have h := cut (G := G) (x := 0) (y := 1) (Z := {2}) (T := ∅) hr
    ![True, False, True, False] ![False, True, False, True] trivial trivial
    (by intro j hj; obtain rfl := mem_singleton.mp hj; exact Or.inl trivial)
    (by simp [Fin.forall_fin_succ])
    (by simp [Fin.forall_fin_succ, nd10, nd12, nd30, nd32])
    (by simp [Fin.forall_fin_succ, nd01, nd03])
    (by simp [Fin.forall_fin_succ]; grind only [U.flip])
  simpa only [image_empty, image_singleton, under_empty] using h

theorem cut6_1210 (hr : Function.Injective r)
    (nd01 : ¬ D G r 0 1) (nd10 : ¬ D G r 1 0) (nd12 : ¬ D G r 1 2) (nd30 : ¬ D G r 3 0)
    (nd31 : ¬ D G r 3 1) (nd32 : ¬ D G r 3 2) (nu01 : ¬ U G r 0 1) (nu12 : ¬ U G r 1 2) :
    DSep G {r 0} {r 1} {r 2} := by
  have h := cut (G := G) (x := 0) (y := 1) (Z := {2}) (T := ∅) hr
    ![True, False, True, False] ![False, True, False, False] trivial trivial
    (by intro j hj; obtain rfl := mem_singleton.mp hj; exact Or.inl trivial)
    (by simp [Fin.forall_fin_succ])
    (by simp [Fin.forall_fin_succ, nd10, nd12, nd30, nd32])
    (by simp [Fin.forall_fin_succ, nd01, nd31])
    (by simp [Fin.forall_fin_succ]; grind only [U.flip])
  simpa only [image_empty, image_singleton, under_empty] using h

theorem cut7_0212 (hr : Function.Injective r)
    (nd01 : ¬ D G r 0 1) (nd02 : ¬ D G r 0 2) (nd03 : ¬ D G r 0 3) (nd12 : ¬ D G r 1 2)
    (nd21 : ¬ D G r 2 1) (nd23 : ¬ D G r 2 3) (nd32 : ¬ D G r 3 2) (nu12 : ¬ U G r 1 2)
    (nu23 : ¬ U G r 2 3) :
    DSep G {r 2} {r 3} ∅ := by
  have h := cut (G := G) (x := 2) (y := 3) (Z := ∅) (T := ∅) hr
    ![False, False, True, False] ![False, True, False, True] trivial trivial
    (by simp)
    (by simp [Fin.forall_fin_succ])
    (by simp [Fin.forall_fin_succ, nd02, nd12, nd32])
    (by simp [Fin.forall_fin_succ, nd01, nd03, nd21, nd23])
    (by simp [Fin.forall_fin_succ]; grind only [U.flip])
  simpa only [image_empty, image_singleton, under_empty] using h

theorem cut7_1212 (hr : Function.Injective r)
    (nd01 : ¬ D G r 0 1) (nd03 : ¬ D G r 0 3) (nd10 : ¬ D G r 1 0) (nd12 : ¬ D G r 1 2)
    (nd21 : ¬ D G r 2 1) (nd23 : ¬ D G r 2 3) (nd30 : ¬ D G r 3 0) (nd32 : ¬ D G r 3 2)
    (nu01 : ¬ U G r 0 1) (nu03 : ¬ U G r 0 3) (nu12 : ¬ U G r 1 2) (nu23 : ¬ U G r 2 3) :
    DSep G {r 2} {r 3} ∅ := by
  have h := cut (G := G) (x := 2) (y := 3) (Z := ∅) (T := ∅) hr
    ![True, False, True, False] ![False, True, False, True] trivial trivial
    (by simp)
    (by simp [Fin.forall_fin_succ])
    (by simp [Fin.forall_fin_succ, nd10, nd12, nd30, nd32])
    (by simp [Fin.forall_fin_succ, nd01, nd03, nd21, nd23])
    (by simp [Fin.forall_fin_succ]; grind only [U.flip])
  simpa only [image_empty, image_singleton, under_empty] using h

theorem cut7_0012 (hr : Function.Injective r)
    (nd02 : ¬ D G r 0 2) (nd03 : ¬ D G r 0 3) (nd12 : ¬ D G r 1 2) (nd13 : ¬ D G r 1 3)
    (nd23 : ¬ D G r 2 3) (nd32 : ¬ D G r 3 2) (nu23 : ¬ U G r 2 3) :
    DSep G {r 2} {r 3} ∅ := by
  have h := cut (G := G) (x := 2) (y := 3) (Z := ∅) (T := ∅) hr
    ![False, False, True, False] ![False, False, False, True] trivial trivial
    (by simp)
    (by simp [Fin.forall_fin_succ])
    (by simp [Fin.forall_fin_succ, nd02, nd12, nd32])
    (by simp [Fin.forall_fin_succ, nd03, nd13, nd23])
    (by simp [Fin.forall_fin_succ]; grind only [U.flip])
  simpa only [image_empty, image_singleton, under_empty] using h

theorem cut7_2012 (hr : Function.Injective r)
    (nd02 : ¬ D G r 0 2) (nd10 : ¬ D G r 1 0) (nd12 : ¬ D G r 1 2) (nd13 : ¬ D G r 1 3)
    (nd20 : ¬ D G r 2 0) (nd23 : ¬ D G r 2 3) (nd32 : ¬ D G r 3 2) (nu02 : ¬ U G r 0 2)
    (nu23 : ¬ U G r 2 3) :
    DSep G {r 2} {r 3} ∅ := by
  have h := cut (G := G) (x := 2) (y := 3) (Z := ∅) (T := ∅) hr
    ![False, False, True, False] ![True, False, False, True] trivial trivial
    (by simp)
    (by simp [Fin.forall_fin_succ])
    (by simp [Fin.forall_fin_succ, nd02, nd12, nd32])
    (by simp [Fin.forall_fin_succ, nd10, nd13, nd20, nd23])
    (by simp [Fin.forall_fin_succ]; grind only [U.flip])
  simpa only [image_empty, image_singleton, under_empty] using h

theorem cut7_2212 (hr : Function.Injective r)
    (nd02 : ¬ D G r 0 2) (nd12 : ¬ D G r 1 2) (nd20 : ¬ D G r 2 0) (nd21 : ¬ D G r 2 1)
    (nd23 : ¬ D G r 2 3) (nd32 : ¬ D G r 3 2) (nu02 : ¬ U G r 0 2) (nu12 : ¬ U G r 1 2)
    (nu23 : ¬ U G r 2 3) :
    DSep G {r 2} {r 3} ∅ := by
  have h := cut (G := G) (x := 2) (y := 3) (Z := ∅) (T := ∅) hr
    ![False, False, True, False] ![True, True, False, True] trivial trivial
    (by simp)
    (by simp [Fin.forall_fin_succ])
    (by simp [Fin.forall_fin_succ, nd02, nd12, nd32])
    (by simp [Fin.forall_fin_succ, nd20, nd21, nd23])
    (by simp [Fin.forall_fin_succ]; grind only [U.flip])
  simpa only [image_empty, image_singleton, under_empty] using h

theorem cut8_0211 (hr : Function.Injective r)
    (nd01 : ¬ D G r 0 1) (nd02 : ¬ D G r 0 2) (nd03 : ¬ D G r 0 3) (nd12 : ¬ D G r 1 2)
    (nd13 : ¬ D G r 1 3) (nd21 : ¬ D G r 2 1) (nu12 : ¬ U G r 1 2) (nu13 : ¬ U G r 1 3) :
    DSep G {r 2} {r 1} {r 3} := by
  have h := cut (G := G) (x := 2) (y := 1) (Z := {3}) (T := ∅) hr
    ![False, False, True, True] ![False, True, False, False] trivial trivial
    (by intro j hj; obtain rfl := mem_singleton.mp hj; exact Or.inl trivial)
    (by simp [Fin.forall_fin_succ])
    (by simp [Fin.forall_fin_succ, nd02, nd03, nd12, nd13])
    (by simp [Fin.forall_fin_succ, nd01, nd21])
    (by simp [Fin.forall_fin_succ]; grind only [U.flip])
  simpa only [image_empty, image_singleton, under_empty] using h

theorem cut8_0212 (hr : Function.Injective r)
    (nd01 : ¬ D G r 0 1) (nd02 : ¬ D G r 0 2) (nd03 : ¬ D G r 0 3) (nd12 : ¬ D G r 1 2)
    (nd21 : ¬ D G r 2 1) (nd23 : ¬ D G r 2 3) (nu12 : ¬ U G r 1 2) (nu23 : ¬ U G r 2 3) :
    DSep G {r 2} {r 1} {r 3} := by
  have h := cut (G := G) (x := 2) (y := 1) (Z := {3}) (T := ∅) hr
    ![False, False, True, False] ![False, True, False, True] trivial trivial
    (by intro j hj; obtain rfl := mem_singleton.mp hj; exact Or.inr trivial)
    (by simp [Fin.forall_fin_succ])
    (by simp [Fin.forall_fin_succ, nd02, nd12])
    (by simp [Fin.forall_fin_succ, nd01, nd03, nd21, nd23])
    (by simp [Fin.forall_fin_succ]; grind only [U.flip])
  simpa only [image_empty, image_singleton, under_empty] using h

-- Excluded conjunctions. In each name dij denotes D G r i j and
-- uij denotes U G r i j. Each check concerns one four-role table.
-- The accompanying proof works for any realization of the stated
-- links and forks, regardless of the other edges of G.
def ban_d10_g : Gate 0 := fun a x =>
  ![(x (.inl 1)).toNat, 0, 0, 0] a
theorem ban_d10_ne : differs ban_d10_g := by unfold differs; decide +kernel
theorem ban_d10 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d10 : D G r 1 0) : False := by
  refine impossible (m := 0) ⟨hr, Fin.elim0, ?_, ban_d10_g, ?_⟩ ac hv ban_d10_ne
  · exact fun i => i.elim0
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · change (x (.inl 1)).toNat = _
      rw [hd 1 d10]
      rfl
    · rfl
    · rfl
    · rfl

def ban_u01_g : Gate 1 := fun a x =>
  ![(x (.inr 0)).toNat, (x (.inr 0)).toNat, 0, 0] a
theorem ban_u01_ne : differs ban_u01_g := by unfold differs; decide +kernel
theorem ban_u01 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (u01 : U G r 0 1) : False := by
  obtain ⟨iu01, hu01, lu010, lu011⟩ := u01
  refine impossible (m := 1) ⟨hr, ![iu01], ?_, ban_u01_g, ?_⟩ ac hv ban_u01_ne
  · exact fun i => by have : i = 0 := Subsingleton.elim _ _; subst i; assumption
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu010]
      rfl
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu011]
      rfl
    · rfl
    · rfl

def ban_d01_d03_g : Gate 0 := fun a x =>
  ![0, (x (.inl 0)).toNat, 0, (x (.inl 0)).toNat] a
theorem ban_d01_d03_ne : differs ban_d01_d03_g := by unfold differs; decide +kernel
theorem ban_d01_d03 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d01 : D G r 0 1) (d03 : D G r 0 3) : False := by
  refine impossible (m := 0) ⟨hr, Fin.elim0, ?_, ban_d01_d03_g, ?_⟩ ac hv ban_d01_d03_ne
  · exact fun i => i.elim0
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · rfl
    · change (x (.inl 0)).toNat = _
      rw [hd 0 d01]
      rfl
    · rfl
    · change (x (.inl 0)).toNat = _
      rw [hd 0 d03]
      rfl

def ban_d01_d12_g : Gate 0 := fun a x =>
  ![0, (x (.inl 0)).toNat, (x (.inl 1)).toNat, 0] a
theorem ban_d01_d12_ne : differs ban_d01_d12_g := by unfold differs; decide +kernel
theorem ban_d01_d12 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d01 : D G r 0 1) (d12 : D G r 1 2) : False := by
  refine impossible (m := 0) ⟨hr, Fin.elim0, ?_, ban_d01_d12_g, ?_⟩ ac hv ban_d01_d12_ne
  · exact fun i => i.elim0
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · rfl
    · change (x (.inl 0)).toNat = _
      rw [hd 0 d01]
      rfl
    · change (x (.inl 1)).toNat = _
      rw [hd 1 d12]
      rfl
    · rfl

def ban_d01_d13_g : Gate 0 := fun a x =>
  ![0, (x (.inl 0)).toNat, 0, (x (.inl 1)).toNat] a
theorem ban_d01_d13_ne : differs ban_d01_d13_g := by unfold differs; decide +kernel
theorem ban_d01_d13 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d01 : D G r 0 1) (d13 : D G r 1 3) : False := by
  refine impossible (m := 0) ⟨hr, Fin.elim0, ?_, ban_d01_d13_g, ?_⟩ ac hv ban_d01_d13_ne
  · exact fun i => i.elim0
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · rfl
    · change (x (.inl 0)).toNat = _
      rw [hd 0 d01]
      rfl
    · rfl
    · change (x (.inl 1)).toNat = _
      rw [hd 1 d13]
      rfl

def ban_d01_d30_g : Gate 0 := fun a x =>
  ![(x (.inl 3)).toNat, (x (.inl 0)).toNat, 0, 0] a
theorem ban_d01_d30_ne : differs ban_d01_d30_g := by unfold differs; decide +kernel
theorem ban_d01_d30 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d01 : D G r 0 1) (d30 : D G r 3 0) : False := by
  refine impossible (m := 0) ⟨hr, Fin.elim0, ?_, ban_d01_d30_g, ?_⟩ ac hv ban_d01_d30_ne
  · exact fun i => i.elim0
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · change (x (.inl 3)).toNat = _
      rw [hd 3 d30]
      rfl
    · change (x (.inl 0)).toNat = _
      rw [hd 0 d01]
      rfl
    · rfl
    · rfl

def ban_d01_d31_g : Gate 0 := fun a x =>
  ![0, (x (.inl 0)).toNat + (x (.inl 3)).toNat, 0, 0] a
theorem ban_d01_d31_ne : differs ban_d01_d31_g := by unfold differs; decide +kernel
theorem ban_d01_d31 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d01 : D G r 0 1) (d31 : D G r 3 1) : False := by
  refine impossible (m := 0) ⟨hr, Fin.elim0, ?_, ban_d01_d31_g, ?_⟩ ac hv ban_d01_d31_ne
  · exact fun i => i.elim0
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · rfl
    · change (x (.inl 0)).toNat + (x (.inl 3)).toNat = _
      rw [hd 0 d01, hd 3 d31]
      rfl
    · rfl
    · rfl

def ban_d01_u03_g : Gate 1 := fun a x =>
  ![(x (.inr 0)).toNat, (x (.inl 0)).toNat, 0, (x (.inr 0)).toNat] a
theorem ban_d01_u03_ne : differs ban_d01_u03_g := by unfold differs; decide +kernel
theorem ban_d01_u03 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d01 : D G r 0 1) (u03 : U G r 0 3) : False := by
  obtain ⟨iu03, hu03, lu030, lu033⟩ := u03
  refine impossible (m := 1) ⟨hr, ![iu03], ?_, ban_d01_u03_g, ?_⟩ ac hv ban_d01_u03_ne
  · exact fun i => by have : i = 0 := Subsingleton.elim _ _; subst i; assumption
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu030]
      rfl
    · change (x (.inl 0)).toNat = _
      rw [hd 0 d01]
      rfl
    · rfl
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu033]
      rfl

def ban_d01_u13_g : Gate 1 := fun a x =>
  ![0, (x (.inl 0)).toNat + (x (.inr 0)).toNat, 0, (x (.inr 0)).toNat] a
theorem ban_d01_u13_ne : differs ban_d01_u13_g := by unfold differs; decide +kernel
theorem ban_d01_u13 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d01 : D G r 0 1) (u13 : U G r 1 3) : False := by
  obtain ⟨iu13, hu13, lu131, lu133⟩ := u13
  refine impossible (m := 1) ⟨hr, ![iu13], ?_, ban_d01_u13_g, ?_⟩ ac hv ban_d01_u13_ne
  · exact fun i => by have : i = 0 := Subsingleton.elim _ _; subst i; assumption
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · rfl
    · change (x (.inl 0)).toNat + (x (.inr 0)).toNat = _
      rw [hd 0 d01, hu 0 lu131]
      rfl
    · rfl
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu133]
      rfl

def ban_d02_d12_g : Gate 0 := fun a x =>
  ![0, 0, (x (.inl 0)).toNat + (x (.inl 1)).toNat, 0] a
theorem ban_d02_d12_ne : differs ban_d02_d12_g := by unfold differs; decide +kernel
theorem ban_d02_d12 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d02 : D G r 0 2) (d12 : D G r 1 2) : False := by
  refine impossible (m := 0) ⟨hr, Fin.elim0, ?_, ban_d02_d12_g, ?_⟩ ac hv ban_d02_d12_ne
  · exact fun i => i.elim0
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · rfl
    · rfl
    · change (x (.inl 0)).toNat + (x (.inl 1)).toNat = _
      rw [hd 0 d02, hd 1 d12]
      rfl
    · rfl

def ban_d02_d21_g : Gate 0 := fun a x =>
  ![0, (x (.inl 2)).toNat, (x (.inl 0)).toNat, 0] a
theorem ban_d02_d21_ne : differs ban_d02_d21_g := by unfold differs; decide +kernel
theorem ban_d02_d21 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d02 : D G r 0 2) (d21 : D G r 2 1) : False := by
  refine impossible (m := 0) ⟨hr, Fin.elim0, ?_, ban_d02_d21_g, ?_⟩ ac hv ban_d02_d21_ne
  · exact fun i => i.elim0
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · rfl
    · change (x (.inl 2)).toNat = _
      rw [hd 2 d21]
      rfl
    · change (x (.inl 0)).toNat = _
      rw [hd 0 d02]
      rfl
    · rfl

def ban_d02_u12_g : Gate 1 := fun a x =>
  ![0, (x (.inr 0)).toNat, (x (.inl 0)).toNat + (x (.inr 0)).toNat, 0] a
theorem ban_d02_u12_ne : differs ban_d02_u12_g := by unfold differs; decide +kernel
theorem ban_d02_u12 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d02 : D G r 0 2) (u12 : U G r 1 2) : False := by
  obtain ⟨iu12, hu12, lu121, lu122⟩ := u12
  refine impossible (m := 1) ⟨hr, ![iu12], ?_, ban_d02_u12_g, ?_⟩ ac hv ban_d02_u12_ne
  · exact fun i => by have : i = 0 := Subsingleton.elim _ _; subst i; assumption
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · rfl
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu121]
      rfl
    · change (x (.inl 0)).toNat + (x (.inr 0)).toNat = _
      rw [hd 0 d02, hu 0 lu122]
      rfl
    · rfl

def ban_d03_d31_g : Gate 0 := fun a x =>
  ![0, (x (.inl 3)).toNat, 0, (x (.inl 0)).toNat] a
theorem ban_d03_d31_ne : differs ban_d03_d31_g := by unfold differs; decide +kernel
theorem ban_d03_d31 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d03 : D G r 0 3) (d31 : D G r 3 1) : False := by
  refine impossible (m := 0) ⟨hr, Fin.elim0, ?_, ban_d03_d31_g, ?_⟩ ac hv ban_d03_d31_ne
  · exact fun i => i.elim0
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · rfl
    · change (x (.inl 3)).toNat = _
      rw [hd 3 d31]
      rfl
    · rfl
    · change (x (.inl 0)).toNat = _
      rw [hd 0 d03]
      rfl

def ban_d12_d13_g : Gate 0 := fun a x =>
  ![0, 0, (x (.inl 1)).toNat, (x (.inl 1)).toNat] a
theorem ban_d12_d13_ne : differs ban_d12_d13_g := by unfold differs; decide +kernel
theorem ban_d12_d13 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d12 : D G r 1 2) (d13 : D G r 1 3) : False := by
  refine impossible (m := 0) ⟨hr, Fin.elim0, ?_, ban_d12_d13_g, ?_⟩ ac hv ban_d12_d13_ne
  · exact fun i => i.elim0
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · rfl
    · rfl
    · change (x (.inl 1)).toNat = _
      rw [hd 1 d12]
      rfl
    · change (x (.inl 1)).toNat = _
      rw [hd 1 d13]
      rfl

def ban_d12_d31_g : Gate 0 := fun a x =>
  ![0, (x (.inl 3)).toNat, (x (.inl 1)).toNat, 0] a
theorem ban_d12_d31_ne : differs ban_d12_d31_g := by unfold differs; decide +kernel
theorem ban_d12_d31 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d12 : D G r 1 2) (d31 : D G r 3 1) : False := by
  refine impossible (m := 0) ⟨hr, Fin.elim0, ?_, ban_d12_d31_g, ?_⟩ ac hv ban_d12_d31_ne
  · exact fun i => i.elim0
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · rfl
    · change (x (.inl 3)).toNat = _
      rw [hd 3 d31]
      rfl
    · change (x (.inl 1)).toNat = _
      rw [hd 1 d12]
      rfl
    · rfl

def ban_d12_d32_g : Gate 0 := fun a x =>
  ![0, 0, (x (.inl 1)).toNat + (x (.inl 3)).toNat, 0] a
theorem ban_d12_d32_ne : differs ban_d12_d32_g := by unfold differs; decide +kernel
theorem ban_d12_d32 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d12 : D G r 1 2) (d32 : D G r 3 2) : False := by
  refine impossible (m := 0) ⟨hr, Fin.elim0, ?_, ban_d12_d32_g, ?_⟩ ac hv ban_d12_d32_ne
  · exact fun i => i.elim0
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · rfl
    · rfl
    · change (x (.inl 1)).toNat + (x (.inl 3)).toNat = _
      rw [hd 1 d12, hd 3 d32]
      rfl
    · rfl

def ban_d12_u02_g : Gate 1 := fun a x =>
  ![(x (.inr 0)).toNat, 0, (x (.inl 1)).toNat + (x (.inr 0)).toNat, 0] a
theorem ban_d12_u02_ne : differs ban_d12_u02_g := by unfold differs; decide +kernel
theorem ban_d12_u02 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d12 : D G r 1 2) (u02 : U G r 0 2) : False := by
  obtain ⟨iu02, hu02, lu020, lu022⟩ := u02
  refine impossible (m := 1) ⟨hr, ![iu02], ?_, ban_d12_u02_g, ?_⟩ ac hv ban_d12_u02_ne
  · exact fun i => by have : i = 0 := Subsingleton.elim _ _; subst i; assumption
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu020]
      rfl
    · rfl
    · change (x (.inl 1)).toNat + (x (.inr 0)).toNat = _
      rw [hd 1 d12, hu 0 lu022]
      rfl
    · rfl

def ban_d12_u13_g : Gate 1 := fun a x =>
  ![0, (x (.inr 0)).toNat, (x (.inl 1)).toNat, (x (.inr 0)).toNat] a
theorem ban_d12_u13_ne : differs ban_d12_u13_g := by unfold differs; decide +kernel
theorem ban_d12_u13 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d12 : D G r 1 2) (u13 : U G r 1 3) : False := by
  obtain ⟨iu13, hu13, lu131, lu133⟩ := u13
  refine impossible (m := 1) ⟨hr, ![iu13], ?_, ban_d12_u13_g, ?_⟩ ac hv ban_d12_u13_ne
  · exact fun i => by have : i = 0 := Subsingleton.elim _ _; subst i; assumption
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · rfl
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu131]
      rfl
    · change (x (.inl 1)).toNat = _
      rw [hd 1 d12]
      rfl
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu133]
      rfl

def ban_d12_u23_g : Gate 1 := fun a x =>
  ![0, 0, (x (.inl 1)).toNat + (x (.inr 0)).toNat, (x (.inr 0)).toNat] a
theorem ban_d12_u23_ne : differs ban_d12_u23_g := by unfold differs; decide +kernel
theorem ban_d12_u23 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d12 : D G r 1 2) (u23 : U G r 2 3) : False := by
  obtain ⟨iu23, hu23, lu232, lu233⟩ := u23
  refine impossible (m := 1) ⟨hr, ![iu23], ?_, ban_d12_u23_g, ?_⟩ ac hv ban_d12_u23_ne
  · exact fun i => by have : i = 0 := Subsingleton.elim _ _; subst i; assumption
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · rfl
    · rfl
    · change (x (.inl 1)).toNat + (x (.inr 0)).toNat = _
      rw [hd 1 d12, hu 0 lu232]
      rfl
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu233]
      rfl

def ban_d13_d21_g : Gate 0 := fun a x =>
  ![0, (x (.inl 2)).toNat, 0, (x (.inl 1)).toNat] a
theorem ban_d13_d21_ne : differs ban_d13_d21_g := by unfold differs; decide +kernel
theorem ban_d13_d21 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d13 : D G r 1 3) (d21 : D G r 2 1) : False := by
  refine impossible (m := 0) ⟨hr, Fin.elim0, ?_, ban_d13_d21_g, ?_⟩ ac hv ban_d13_d21_ne
  · exact fun i => i.elim0
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · rfl
    · change (x (.inl 2)).toNat = _
      rw [hd 2 d21]
      rfl
    · rfl
    · change (x (.inl 1)).toNat = _
      rw [hd 1 d13]
      rfl

def ban_d13_d23_g : Gate 0 := fun a x =>
  ![0, 0, 0, (x (.inl 1)).toNat + (x (.inl 2)).toNat] a
theorem ban_d13_d23_ne : differs ban_d13_d23_g := by unfold differs; decide +kernel
theorem ban_d13_d23 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d13 : D G r 1 3) (d23 : D G r 2 3) : False := by
  refine impossible (m := 0) ⟨hr, Fin.elim0, ?_, ban_d13_d23_g, ?_⟩ ac hv ban_d13_d23_ne
  · exact fun i => i.elim0
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · rfl
    · rfl
    · rfl
    · change (x (.inl 1)).toNat + (x (.inl 2)).toNat = _
      rw [hd 1 d13, hd 2 d23]
      rfl

def ban_d13_d30_g : Gate 0 := fun a x =>
  ![(x (.inl 3)).toNat, 0, 0, (x (.inl 1)).toNat] a
theorem ban_d13_d30_ne : differs ban_d13_d30_g := by unfold differs; decide +kernel
theorem ban_d13_d30 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d13 : D G r 1 3) (d30 : D G r 3 0) : False := by
  refine impossible (m := 0) ⟨hr, Fin.elim0, ?_, ban_d13_d30_g, ?_⟩ ac hv ban_d13_d30_ne
  · exact fun i => i.elim0
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · change (x (.inl 3)).toNat = _
      rw [hd 3 d30]
      rfl
    · rfl
    · rfl
    · change (x (.inl 1)).toNat = _
      rw [hd 1 d13]
      rfl

def ban_d13_u12_g : Gate 1 := fun a x =>
  ![0, (x (.inr 0)).toNat, (x (.inr 0)).toNat, (x (.inl 1)).toNat] a
theorem ban_d13_u12_ne : differs ban_d13_u12_g := by unfold differs; decide +kernel
theorem ban_d13_u12 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d13 : D G r 1 3) (u12 : U G r 1 2) : False := by
  obtain ⟨iu12, hu12, lu121, lu122⟩ := u12
  refine impossible (m := 1) ⟨hr, ![iu12], ?_, ban_d13_u12_g, ?_⟩ ac hv ban_d13_u12_ne
  · exact fun i => by have : i = 0 := Subsingleton.elim _ _; subst i; assumption
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · rfl
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu121]
      rfl
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu122]
      rfl
    · change (x (.inl 1)).toNat = _
      rw [hd 1 d13]
      rfl

def ban_d13_u23_g : Gate 1 := fun a x =>
  ![0, 0, (x (.inr 0)).toNat, (x (.inl 1)).toNat + (x (.inr 0)).toNat] a
theorem ban_d13_u23_ne : differs ban_d13_u23_g := by unfold differs; decide +kernel
theorem ban_d13_u23 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d13 : D G r 1 3) (u23 : U G r 2 3) : False := by
  obtain ⟨iu23, hu23, lu232, lu233⟩ := u23
  refine impossible (m := 1) ⟨hr, ![iu23], ?_, ban_d13_u23_g, ?_⟩ ac hv ban_d13_u23_ne
  · exact fun i => by have : i = 0 := Subsingleton.elim _ _; subst i; assumption
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · rfl
    · rfl
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu232]
      rfl
    · change (x (.inl 1)).toNat + (x (.inr 0)).toNat = _
      rw [hd 1 d13, hu 0 lu233]
      rfl

def ban_d23_u13_g : Gate 1 := fun a x =>
  ![0, (x (.inr 0)).toNat, 0, (x (.inl 2)).toNat + (x (.inr 0)).toNat] a
theorem ban_d23_u13_ne : differs ban_d23_u13_g := by unfold differs; decide +kernel
theorem ban_d23_u13 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d23 : D G r 2 3) (u13 : U G r 1 3) : False := by
  obtain ⟨iu13, hu13, lu131, lu133⟩ := u13
  refine impossible (m := 1) ⟨hr, ![iu13], ?_, ban_d23_u13_g, ?_⟩ ac hv ban_d23_u13_ne
  · exact fun i => by have : i = 0 := Subsingleton.elim _ _; subst i; assumption
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · rfl
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu131]
      rfl
    · rfl
    · change (x (.inl 2)).toNat + (x (.inr 0)).toNat = _
      rw [hd 2 d23, hu 0 lu133]
      rfl

def ban_d30_d31_g : Gate 0 := fun a x =>
  ![(x (.inl 3)).toNat, (x (.inl 3)).toNat, 0, 0] a
theorem ban_d30_d31_ne : differs ban_d30_d31_g := by unfold differs; decide +kernel
theorem ban_d30_d31 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d30 : D G r 3 0) (d31 : D G r 3 1) : False := by
  refine impossible (m := 0) ⟨hr, Fin.elim0, ?_, ban_d30_d31_g, ?_⟩ ac hv ban_d30_d31_ne
  · exact fun i => i.elim0
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · change (x (.inl 3)).toNat = _
      rw [hd 3 d30]
      rfl
    · change (x (.inl 3)).toNat = _
      rw [hd 3 d31]
      rfl
    · rfl
    · rfl

def ban_d30_u13_g : Gate 1 := fun a x =>
  ![(x (.inl 3)).toNat, (x (.inr 0)).toNat, 0, (x (.inr 0)).toNat] a
theorem ban_d30_u13_ne : differs ban_d30_u13_g := by unfold differs; decide +kernel
theorem ban_d30_u13 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d30 : D G r 3 0) (u13 : U G r 1 3) : False := by
  obtain ⟨iu13, hu13, lu131, lu133⟩ := u13
  refine impossible (m := 1) ⟨hr, ![iu13], ?_, ban_d30_u13_g, ?_⟩ ac hv ban_d30_u13_ne
  · exact fun i => by have : i = 0 := Subsingleton.elim _ _; subst i; assumption
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · change (x (.inl 3)).toNat = _
      rw [hd 3 d30]
      rfl
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu131]
      rfl
    · rfl
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu133]
      rfl

def ban_d31_u03_g : Gate 1 := fun a x =>
  ![(x (.inr 0)).toNat, (x (.inl 3)).toNat, 0, (x (.inr 0)).toNat] a
theorem ban_d31_u03_ne : differs ban_d31_u03_g := by unfold differs; decide +kernel
theorem ban_d31_u03 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d31 : D G r 3 1) (u03 : U G r 0 3) : False := by
  obtain ⟨iu03, hu03, lu030, lu033⟩ := u03
  refine impossible (m := 1) ⟨hr, ![iu03], ?_, ban_d31_u03_g, ?_⟩ ac hv ban_d31_u03_ne
  · exact fun i => by have : i = 0 := Subsingleton.elim _ _; subst i; assumption
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu030]
      rfl
    · change (x (.inl 3)).toNat = _
      rw [hd 3 d31]
      rfl
    · rfl
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu033]
      rfl

def ban_d32_u12_g : Gate 1 := fun a x =>
  ![0, (x (.inr 0)).toNat, (x (.inl 3)).toNat + (x (.inr 0)).toNat, 0] a
theorem ban_d32_u12_ne : differs ban_d32_u12_g := by unfold differs; decide +kernel
theorem ban_d32_u12 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d32 : D G r 3 2) (u12 : U G r 1 2) : False := by
  obtain ⟨iu12, hu12, lu121, lu122⟩ := u12
  refine impossible (m := 1) ⟨hr, ![iu12], ?_, ban_d32_u12_g, ?_⟩ ac hv ban_d32_u12_ne
  · exact fun i => by have : i = 0 := Subsingleton.elim _ _; subst i; assumption
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · rfl
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu121]
      rfl
    · change (x (.inl 3)).toNat + (x (.inr 0)).toNat = _
      rw [hd 3 d32, hu 0 lu122]
      rfl
    · rfl

def ban_u02_u12_g : Gate 2 := fun a x =>
  ![(x (.inr 0)).toNat, (x (.inr 1)).toNat, (x (.inr 0)).toNat + (x (.inr 1)).toNat, 0] a
theorem ban_u02_u12_ne : differs ban_u02_u12_g := by unfold differs; decide +kernel
theorem ban_u02_u12 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (u02 : U G r 0 2) (u12 : U G r 1 2) : False := by
  obtain ⟨iu02, hu02, lu020, lu022⟩ := u02
  obtain ⟨iu12, hu12, lu121, lu122⟩ := u12
  refine impossible (m := 2) ⟨hr, ![iu02, iu12], ?_, ban_u02_u12_g, ?_⟩ ac hv ban_u02_u12_ne
  · exact Fin.cases (by assumption) (Fin.cases (by assumption) (fun i => i.elim0))
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu020]
      rfl
    · change (x (.inr 1)).toNat = _
      rw [hu 1 lu121]
      rfl
    · change (x (.inr 0)).toNat + (x (.inr 1)).toNat = _
      rw [hu 0 lu022, hu 1 lu122]
      rfl
    · rfl

def ban_u12_u23_g : Gate 2 := fun a x =>
  ![0, (x (.inr 0)).toNat, (x (.inr 0)).toNat + (x (.inr 1)).toNat, (x (.inr 1)).toNat] a
theorem ban_u12_u23_ne : differs ban_u12_u23_g := by unfold differs; decide +kernel
theorem ban_u12_u23 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (u12 : U G r 1 2) (u23 : U G r 2 3) : False := by
  obtain ⟨iu12, hu12, lu121, lu122⟩ := u12
  obtain ⟨iu23, hu23, lu232, lu233⟩ := u23
  refine impossible (m := 2) ⟨hr, ![iu12, iu23], ?_, ban_u12_u23_g, ?_⟩ ac hv ban_u12_u23_ne
  · exact Fin.cases (by assumption) (Fin.cases (by assumption) (fun i => i.elim0))
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · rfl
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu121]
      rfl
    · change (x (.inr 0)).toNat + (x (.inr 1)).toNat = _
      rw [hu 0 lu122, hu 1 lu232]
      rfl
    · change (x (.inr 1)).toNat = _
      rw [hu 1 lu233]
      rfl

def ban_u13_u23_g : Gate 2 := fun a x =>
  ![0, (x (.inr 0)).toNat, (x (.inr 1)).toNat, (x (.inr 0)).toNat + (x (.inr 1)).toNat] a
theorem ban_u13_u23_ne : differs ban_u13_u23_g := by unfold differs; decide +kernel
theorem ban_u13_u23 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (u13 : U G r 1 3) (u23 : U G r 2 3) : False := by
  obtain ⟨iu13, hu13, lu131, lu133⟩ := u13
  obtain ⟨iu23, hu23, lu232, lu233⟩ := u23
  refine impossible (m := 2) ⟨hr, ![iu13, iu23], ?_, ban_u13_u23_g, ?_⟩ ac hv ban_u13_u23_ne
  · exact Fin.cases (by assumption) (Fin.cases (by assumption) (fun i => i.elim0))
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · rfl
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu131]
      rfl
    · change (x (.inr 1)).toNat = _
      rw [hu 1 lu232]
      rfl
    · change (x (.inr 0)).toNat + (x (.inr 1)).toNat = _
      rw [hu 0 lu133, hu 1 lu233]
      rfl

def ban_d01_d02_d32_g : Gate 0 := fun a x =>
  ![0, (x (.inl 0)).toNat, (x (.inl 0)).toNat + (x (.inl 3)).toNat, 0] a
theorem ban_d01_d02_d32_ne : differs ban_d01_d02_d32_g := by unfold differs; decide +kernel
theorem ban_d01_d02_d32 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d01 : D G r 0 1) (d02 : D G r 0 2) (d32 : D G r 3 2) : False := by
  refine impossible (m := 0) ⟨hr, Fin.elim0, ?_, ban_d01_d02_d32_g, ?_⟩ ac hv ban_d01_d02_d32_ne
  · exact fun i => i.elim0
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · rfl
    · change (x (.inl 0)).toNat = _
      rw [hd 0 d01]
      rfl
    · change (x (.inl 0)).toNat + (x (.inl 3)).toNat = _
      rw [hd 0 d02, hd 3 d32]
      rfl
    · rfl

def ban_d01_d02_u23_g : Gate 1 := fun a x =>
  ![0, (x (.inl 0)).toNat, (x (.inl 0)).toNat + (x (.inr 0)).toNat, (x (.inr 0)).toNat] a
theorem ban_d01_d02_u23_ne : differs ban_d01_d02_u23_g := by unfold differs; decide +kernel
theorem ban_d01_d02_u23 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d01 : D G r 0 1) (d02 : D G r 0 2) (u23 : U G r 2 3) : False := by
  obtain ⟨iu23, hu23, lu232, lu233⟩ := u23
  refine impossible (m := 1) ⟨hr, ![iu23], ?_, ban_d01_d02_u23_g, ?_⟩ ac hv ban_d01_d02_u23_ne
  · exact fun i => by have : i = 0 := Subsingleton.elim _ _; subst i; assumption
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · rfl
    · change (x (.inl 0)).toNat = _
      rw [hd 0 d01]
      rfl
    · change (x (.inl 0)).toNat + (x (.inr 0)).toNat = _
      rw [hd 0 d02, hu 0 lu232]
      rfl
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu233]
      rfl

def ban_d01_d32_u02_g : Gate 1 := fun a x =>
  ![(x (.inr 0)).toNat, (x (.inl 0)).toNat, (x (.inl 3)).toNat + (x (.inr 0)).toNat, 0] a
theorem ban_d01_d32_u02_ne : differs ban_d01_d32_u02_g := by unfold differs; decide +kernel
theorem ban_d01_d32_u02 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d01 : D G r 0 1) (d32 : D G r 3 2) (u02 : U G r 0 2) : False := by
  obtain ⟨iu02, hu02, lu020, lu022⟩ := u02
  refine impossible (m := 1) ⟨hr, ![iu02], ?_, ban_d01_d32_u02_g, ?_⟩ ac hv ban_d01_d32_u02_ne
  · exact fun i => by have : i = 0 := Subsingleton.elim _ _; subst i; assumption
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu020]
      rfl
    · change (x (.inl 0)).toNat = _
      rw [hd 0 d01]
      rfl
    · change (x (.inl 3)).toNat + (x (.inr 0)).toNat = _
      rw [hd 3 d32, hu 0 lu022]
      rfl
    · rfl

def ban_d01_u02_u23_g : Gate 2 := fun a x =>
  ![(x (.inr 0)).toNat, (x (.inl 0)).toNat, (x (.inr 0)).toNat + (x (.inr 1)).toNat, (x (.inr 1)).toNat] a
theorem ban_d01_u02_u23_ne : differs ban_d01_u02_u23_g := by unfold differs; decide +kernel
theorem ban_d01_u02_u23 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d01 : D G r 0 1) (u02 : U G r 0 2) (u23 : U G r 2 3) : False := by
  obtain ⟨iu02, hu02, lu020, lu022⟩ := u02
  obtain ⟨iu23, hu23, lu232, lu233⟩ := u23
  refine impossible (m := 2) ⟨hr, ![iu02, iu23], ?_, ban_d01_u02_u23_g, ?_⟩ ac hv ban_d01_u02_u23_ne
  · exact Fin.cases (by assumption) (Fin.cases (by assumption) (fun i => i.elim0))
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu020]
      rfl
    · change (x (.inl 0)).toNat = _
      rw [hd 0 d01]
      rfl
    · change (x (.inr 0)).toNat + (x (.inr 1)).toNat = _
      rw [hu 0 lu022, hu 1 lu232]
      rfl
    · change (x (.inr 1)).toNat = _
      rw [hu 1 lu233]
      rfl

def ban_d02_d03_d13_g : Gate 0 := fun a x =>
  ![0, 0, (x (.inl 0)).toNat, (x (.inl 0)).toNat + (x (.inl 1)).toNat] a
theorem ban_d02_d03_d13_ne : differs ban_d02_d03_d13_g := by unfold differs; decide +kernel
theorem ban_d02_d03_d13 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d02 : D G r 0 2) (d03 : D G r 0 3) (d13 : D G r 1 3) : False := by
  refine impossible (m := 0) ⟨hr, Fin.elim0, ?_, ban_d02_d03_d13_g, ?_⟩ ac hv ban_d02_d03_d13_ne
  · exact fun i => i.elim0
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · rfl
    · rfl
    · change (x (.inl 0)).toNat = _
      rw [hd 0 d02]
      rfl
    · change (x (.inl 0)).toNat + (x (.inl 1)).toNat = _
      rw [hd 0 d03, hd 1 d13]
      rfl

def ban_d02_d03_u13_g : Gate 1 := fun a x =>
  ![0, (x (.inr 0)).toNat, (x (.inl 0)).toNat, (x (.inl 0)).toNat + (x (.inr 0)).toNat] a
theorem ban_d02_d03_u13_ne : differs ban_d02_d03_u13_g := by unfold differs; decide +kernel
theorem ban_d02_d03_u13 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d02 : D G r 0 2) (d03 : D G r 0 3) (u13 : U G r 1 3) : False := by
  obtain ⟨iu13, hu13, lu131, lu133⟩ := u13
  refine impossible (m := 1) ⟨hr, ![iu13], ?_, ban_d02_d03_u13_g, ?_⟩ ac hv ban_d02_d03_u13_ne
  · exact fun i => by have : i = 0 := Subsingleton.elim _ _; subst i; assumption
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · rfl
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu131]
      rfl
    · change (x (.inl 0)).toNat = _
      rw [hd 0 d02]
      rfl
    · change (x (.inl 0)).toNat + (x (.inr 0)).toNat = _
      rw [hd 0 d03, hu 0 lu133]
      rfl

def ban_d02_d13_d32_g : Gate 0 := fun a x =>
  ![0, 0, (x (.inl 0)).toNat + (x (.inl 3)).toNat, (x (.inl 1)).toNat] a
theorem ban_d02_d13_d32_ne : differs ban_d02_d13_d32_g := by unfold differs; decide +kernel
theorem ban_d02_d13_d32 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d02 : D G r 0 2) (d13 : D G r 1 3) (d32 : D G r 3 2) : False := by
  refine impossible (m := 0) ⟨hr, Fin.elim0, ?_, ban_d02_d13_d32_g, ?_⟩ ac hv ban_d02_d13_d32_ne
  · exact fun i => i.elim0
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · rfl
    · rfl
    · change (x (.inl 0)).toNat + (x (.inl 3)).toNat = _
      rw [hd 0 d02, hd 3 d32]
      rfl
    · change (x (.inl 1)).toNat = _
      rw [hd 1 d13]
      rfl

def ban_d02_d13_u03_g : Gate 1 := fun a x =>
  ![(x (.inr 0)).toNat, 0, (x (.inl 0)).toNat, (x (.inl 1)).toNat + (x (.inr 0)).toNat] a
theorem ban_d02_d13_u03_ne : differs ban_d02_d13_u03_g := by unfold differs; decide +kernel
theorem ban_d02_d13_u03 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d02 : D G r 0 2) (d13 : D G r 1 3) (u03 : U G r 0 3) : False := by
  obtain ⟨iu03, hu03, lu030, lu033⟩ := u03
  refine impossible (m := 1) ⟨hr, ![iu03], ?_, ban_d02_d13_u03_g, ?_⟩ ac hv ban_d02_d13_u03_ne
  · exact fun i => by have : i = 0 := Subsingleton.elim _ _; subst i; assumption
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu030]
      rfl
    · rfl
    · change (x (.inl 0)).toNat = _
      rw [hd 0 d02]
      rfl
    · change (x (.inl 1)).toNat + (x (.inr 0)).toNat = _
      rw [hd 1 d13, hu 0 lu033]
      rfl

def ban_d02_d23_d31_g : Gate 0 := fun a x =>
  ![0, (x (.inl 3)).toNat, (x (.inl 0)).toNat, (x (.inl 2)).toNat] a
theorem ban_d02_d23_d31_ne : differs ban_d02_d23_d31_g := by unfold differs; decide +kernel
theorem ban_d02_d23_d31 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d02 : D G r 0 2) (d23 : D G r 2 3) (d31 : D G r 3 1) : False := by
  refine impossible (m := 0) ⟨hr, Fin.elim0, ?_, ban_d02_d23_d31_g, ?_⟩ ac hv ban_d02_d23_d31_ne
  · exact fun i => i.elim0
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · rfl
    · change (x (.inl 3)).toNat = _
      rw [hd 3 d31]
      rfl
    · change (x (.inl 0)).toNat = _
      rw [hd 0 d02]
      rfl
    · change (x (.inl 2)).toNat = _
      rw [hd 2 d23]
      rfl

def ban_d02_d31_d32_g : Gate 0 := fun a x =>
  ![0, (x (.inl 3)).toNat, (x (.inl 0)).toNat + (x (.inl 3)).toNat, 0] a
theorem ban_d02_d31_d32_ne : differs ban_d02_d31_d32_g := by unfold differs; decide +kernel
theorem ban_d02_d31_d32 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d02 : D G r 0 2) (d31 : D G r 3 1) (d32 : D G r 3 2) : False := by
  refine impossible (m := 0) ⟨hr, Fin.elim0, ?_, ban_d02_d31_d32_g, ?_⟩ ac hv ban_d02_d31_d32_ne
  · exact fun i => i.elim0
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · rfl
    · change (x (.inl 3)).toNat = _
      rw [hd 3 d31]
      rfl
    · change (x (.inl 0)).toNat + (x (.inl 3)).toNat = _
      rw [hd 0 d02, hd 3 d32]
      rfl
    · rfl

def ban_d02_d31_u23_g : Gate 1 := fun a x =>
  ![0, (x (.inl 3)).toNat, (x (.inl 0)).toNat + (x (.inr 0)).toNat, (x (.inr 0)).toNat] a
theorem ban_d02_d31_u23_ne : differs ban_d02_d31_u23_g := by unfold differs; decide +kernel
theorem ban_d02_d31_u23 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d02 : D G r 0 2) (d31 : D G r 3 1) (u23 : U G r 2 3) : False := by
  obtain ⟨iu23, hu23, lu232, lu233⟩ := u23
  refine impossible (m := 1) ⟨hr, ![iu23], ?_, ban_d02_d31_u23_g, ?_⟩ ac hv ban_d02_d31_u23_ne
  · exact fun i => by have : i = 0 := Subsingleton.elim _ _; subst i; assumption
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · rfl
    · change (x (.inl 3)).toNat = _
      rw [hd 3 d31]
      rfl
    · change (x (.inl 0)).toNat + (x (.inr 0)).toNat = _
      rw [hd 0 d02, hu 0 lu232]
      rfl
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu233]
      rfl

def ban_d02_d32_u13_g : Gate 1 := fun a x =>
  ![0, (x (.inr 0)).toNat, (x (.inl 0)).toNat + (x (.inl 3)).toNat, (x (.inr 0)).toNat] a
theorem ban_d02_d32_u13_ne : differs ban_d02_d32_u13_g := by unfold differs; decide +kernel
theorem ban_d02_d32_u13 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d02 : D G r 0 2) (d32 : D G r 3 2) (u13 : U G r 1 3) : False := by
  obtain ⟨iu13, hu13, lu131, lu133⟩ := u13
  refine impossible (m := 1) ⟨hr, ![iu13], ?_, ban_d02_d32_u13_g, ?_⟩ ac hv ban_d02_d32_u13_ne
  · exact fun i => by have : i = 0 := Subsingleton.elim _ _; subst i; assumption
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · rfl
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu131]
      rfl
    · change (x (.inl 0)).toNat + (x (.inl 3)).toNat = _
      rw [hd 0 d02, hd 3 d32]
      rfl
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu133]
      rfl

def ban_d02_u03_u13_g : Gate 2 := fun a x =>
  ![(x (.inr 0)).toNat, (x (.inr 1)).toNat, (x (.inl 0)).toNat, (x (.inr 0)).toNat + (x (.inr 1)).toNat] a
theorem ban_d02_u03_u13_ne : differs ban_d02_u03_u13_g := by unfold differs; decide +kernel
theorem ban_d02_u03_u13 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d02 : D G r 0 2) (u03 : U G r 0 3) (u13 : U G r 1 3) : False := by
  obtain ⟨iu03, hu03, lu030, lu033⟩ := u03
  obtain ⟨iu13, hu13, lu131, lu133⟩ := u13
  refine impossible (m := 2) ⟨hr, ![iu03, iu13], ?_, ban_d02_u03_u13_g, ?_⟩ ac hv ban_d02_u03_u13_ne
  · exact Fin.cases (by assumption) (Fin.cases (by assumption) (fun i => i.elim0))
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu030]
      rfl
    · change (x (.inr 1)).toNat = _
      rw [hu 1 lu131]
      rfl
    · change (x (.inl 0)).toNat = _
      rw [hd 0 d02]
      rfl
    · change (x (.inr 0)).toNat + (x (.inr 1)).toNat = _
      rw [hu 0 lu033, hu 1 lu133]
      rfl

def ban_d03_d13_d20_g : Gate 0 := fun a x =>
  ![(x (.inl 2)).toNat, 0, 0, (x (.inl 0)).toNat + (x (.inl 1)).toNat] a
theorem ban_d03_d13_d20_ne : differs ban_d03_d13_d20_g := by unfold differs; decide +kernel
theorem ban_d03_d13_d20 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d03 : D G r 0 3) (d13 : D G r 1 3) (d20 : D G r 2 0) : False := by
  refine impossible (m := 0) ⟨hr, Fin.elim0, ?_, ban_d03_d13_d20_g, ?_⟩ ac hv ban_d03_d13_d20_ne
  · exact fun i => i.elim0
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · change (x (.inl 2)).toNat = _
      rw [hd 2 d20]
      rfl
    · rfl
    · rfl
    · change (x (.inl 0)).toNat + (x (.inl 1)).toNat = _
      rw [hd 0 d03, hd 1 d13]
      rfl

def ban_d03_d13_d32_g : Gate 0 := fun a x =>
  ![0, 0, (x (.inl 3)).toNat, (x (.inl 0)).toNat + (x (.inl 1)).toNat] a
theorem ban_d03_d13_d32_ne : differs ban_d03_d13_d32_g := by unfold differs; decide +kernel
theorem ban_d03_d13_d32 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d03 : D G r 0 3) (d13 : D G r 1 3) (d32 : D G r 3 2) : False := by
  refine impossible (m := 0) ⟨hr, Fin.elim0, ?_, ban_d03_d13_d32_g, ?_⟩ ac hv ban_d03_d13_d32_ne
  · exact fun i => i.elim0
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · rfl
    · rfl
    · change (x (.inl 3)).toNat = _
      rw [hd 3 d32]
      rfl
    · change (x (.inl 0)).toNat + (x (.inl 1)).toNat = _
      rw [hd 0 d03, hd 1 d13]
      rfl

def ban_d03_d13_u02_g : Gate 1 := fun a x =>
  ![(x (.inr 0)).toNat, 0, (x (.inr 0)).toNat, (x (.inl 0)).toNat + (x (.inl 1)).toNat] a
theorem ban_d03_d13_u02_ne : differs ban_d03_d13_u02_g := by unfold differs; decide +kernel
theorem ban_d03_d13_u02 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d03 : D G r 0 3) (d13 : D G r 1 3) (u02 : U G r 0 2) : False := by
  obtain ⟨iu02, hu02, lu020, lu022⟩ := u02
  refine impossible (m := 1) ⟨hr, ![iu02], ?_, ban_d03_d13_u02_g, ?_⟩ ac hv ban_d03_d13_u02_ne
  · exact fun i => by have : i = 0 := Subsingleton.elim _ _; subst i; assumption
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu020]
      rfl
    · rfl
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu022]
      rfl
    · change (x (.inl 0)).toNat + (x (.inl 1)).toNat = _
      rw [hd 0 d03, hd 1 d13]
      rfl

def ban_d03_d20_u13_g : Gate 1 := fun a x =>
  ![(x (.inl 2)).toNat, (x (.inr 0)).toNat, 0, (x (.inl 0)).toNat + (x (.inr 0)).toNat] a
theorem ban_d03_d20_u13_ne : differs ban_d03_d20_u13_g := by unfold differs; decide +kernel
theorem ban_d03_d20_u13 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d03 : D G r 0 3) (d20 : D G r 2 0) (u13 : U G r 1 3) : False := by
  obtain ⟨iu13, hu13, lu131, lu133⟩ := u13
  refine impossible (m := 1) ⟨hr, ![iu13], ?_, ban_d03_d20_u13_g, ?_⟩ ac hv ban_d03_d20_u13_ne
  · exact fun i => by have : i = 0 := Subsingleton.elim _ _; subst i; assumption
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · change (x (.inl 2)).toNat = _
      rw [hd 2 d20]
      rfl
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu131]
      rfl
    · rfl
    · change (x (.inl 0)).toNat + (x (.inr 0)).toNat = _
      rw [hd 0 d03, hu 0 lu133]
      rfl

def ban_d03_d21_d32_g : Gate 0 := fun a x =>
  ![0, (x (.inl 2)).toNat, (x (.inl 3)).toNat, (x (.inl 0)).toNat] a
theorem ban_d03_d21_d32_ne : differs ban_d03_d21_d32_g := by unfold differs; decide +kernel
theorem ban_d03_d21_d32 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d03 : D G r 0 3) (d21 : D G r 2 1) (d32 : D G r 3 2) : False := by
  refine impossible (m := 0) ⟨hr, Fin.elim0, ?_, ban_d03_d21_d32_g, ?_⟩ ac hv ban_d03_d21_d32_ne
  · exact fun i => i.elim0
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · rfl
    · change (x (.inl 2)).toNat = _
      rw [hd 2 d21]
      rfl
    · change (x (.inl 3)).toNat = _
      rw [hd 3 d32]
      rfl
    · change (x (.inl 0)).toNat = _
      rw [hd 0 d03]
      rfl

def ban_d03_d32_u13_g : Gate 1 := fun a x =>
  ![0, (x (.inr 0)).toNat, (x (.inl 3)).toNat, (x (.inl 0)).toNat + (x (.inr 0)).toNat] a
theorem ban_d03_d32_u13_ne : differs ban_d03_d32_u13_g := by unfold differs; decide +kernel
theorem ban_d03_d32_u13 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d03 : D G r 0 3) (d32 : D G r 3 2) (u13 : U G r 1 3) : False := by
  obtain ⟨iu13, hu13, lu131, lu133⟩ := u13
  refine impossible (m := 1) ⟨hr, ![iu13], ?_, ban_d03_d32_u13_g, ?_⟩ ac hv ban_d03_d32_u13_ne
  · exact fun i => by have : i = 0 := Subsingleton.elim _ _; subst i; assumption
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · rfl
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu131]
      rfl
    · change (x (.inl 3)).toNat = _
      rw [hd 3 d32]
      rfl
    · change (x (.inl 0)).toNat + (x (.inr 0)).toNat = _
      rw [hd 0 d03, hu 0 lu133]
      rfl

def ban_d03_u02_u13_g : Gate 2 := fun a x =>
  ![(x (.inr 0)).toNat, (x (.inr 1)).toNat, (x (.inr 0)).toNat, (x (.inl 0)).toNat + (x (.inr 1)).toNat] a
theorem ban_d03_u02_u13_ne : differs ban_d03_u02_u13_g := by unfold differs; decide +kernel
theorem ban_d03_u02_u13 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d03 : D G r 0 3) (u02 : U G r 0 2) (u13 : U G r 1 3) : False := by
  obtain ⟨iu02, hu02, lu020, lu022⟩ := u02
  obtain ⟨iu13, hu13, lu131, lu133⟩ := u13
  refine impossible (m := 2) ⟨hr, ![iu02, iu13], ?_, ban_d03_u02_u13_g, ?_⟩ ac hv ban_d03_u02_u13_ne
  · exact Fin.cases (by assumption) (Fin.cases (by assumption) (fun i => i.elim0))
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu020]
      rfl
    · change (x (.inr 1)).toNat = _
      rw [hu 1 lu131]
      rfl
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu022]
      rfl
    · change (x (.inl 0)).toNat + (x (.inr 1)).toNat = _
      rw [hd 0 d03, hu 1 lu133]
      rfl

def ban_d13_d32_u02_g : Gate 1 := fun a x =>
  ![(x (.inr 0)).toNat, 0, (x (.inl 3)).toNat + (x (.inr 0)).toNat, (x (.inl 1)).toNat] a
theorem ban_d13_d32_u02_ne : differs ban_d13_d32_u02_g := by unfold differs; decide +kernel
theorem ban_d13_d32_u02 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d13 : D G r 1 3) (d32 : D G r 3 2) (u02 : U G r 0 2) : False := by
  obtain ⟨iu02, hu02, lu020, lu022⟩ := u02
  refine impossible (m := 1) ⟨hr, ![iu02], ?_, ban_d13_d32_u02_g, ?_⟩ ac hv ban_d13_d32_u02_ne
  · exact fun i => by have : i = 0 := Subsingleton.elim _ _; subst i; assumption
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu020]
      rfl
    · rfl
    · change (x (.inl 3)).toNat + (x (.inr 0)).toNat = _
      rw [hd 3 d32, hu 0 lu022]
      rfl
    · change (x (.inl 1)).toNat = _
      rw [hd 1 d13]
      rfl

def ban_d13_d32_u03_g : Gate 1 := fun a x =>
  ![(x (.inr 0)).toNat, 0, (x (.inl 3)).toNat, (x (.inl 1)).toNat + (x (.inr 0)).toNat] a
theorem ban_d13_d32_u03_ne : differs ban_d13_d32_u03_g := by unfold differs; decide +kernel
theorem ban_d13_d32_u03 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d13 : D G r 1 3) (d32 : D G r 3 2) (u03 : U G r 0 3) : False := by
  obtain ⟨iu03, hu03, lu030, lu033⟩ := u03
  refine impossible (m := 1) ⟨hr, ![iu03], ?_, ban_d13_d32_u03_g, ?_⟩ ac hv ban_d13_d32_u03_ne
  · exact fun i => by have : i = 0 := Subsingleton.elim _ _; subst i; assumption
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu030]
      rfl
    · rfl
    · change (x (.inl 3)).toNat = _
      rw [hd 3 d32]
      rfl
    · change (x (.inl 1)).toNat + (x (.inr 0)).toNat = _
      rw [hd 1 d13, hu 0 lu033]
      rfl

def ban_d21_d23_d31_g : Gate 0 := fun a x =>
  ![0, (x (.inl 2)).toNat + (x (.inl 3)).toNat, 0, (x (.inl 2)).toNat] a
theorem ban_d21_d23_d31_ne : differs ban_d21_d23_d31_g := by unfold differs; decide +kernel
theorem ban_d21_d23_d31 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d21 : D G r 2 1) (d23 : D G r 2 3) (d31 : D G r 3 1) : False := by
  refine impossible (m := 0) ⟨hr, Fin.elim0, ?_, ban_d21_d23_d31_g, ?_⟩ ac hv ban_d21_d23_d31_ne
  · exact fun i => i.elim0
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · rfl
    · change (x (.inl 2)).toNat + (x (.inl 3)).toNat = _
      rw [hd 2 d21, hd 3 d31]
      rfl
    · rfl
    · change (x (.inl 2)).toNat = _
      rw [hd 2 d23]
      rfl

def ban_d21_d31_d32_g : Gate 0 := fun a x =>
  ![0, (x (.inl 2)).toNat + (x (.inl 3)).toNat, (x (.inl 3)).toNat, 0] a
theorem ban_d21_d31_d32_ne : differs ban_d21_d31_d32_g := by unfold differs; decide +kernel
theorem ban_d21_d31_d32 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d21 : D G r 2 1) (d31 : D G r 3 1) (d32 : D G r 3 2) : False := by
  refine impossible (m := 0) ⟨hr, Fin.elim0, ?_, ban_d21_d31_d32_g, ?_⟩ ac hv ban_d21_d31_d32_ne
  · exact fun i => i.elim0
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · rfl
    · change (x (.inl 2)).toNat + (x (.inl 3)).toNat = _
      rw [hd 2 d21, hd 3 d31]
      rfl
    · change (x (.inl 3)).toNat = _
      rw [hd 3 d32]
      rfl
    · rfl

def ban_d21_d31_u23_g : Gate 1 := fun a x =>
  ![0, (x (.inl 2)).toNat + (x (.inl 3)).toNat, (x (.inr 0)).toNat, (x (.inr 0)).toNat] a
theorem ban_d21_d31_u23_ne : differs ban_d21_d31_u23_g := by unfold differs; decide +kernel
theorem ban_d21_d31_u23 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d21 : D G r 2 1) (d31 : D G r 3 1) (u23 : U G r 2 3) : False := by
  obtain ⟨iu23, hu23, lu232, lu233⟩ := u23
  refine impossible (m := 1) ⟨hr, ![iu23], ?_, ban_d21_d31_u23_g, ?_⟩ ac hv ban_d21_d31_u23_ne
  · exact fun i => by have : i = 0 := Subsingleton.elim _ _; subst i; assumption
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · rfl
    · change (x (.inl 2)).toNat + (x (.inl 3)).toNat = _
      rw [hd 2 d21, hd 3 d31]
      rfl
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu232]
      rfl
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu233]
      rfl

def ban_d21_d32_u13_g : Gate 1 := fun a x =>
  ![0, (x (.inl 2)).toNat + (x (.inr 0)).toNat, (x (.inl 3)).toNat, (x (.inr 0)).toNat] a
theorem ban_d21_d32_u13_ne : differs ban_d21_d32_u13_g := by unfold differs; decide +kernel
theorem ban_d21_d32_u13 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d21 : D G r 2 1) (d32 : D G r 3 2) (u13 : U G r 1 3) : False := by
  obtain ⟨iu13, hu13, lu131, lu133⟩ := u13
  refine impossible (m := 1) ⟨hr, ![iu13], ?_, ban_d21_d32_u13_g, ?_⟩ ac hv ban_d21_d32_u13_ne
  · exact fun i => by have : i = 0 := Subsingleton.elim _ _; subst i; assumption
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · rfl
    · change (x (.inl 2)).toNat + (x (.inr 0)).toNat = _
      rw [hd 2 d21, hu 0 lu131]
      rfl
    · change (x (.inl 3)).toNat = _
      rw [hd 3 d32]
      rfl
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu133]
      rfl

def ban_d23_d31_u12_g : Gate 1 := fun a x =>
  ![0, (x (.inl 3)).toNat + (x (.inr 0)).toNat, (x (.inr 0)).toNat, (x (.inl 2)).toNat] a
theorem ban_d23_d31_u12_ne : differs ban_d23_d31_u12_g := by unfold differs; decide +kernel
theorem ban_d23_d31_u12 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d23 : D G r 2 3) (d31 : D G r 3 1) (u12 : U G r 1 2) : False := by
  obtain ⟨iu12, hu12, lu121, lu122⟩ := u12
  refine impossible (m := 1) ⟨hr, ![iu12], ?_, ban_d23_d31_u12_g, ?_⟩ ac hv ban_d23_d31_u12_ne
  · exact fun i => by have : i = 0 := Subsingleton.elim _ _; subst i; assumption
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · rfl
    · change (x (.inl 3)).toNat + (x (.inr 0)).toNat = _
      rw [hd 3 d31, hu 0 lu121]
      rfl
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu122]
      rfl
    · change (x (.inl 2)).toNat = _
      rw [hd 2 d23]
      rfl

def ban_d31_d32_u02_g : Gate 1 := fun a x =>
  ![(x (.inr 0)).toNat, (x (.inl 3)).toNat, (x (.inl 3)).toNat + (x (.inr 0)).toNat, 0] a
theorem ban_d31_d32_u02_ne : differs ban_d31_d32_u02_g := by unfold differs; decide +kernel
theorem ban_d31_d32_u02 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d31 : D G r 3 1) (d32 : D G r 3 2) (u02 : U G r 0 2) : False := by
  obtain ⟨iu02, hu02, lu020, lu022⟩ := u02
  refine impossible (m := 1) ⟨hr, ![iu02], ?_, ban_d31_d32_u02_g, ?_⟩ ac hv ban_d31_d32_u02_ne
  · exact fun i => by have : i = 0 := Subsingleton.elim _ _; subst i; assumption
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu020]
      rfl
    · change (x (.inl 3)).toNat = _
      rw [hd 3 d31]
      rfl
    · change (x (.inl 3)).toNat + (x (.inr 0)).toNat = _
      rw [hd 3 d32, hu 0 lu022]
      rfl
    · rfl

def ban_d31_u02_u23_g : Gate 2 := fun a x =>
  ![(x (.inr 0)).toNat, (x (.inl 3)).toNat, (x (.inr 0)).toNat + (x (.inr 1)).toNat, (x (.inr 1)).toNat] a
theorem ban_d31_u02_u23_ne : differs ban_d31_u02_u23_g := by unfold differs; decide +kernel
theorem ban_d31_u02_u23 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d31 : D G r 3 1) (u02 : U G r 0 2) (u23 : U G r 2 3) : False := by
  obtain ⟨iu02, hu02, lu020, lu022⟩ := u02
  obtain ⟨iu23, hu23, lu232, lu233⟩ := u23
  refine impossible (m := 2) ⟨hr, ![iu02, iu23], ?_, ban_d31_u02_u23_g, ?_⟩ ac hv ban_d31_u02_u23_ne
  · exact Fin.cases (by assumption) (Fin.cases (by assumption) (fun i => i.elim0))
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu020]
      rfl
    · change (x (.inl 3)).toNat = _
      rw [hd 3 d31]
      rfl
    · change (x (.inr 0)).toNat + (x (.inr 1)).toNat = _
      rw [hu 0 lu022, hu 1 lu232]
      rfl
    · change (x (.inr 1)).toNat = _
      rw [hu 1 lu233]
      rfl

def ban_d32_u02_u13_g : Gate 2 := fun a x =>
  ![(x (.inr 0)).toNat, (x (.inr 1)).toNat, (x (.inl 3)).toNat + (x (.inr 0)).toNat, (x (.inr 1)).toNat] a
theorem ban_d32_u02_u13_ne : differs ban_d32_u02_u13_g := by unfold differs; decide +kernel
theorem ban_d32_u02_u13 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d32 : D G r 3 2) (u02 : U G r 0 2) (u13 : U G r 1 3) : False := by
  obtain ⟨iu02, hu02, lu020, lu022⟩ := u02
  obtain ⟨iu13, hu13, lu131, lu133⟩ := u13
  refine impossible (m := 2) ⟨hr, ![iu02, iu13], ?_, ban_d32_u02_u13_g, ?_⟩ ac hv ban_d32_u02_u13_ne
  · exact Fin.cases (by assumption) (Fin.cases (by assumption) (fun i => i.elim0))
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu020]
      rfl
    · change (x (.inr 1)).toNat = _
      rw [hu 1 lu131]
      rfl
    · change (x (.inl 3)).toNat + (x (.inr 0)).toNat = _
      rw [hd 3 d32, hu 0 lu022]
      rfl
    · change (x (.inr 1)).toNat = _
      rw [hu 1 lu133]
      rfl

def ban_d32_u03_u13_g : Gate 2 := fun a x =>
  ![(x (.inr 0)).toNat, (x (.inr 1)).toNat, (x (.inl 3)).toNat, (x (.inr 0)).toNat + (x (.inr 1)).toNat] a
theorem ban_d32_u03_u13_ne : differs ban_d32_u03_u13_g := by unfold differs; decide +kernel
theorem ban_d32_u03_u13 (ac : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (d32 : D G r 3 2) (u03 : U G r 0 3) (u13 : U G r 1 3) : False := by
  obtain ⟨iu03, hu03, lu030, lu033⟩ := u03
  obtain ⟨iu13, hu13, lu131, lu133⟩ := u13
  refine impossible (m := 2) ⟨hr, ![iu03, iu13], ?_, ban_d32_u03_u13_g, ?_⟩ ac hv ban_d32_u03_u13_ne
  · exact Fin.cases (by assumption) (Fin.cases (by assumption) (fun i => i.elim0))
  · intro a x y
    revert a
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) <;> intro hd hu
    · change (x (.inr 0)).toNat = _
      rw [hu 0 lu030]
      rfl
    · change (x (.inr 1)).toNat = _
      rw [hu 1 lu131]
      rfl
    · change (x (.inl 3)).toNat = _
      rw [hd 3 d32]
      rfl
    · change (x (.inr 0)).toNat + (x (.inr 1)).toNat = _
      rw [hu 0 lu033, hu 1 lu133]
      rfl

-- Sufficient sets of absent links and forks for individual branches of C.
theorem enough0 (hr : Function.Injective r)
    (nd01 : ¬ D G r 0 1) (nd02 : ¬ D G r 0 2) (nd03 : ¬ D G r 0 3) (nd10 : ¬ D G r 1 0)
    (nd12 : ¬ D G r 1 2) (nd13 : ¬ D G r 1 3) (nd21 : ¬ D G r 2 1) (nd30 : ¬ D G r 3 0)
    (nd32 : ¬ D G r 3 2) (nu01 : ¬ U G r 0 1) (nu03 : ¬ U G r 0 3) (nu12 : ¬ U G r 1 2)
    (nu13 : ¬ U G r 1 3) (nu23 : ¬ U G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, bar_empty, under_empty, insert_empty_eq]
  have h0 := cut5_0222 hr nd01 nd02 nd03
  have h1 := cut6_1212 hr nd01 nd03 nd10 nd12 nd30 nd32 nu01 nu03 nu12 nu23
  have h2 := cut8_0211 hr nd01 nd02 nd03 nd12 nd13 nd21 nu12 nu13
  exact .inr ⟨h0, h1, .inr h2⟩

theorem enough1 (hr : Function.Injective r)
    (nd01 : ¬ D G r 0 1) (nd02 : ¬ D G r 0 2) (nd03 : ¬ D G r 0 3) (nd10 : ¬ D G r 1 0)
    (nd12 : ¬ D G r 1 2) (nd13 : ¬ D G r 1 3) (nd21 : ¬ D G r 2 1) (nd30 : ¬ D G r 3 0)
    (nu01 : ¬ U G r 0 1) (nu02 : ¬ U G r 0 2) (nu03 : ¬ U G r 0 3) (nu12 : ¬ U G r 1 2)
    (nu13 : ¬ U G r 1 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, bar_empty, under_empty, insert_empty_eq]
  have h0 := cut5_0222 hr nd01 nd02 nd03
  have h1 := cut6_1222 hr nd01 nd02 nd03 nd10 nd30 nu01 nu02 nu03
  have h2 := cut8_0211 hr nd01 nd02 nd03 nd12 nd13 nd21 nu12 nu13
  exact .inr ⟨h0, h1, .inr h2⟩

theorem enough2 (hr : Function.Injective r)
    (nd01 : ¬ D G r 0 1) (nd02 : ¬ D G r 0 2) (nd03 : ¬ D G r 0 3) (nd10 : ¬ D G r 1 0)
    (nd12 : ¬ D G r 1 2) (nd13 : ¬ D G r 1 3) (nd23 : ¬ D G r 2 3) (nd30 : ¬ D G r 3 0)
    (nd31 : ¬ D G r 3 1) (nd32 : ¬ D G r 3 2) (nu01 : ¬ U G r 0 1) (nu02 : ¬ U G r 0 2)
    (nu23 : ¬ U G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, bar_empty, under_empty, insert_empty_eq]
  have h0 := cut5_0220 hr nd01 nd02 nd31 nd32
  have h1 := cut6_1220 hr nd01 nd02 nd10 nd30 nd31 nd32 nu01 nu02
  have h2 := cut7_0012 hr nd02 nd03 nd12 nd13 nd23 nd32 nu23
  exact .inr ⟨h0, h1, .inl h2⟩

theorem enough3 (hr : Function.Injective r)
    (nd01 : ¬ D G r 0 1) (nd02 : ¬ D G r 0 2) (nd03 : ¬ D G r 0 3) (nd10 : ¬ D G r 1 0)
    (nd12 : ¬ D G r 1 2) (nd13 : ¬ D G r 1 3) (nd23 : ¬ D G r 2 3) (nd30 : ¬ D G r 3 0)
    (nd31 : ¬ D G r 3 1) (nd32 : ¬ D G r 3 2) (nu01 : ¬ U G r 0 1) (nu12 : ¬ U G r 1 2)
    (nu23 : ¬ U G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, bar_empty, under_empty, insert_empty_eq]
  have h0 := cut5_0220 hr nd01 nd02 nd31 nd32
  have h1 := cut6_1210 hr nd01 nd10 nd12 nd30 nd31 nd32 nu01 nu12
  have h2 := cut7_0012 hr nd02 nd03 nd12 nd13 nd23 nd32 nu23
  exact .inr ⟨h0, h1, .inl h2⟩

theorem enough4 (hr : Function.Injective r)
    (nd01 : ¬ D G r 0 1) (nd02 : ¬ D G r 0 2) (nd03 : ¬ D G r 0 3) (nd10 : ¬ D G r 1 0)
    (nd12 : ¬ D G r 1 2) (nd13 : ¬ D G r 1 3) (nd23 : ¬ D G r 2 3) (nd30 : ¬ D G r 3 0)
    (nd32 : ¬ D G r 3 2) (nu01 : ¬ U G r 0 1) (nu02 : ¬ U G r 0 2) (nu03 : ¬ U G r 0 3)
    (nu23 : ¬ U G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, bar_empty, under_empty, insert_empty_eq]
  have h0 := cut5_0222 hr nd01 nd02 nd03
  have h1 := cut6_1222 hr nd01 nd02 nd03 nd10 nd30 nu01 nu02 nu03
  have h2 := cut7_0012 hr nd02 nd03 nd12 nd13 nd23 nd32 nu23
  exact .inr ⟨h0, h1, .inl h2⟩

theorem enough5 (hr : Function.Injective r)
    (nd01 : ¬ D G r 0 1) (nd02 : ¬ D G r 0 2) (nd03 : ¬ D G r 0 3) (nd10 : ¬ D G r 1 0)
    (nd12 : ¬ D G r 1 2) (nd13 : ¬ D G r 1 3) (nd23 : ¬ D G r 2 3) (nd30 : ¬ D G r 3 0)
    (nd32 : ¬ D G r 3 2) (nu01 : ¬ U G r 0 1) (nu03 : ¬ U G r 0 3) (nu12 : ¬ U G r 1 2)
    (nu23 : ¬ U G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, bar_empty, under_empty, insert_empty_eq]
  have h0 := cut5_0222 hr nd01 nd02 nd03
  have h1 := cut6_1212 hr nd01 nd03 nd10 nd12 nd30 nd32 nu01 nu03 nu12 nu23
  have h2 := cut7_0012 hr nd02 nd03 nd12 nd13 nd23 nd32 nu23
  exact .inr ⟨h0, h1, .inl h2⟩

theorem enough6 (hr : Function.Injective r)
    (nd01 : ¬ D G r 0 1) (nd02 : ¬ D G r 0 2) (nd03 : ¬ D G r 0 3) (nd10 : ¬ D G r 1 0)
    (nd12 : ¬ D G r 1 2) (nd13 : ¬ D G r 1 3) (nd31 : ¬ D G r 3 1) (nu01 : ¬ U G r 0 1)
    (nu12 : ¬ U G r 1 2) (nu13 : ¬ U G r 1 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, bar_empty, under_empty, insert_empty_eq]
  have h0 := cut0_0211 hr nd01 nd02 nd03 nd12 nd13 nd31 nu12 nu13
  have h1 := cut1_0022 hr nd02 nd03 nd12 nd13
  have h2 := cut2_1211 hr nd10 nd12 nd13 nd31 nu01 nu12 nu13
  exact .inl ⟨h0, .inl ⟨h1, h2⟩⟩

theorem enough7 (hr : Function.Injective r)
    (nd01 : ¬ D G r 0 1) (nd02 : ¬ D G r 0 2) (nd03 : ¬ D G r 0 3) (nd10 : ¬ D G r 1 0)
    (nd12 : ¬ D G r 1 2) (nd21 : ¬ D G r 2 1) (nd23 : ¬ D G r 2 3) (nd30 : ¬ D G r 3 0)
    (nd31 : ¬ D G r 3 1) (nd32 : ¬ D G r 3 2) (nu01 : ¬ U G r 0 1) (nu12 : ¬ U G r 1 2)
    (nu23 : ¬ U G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, bar_empty, under_empty, insert_empty_eq]
  have h0 := cut5_0200 hr nd01 nd21 nd31
  have h1 := cut6_1210 hr nd01 nd10 nd12 nd30 nd31 nd32 nu01 nu12
  have h2 := cut7_0212 hr nd01 nd02 nd03 nd12 nd21 nd23 nd32 nu12 nu23
  exact .inr ⟨h0, h1, .inl h2⟩

theorem enough8 (hr : Function.Injective r)
    (nd01 : ¬ D G r 0 1) (nd02 : ¬ D G r 0 2) (nd03 : ¬ D G r 0 3) (nd10 : ¬ D G r 1 0)
    (nd12 : ¬ D G r 1 2) (nd21 : ¬ D G r 2 1) (nd23 : ¬ D G r 2 3) (nd30 : ¬ D G r 3 0)
    (nu01 : ¬ U G r 0 1) (nu02 : ¬ U G r 0 2) (nu03 : ¬ U G r 0 3) (nu12 : ¬ U G r 1 2)
    (nu23 : ¬ U G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, bar_empty, under_empty, insert_empty_eq]
  have h0 := cut5_0202 hr nd01 nd03 nd21 nd23
  have h1 := cut6_1222 hr nd01 nd02 nd03 nd10 nd30 nu01 nu02 nu03
  have h2 := cut8_0212 hr nd01 nd02 nd03 nd12 nd21 nd23 nu12 nu23
  exact .inr ⟨h0, h1, .inr h2⟩

theorem enough9 (hr : Function.Injective r)
    (nd01 : ¬ D G r 0 1) (nd02 : ¬ D G r 0 2) (nd10 : ¬ D G r 1 0) (nd12 : ¬ D G r 1 2)
    (nd13 : ¬ D G r 1 3) (nd20 : ¬ D G r 2 0) (nd23 : ¬ D G r 2 3) (nd30 : ¬ D G r 3 0)
    (nd31 : ¬ D G r 3 1) (nd32 : ¬ D G r 3 2) (nu01 : ¬ U G r 0 1) (nu02 : ¬ U G r 0 2)
    (nu23 : ¬ U G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, bar_empty, under_empty, insert_empty_eq]
  have h0 := cut5_0220 hr nd01 nd02 nd31 nd32
  have h1 := cut6_1220 hr nd01 nd02 nd10 nd30 nd31 nd32 nu01 nu02
  have h2 := cut7_2012 hr nd02 nd10 nd12 nd13 nd20 nd23 nd32 nu02 nu23
  exact .inr ⟨h0, h1, .inl h2⟩

theorem enough10 (hr : Function.Injective r)
    (nd01 : ¬ D G r 0 1) (nd02 : ¬ D G r 0 2) (nd10 : ¬ D G r 1 0) (nd12 : ¬ D G r 1 2)
    (nd13 : ¬ D G r 1 3) (nd31 : ¬ D G r 3 1) (nd32 : ¬ D G r 3 2) (nu01 : ¬ U G r 0 1)
    (nu12 : ¬ U G r 1 2) (nu13 : ¬ U G r 1 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, bar_empty, under_empty, insert_empty_eq]
  have h0 := cut0_1211 hr nd01 nd10 nd12 nd13 nd31 nu01 nu12 nu13
  have h1 := cut1_0020 hr nd02 nd12 nd32
  have h2 := cut2_1211 hr nd10 nd12 nd13 nd31 nu01 nu12 nu13
  exact .inl ⟨h0, .inl ⟨h1, h2⟩⟩

theorem enough11 (hr : Function.Injective r)
    (nd01 : ¬ D G r 0 1) (nd02 : ¬ D G r 0 2) (nd10 : ¬ D G r 1 0) (nd12 : ¬ D G r 1 2)
    (nd20 : ¬ D G r 2 0) (nd21 : ¬ D G r 2 1) (nd23 : ¬ D G r 2 3) (nd30 : ¬ D G r 3 0)
    (nd31 : ¬ D G r 3 1) (nd32 : ¬ D G r 3 2) (nu01 : ¬ U G r 0 1) (nu02 : ¬ U G r 0 2)
    (nu12 : ¬ U G r 1 2) (nu23 : ¬ U G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, bar_empty, under_empty, insert_empty_eq]
  have h0 := cut5_0200 hr nd01 nd21 nd31
  have h1 := cut6_1210 hr nd01 nd10 nd12 nd30 nd31 nd32 nu01 nu12
  have h2 := cut7_2212 hr nd02 nd12 nd20 nd21 nd23 nd32 nu02 nu12 nu23
  exact .inr ⟨h0, h1, .inl h2⟩

theorem enough12 (hr : Function.Injective r)
    (nd01 : ¬ D G r 0 1) (nd02 : ¬ D G r 0 2) (nd10 : ¬ D G r 1 0) (nd13 : ¬ D G r 1 3)
    (nd31 : ¬ D G r 3 1) (nd32 : ¬ D G r 3 2) (nu01 : ¬ U G r 0 1) (nu02 : ¬ U G r 0 2)
    (nu13 : ¬ U G r 1 3) (nu23 : ¬ U G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, bar_empty, under_empty, insert_empty_eq]
  have h0 := cut0_1221 hr nd01 nd02 nd10 nd13 nd31 nd32 nu01 nu02 nu13 nu23
  have h1 := cut1_0220 hr nd01 nd02 nd31 nd32
  have h2 := cut2_1221 hr nd10 nd13 nd31 nd32 nu01 nu02 nu13 nu23
  exact .inl ⟨h0, .inl ⟨h1, h2⟩⟩

theorem enough13 (hr : Function.Injective r)
    (nd01 : ¬ D G r 0 1) (nd03 : ¬ D G r 0 3) (nd10 : ¬ D G r 1 0) (nd12 : ¬ D G r 1 2)
    (nd21 : ¬ D G r 2 1) (nd23 : ¬ D G r 2 3) (nd30 : ¬ D G r 3 0) (nd32 : ¬ D G r 3 2)
    (nu01 : ¬ U G r 0 1) (nu03 : ¬ U G r 0 3) (nu12 : ¬ U G r 1 2) (nu23 : ¬ U G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, bar_empty, under_empty, insert_empty_eq]
  have h0 := cut5_0202 hr nd01 nd03 nd21 nd23
  have h1 := cut6_1212 hr nd01 nd03 nd10 nd12 nd30 nd32 nu01 nu03 nu12 nu23
  have h2 := cut7_1212 hr nd01 nd03 nd10 nd12 nd21 nd23 nd30 nd32 nu01 nu03 nu12 nu23
  exact .inr ⟨h0, h1, .inl h2⟩

theorem enough14 (hr : Function.Injective r)
    (nd01 : ¬ D G r 0 1) (nd10 : ¬ D G r 1 0) (nd12 : ¬ D G r 1 2) (nd13 : ¬ D G r 1 3)
    (nd21 : ¬ D G r 2 1) (nd31 : ¬ D G r 3 1) (nu01 : ¬ U G r 0 1) (nu12 : ¬ U G r 1 2)
    (nu13 : ¬ U G r 1 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, bar_empty, under_empty, insert_empty_eq]
  have h0 := cut0_1211 hr nd01 nd10 nd12 nd13 nd31 nu01 nu12 nu13
  have h1 := cut3_2122 hr nd10 nd12 nd13 nd21 nd31 nu01 nu12 nu13
  have h2 := cut4_1211 hr nd10 nd12 nd13 nd21 nd31 nu01 nu12 nu13
  exact .inl ⟨h0, .inr ⟨h1, h2⟩⟩

theorem enough15 (hr : Function.Injective r)
    (nd02 : ¬ D G r 0 2) (nd03 : ¬ D G r 0 3) (nd10 : ¬ D G r 1 0) (nd12 : ¬ D G r 1 2)
    (nd13 : ¬ D G r 1 3) (nd30 : ¬ D G r 3 0) (nd31 : ¬ D G r 3 1) (nd32 : ¬ D G r 3 2)
    (nu01 : ¬ U G r 0 1) (nu02 : ¬ U G r 0 2) (nu03 : ¬ U G r 0 3) (nu13 : ¬ U G r 1 3)
    (nu23 : ¬ U G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, bar_empty, under_empty, insert_empty_eq]
  have h0 := cut0_2221 hr nd03 nd13 nd30 nd31 nd32 nu03 nu13 nu23
  have h1 := cut1_0020 hr nd02 nd12 nd32
  have h2 := cut2_1220 hr nd10 nd30 nd31 nd32 nu01 nu02
  exact .inl ⟨h0, .inl ⟨h1, h2⟩⟩

theorem enough16 (hr : Function.Injective r)
    (nd02 : ¬ D G r 0 2) (nd03 : ¬ D G r 0 3) (nd10 : ¬ D G r 1 0) (nd12 : ¬ D G r 1 2)
    (nd13 : ¬ D G r 1 3) (nd30 : ¬ D G r 3 0) (nd31 : ¬ D G r 3 1) (nd32 : ¬ D G r 3 2)
    (nu01 : ¬ U G r 0 1) (nu03 : ¬ U G r 0 3) (nu12 : ¬ U G r 1 2) (nu13 : ¬ U G r 1 3)
    (nu23 : ¬ U G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, bar_empty, under_empty, insert_empty_eq]
  have h0 := cut0_2221 hr nd03 nd13 nd30 nd31 nd32 nu03 nu13 nu23
  have h1 := cut1_0020 hr nd02 nd12 nd32
  have h2 := cut2_1210 hr nd10 nd12 nd30 nd31 nd32 nu01 nu12
  exact .inl ⟨h0, .inl ⟨h1, h2⟩⟩

theorem enough17 (hr : Function.Injective r)
    (nd02 : ¬ D G r 0 2) (nd03 : ¬ D G r 0 3) (nd10 : ¬ D G r 1 0) (nd12 : ¬ D G r 1 2)
    (nd13 : ¬ D G r 1 3) (nd30 : ¬ D G r 3 0) (nd31 : ¬ D G r 3 1) (nu01 : ¬ U G r 0 1)
    (nu02 : ¬ U G r 0 2) (nu03 : ¬ U G r 0 3) (nu12 : ¬ U G r 1 2) (nu13 : ¬ U G r 1 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, bar_empty, under_empty, insert_empty_eq]
  have h0 := cut0_2211 hr nd02 nd03 nd12 nd13 nd30 nd31 nu02 nu03 nu12 nu13
  have h1 := cut1_0022 hr nd02 nd03 nd12 nd13
  have h2 := cut2_1211 hr nd10 nd12 nd13 nd31 nu01 nu12 nu13
  exact .inl ⟨h0, .inl ⟨h1, h2⟩⟩

theorem enough18 (hr : Function.Injective r)
    (nd03 : ¬ D G r 0 3) (nd10 : ¬ D G r 1 0) (nd12 : ¬ D G r 1 2) (nd13 : ¬ D G r 1 3)
    (nd21 : ¬ D G r 2 1) (nd30 : ¬ D G r 3 0) (nd31 : ¬ D G r 3 1) (nd32 : ¬ D G r 3 2)
    (nu01 : ¬ U G r 0 1) (nu03 : ¬ U G r 0 3) (nu12 : ¬ U G r 1 2) (nu13 : ¬ U G r 1 3)
    (nu23 : ¬ U G r 2 3) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, bar_empty, under_empty, insert_empty_eq]
  have h0 := cut0_2221 hr nd03 nd13 nd30 nd31 nd32 nu03 nu13 nu23
  have h1 := cut3_2120 hr nd10 nd12 nd21 nd30 nd31 nd32 nu01 nu12
  have h2 := cut4_1210 hr nd10 nd12 nd21 nd30 nd31 nd32 nu01 nu12
  exact .inl ⟨h0, .inr ⟨h1, h2⟩⟩

-- Propositional implication from the exclusions and the cut certificates.
-- All arguments here are abstract propositions.
theorem combine (d01 d02 d03 d10 d12 d13 d20 d21 d23 d30 d31 d32 u01 u02 u03 u12 u13 u23 q : Prop)
    (ban_d10_h : d10 → False)
    (ban_u01_h : u01 → False)
    (ban_d01_d03_h : d01 → d03 → False)
    (ban_d01_d12_h : d01 → d12 → False)
    (ban_d01_d13_h : d01 → d13 → False)
    (ban_d01_d30_h : d01 → d30 → False)
    (ban_d01_d31_h : d01 → d31 → False)
    (ban_d01_u03_h : d01 → u03 → False)
    (ban_d01_u13_h : d01 → u13 → False)
    (ban_d02_d12_h : d02 → d12 → False)
    (ban_d02_d21_h : d02 → d21 → False)
    (ban_d02_u12_h : d02 → u12 → False)
    (ban_d03_d31_h : d03 → d31 → False)
    (ban_d12_d13_h : d12 → d13 → False)
    (ban_d12_d31_h : d12 → d31 → False)
    (ban_d12_d32_h : d12 → d32 → False)
    (ban_d12_u02_h : d12 → u02 → False)
    (ban_d12_u13_h : d12 → u13 → False)
    (ban_d12_u23_h : d12 → u23 → False)
    (ban_d13_d21_h : d13 → d21 → False)
    (ban_d13_d23_h : d13 → d23 → False)
    (ban_d13_d30_h : d13 → d30 → False)
    (ban_d13_u12_h : d13 → u12 → False)
    (ban_d13_u23_h : d13 → u23 → False)
    (ban_d23_u13_h : d23 → u13 → False)
    (ban_d30_d31_h : d30 → d31 → False)
    (ban_d30_u13_h : d30 → u13 → False)
    (ban_d31_u03_h : d31 → u03 → False)
    (ban_d32_u12_h : d32 → u12 → False)
    (ban_u02_u12_h : u02 → u12 → False)
    (ban_u12_u23_h : u12 → u23 → False)
    (ban_u13_u23_h : u13 → u23 → False)
    (ban_d01_d02_d32_h : d01 → d02 → d32 → False)
    (ban_d01_d02_u23_h : d01 → d02 → u23 → False)
    (ban_d01_d32_u02_h : d01 → d32 → u02 → False)
    (ban_d01_u02_u23_h : d01 → u02 → u23 → False)
    (ban_d02_d03_d13_h : d02 → d03 → d13 → False)
    (ban_d02_d03_u13_h : d02 → d03 → u13 → False)
    (ban_d02_d13_d32_h : d02 → d13 → d32 → False)
    (ban_d02_d13_u03_h : d02 → d13 → u03 → False)
    (ban_d02_d23_d31_h : d02 → d23 → d31 → False)
    (ban_d02_d31_d32_h : d02 → d31 → d32 → False)
    (ban_d02_d31_u23_h : d02 → d31 → u23 → False)
    (ban_d02_d32_u13_h : d02 → d32 → u13 → False)
    (ban_d02_u03_u13_h : d02 → u03 → u13 → False)
    (ban_d03_d13_d20_h : d03 → d13 → d20 → False)
    (ban_d03_d13_d32_h : d03 → d13 → d32 → False)
    (ban_d03_d13_u02_h : d03 → d13 → u02 → False)
    (ban_d03_d20_u13_h : d03 → d20 → u13 → False)
    (ban_d03_d21_d32_h : d03 → d21 → d32 → False)
    (ban_d03_d32_u13_h : d03 → d32 → u13 → False)
    (ban_d03_u02_u13_h : d03 → u02 → u13 → False)
    (ban_d13_d32_u02_h : d13 → d32 → u02 → False)
    (ban_d13_d32_u03_h : d13 → d32 → u03 → False)
    (ban_d21_d23_d31_h : d21 → d23 → d31 → False)
    (ban_d21_d31_d32_h : d21 → d31 → d32 → False)
    (ban_d21_d31_u23_h : d21 → d31 → u23 → False)
    (ban_d21_d32_u13_h : d21 → d32 → u13 → False)
    (ban_d23_d31_u12_h : d23 → d31 → u12 → False)
    (ban_d31_d32_u02_h : d31 → d32 → u02 → False)
    (ban_d31_u02_u23_h : d31 → u02 → u23 → False)
    (ban_d32_u02_u13_h : d32 → u02 → u13 → False)
    (ban_d32_u03_u13_h : d32 → u03 → u13 → False)
    (ok0 : ¬ d01 → ¬ d02 → ¬ d03 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d21 → ¬ d30 → ¬ d32 → ¬ u01 → ¬ u03 → ¬ u12 → ¬ u13 → ¬ u23 → q)
    (ok1 : ¬ d01 → ¬ d02 → ¬ d03 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d21 → ¬ d30 → ¬ u01 → ¬ u02 → ¬ u03 → ¬ u12 → ¬ u13 → q)
    (ok2 : ¬ d01 → ¬ d02 → ¬ d03 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d23 → ¬ d30 → ¬ d31 → ¬ d32 → ¬ u01 → ¬ u02 → ¬ u23 → q)
    (ok3 : ¬ d01 → ¬ d02 → ¬ d03 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d23 → ¬ d30 → ¬ d31 → ¬ d32 → ¬ u01 → ¬ u12 → ¬ u23 → q)
    (ok4 : ¬ d01 → ¬ d02 → ¬ d03 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d23 → ¬ d30 → ¬ d32 → ¬ u01 → ¬ u02 → ¬ u03 → ¬ u23 → q)
    (ok5 : ¬ d01 → ¬ d02 → ¬ d03 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d23 → ¬ d30 → ¬ d32 → ¬ u01 → ¬ u03 → ¬ u12 → ¬ u23 → q)
    (ok6 : ¬ d01 → ¬ d02 → ¬ d03 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d31 → ¬ u01 → ¬ u12 → ¬ u13 → q)
    (ok7 : ¬ d01 → ¬ d02 → ¬ d03 → ¬ d10 → ¬ d12 → ¬ d21 → ¬ d23 → ¬ d30 → ¬ d31 → ¬ d32 → ¬ u01 → ¬ u12 → ¬ u23 → q)
    (ok8 : ¬ d01 → ¬ d02 → ¬ d03 → ¬ d10 → ¬ d12 → ¬ d21 → ¬ d23 → ¬ d30 → ¬ u01 → ¬ u02 → ¬ u03 → ¬ u12 → ¬ u23 → q)
    (ok9 : ¬ d01 → ¬ d02 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d20 → ¬ d23 → ¬ d30 → ¬ d31 → ¬ d32 → ¬ u01 → ¬ u02 → ¬ u23 → q)
    (ok10 : ¬ d01 → ¬ d02 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d31 → ¬ d32 → ¬ u01 → ¬ u12 → ¬ u13 → q)
    (ok11 : ¬ d01 → ¬ d02 → ¬ d10 → ¬ d12 → ¬ d20 → ¬ d21 → ¬ d23 → ¬ d30 → ¬ d31 → ¬ d32 → ¬ u01 → ¬ u02 → ¬ u12 → ¬ u23 → q)
    (ok12 : ¬ d01 → ¬ d02 → ¬ d10 → ¬ d13 → ¬ d31 → ¬ d32 → ¬ u01 → ¬ u02 → ¬ u13 → ¬ u23 → q)
    (ok13 : ¬ d01 → ¬ d03 → ¬ d10 → ¬ d12 → ¬ d21 → ¬ d23 → ¬ d30 → ¬ d32 → ¬ u01 → ¬ u03 → ¬ u12 → ¬ u23 → q)
    (ok14 : ¬ d01 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d21 → ¬ d31 → ¬ u01 → ¬ u12 → ¬ u13 → q)
    (ok15 : ¬ d02 → ¬ d03 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d30 → ¬ d31 → ¬ d32 → ¬ u01 → ¬ u02 → ¬ u03 → ¬ u13 → ¬ u23 → q)
    (ok16 : ¬ d02 → ¬ d03 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d30 → ¬ d31 → ¬ d32 → ¬ u01 → ¬ u03 → ¬ u12 → ¬ u13 → ¬ u23 → q)
    (ok17 : ¬ d02 → ¬ d03 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d30 → ¬ d31 → ¬ u01 → ¬ u02 → ¬ u03 → ¬ u12 → ¬ u13 → q)
    (ok18 : ¬ d03 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d21 → ¬ d30 → ¬ d31 → ¬ d32 → ¬ u01 → ¬ u03 → ¬ u12 → ¬ u13 → ¬ u23 → q)
    : q := by
  by_contra hq
  grind +splitImp (branches := 1000) only

theorem necessary : Formula.Necessary F C := by
  intro n G ac r hr hv
  exact combine
    (D G r 0 1) (D G r 0 2) (D G r 0 3) (D G r 1 0)
    (D G r 1 2) (D G r 1 3) (D G r 2 0) (D G r 2 1)
    (D G r 2 3) (D G r 3 0) (D G r 3 1) (D G r 3 2)
    (U G r 0 1) (U G r 0 2) (U G r 0 3) (U G r 1 2)
    (U G r 1 3) (U G r 2 3) (C.Holds G r)
    (ban_d10 ac hr hv)
    (ban_u01 ac hr hv)
    (ban_d01_d03 ac hr hv)
    (ban_d01_d12 ac hr hv)
    (ban_d01_d13 ac hr hv)
    (ban_d01_d30 ac hr hv)
    (ban_d01_d31 ac hr hv)
    (ban_d01_u03 ac hr hv)
    (ban_d01_u13 ac hr hv)
    (ban_d02_d12 ac hr hv)
    (ban_d02_d21 ac hr hv)
    (ban_d02_u12 ac hr hv)
    (ban_d03_d31 ac hr hv)
    (ban_d12_d13 ac hr hv)
    (ban_d12_d31 ac hr hv)
    (ban_d12_d32 ac hr hv)
    (ban_d12_u02 ac hr hv)
    (ban_d12_u13 ac hr hv)
    (ban_d12_u23 ac hr hv)
    (ban_d13_d21 ac hr hv)
    (ban_d13_d23 ac hr hv)
    (ban_d13_d30 ac hr hv)
    (ban_d13_u12 ac hr hv)
    (ban_d13_u23 ac hr hv)
    (ban_d23_u13 ac hr hv)
    (ban_d30_d31 ac hr hv)
    (ban_d30_u13 ac hr hv)
    (ban_d31_u03 ac hr hv)
    (ban_d32_u12 ac hr hv)
    (ban_u02_u12 ac hr hv)
    (ban_u12_u23 ac hr hv)
    (ban_u13_u23 ac hr hv)
    (ban_d01_d02_d32 ac hr hv)
    (ban_d01_d02_u23 ac hr hv)
    (ban_d01_d32_u02 ac hr hv)
    (ban_d01_u02_u23 ac hr hv)
    (ban_d02_d03_d13 ac hr hv)
    (ban_d02_d03_u13 ac hr hv)
    (ban_d02_d13_d32 ac hr hv)
    (ban_d02_d13_u03 ac hr hv)
    (ban_d02_d23_d31 ac hr hv)
    (ban_d02_d31_d32 ac hr hv)
    (ban_d02_d31_u23 ac hr hv)
    (ban_d02_d32_u13 ac hr hv)
    (ban_d02_u03_u13 ac hr hv)
    (ban_d03_d13_d20 ac hr hv)
    (ban_d03_d13_d32 ac hr hv)
    (ban_d03_d13_u02 ac hr hv)
    (ban_d03_d20_u13 ac hr hv)
    (ban_d03_d21_d32 ac hr hv)
    (ban_d03_d32_u13 ac hr hv)
    (ban_d03_u02_u13 ac hr hv)
    (ban_d13_d32_u02 ac hr hv)
    (ban_d13_d32_u03 ac hr hv)
    (ban_d21_d23_d31 ac hr hv)
    (ban_d21_d31_d32 ac hr hv)
    (ban_d21_d31_u23 ac hr hv)
    (ban_d21_d32_u13 ac hr hv)
    (ban_d23_d31_u12 ac hr hv)
    (ban_d31_d32_u02 ac hr hv)
    (ban_d31_u02_u23 ac hr hv)
    (ban_d32_u02_u13 ac hr hv)
    (ban_d32_u03_u13 ac hr hv)
    (enough0 hr)
    (enough1 hr)
    (enough2 hr)
    (enough3 hr)
    (enough4 hr)
    (enough5 hr)
    (enough6 hr)
    (enough7 hr)
    (enough8 hr)
    (enough9 hr)
    (enough10 hr)
    (enough11 hr)
    (enough12 hr)
    (enough13 hr)
    (enough14 hr)
    (enough15 hr)
    (enough16 hr)
    (enough17 hr)
    (enough18 hr)

end

end IdTheory.Discovered.Shape63

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape63.F IdTheory.Discovered.Shape63.C :=
  IdTheory.Discovered.Shape63.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape63.F IdTheory.Discovered.Shape63.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape63.necessary

#print axioms IdTheory.Discovered.Shape63.necessary
