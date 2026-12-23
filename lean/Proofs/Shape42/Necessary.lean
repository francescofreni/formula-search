import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape42

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b) (sum_{t} P(t | a) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.sum {0} (.mul (.prob 0 {2}) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((({T} ⊥ {Y} | {A, B} in G) ∧ ((({T} ⊥ {B} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (({Y} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])))) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ((({T} ⊥ {B} | {A} in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B} in G))) ∨ (({Y} ⊥ {B} | {A, T} in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {} in G)))))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.or (.and (.dsep ⟨[0], []⟩ [0] [3] []) (.dsep ⟨[], [0]⟩ [0] [1] [3])) (.and (.dsep ⟨[], []⟩ [1] [3] [0]) (.dsep ⟨[], [0]⟩ [0] [1] [])))) (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.or (.and (.dsep ⟨[], []⟩ [0] [3] [2]) (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [3]))) (.and (.dsep ⟨[], []⟩ [1] [3] [2, 0]) (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] []))))))
/- Binary test distributions. Counts have a common power-of-two denominator.
Three independent bits suffice for the forks used in the witnesses. -/
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
abbrev R := Fin 4
abbrev W := R → Bool
abbrev H := Fin 3 → Bool
abbrev Gate := R → W → H → Bool
def wt (p v : Bool) : ℕ := if p then 2 else if v then 1 else 3
def bits (t y a b : Bool) : W := ![t,y,a,b]
def both {α : Type} [Add α] (f : Bool → α) := f false + f true
def tally (f : H → ℕ) := both fun i => both fun j => both fun k => f ![i,j,k]
def count (g : Gate) (t y a b : Bool) : ℕ :=
  let x := bits t y a b
  tally fun h => wt (g 0 x h) t * wt (g 1 x h) y * wt (g 2 x h) a * wt (g 3 x h) b
def effectN (g : Gate) :=
  both fun a => both fun b =>
  let x := bits true true a b
  tally fun h => wt (g 1 x h) true * wt (g 2 x h) a * wt (g 3 x h) b
def tab (g : Gate) (t a b : Bool) := both fun y => count g t y a b
def test (g : Gate) : ℚ :=
  both fun a => both fun b =>
  (tab g true a b : ℚ) / (both fun i => tab g true i b) *
  (((both fun t => both fun i => tab g t i b : ℕ) : ℚ) / (both fun s => both fun i => both fun j => tab g s i j) *
  (both fun t => (((both fun j => tab g t a j : ℕ) : ℚ) /
    (both fun s => both fun j => tab g s a j)) *
    ((count g t true a b : ℚ) / tab g t a b)))
def fails (g : Gate) : Prop := test g ≠ (effectN g : ℚ) / 512

noncomputable section

variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n} {g : Gate}

/-- Positive-length directed paths whose internal vertices are unbound. -/
def Free (r : R → Fin n) (i : Fin n) := ∀ j, i ≠ r j

inductive Path (G : Graph (Fin n)) (r : R → Fin n) (i : Fin n) : Fin n → Prop
  | edge {j} : i ∈ G j → Path G r i j
  | step {j k} : Path G r i j → Free r j → j ∈ G k → Path G r i k

def D (G : Graph (Fin n)) (r : R → Fin n) (a b : R) := Path G r (r a) (r b)
def Fork (G : Graph (Fin n)) (r : R → Fin n) (a b : R) :=
  ∃ i, Free r i ∧ Path G r i (r a) ∧ Path G r i (r b)

theorem Path.rank {i j : Fin n} (p : Path G r i j)
    {ρ : Fin n → ℕ} (h : ∀ a, ∀ b ∈ G a, ρ b < ρ a) : ρ i < ρ j := by
  induction p with
  | edge e => exact h _ _ e
  | step _ _ e ih => exact lt_trans ih (h _ _ e)

def Reads (G : Graph (Fin n)) (r : R → Fin n) (o : Fin 3 → Fin n) (g : Gate) :=
  ∀ a (x y : W) (h k : H), (∀ j, D G r j a → x j = y j) →
    (∀ j, Free r (o j) ∧ Path G r (o j) (r a) → h j = k j) →
    g a x h = g a y k
end

/- Extend the identity to nonnegative tables with full support on the roles. -/
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n} {g : Gate}

/-- Right continuity at zero for the rational perturbations used below. -/
def Stable (f : ℚ → ℚ) : Prop := ∀ ε : ℚ, 0 < ε → ∃ δ : ℚ, 0 < δ ∧
  ∀ x : ℚ, 0 < x → x < δ → |f x - f 0| < ε

namespace Stable
variable {f q : ℚ → ℚ}
theorem const (a : ℚ) : Stable (fun _ => a) := by
  intro e he
  exact ⟨1, by decide, fun _ _ _ => by simpa using he⟩

theorem self : Stable (fun x => x) := by
  intro e he
  exact ⟨e, he, fun x hx h => by simpa [abs_of_pos hx] using h⟩

theorem add (hf : Stable f) (hg : Stable q) : Stable (fun x => f x + q x) := by
  intro e he
  obtain ⟨a,ha,h⟩ := hf (e/2) (by linarith)
  obtain ⟨b,hb,k⟩ := hg (e/2) (by linarith)
  refine ⟨min a b,lt_min ha hb,fun x hx h' => ?_⟩
  obtain ⟨u,v⟩ := lt_min_iff.mp h'
  rw [show f x + q x - (f 0 + q 0) = (f x - f 0) + (q x - q 0) by ring]
  exact (abs_add_le _ _).trans_lt (by linarith [h x hx u,k x hx v])

theorem mul (hf : Stable f) (hg : Stable q) : Stable (fun x => f x * q x) := by
  intro e he
  have ha : 0 < |q 0| + 1 := by linarith [abs_nonneg (q 0)]
  have hb : 0 < |f 0| + 1 := by linarith [abs_nonneg (f 0)]
  obtain ⟨a,pa,h⟩ := hf (e/2 / (|q 0| + 1)) (div_pos (by linarith) ha)
  obtain ⟨b,pb,k⟩ := hg (min 1 (e/2 / (|f 0| + 1))) (lt_min (by decide) (div_pos (by linarith) hb))
  refine ⟨min a b,lt_min pa pb,fun x hx h' => ?_⟩
  obtain ⟨u,v⟩ := lt_min_iff.mp h'
  obtain ⟨v1,v2⟩ := lt_min_iff.mp (k x hx v)
  have j : |q x| ≤ |q 0| + 1 := by
    have := abs_add_le (q x - q 0) (q 0)
    rw [sub_add_cancel] at this
    linarith
  rw [show f x * q x - f 0 * q 0 = (f x - f 0) * q x + (q x - q 0) * f 0 by ring]
  apply (abs_add_le _ _).trans_lt
  rw [abs_mul,abs_mul]
  have i := (mul_le_mul_of_nonneg_left j (abs_nonneg (f x - f 0))).trans_lt
    ((lt_div_iff₀ ha).mp (h x hx u))
  have m := (mul_le_mul_of_nonneg_left (show |f 0| ≤ |f 0|+1 by linarith)
    (abs_nonneg (q x - q 0))).trans_lt ((lt_div_iff₀ hb).mp v2)
  linarith

theorem sub (hf : Stable f) (hg : Stable q) : Stable (fun x => f x - q x) := by
  simpa [sub_eq_add_neg] using hf.add ((const (-1)).mul hg)

theorem div (hf : Stable f) (hg : Stable q) (pos : 0 < q 0) :
    Stable (fun x => f x / q x) := by
  intro e he
  obtain ⟨a,ha,h⟩ := hg (q 0/2) (by linarith)
  obtain ⟨b,hb,k⟩ := ((hf.mul (const (q 0))).sub (hg.mul (const (f 0))))
    (e * (q 0/2 * q 0)) (mul_pos he (mul_pos (by linarith) pos))
  refine ⟨min a b,lt_min ha hb,fun x hx h' => ?_⟩
  obtain ⟨u,v⟩ := lt_min_iff.mp h'
  have j : q 0 / 2 < q x := by linarith [(abs_lt.mp (h x hx u)).1]
  have p : 0 < q x := by linarith
  have l := k x hx v
  dsimp only at l ⊢
  rw [mul_comm (q 0) (f 0), sub_self, sub_zero] at l
  rw [div_sub_div _ _ p.ne' pos.ne', abs_div, abs_of_pos (mul_pos p pos)]
  exact (div_lt_iff₀ (mul_pos p pos)).mpr (lt_trans l
    (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right j pos) he))

theorem sum {ι : Type} {s : Finset ι} {u : ℚ → ι → ℚ}
    (h : ∀ i, Stable (fun x => u x i)) : Stable (fun x => ∑ i ∈ s, u x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih => simpa only [sum_insert hi] using (h i).add ih

theorem prod {ι : Type} {s : Finset ι} {u : ℚ → ι → ℚ}
    (h : ∀ i, Stable (fun x => u x i)) : Stable (fun x => ∏ i ∈ s, u x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | @insert i s hi ih => simpa only [prod_insert hi] using (h i).mul ih

theorem same (hf : Stable f) (hg : Stable q) (h : ∀ x, 0 < x → x < 1 → f x = q x) :
    f 0 = q 0 := by
  by_contra ne
  obtain ⟨a,ha,k⟩ := (hf.sub hg) _ (abs_pos.mpr (sub_ne_zero.mpr ne))
  let x := min a 1 / 2
  have xp : 0 < x := div_pos (lt_min ha (by decide)) (by decide)
  have xs : x < min a 1 := by unfold x; linarith [lt_min ha (show (0:ℚ)<1 by decide)]
  obtain ⟨u,v⟩ := lt_min_iff.mp xs
  have l := k x xp u
  dsimp only at l
  rw [h x xp v, sub_self, zero_sub, abs_neg] at l
  exact lt_irrefl _ l
end Stable

abbrev State (c : Fin n → ℕ) := ∀ i, Fin (c i)
abbrev Table (c : Fin n → ℕ) := ∀ i, State c → Fin (c i) → ℚ
variable {c : Fin n → ℕ}
structure Regular (G : Graph (Fin n)) (p : Table c) : Prop where
  loc : ∀ i x y, (∀ j ∈ G i, x j = y j) → p i x = p i y
  nn : ∀ i x v, 0 ≤ p i x v
  norm : ∀ i x, ∑ v, p i x v = 1

def perturb (p : Table c) (e : ℚ) : Table c :=
  fun i x v => (1-e) * p i x v + e * (1 / (c i : ℚ))

def joint (p : Table c) (x : State c) : ℚ := ∏ i, p i x (x i)

def trim (p : Table c) (t : Fin n) (x : State c) : ℚ :=
  ∏ i, if i = t then 1 else p i x (x i)

def target (p : Table c) (t y : Fin n) (z : State c) :=
  marg (trim p t) {t,y} z

theorem trim_eq (p : Table c) (t : Fin n) (x : State c) :
    trim p t x = ∏ i ∈ univ \ {t}, p i x (x i) := by
  unfold trim
  rw [prod_ite, prod_const_one, one_mul]
  congr 1
  ext i
  simp

theorem Regular.at_zero {p : Table c} (hp : Regular G p) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (full : ∀ z, 0 < marg (joint p) (univ.image r) z) (z : State c) :
    (F.map r).eval (joint p) z = target p (r 0) (r 1) z := by
  have hpc (i : Fin n) : 0 < (c i : ℚ) := by exact_mod_cast Nat.zero_lt_of_lt (z i).isLt
  have pos (s : Finset (Fin n)) (hs : s ⊆ univ.image r) (x : State c) :
      0 < marg (joint p) s x := by
    apply lt_of_lt_of_le (full x)
    apply sum_le_sum_of_subset_of_nonneg
    · intro v h; simp only [mem_filter] at h ⊢; exact ⟨mem_univ _, fun i hi => h.2 i (hs hi)⟩
    · exact fun v _ _ => prod_nonneg (fun i _ => hp.nn i v _)
  have h0 : perturb p 0 = p := by funext i x v; simp [perturb]
  have cp (i : Fin n) (x : State c) : Stable (fun e => perturb p e i x (x i)) :=
    (((Stable.const 1).sub Stable.self).mul (.const _)).add (Stable.self.mul (.const _))
  have cm (s : Finset (Fin n)) (x : State c) :
      Stable (fun e => marg (joint (perturb p e)) s x) :=
    Stable.sum (u := fun e => joint (perturb p e)) fun v =>
      Stable.prod (u := fun e i => perturb p e i v (v i)) fun i => cp i v
  have cc (i : Fin n) (s : Finset (Fin n)) (x : State c) (hs : s ⊆ univ.image r) :
      Stable (fun e => cond (joint (perturb p e)) {i} s x) :=
    (cm _ x).div (cm s x) (by rw [h0]; exact pos s hs x)
  have cf : Stable (fun e => (F.map r).eval (joint (perturb p e)) z) := by
    simp only [F,Formula.map,Formula.eval_sum,Formula.eval_mul,Formula.eval_prob]
    apply Stable.sum
    intro v
    apply Stable.mul (cc _ _ _ (image_mono r (subset_univ _)))
    apply Stable.mul (cc _ _ _ (image_mono r (subset_univ _)))
    apply Stable.sum
    intro w
    exact (cc _ _ _ (image_mono r (subset_univ _))).mul (cc _ _ _ (image_mono r (subset_univ _)))
  have ct : Stable (fun e => target (perturb p e) (r 0) (r 1) z) := by
    unfold target marg trim
    apply Stable.sum
    intro v
    apply Stable.prod
    intro i
    by_cases h : i = r 0
    · simp only [h, ite_true]; exact .const _
    · simp only [ite_eq_right h]; exact cp i v
  suffices ∀ e, 0 < e → e < 1 →
      (F.map r).eval (joint (perturb p e)) z = target (perturb p e) (r 0) (r 1) z by
    simpa only [h0] using cf.same ct this
  intro e he h1
  let M : RatModel G (fun i => Fin (c i)) :=
    { cpt := perturb p e
      local_ := fun i x y h => by funext v; simp only [perturb,hp.loc i x y h]
      pos := fun i x v => add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr h1.le) (hp.nn i x v))
        (mul_pos he (div_pos one_pos (hpc i)))
      norm := fun i x => by
        simp only [perturb, sum_add_distrib, ← mul_sum, hp.norm, sum_const,
          card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [one_div, mul_inv_cancel₀ (hpc i).ne']
        ring }
  have eq : (F.map r).eval M.joint z = marg (M.doJoint {r 0} z) {r 1} z :=
    by_contra fun ne => Formula.not_valid_of_rat M _ _ _ _ ne (hv c)
  change (F.map r).eval M.joint z = _
  rw [eq]
  unfold target marg
  rw [sum_filter, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  simp only [RatModel.doJoint, mem_singleton, forall_eq, forall_mem_insert, trim_eq, M]
  by_cases ht : v (r 0) = z (r 0) <;> by_cases hy : v (r 1) = z (r 1) <;> simp [ht,hy]
end

/- Realize compatible binary kernels along directed paths and forks.
The tables at every vertex read only its immediate parents. -/
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n} {g : Gate}

/-- Role vertices are binary. Other vertices carry separate coordinates for all
    role bits and fork bits, even when several paths share a vertex. -/
structure Layout (r : R → Fin n) where
  size : Fin n → ℕ
  role : ∀ a, Bool ≃ Fin (size (r a))
  other : ∀ i, Free r i → (W × H) ≃ Fin (size i)

def layout (r : R → Fin n) : Layout r := by
  classical
  let c := fun i => if Free r i then Fintype.card (W × H) else Fintype.card Bool
  refine ⟨c, fun a => Fintype.equivFinOfCardEq ?_,fun i hi => Fintype.equivFinOfCardEq ?_⟩
  · simp [c, show ¬ Free r (r a) from fun h => h a rfl]
  · simp [c,hi]

variable {o : Fin 3 → Fin n}
def packet (G : Graph (Fin n)) (r : R → Fin n) (o : Fin 3 → Fin n)
    (x : W) (h : H) (i : Fin n) : W × H := by
  classical
  exact (fun a => if Path G r (r a) i then x a else false,
         fun j => if Free r (o j) ∧ (o j = i ∨ Path G r (o j) i) then h j else false)

theorem role_of {i : Fin n} (e : ¬Free r i) : ∃ a, i = r a := by
  by_contra ne
  exact e fun a h => ne ⟨a,h⟩

namespace Layout
variable (L : Layout r)
def put (G : Graph (Fin n)) (o : Fin 3 → Fin n) (x : W) (h : H) : State L.size := by
  classical
  intro i
  by_cases hi : Free r i
  · exact L.other i hi (packet G r o x h i)
  · obtain ⟨a,ha⟩ := Classical.indefiniteDescription _ (role_of hi)
    exact Fin.cast (congrArg L.size ha.symm) (L.role a (x a))

def read (z : State L.size) : W := fun a => (L.role a).symm (z (r a))

theorem put_role (hr : Function.Injective r) (G : Graph (Fin n)) (o : Fin 3 → Fin n)
    (x : W) (h : H) (a : R) : L.put G o x h (r a) = L.role a (x a) := by
  have hn : ¬Free r (r a) := fun h => h a rfl
  unfold put
  simp only [dite_eq_right hn]
  generalize Classical.indefiniteDescription _ (role_of hn) = u
  rcases u with ⟨b,hb⟩
  obtain rfl := hr hb
  rfl

theorem read_put (hr : Function.Injective r) (G : Graph (Fin n)) (o : Fin 3 → Fin n)
    (x : W) (h : H) : L.read (L.put G o x h) = x := by
  funext a
  simp [read, L.put_role hr]

theorem put_free {i : Fin n} (hi : Free r i) (G : Graph (Fin n)) (o : Fin 3 → Fin n)
    (x : W) (h : H) : L.put G o x h i = L.other i hi (packet G r o x h i) := by
  simp [put,hi]

def ideal (G : Graph (Fin n)) (o : Fin 3 → Fin n) (g : Gate)
    (i : Fin n) (x : W) (h : H) (v : Fin (L.size i)) : ℚ := by
  classical
  by_cases hi : Free r i
  · exact if v = L.put G o x h i then 1 else 0
  · obtain ⟨a,ha⟩ := Classical.indefiniteDescription _ (role_of hi)
    exact (wt (g a x h) ((L.role a).symm (Fin.cast (congrArg L.size ha) v)) : ℚ) / 4

theorem ideal_role (hr : Function.Injective r) (G : Graph (Fin n)) (o : Fin 3 → Fin n)
    (g : Gate) (a : R) (x : W) (h : H) (v : Fin (L.size (r a))) :
    L.ideal G o g (r a) x h v = (wt (g a x h) ((L.role a).symm v) : ℚ) / 4 := by
  have hn : ¬Free r (r a) := fun h => h a rfl
  unfold ideal
  simp only [dite_eq_right hn]
  generalize Classical.indefiniteDescription _ (role_of hn) = u
  rcases u with ⟨b,hb⟩
  obtain rfl := hr hb
  rfl

theorem ideal_free {i : Fin n} (hi : Free r i) (G : Graph (Fin n)) (o : Fin 3 → Fin n)
    (g : Gate) (x : W) (h : H) (v : Fin (L.size i)) :
    L.ideal G o g i x h v = if v = L.put G o x h i then 1 else 0 := by
  simp [ideal,hi]

theorem ideal_agree (hr : Function.Injective r) (hg : Reads G r o g) (i : Fin n)
    (x y : W) (h k : H) (par : ∀ j ∈ G i, L.put G o x h j = L.put G o y k j)
    (fresh : ∀ j, o j = i → h j = k j) :
    L.ideal G o g i x h = L.ideal G o g i y k := by
  have pkt (j : Fin n) (hj : Free r j) (e : j ∈ G i) :
      packet G r o x h j = packet G r o y k j := by
    have he := par j e
    rw [L.put_free hj,L.put_free hj] at he
    exact (L.other j hj).injective he
  have dx (a : R) (p : Path G r (r a) i) : x a = y a := by
    cases p with
    | edge e =>
      have he := par _ e
      rw [L.put_role hr,L.put_role hr] at he
      exact (L.role a).injective he
    | step q hj e =>
      simpa [packet,q] using congrArg (fun u : W × H => u.1 a) (pkt _ hj e)
  have dh (a : Fin 3) (p : Free r (o a) ∧ Path G r (o a) i) : h a = k a := by
    rcases p with ⟨hf,hp⟩
    cases hp with
    | edge e => simpa [packet,hf] using congrArg (fun u : W × H => u.2 a) (pkt _ hf e)
    | step q hj e =>
      simpa [packet,q,hf] using congrArg (fun u : W × H => u.2 a) (pkt _ hj e)
  funext v
  by_cases hi : Free r i
  · have ep : packet G r o x h i = packet G r o y k i := by
      apply Prod.ext
      · funext a
        by_cases p : Path G r (r a) i
        · simp [packet,p,dx a p]
        · simp [packet,p]
      · funext a
        by_cases p : o a = i
        · simp [packet,p,fresh a p]
        by_cases q : Path G r (o a) i
        · by_cases hf : Free r (o a)
          · simp [packet,q,hf,dh a ⟨hf,q⟩]
          · simp [packet,hf]
        · simp [packet,p,q]
    simp only [L.ideal_free hi,L.put_free hi,ep]
  · obtain ⟨a,rfl⟩ := role_of hi
    rw [L.ideal_role hr,L.ideal_role hr,hg a x y h k dx dh]

def fits (G : Graph (Fin n)) (o : Fin 3 → Fin n) (i : Fin n) (z : State L.size)
    (u : H) (p : W × H) :=
  (∀ j ∈ G i, L.put G o p.1 p.2 j = z j) ∧ (∀ j, o j = i → p.2 j = u j)

def pick (P : W × H → Prop) : W × H := by
  classical
  exact if e : ∃ w, P w then e.choose else (fun _ => false,fun _ => false)

def localK (G : Graph (Fin n)) (o : Fin 3 → Fin n) (g : Gate) (i : Fin n)
    (z : State L.size) (u : H) : Fin (L.size i) → ℚ :=
  let p := pick (L.fits G o i z u)
  L.ideal G o g i p.1 p.2

def modelK (G : Graph (Fin n)) (o : Fin 3 → Fin n) (g : Gate) : Table L.size :=
  fun i z v => ∑ u, L.localK G o g i z u v / 8

theorem regular (hr : Function.Injective r) (G : Graph (Fin n)) (o : Fin 3 → Fin n)
    (g : Gate) : Regular G (L.modelK G o g) := by
  have norm (i : Fin n) (x : W) (h : H) : ∑ v, L.ideal G o g i x h v = 1 := by
    by_cases hi : Free r i
    · simp [L.ideal_free hi]
    obtain ⟨a,rfl⟩ := role_of hi
    rw [← Equiv.sum_comp (L.role a)]
    simp only [Fintype.sum_bool, L.ideal_role hr, Equiv.symm_apply_apply]
    cases g a x h <;> norm_num [wt]
  constructor
  · intro i x y h
    have he : L.fits G o i x = L.fits G o i y := by
      funext u p
      unfold fits
      exact propext (and_congr (forall_congr' fun j => forall_congr' fun e => by rw [h j e]) Iff.rfl)
    funext v; simp only [modelK,localK,he]
  · intro i x v
    apply sum_nonneg
    intro u _
    apply div_nonneg _ (by decide)
    unfold localK
    by_cases hi : Free r i
    · simp only [L.ideal_free hi]
      split <;> decide
    obtain ⟨a,rfl⟩ := role_of hi
    rw [L.ideal_role hr]
    exact div_nonneg (Nat.cast_nonneg _) (by decide)
  · intro i x
    unfold modelK localK
    rw [sum_comm]
    simp only [← sum_div, norm, sum_const, card_univ, H, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool]
    norm_num

def source (o : Fin 3 → Fin n) (s : Fin n → H) : H := fun a => s (o a) a

theorem localK_eq (hr : Function.Injective r) (hg : Reads G r o g)
    (i : Fin n) (z : State L.size) (s : Fin n → H) (x : W)
    (he : ∀ j ∈ G i, L.put G o x (source o s) j = z j) :
    L.localK G o g i z (s i) = L.ideal G o g i x (source o s) := by
  have hf : L.fits G o i z (s i) (x,source o s) :=
    ⟨he, fun j hj => by simp [source,hj]⟩
  have hp : L.fits G o i z (s i) (pick (L.fits G o i z (s i))) := by
    have ex := Exists.intro (p := L.fits G o i z (s i)) _ hf
    unfold pick
    rw [dite_eq_left ex]
    exact ex.choose_spec
  exact L.ideal_agree hr hg i _ _ _ _ (fun j e => (hp.1 j e).trans (he j e).symm)
    (fun j e => (hp.2 j e).trans (hf.2 j e).symm)
end Layout
end

/- Compute the marginal at the roles, both with and without truncation. -/
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n} {g : Gate}

namespace Layout
variable (L : Layout r) {o : Fin 3 → Fin n}

/-- Swapping each selected bit with a fresh bit shows that the selected
    coordinates of independent seeds are themselves uniform. -/
def switchSeeds (o : Fin 3 → Fin n) (p : (Fin n → H) × H) : (Fin n → H) × H :=
  (fun i a => if o a = i then p.2 a else p.1 i a, source o p.1)

theorem average (o : Fin 3 → Fin n) (f : H → ℚ) :
    (∑ s : Fin n → H, f (source o s) / (8:ℚ)^n) = (∑ h, f h) / 8 := by
  have inv : Function.Involutive (switchSeeds o) := by
    intro p
    apply Prod.ext
    · funext i a
      by_cases h : o a = i <;> simp [switchSeeds,source,h]
    · funext a
      simp [switchSeeds,source]
  let e : ((Fin n → H) × H) ≃ ((Fin n → H) × H) := ⟨_,_,inv,inv⟩
  have hs := Fintype.sum_equiv e (fun p => f (source o p.1)) (fun p => f p.2) (fun _ => rfl)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hs
  simp only [sum_const,card_univ,nsmul_eq_mul,H,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat, ← mul_sum] at hs
  norm_num at hs
  rw [← sum_div, div_eq_div_iff (by exact pow_ne_zero _ (by decide)) (by decide),
      mul_comm, mul_comm _ ((8:ℚ)^n)]
  exact hs

def slice (f : State L.size → ℚ) (x : W) :=
  ∑ z ∈ univ.filter (fun z : State L.size => L.read z = x), f z

def masked {c : Fin n → ℕ} (t : Fin n) (cut : Bool) (p : Table c)
    (z : State c) : ℚ := ∏ i, if cut = true ∧ i = t then 1 else p i z (z i)

def seeded (G : Graph (Fin n)) (o : Fin 3 → Fin n) (g : Gate) (cut : Bool)
    (s : Fin n → H) (z : State L.size) : ℚ :=
  ∏ i, if cut = true ∧ i = r 0 then 1 else L.localK G o g i z (s i) (z i)

def reduced (g : Gate) (cut : Bool) (x : W) (h : H) : ℚ :=
  ∏ a, if cut = true ∧ a = 0 then 1 else (wt (g a x h) (x a) : ℚ) / 4

theorem masked_seed (G : Graph (Fin n)) (o : Fin 3 → Fin n) (g : Gate) (cut : Bool)
    (z : State L.size) :
    masked (r 0) cut (L.modelK G o g) z =
      ∑ s, L.seeded G o g cut s z / (8:ℚ)^n := by
  let k := fun i u => (if cut = true ∧ i = r 0 then 1 else L.localK G o g i z u (z i)) / 8
  trans ∏ i, ∑ u, k i u
  · refine prod_congr rfl fun i _ => ?_
    by_cases p : cut = true ∧ i = r 0
    · norm_num [k,p,H,Fintype.card_fun]
    · simp only [k,ite_eq_right p,modelK]
  rw [Fintype.prod_sum]
  simp only [k,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,seeded]

theorem seeded_support (hr : Function.Injective r) (hg : Reads G r o g) (ha : Acyclic G)
    (cut : Bool) (s : Fin n → H) (x : W) (z : State L.size) (hx : L.read z = x)
    (hz : L.seeded G o g cut s z ≠ 0) : L.put G o x (source o s) = z := by
  obtain ⟨ρ,lt⟩ := ha
  funext i
  induction i using (measure ρ).wf.induction with
  | h i ih =>
    by_cases hi : Free r i
    · have hl := L.localK_eq hr hg i z s x (fun j hj => ih j (lt i j hj))
      by_contra hne
      exact hz (prod_eq_zero (mem_univ i) (by
        simp only [hl,L.ideal_free hi,hi 0, and_false,ite_false,ite_eq_right (Ne.symm hne)]))
    · obtain ⟨a,rfl⟩ := role_of hi
      rw [L.put_role hr, ← hx]
      exact Equiv.apply_symm_apply _ _

theorem seeded_put (hr : Function.Injective r) (hg : Reads G r o g)
    (cut : Bool) (s : Fin n → H) (x : W) :
    L.seeded G o g cut s (L.put G o x (source o s)) = reduced g cut x (source o s) := by
  let z := L.put G o x (source o s)
  have he (i : Fin n) : L.localK G o g i z (s i) = L.ideal G o g i x (source o s) :=
    L.localK_eq hr hg i z s x (fun _ _ => rfl)
  unfold seeded
  rw [← prod_subset (subset_univ (univ.image r)) (by
    intro i _ h
    have hi : Free r i := fun a e => h (mem_image.mpr ⟨a,mem_univ _,e.symm⟩)
    rw [he,L.ideal_free hi]
    simp), prod_image hr.injOn]
  refine prod_congr rfl fun a _ => ?_
  rw [he]
  simp only [L.ideal_role hr,L.put_role hr,Equiv.symm_apply_apply,hr.eq_iff]

theorem marginal (hr : Function.Injective r) (hg : Reads G r o g) (ha : Acyclic G)
    (cut : Bool) (x : W) :
    L.slice (masked (r 0) cut (L.modelK G o g)) x = (∑ h, reduced g cut x h) / 8 := by
  unfold slice
  simp only [L.masked_seed]
  rw [sum_comm, ← average o (reduced g cut x)]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_div, sum_eq_single (L.put G o x (source o s))]
  · rw [L.seeded_put hr hg]
  · intro z h hz
    by_contra hn
    exact hz (L.seeded_support hr hg ha cut s x z (mem_filter.mp h).2 hn).symm
  · simp [L.read_put hr]
end Layout
end

/- Transport the expression through the role encoding, then evaluate it by counts. -/
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n} {g : Gate}

namespace Layout
variable (L : Layout r)

theorem marg_read (p : State L.size → ℚ) (s : Finset R) (z : State L.size) :
    marg p (s.image r) z = marg (V := fun _ => Bool) (L.slice p) s (L.read z) := by
  have h (v : State L.size) :
      (∀ i ∈ s.image r, v i = z i) ↔ (∀ a ∈ s, L.read v a = L.read z a) := by
    simp [read]
  unfold marg
  rw [sum_filter, sum_filter, ← sum_fiberwise _ L.read]
  refine sum_congr rfl fun x _ => ?_
  unfold slice
  by_cases hx : ∀ i ∈ s, x i = L.read z i
  · rw [ite_eq_left hx]
    refine sum_congr rfl fun v hv => ?_
    exact ite_eq_left ((h v).mpr (by rw [(mem_filter.mp hv).2]; exact hx))
  rw [ite_eq_right hx]
  apply sum_eq_zero
  intro v hv
  have he := (mem_filter.mp hv).2
  exact ite_eq_right (fun y => hx (by rw [← he]; exact (h v).mp y))

def replace (z : State L.size) (s : Finset R) (x : W) : State L.size := by
  intro i
  by_cases hi : i ∈ s.image r
  · obtain ⟨a,ha⟩ := Classical.indefiniteDescription _ (mem_image.mp hi)
    exact Fin.cast (congrArg L.size ha.2) (L.role a (x a))
  · exact z i

theorem replace_in (hr : Function.Injective r) (z : State L.size) (s : Finset R)
    (x : W) (a : R) (ha : a ∈ s) : L.replace z s x (r a) = L.role a (x a) := by
  have h := mem_image_of_mem r ha
  unfold replace
  simp only [dite_eq_left h]
  generalize Classical.indefiniteDescription _ (mem_image.mp h) = u
  rcases u with ⟨b,_,hb⟩
  obtain rfl := hr hb
  rfl

theorem eval_read (hr : Function.Injective r) (p : State L.size → ℚ) (A : Formula R)
    (z : State L.size) :
    (A.map r).eval p z = A.eval (V := fun _ => Bool) (L.slice p) (L.read z) := by
  induction A generalizing z with
  | prob a s =>
    simp only [Formula.map,Formula.eval_prob, cond, ← image_singleton, ← image_union,L.marg_read]
  | mul a b ha hb => simp only [Formula.map,Formula.eval_mul,ha,hb]
  | div a b ha hb => simp only [Formula.map,Formula.eval_div,ha,hb]
  | sum s a ih =>
    simp only [Formula.map,Formula.eval_sum]
    refine sum_bij (fun v _ => L.read v) ?_ ?_ ?_ (fun v _ => ih v)
    · intro v hv
      simp only [mem_filter,mem_univ,true_and] at hv ⊢
      intro j hj
      simp only [read, hv _ (show r j ∉ s.image r by simpa [hr.eq_iff] using hj)]
    · intro v hv w hw he
      simp only [mem_filter,mem_univ,true_and] at hv hw
      funext i
      by_cases hi : i ∈ s.image r
      · obtain ⟨j,_,rfl⟩ := mem_image.mp hi
        exact (L.role j).symm.injective (congrFun he j)
      · rw [hv _ hi,hw _ hi]
    · intro x hx
      simp only [mem_filter,mem_univ,true_and] at hx
      refine ⟨L.replace z s x,?_,?_⟩
      · simp only [mem_filter,mem_univ,true_and]
        intro i hi
        simp [replace,hi]
      · funext j
        by_cases hj : j ∈ s
        · simp [read,L.replace_in hr _ _ _ j hj]
        · have ne : r j ∉ s.image r := by simpa [hr.eq_iff] using hj
          rw [hx _ hj]
          simp [read,replace,ne]
end Layout

theorem sumW {α : Type} [AddCommMonoid α] (f : W → α) :
    (∑ x, f x) = ∑ t, ∑ a, ∑ b, ∑ y, f (bits t y a b) := by
  let e : (Bool × Bool × Bool × Bool) ≃ W :=
    ⟨fun p => bits p.1 p.2.2.2 p.2.1 p.2.2.1, fun x => (x 0,x 2,x 3,x 1),
      fun _ => rfl, fun x => by funext i; revert i; rw [Fin.forall_fin_succ];
                                 exact ⟨rfl,by simp only [Fin.forall_fin_succ]; exact ⟨rfl,rfl,rfl,Fin.forall_fin_zero.mpr trivial⟩⟩⟩
  rw [← e.sum_comp f]
  simp only [Fintype.sum_prod_type]
  rfl

theorem sumH (f : H → ℕ) : (∑ h, f h) = tally f := by
  let e : (Bool × Bool × Bool) ≃ H :=
    ⟨fun p => ![p.1,p.2.1,p.2.2], fun h => (h 0,h 1,h 2),
      fun _ => rfl, fun h => by
        funext i
        revert i
        simp only [Fin.forall_fin_succ]
        exact ⟨rfl,rfl,rfl,Fin.forall_fin_zero.mpr trivial⟩⟩
  rw [← e.sum_comp f]
  have hb (f : Bool → ℕ) : ∑ b, f b = both f := by rw [Fintype.sum_bool,add_comm]; rfl
  simp only [Fintype.sum_prod_type,hb]
  rfl

theorem bits0 (t y a b : Bool) : bits t y a b 0 = t := rfl
theorem bits1 (t y a b : Bool) : bits t y a b 1 = y := rfl
theorem bits2 (t y a b : Bool) : bits t y a b 2 = a := rfl
theorem bits3 (t y a b : Bool) : bits t y a b 3 = b := rfl
theorem hbq (f : Bool → ℚ) : ∑ b, f b = both f := by rw [Fintype.sum_bool,add_comm]; rfl

theorem small_marg (p : W → ℚ) (s : Finset R) (x : W) :
    marg (V := fun _ => Bool) p s x =
    ∑ t, ∑ a, ∑ b, ∑ y, if (∀ i ∈ s, bits t y a b i = x i) then p (bits t y a b) else 0 := by
  unfold marg
  rw [sum_filter,sumW]
  refine sum_congr rfl fun t _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun y _ => ?_
  congr 1

theorem mtab {p : W → ℚ}
    (hp : ∀ t y a b, p (bits t y a b) = (count g t y a b : ℚ)/2048) (x : W) :
    marg (V := fun _ => Bool) p {0,2,3} x =
      (tab g (x 0) (x 2) (x 3) : ℚ)/2048 := by
  rw [small_marg]
  simp only [forall_mem_insert,mem_singleton,forall_eq,bits0,bits2,bits3, ite_and,
    sum_ite_irrel, sum_const_zero,sum_ite_eq',mem_univ,ite_true]
  simp only [hp,hbq,tab,both,Nat.cast_add,add_div]

theorem mb {p : W → ℚ}
    (hp : ∀ t y a b, p (bits t y a b) = (count g t y a b : ℚ)/2048) (x : W) :
    marg (V := fun _ => Bool) p {3} x =
      ((both fun t => both fun a => tab g t a (x 3) : ℕ) : ℚ)/2048 := by
  rw [small_marg]
  simp only [mem_singleton, forall_eq, bits3, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true]
  simp only [hp,hbq,tab,both,Nat.cast_add,add_div]

theorem mall {p : W → ℚ}
    (hp : ∀ t y a b, p (bits t y a b) = (count g t y a b : ℚ)/2048) (x : W) :
    marg (V := fun _ => Bool) p ∅ x =
      ((both fun t => both fun a => both fun b => tab g t a b : ℕ) : ℚ)/2048 := by
  rw [small_marg]
  simp only [notMem_empty, false_implies, forall_const, ite_true]
  simp only [hp,hbq,tab,both,Nat.cast_add,add_div]

theorem ma {p : W → ℚ}
    (hp : ∀ t y a b, p (bits t y a b) = (count g t y a b : ℚ)/2048) (x : W) :
    marg (V := fun _ => Bool) p {2} x =
      ((both fun t => both fun b => tab g t (x 2) b : ℕ) : ℚ)/2048 := by
  rw [small_marg]
  simp only [mem_singleton, forall_eq, bits2, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true]
  simp only [hp,hbq,tab,both,Nat.cast_add,add_div]

theorem mta {p : W → ℚ}
    (hp : ∀ t y a b, p (bits t y a b) = (count g t y a b : ℚ)/2048) (x : W) :
    marg (V := fun _ => Bool) p {0,2} x =
      ((both fun b => tab g (x 0) (x 2) b : ℕ) : ℚ)/2048 := by
  rw [small_marg]
  simp only [forall_mem_insert, mem_singleton, forall_eq, bits0, bits2, ite_and, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true]
  simp only [hp,hbq,tab,both,Nat.cast_add,add_div]

theorem mtb {p : W → ℚ}
    (hp : ∀ t y a b, p (bits t y a b) = (count g t y a b : ℚ)/2048) (x : W) :
    marg (V := fun _ => Bool) p {0,3} x =
      ((both fun a => tab g (x 0) a (x 3) : ℕ) : ℚ)/2048 := by
  rw [small_marg]
  simp only [forall_mem_insert, mem_singleton, forall_eq, bits0, bits3, ite_and, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true]
  simp only [hp,hbq,tab,both,Nat.cast_add,add_div]

theorem mfull {p : W → ℚ}
    (hp : ∀ t y a b, p (bits t y a b) = (count g t y a b : ℚ)/2048) (x : W) :
    marg (V := fun _ => Bool) p {0,2,3,1} x =
      ((count g (x 0) (x 1) (x 2) (x 3) : ℕ) : ℚ)/2048 := by
  rw [small_marg]
  simp only [forall_mem_insert, mem_singleton, forall_eq, bits0, bits2, bits3, bits1, ite_and, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true]
  exact hp _ _ _ _

theorem rebound (p : W → ℚ) (A : Formula R) (s q : Finset R) (hs : ∀ i, i ∉ s ↔ i ∈ q)
    (x : W) : (Formula.sum s A).eval (V := fun _ => Bool) p x =
      marg (V := fun _ => Bool) (A.eval (V := fun _ => Bool) p) q x := by
  unfold marg
  rw [Formula.eval_sum]
  congr 1
  ext v; simp only [mem_filter,hs]

theorem outer (p : W → ℚ) (A : Formula R) (x : W) :
    (Formula.sum {2,3} A).eval (V := fun _ => Bool) p x =
      ∑ a, ∑ b, A.eval (V := fun _ => Bool) p (bits (x 0) (x 1) a b) := by
  rw [rebound p A _ {0,1} (by decide),small_marg]
  simp only [forall_mem_insert,mem_singleton,forall_eq,bits0,bits1,ite_and,
    sum_ite_irrel,sum_const_zero,sum_ite_eq',mem_univ,ite_true]

theorem inner (p : W → ℚ) (A : Formula R) (x : W) :
    (Formula.sum {0} A).eval (V := fun _ => Bool) p x =
      ∑ t, A.eval (V := fun _ => Bool) p (bits t (x 1) (x 2) (x 3)) := by
  rw [rebound p A _ {2,3,1} (by decide),small_marg]
  simp only [forall_mem_insert,mem_singleton,forall_eq,bits2,bits3,bits1,ite_and,
    sum_ite_irrel,sum_const_zero,sum_ite_eq',mem_univ,ite_true]

theorem formula_count {p : W → ℚ}
    (hp : ∀ t y a b, p (bits t y a b) = (count g t y a b : ℚ)/2048) :
    F.eval (V := fun _ => Bool) p (fun _ => true) = test g := by
  unfold F
  rw [outer]
  have ea : ({2} ∪ {0,3} : Finset R) = {0,2,3} := by decide
  have eb : ({3} ∪ ∅ : Finset R) = {3} := by decide
  have et : ({0} ∪ {2} : Finset R) = {0,2} := by decide
  have ey : ({1} ∪ {0,2,3} : Finset R) = {0,2,3,1} := by decide
  simp only [Formula.eval_mul,inner,Formula.eval_prob,cond,ea,eb,et,ey,
    mfull hp,mtab hp,mb hp,mall hp,mtb hp,mta hp,ma hp,bits0,bits1,bits2,bits3,
    div_div_div_cancel_right₀ (show (2048 : ℚ) ≠ 0 by decide),hbq,test]

namespace Layout
variable (L : Layout r) {o : Fin 3 → Fin n}

theorem obs_count (hr : Function.Injective r) (hg : Reads G r o g) (ha : Acyclic G)
    (t y a b : Bool) :
    L.slice (joint (L.modelK G o g)) (bits t y a b) = (count g t y a b : ℚ) / 2048 := by
  have h := L.marginal hr hg ha false (bits t y a b)
  rw [show masked (r 0) false (L.modelK G o g) = joint (L.modelK G o g) by funext u; simp [masked,joint]] at h
  rw [h,count,← sumH,Nat.cast_sum,sum_div,sum_div]
  refine sum_congr rfl fun u _ => ?_
  simp only [reduced,Fin.prod_univ_four, Bool.false_eq_true, false_and,ite_false,
    bits0,bits1,bits2,bits3,Nat.cast_mul]
  ring

theorem do_count (hr : Function.Injective r) (hg : Reads G r o g) (ha : Acyclic G)
    (z : State L.size) (hz : L.read z = fun _ => true) :
    target (L.modelK G o g) (r 0) (r 1) z = (effectN g : ℚ) / 512 := by
  have h (a b : Bool) : L.slice (trim (L.modelK G o g) (r 0)) (bits true true a b) =
      ((tally fun u => wt (g 1 (bits true true a b) u) true *
        wt (g 2 (bits true true a b) u) a * wt (g 3 (bits true true a b) u) b : ℕ) : ℚ)/512 := by
    have h := L.marginal hr hg ha true (bits true true a b)
    rw [show masked (r 0) true (L.modelK G o g) = trim (L.modelK G o g) (r 0) by funext u; simp [masked,trim]] at h
    rw [h,← sumH,Nat.cast_sum,sum_div,sum_div]
    refine sum_congr rfl fun u _ => ?_
    norm_num [reduced,Fin.prod_univ_four,bits0,bits1,bits2,bits3]
    ring
  have e : ({r 0,r 1} : Finset (Fin n)) = image r {0,1} := by simp
  rw [target,e,L.marg_read, hz,small_marg]
  simp only [forall_mem_insert,mem_singleton,forall_eq,bits0,bits1,ite_and,
    sum_ite_irrel,sum_const_zero,sum_ite_eq',mem_univ,ite_true,h,hbq,effectN,both,Nat.cast_add,add_div]

theorem full_support (hr : Function.Injective r) (hg : Reads G r o g) (ha : Acyclic G)
    (z : State L.size) :
    0 < marg (joint (L.modelK G o g)) (univ.image r) z := by
  rw [L.marg_read]
  have he : marg (V := fun _ => Bool) (L.slice (joint (L.modelK G o g))) univ (L.read z) =
      L.slice (joint (L.modelK G o g)) (L.read z) := by
    unfold marg
    rw [sum_eq_single (L.read z)]
    · intro x hx ne
      simp only [mem_filter,mem_univ,true_and] at hx
      exact (ne (funext (fun i => hx i trivial))).elim
    · simp
  rw [he]
  have h := L.marginal hr hg ha false (L.read z)
  rw [show masked (r 0) false (L.modelK G o g) = joint (L.modelK G o g) by funext u; simp [masked,joint]] at h
  rw [h]
  apply div_pos _ (by decide)
  refine sum_pos (fun u _ => prod_pos (fun i _ => ?_)) univ_nonempty
  simp only [Bool.false_eq_true, false_and,ite_false]
  apply div_pos _ (by decide)
  have hw (a b : Bool) : (0:ℚ) < wt a b := by cases a <;> cases b <;> decide
  exact hw _ _
end Layout

theorem exclude (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) {o : Fin 3 → Fin n}
    (hg : Reads G r o g) (hf : fails g) : False := by
  let L := layout r
  let z := L.put G o (fun _ => true) (fun _ => false)
  have hz : L.read z = fun _ => true := L.read_put hr _ _ _ _
  have h := (L.regular hr G o g).at_zero hv (L.full_support hr hg ha) z
  rw [L.eval_read hr, hz, formula_count (L.obs_count hr hg ha), L.do_count hr hg ha z hz] at h
  exact hf h
end

/- Lift family colorings to the ancestral moral graph on all vertices. -/
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n} {g : Gate}

/-- A separation certificate colors the families of active roles with
    one of two colors. Color zero omits families outside the ancestral set. -/
abbrev Color := R → Fin 3

def Tag (G : Graph (Fin n)) (r : R → Fin n) (c : Color) (i : Fin n) (u : Fin 3) :=
  ∃ a, c a ≠ 0 ∧ c a = u ∧ (i = r a ∨ (Free r i ∧ Path G r i (r a)))

theorem Path.prepend {i j k : Fin n} (p : Path G r j k) (hj : Free r j)
    (e : i ∈ G j) : Path G r i k := by
  induction p with
  | edge f => exact .step (.edge e) hj f
  | step _ hu f ih => exact .step ih hu f

structure Cut (G : Graph (Fin n)) (r : R → Fin n) (c : Color) (z : Finset (Fin n)) : Prop where
  mark : ∀ i ∈ z, ∃ a, i = r a ∧ c a ≠ 0
  dir : ∀ a b, D G r a b → c b ≠ 0 → r a ∉ z → c a = c b
  fork : ∀ a b, Fork G r a b → c a ≠ 0 → c b ≠ 0 → c a = c b

namespace Cut
variable {c : Color} {z : Finset (Fin n)}
theorem unique (p : Cut G r c z) (hr : Function.Injective r)
    {i : Fin n} {u v : Fin 3} (h : Tag G r c i u) (k : Tag G r c i v) : u = v := by
  obtain ⟨a,ha,rfl,ea⟩ := h
  obtain ⟨b,hb,rfl,eb⟩ := k
  rcases ea with e|⟨f,q⟩ <;> rcases eb with d|⟨g,s⟩
  · exact congrArg c (hr (e.symm.trans d))
  · exact (g a e).elim
  · exact (f b d).elim
  · exact p.fork a b ⟨i,f,q,s⟩ ha hb

theorem marked (p : Cut G r c z) {i : Fin n} (h : i ∈ z) : ∃ u, Tag G r c i u := by
  obtain ⟨a,e,hc⟩ := p.mark i h
  exact ⟨_,a,hc,rfl,.inl e⟩

theorem parent (p : Cut G r c z) {i j : Fin n} {u : Fin 3} (h : Tag G r c i u)
    (e : j ∈ G i) (hj : j ∉ z) : Tag G r c j u := by
  obtain ⟨a,ha,rfl,ea⟩ := h
  have q : Path G r j (r a) := by
    rcases ea with rfl|⟨hf,hp⟩
    · exact .edge e
    · exact hp.prepend hf e
  by_cases hf : Free r j
  · exact ⟨a,ha,rfl,.inr ⟨hf,q⟩⟩
  obtain ⟨b,rfl⟩ := role_of hf
  have eq := p.dir b a q ha hj
  exact ⟨b,eq ▸ ha,eq,.inl rfl⟩

theorem ancestral (p : Cut G r c z) {s : Finset (Fin n)}
    (h : ∀ i ∈ s, ∃ u, Tag G r c i u) : ∀ i ∈ ancestors G s, ∃ u, Tag G r c i u := by
  unfold ancestors
  generalize Fintype.card (Fin n) = m
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    intro i hi
    simp only [addParents,mem_union,mem_filter,mem_univ,true_and] at hi
    rcases hi with hi|⟨j,hj,e⟩
    · exact ih i hi
    by_cases hz : i ∈ z
    · exact p.marked hz
    obtain ⟨u,hu⟩ := ih j hj
    exact ⟨u,p.parent hu e hz⟩

theorem transfer (p : Cut G r c z) (hr : Function.Injective r)
    {s : Finset (Fin n)} (h : ∀ i ∈ s, ∃ u, Tag G r c i u)
    {i j : Fin n} {u : Fin 3} (hi : i ∉ z) (hj : j ∉ z)
    (e : moralAdj G s i j) (ht : Tag G r c i u) : Tag G r c j u := by
  obtain ⟨_,js,f|f|⟨k,ks,fi,fj⟩⟩ := e
  · exact p.parent ht f hj
  · obtain ⟨v,hv⟩ := h j js
    rw [p.unique hr ht (p.parent hv f hi)]
    exact hv
  · obtain ⟨v,hv⟩ := h k ks
    rw [p.unique hr ht (p.parent hv fi hi)]
    exact p.parent hv fj hj

theorem sepDir (p : Cut G r c z) (hr : Function.Injective r) (a b : R)
    (ha : c a ≠ 0) (hb : c b ≠ 0) (hne : c a ≠ c b) :
    DSepDir G {r a} {r b} z := by
  have ta : Tag G r c (r a) (c a) := ⟨a,ha,rfl,.inl rfl⟩
  have tb : Tag G r c (r b) (c b) := ⟨b,hb,rfl,.inl rfl⟩
  let s := ancestors G ({r a} ∪ {r b} ∪ z)
  have hs : ∀ i ∈ s, ∃ u, Tag G r c i u := by
    apply p.ancestral
    intro i hi
    simp only [mem_union,mem_singleton] at hi
    rcases hi with (rfl|rfl)|hi
    · exact ⟨_,ta⟩
    · exact ⟨_,tb⟩
    · exact p.marked hi
  have step (m : ℕ) : ∀ i ∈ (addNeighbours G s z)^[m] ({r a} \ z),
      i ∉ z ∧ Tag G r c i (c a) := by
    induction m with
    | zero =>
      intro i hi
      obtain ⟨e,hz⟩ := mem_sdiff.mp hi
      rw [mem_singleton] at e
      exact ⟨hz,e.symm ▸ ta⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      intro i hi
      simp only [addNeighbours,mem_union,mem_filter,mem_univ,true_and] at hi
      rcases hi with hi|⟨hz,j,hj,e⟩
      · exact ih i hi
      have h := ih j hj
      exact ⟨hz,p.transfer hr hs h.1 hz e h.2⟩
  apply disjoint_left.mpr
  intro i hi hj
  obtain rfl := mem_singleton.mp (mem_sdiff.mp hj).1
  exact hne (p.unique hr (step _ _ hi).2 tb)
end Cut

theorem role_mem {a : R} {s : List R} (r : R → Fin n) (h : a ∈ s) :
    r a ∈ roleSet r s := List.mem_toFinset.mpr (List.mem_map_of_mem h)

theorem Path.original {m : Mut 4} {i j : Fin n} (p : Path (m.graph G r) r i j) :
    Path G r i j ∧ i ∉ roleSet r m.under ∧ j ∉ roleSet r m.bar := by
  have one (a b : Fin n) (h : a ∈ m.graph G r b) :
      a ∈ G b ∧ a ∉ roleSet r m.under ∧ b ∉ roleSet r m.bar := by
    obtain ⟨ha,hb⟩ := mem_sdiff.mp h
    by_cases q : b ∈ roleSet r m.bar
    · simp [bar,q] at ha
    · exact ⟨by simpa [bar,q] using ha,hb,q⟩
  induction p with
  | edge e =>
    obtain ⟨u,v,w⟩ := one _ _ e
    exact ⟨.edge u,v,w⟩
  | step _ hj e ih =>
    obtain ⟨u,_,w⟩ := one _ _ e
    exact ⟨.step ih.1 hj u,ih.2.1,w⟩

/-- Each entry of a cut certificate is a directed path or a fork that
    would prevent the proposed coloring. -/
def Absent (G : Graph (Fin n)) (r : R → Fin n) (d f : List (R × R)) :=
  (∀ p ∈ d, ¬ D G r p.1 p.2) ∧ (∀ p ∈ f, ¬ Fork G r p.1 p.2)

def crossD (m : Mut 4) (s : List R) (c : Color) (d : List (R × R)) :=
  ∀ a b : R, b ∉ m.bar ∧ a ∉ m.under ∧ c b ≠ 0 ∧ a ∉ s ∧ c a ≠ c b → (a,b) ∈ d

def crossF (m : Mut 4) (c : Color) (f : List (R × R)) :=
  ∀ a b : R, a ∉ m.bar ∧ b ∉ m.bar ∧ c a ≠ 0 ∧ c b ≠ 0 ∧ c a ≠ c b →
    (a,b) ∈ f ∨ (b,a) ∈ f

instance (m : Mut 4) (s : List R) (c : Color) (d : List (R × R)) :
    Decidable (crossD m s c d) := by unfold crossD; infer_instance

instance (m : Mut 4) (c : Color) (f : List (R × R)) :
    Decidable (crossF m c f) := by unfold crossF; infer_instance

theorem certify (hr : Function.Injective r) (m : Mut 4) (x y : R) (s : List R)
    (c : Color) (d f : List (R × R)) (no : Absent G r d f)
    (hc : c x ≠ 0 ∧ c y ≠ 0 ∧ c x ≠ c y ∧ (∀ a ∈ s, c a ≠ 0) ∧
      crossD m s c d ∧ crossF m c f) :
    Crit.Holds G r (.dsep m [x] [y] s) := by
  obtain ⟨hx,hy,hne,hs,hd,hf⟩ := hc
  have cut : Cut (m.graph G r) r c (roleSet r s) := by
    constructor
    · intro i hi
      obtain ⟨a,ha,e⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
      exact ⟨a,e.symm,hs _ ha⟩
    · intro a b h hb ha
      obtain ⟨e,hu,hb'⟩ := Path.original h
      by_contra ne
      exact no.1 _ (hd a b ⟨fun t => hb' (role_mem r t), fun t => hu (role_mem r t),
        hb,fun t => ha (role_mem r t),ne⟩) e
    · rintro a b ⟨i,hi,p,q⟩ ha hb
      obtain ⟨e,_,u⟩ := p.original
      obtain ⟨k,_,v⟩ := q.original
      by_contra ne
      rcases hf a b ⟨fun t => u (role_mem r t),fun t => v (role_mem r t),ha,hb,ne⟩ with h|h
      · exact no.2 _ h ⟨i,hi,e,k⟩
      · exact no.2 _ h ⟨i,hi,k,e⟩
  simp only [Crit.Holds,roleSet_cons,roleSet_nil,insert_empty_eq]
  exact ⟨cut.sepDir hr x y hx hy hne,cut.sepDir hr y x hy hx hne.symm⟩
end

/- Obstructions to validity. Each kernel uses only the paths and forks in its
hypotheses. The strict discrepancies are reduced in the kernel over the rationals. -/
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n} {g : Gate}

theorem four {P : R → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ j, P j := by
  simp only [Fin.forall_fin_succ]
  exact ⟨h0,h1,h2,h3,Fin.forall_fin_zero.mpr trivial⟩

def gate0 : Gate := ![fun _ _ => true, fun x _ => x 0, fun _ _ => true, fun _ _ => true]
theorem gap0 : fails gate0 := by unfold fails; decide +kernel
theorem bad0 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he0 : D G r 0 1) : False := by
  refine exclude ha hr hv (o := ![r 0, r 0, r 0]) ?_ gap0
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intro x y h k dx dh
    change (x 0) = (y 0)
    rw [dx 0 he0]
  · intros; rfl
  · intros; rfl

def gate1 : Gate := ![fun x _ => x 1, fun _ _ => true, fun x _ => x 0, fun _ _ => true]
theorem gap1 : fails gate1 := by unfold fails; decide +kernel
theorem bad1 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he1 : D G r 0 2) (he3 : D G r 1 0) : False := by
  refine exclude ha hr hv (o := ![r 0, r 0, r 0]) ?_ gap1
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (x 1) = (y 1)
    rw [dx 1 he3]
  · intros; rfl
  · intro x y h k dx dh
    change (x 0) = (y 0)
    rw [dx 0 he1]
  · intros; rfl

def gate2 : Gate := ![fun _ _ => true, fun _ _ => true, fun x _ => x 0 && x 1, fun _ _ => true]
theorem gap2 : fails gate2 := by unfold fails; decide +kernel
theorem bad2 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he1 : D G r 0 2) (he4 : D G r 1 2) : False := by
  refine exclude ha hr hv (o := ![r 0, r 0, r 0]) ?_ gap2
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intros; rfl
  · intro x y h k dx dh
    change (x 0 && x 1) = (y 0 && y 1)
    rw [dx 0 he1, dx 1 he4]
  · intros; rfl

def gate3 : Gate := ![fun _ h => h 0, fun _ h => h 0, fun x _ => x 0, fun _ _ => true]
theorem gap3 : fails gate3 := by unfold fails; decide +kernel
theorem bad3 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he1 : D G r 0 2) (he12 : Fork G r 0 1) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he12
  refine exclude ha hr hv (o := ![i0, r 0, r 0]) ?_ gap3
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,q0⟩]
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,w0⟩]
  · intro x y h k dx dh
    change (x 0) = (y 0)
    rw [dx 0 he1]
  · intros; rfl

def gate4 : Gate := ![fun _ _ => true, fun _ h => h 0, fun x h => x 0 && h 0, fun _ _ => true]
theorem gap4 : fails gate4 := by unfold fails; decide +kernel
theorem bad4 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he1 : D G r 0 2) (he15 : Fork G r 1 2) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he15
  refine exclude ha hr hv (o := ![i0, r 0, r 0]) ?_ gap4
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,q0⟩]
  · intro x y h k dx dh
    change (x 0 && h 0) = (y 0 && k 0)
    rw [dx 0 he1, dh 0 ⟨f0,w0⟩]
  · intros; rfl

def gate5 : Gate := ![fun _ _ => true, fun _ _ => true, fun _ _ => true, fun x _ => x 0 && x 1]
theorem gap5 : fails gate5 := by unfold fails; decide +kernel
theorem bad5 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he2 : D G r 0 3) (he5 : D G r 1 3) : False := by
  refine exclude ha hr hv (o := ![r 0, r 0, r 0]) ?_ gap5
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intros; rfl
  · intros; rfl
  · intro x y h k dx dh
    change (x 0 && x 1) = (y 0 && y 1)
    rw [dx 0 he2, dx 1 he5]

def gate6 : Gate := ![fun _ _ => true, fun x _ => x 3, fun _ _ => true, fun x _ => x 0]
theorem gap6 : fails gate6 := by unfold fails; decide +kernel
theorem bad6 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he2 : D G r 0 3) (he10 : D G r 3 1) : False := by
  refine exclude ha hr hv (o := ![r 0, r 0, r 0]) ?_ gap6
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intro x y h k dx dh
    change (x 3) = (y 3)
    rw [dx 3 he10]
  · intros; rfl
  · intro x y h k dx dh
    change (x 0) = (y 0)
    rw [dx 0 he2]

def gate7 : Gate := ![fun _ _ => true, fun _ h => h 0, fun _ _ => true, fun x h => x 0 && h 0]
theorem gap7 : fails gate7 := by unfold fails; decide +kernel
theorem bad7 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he2 : D G r 0 3) (he16 : Fork G r 1 3) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he16
  refine exclude ha hr hv (o := ![i0, r 0, r 0]) ?_ gap7
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,q0⟩]
  · intros; rfl
  · intro x y h k dx dh
    change (x 0 && h 0) = (y 0 && k 0)
    rw [dx 0 he2, dh 0 ⟨f0,w0⟩]

def gate8 : Gate := ![fun x _ => x 1, fun _ _ => true, fun x _ => x 1, fun _ _ => true]
theorem gap8 : fails gate8 := by unfold fails; decide +kernel
theorem bad8 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he3 : D G r 1 0) (he4 : D G r 1 2) : False := by
  refine exclude ha hr hv (o := ![r 0, r 0, r 0]) ?_ gap8
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (x 1) = (y 1)
    rw [dx 1 he3]
  · intros; rfl
  · intro x y h k dx dh
    change (x 1) = (y 1)
    rw [dx 1 he4]
  · intros; rfl

def gate9 : Gate := ![fun x _ => x 1, fun _ _ => true, fun _ _ => true, fun x _ => x 1]
theorem gap9 : fails gate9 := by unfold fails; decide +kernel
theorem bad9 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he3 : D G r 1 0) (he5 : D G r 1 3) : False := by
  refine exclude ha hr hv (o := ![r 0, r 0, r 0]) ?_ gap9
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (x 1) = (y 1)
    rw [dx 1 he3]
  · intros; rfl
  · intros; rfl
  · intro x y h k dx dh
    change (x 1) = (y 1)
    rw [dx 1 he5]

def gate10 : Gate := ![fun x _ => x 1, fun x _ => x 2, fun _ _ => true, fun _ _ => true]
theorem gap10 : fails gate10 := by unfold fails; decide +kernel
theorem bad10 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he3 : D G r 1 0) (he7 : D G r 2 1) : False := by
  refine exclude ha hr hv (o := ![r 0, r 0, r 0]) ?_ gap10
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (x 1) = (y 1)
    rw [dx 1 he3]
  · intro x y h k dx dh
    change (x 2) = (y 2)
    rw [dx 2 he7]
  · intros; rfl
  · intros; rfl

def gate11 : Gate := ![fun x _ => x 1 && x 3, fun _ _ => true, fun _ _ => true, fun _ _ => true]
theorem gap11 : fails gate11 := by unfold fails; decide +kernel
theorem bad11 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he3 : D G r 1 0) (he9 : D G r 3 0) : False := by
  refine exclude ha hr hv (o := ![r 0, r 0, r 0]) ?_ gap11
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (x 1 && x 3) = (y 1 && y 3)
    rw [dx 1 he3, dx 3 he9]
  · intros; rfl
  · intros; rfl
  · intros; rfl

def gate12 : Gate := ![fun x _ => x 1, fun x _ => x 3, fun _ _ => true, fun _ _ => true]
theorem gap12 : fails gate12 := by unfold fails; decide +kernel
theorem bad12 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he3 : D G r 1 0) (he10 : D G r 3 1) : False := by
  refine exclude ha hr hv (o := ![r 0, r 0, r 0]) ?_ gap12
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (x 1) = (y 1)
    rw [dx 1 he3]
  · intro x y h k dx dh
    change (x 3) = (y 3)
    rw [dx 3 he10]
  · intros; rfl
  · intros; rfl

def gate13 : Gate := ![fun x h => x 1 && h 0, fun _ _ => true, fun _ _ => true, fun _ h => h 0]
theorem gap13 : fails gate13 := by unfold fails; decide +kernel
theorem bad13 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he3 : D G r 1 0) (he14 : Fork G r 0 3) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he14
  refine exclude ha hr hv (o := ![i0, r 0, r 0]) ?_ gap13
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (x 1 && h 0) = (y 1 && k 0)
    rw [dx 1 he3, dh 0 ⟨f0,q0⟩]
  · intros; rfl
  · intros; rfl
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,w0⟩]

def gate14 : Gate := ![fun x _ => x 1, fun _ h => h 0, fun _ h => h 0, fun _ _ => true]
theorem gap14 : fails gate14 := by unfold fails; decide +kernel
theorem bad14 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he3 : D G r 1 0) (he15 : Fork G r 1 2) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he15
  refine exclude ha hr hv (o := ![i0, r 0, r 0]) ?_ gap14
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (x 1) = (y 1)
    rw [dx 1 he3]
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,q0⟩]
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,w0⟩]
  · intros; rfl

def gate15 : Gate := ![fun x _ => x 1, fun _ h => h 0, fun _ _ => true, fun _ h => h 0]
theorem gap15 : fails gate15 := by unfold fails; decide +kernel
theorem bad15 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he3 : D G r 1 0) (he16 : Fork G r 1 3) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he16
  refine exclude ha hr hv (o := ![i0, r 0, r 0]) ?_ gap15
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (x 1) = (y 1)
    rw [dx 1 he3]
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,q0⟩]
  · intros; rfl
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,w0⟩]

def gate16 : Gate := ![fun x _ => x 2, fun _ _ => true, fun x _ => x 1, fun _ _ => true]
theorem gap16 : fails gate16 := by unfold fails; decide +kernel
theorem bad16 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he4 : D G r 1 2) (he6 : D G r 2 0) : False := by
  refine exclude ha hr hv (o := ![r 0, r 0, r 0]) ?_ gap16
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (x 2) = (y 2)
    rw [dx 2 he6]
  · intros; rfl
  · intro x y h k dx dh
    change (x 1) = (y 1)
    rw [dx 1 he4]
  · intros; rfl

def gate17 : Gate := ![fun _ h => h 0, fun _ h => h 0, fun x _ => x 1, fun _ _ => true]
theorem gap17 : fails gate17 := by unfold fails; decide +kernel
theorem bad17 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he4 : D G r 1 2) (he12 : Fork G r 0 1) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he12
  refine exclude ha hr hv (o := ![i0, r 0, r 0]) ?_ gap17
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,q0⟩]
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,w0⟩]
  · intro x y h k dx dh
    change (x 1) = (y 1)
    rw [dx 1 he4]
  · intros; rfl

def gate18 : Gate := ![fun _ h => h 0, fun _ _ => true, fun x h => x 1 && h 0, fun _ _ => true]
theorem gap18 : fails gate18 := by unfold fails; decide +kernel
theorem bad18 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he4 : D G r 1 2) (he13 : Fork G r 0 2) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he13
  refine exclude ha hr hv (o := ![i0, r 0, r 0]) ?_ gap18
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,q0⟩]
  · intros; rfl
  · intro x y h k dx dh
    change (x 1 && h 0) = (y 1 && k 0)
    rw [dx 1 he4, dh 0 ⟨f0,w0⟩]
  · intros; rfl

def gate19 : Gate := ![fun _ h => h 0, fun _ h => h 0, fun _ _ => true, fun x _ => x 1]
theorem gap19 : fails gate19 := by unfold fails; decide +kernel
theorem bad19 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he5 : D G r 1 3) (he12 : Fork G r 0 1) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he12
  refine exclude ha hr hv (o := ![i0, r 0, r 0]) ?_ gap19
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,q0⟩]
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,w0⟩]
  · intros; rfl
  · intro x y h k dx dh
    change (x 1) = (y 1)
    rw [dx 1 he5]

def gate20 : Gate := ![fun _ h => h 0, fun _ _ => true, fun _ _ => true, fun x h => x 1 && h 0]
theorem gap20 : fails gate20 := by unfold fails; decide +kernel
theorem bad20 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he5 : D G r 1 3) (he14 : Fork G r 0 3) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he14
  refine exclude ha hr hv (o := ![i0, r 0, r 0]) ?_ gap20
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,q0⟩]
  · intros; rfl
  · intros; rfl
  · intro x y h k dx dh
    change (x 1 && h 0) = (y 1 && k 0)
    rw [dx 1 he5, dh 0 ⟨f0,w0⟩]

def gate21 : Gate := ![fun x _ => x 2, fun x _ => x 2, fun _ _ => true, fun _ _ => true]
theorem gap21 : fails gate21 := by unfold fails; decide +kernel
theorem bad21 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he6 : D G r 2 0) (he7 : D G r 2 1) : False := by
  refine exclude ha hr hv (o := ![r 0, r 0, r 0]) ?_ gap21
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (x 2) = (y 2)
    rw [dx 2 he6]
  · intro x y h k dx dh
    change (x 2) = (y 2)
    rw [dx 2 he7]
  · intros; rfl
  · intros; rfl

def gate22 : Gate := ![fun x _ => x 2, fun _ h => h 0, fun _ h => h 0, fun _ _ => true]
theorem gap22 : fails gate22 := by unfold fails; decide +kernel
theorem bad22 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he6 : D G r 2 0) (he15 : Fork G r 1 2) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he15
  refine exclude ha hr hv (o := ![i0, r 0, r 0]) ?_ gap22
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (x 2) = (y 2)
    rw [dx 2 he6]
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,q0⟩]
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,w0⟩]
  · intros; rfl

def gate23 : Gate := ![fun _ h => h 0, fun x _ => x 2, fun _ h => h 0, fun _ _ => true]
theorem gap23 : fails gate23 := by unfold fails; decide +kernel
theorem bad23 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he7 : D G r 2 1) (he13 : Fork G r 0 2) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he13
  refine exclude ha hr hv (o := ![i0, r 0, r 0]) ?_ gap23
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,q0⟩]
  · intro x y h k dx dh
    change (x 2) = (y 2)
    rw [dx 2 he7]
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,w0⟩]
  · intros; rfl

def gate24 : Gate := ![fun x h => x 3 && h 0, fun _ h => h 0, fun _ _ => true, fun _ _ => true]
theorem gap24 : fails gate24 := by unfold fails; decide +kernel
theorem bad24 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he9 : D G r 3 0) (he12 : Fork G r 0 1) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he12
  refine exclude ha hr hv (o := ![i0, r 0, r 0]) ?_ gap24
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (x 3 && h 0) = (y 3 && k 0)
    rw [dx 3 he9, dh 0 ⟨f0,q0⟩]
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,w0⟩]
  · intros; rfl
  · intros; rfl

def gate25 : Gate := ![fun _ h => h 0 && h 1, fun _ h => h 0, fun _ _ => true, fun _ h => h 1]
theorem gap25 : fails gate25 := by unfold fails; decide +kernel
theorem bad25 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he12 : Fork G r 0 1) (he14 : Fork G r 0 3) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he12
  obtain ⟨i1,f1,q1,w1⟩ := he14
  refine exclude ha hr hv (o := ![i0, i1, r 0]) ?_ gap25
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (h 0 && h 1) = (k 0 && k 1)
    rw [dh 0 ⟨f0,q0⟩, dh 1 ⟨f1,q1⟩]
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,w0⟩]
  · intros; rfl
  · intro x y h k dx dh
    change (h 1) = (k 1)
    rw [dh 1 ⟨f1,w1⟩]

def gate26 : Gate := ![fun _ h => h 0, fun _ h => h 1, fun _ h => h 0 && h 1, fun _ _ => true]
theorem gap26 : fails gate26 := by unfold fails; decide +kernel
theorem bad26 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he13 : Fork G r 0 2) (he15 : Fork G r 1 2) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he13
  obtain ⟨i1,f1,q1,w1⟩ := he15
  refine exclude ha hr hv (o := ![i0, i1, r 0]) ?_ gap26
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,q0⟩]
  · intro x y h k dx dh
    change (h 1) = (k 1)
    rw [dh 1 ⟨f1,q1⟩]
  · intro x y h k dx dh
    change (h 0 && h 1) = (k 0 && k 1)
    rw [dh 0 ⟨f0,w0⟩, dh 1 ⟨f1,w1⟩]
  · intros; rfl

def gate27 : Gate := ![fun _ h => h 0, fun _ h => h 1, fun _ _ => true, fun _ h => h 0 && h 1]
theorem gap27 : fails gate27 := by unfold fails; decide +kernel
theorem bad27 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he14 : Fork G r 0 3) (he16 : Fork G r 1 3) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he14
  obtain ⟨i1,f1,q1,w1⟩ := he16
  refine exclude ha hr hv (o := ![i0, i1, r 0]) ?_ gap27
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,q0⟩]
  · intro x y h k dx dh
    change (h 1) = (k 1)
    rw [dh 1 ⟨f1,q1⟩]
  · intros; rfl
  · intro x y h k dx dh
    change (h 0 && h 1) = (k 0 && k 1)
    rw [dh 0 ⟨f0,w0⟩, dh 1 ⟨f1,w1⟩]

def gate28 : Gate := ![fun _ _ => true, fun x _ => x 2, fun x _ => x 0, fun x _ => x 1]
theorem gap28 : fails gate28 := by unfold fails; decide +kernel
theorem bad28 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he1 : D G r 0 2) (he5 : D G r 1 3) (he7 : D G r 2 1) : False := by
  refine exclude ha hr hv (o := ![r 0, r 0, r 0]) ?_ gap28
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intro x y h k dx dh
    change (x 2) = (y 2)
    rw [dx 2 he7]
  · intro x y h k dx dh
    change (x 0) = (y 0)
    rw [dx 0 he1]
  · intro x y h k dx dh
    change (x 1) = (y 1)
    rw [dx 1 he5]

def gate29 : Gate := ![fun _ _ => true, fun _ _ => true, fun x _ => x 0, fun x _ => x 1 && x 2]
theorem gap29 : fails gate29 := by unfold fails; decide +kernel
theorem bad29 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he1 : D G r 0 2) (he5 : D G r 1 3) (he8 : D G r 2 3) : False := by
  refine exclude ha hr hv (o := ![r 0, r 0, r 0]) ?_ gap29
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intros; rfl
  · intro x y h k dx dh
    change (x 0) = (y 0)
    rw [dx 0 he1]
  · intro x y h k dx dh
    change (x 1 && x 2) = (y 1 && y 2)
    rw [dx 1 he5, dx 2 he8]

def gate30 : Gate := ![fun _ _ => true, fun _ _ => true, fun x h => x 0 && h 0, fun x h => x 1 && h 0]
theorem gap30 : fails gate30 := by unfold fails; decide +kernel
theorem bad30 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he1 : D G r 0 2) (he5 : D G r 1 3) (he17 : Fork G r 2 3) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he17
  refine exclude ha hr hv (o := ![i0, r 0, r 0]) ?_ gap30
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intros; rfl
  · intro x y h k dx dh
    change (x 0 && h 0) = (y 0 && k 0)
    rw [dx 0 he1, dh 0 ⟨f0,q0⟩]
  · intro x y h k dx dh
    change (x 1 && h 0) = (y 1 && k 0)
    rw [dx 1 he5, dh 0 ⟨f0,w0⟩]

def gate31 : Gate := ![fun _ _ => true, fun x _ => x 2, fun x _ => x 0, fun x _ => x 2]
theorem gap31 : fails gate31 := by unfold fails; decide +kernel
theorem bad31 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he1 : D G r 0 2) (he7 : D G r 2 1) (he8 : D G r 2 3) : False := by
  refine exclude ha hr hv (o := ![r 0, r 0, r 0]) ?_ gap31
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intro x y h k dx dh
    change (x 2) = (y 2)
    rw [dx 2 he7]
  · intro x y h k dx dh
    change (x 0) = (y 0)
    rw [dx 0 he1]
  · intro x y h k dx dh
    change (x 2) = (y 2)
    rw [dx 2 he8]

def gate32 : Gate := ![fun _ _ => true, fun x _ => x 3, fun x _ => x 0, fun x _ => x 2]
theorem gap32 : fails gate32 := by unfold fails; decide +kernel
theorem bad32 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he1 : D G r 0 2) (he8 : D G r 2 3) (he10 : D G r 3 1) : False := by
  refine exclude ha hr hv (o := ![r 0, r 0, r 0]) ?_ gap32
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intro x y h k dx dh
    change (x 3) = (y 3)
    rw [dx 3 he10]
  · intro x y h k dx dh
    change (x 0) = (y 0)
    rw [dx 0 he1]
  · intro x y h k dx dh
    change (x 2) = (y 2)
    rw [dx 2 he8]

def gate33 : Gate := ![fun _ _ => true, fun _ h => h 0, fun x _ => x 0, fun x h => x 2 && h 0]
theorem gap33 : fails gate33 := by unfold fails; decide +kernel
theorem bad33 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he1 : D G r 0 2) (he8 : D G r 2 3) (he16 : Fork G r 1 3) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he16
  refine exclude ha hr hv (o := ![i0, r 0, r 0]) ?_ gap33
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,q0⟩]
  · intro x y h k dx dh
    change (x 0) = (y 0)
    rw [dx 0 he1]
  · intro x y h k dx dh
    change (x 2 && h 0) = (y 2 && k 0)
    rw [dx 2 he8, dh 0 ⟨f0,w0⟩]

def gate34 : Gate := ![fun _ _ => true, fun _ h => h 0, fun x h => x 0 && h 1, fun _ h => h 0 && h 1]
theorem gap34 : fails gate34 := by unfold fails; decide +kernel
theorem bad34 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he1 : D G r 0 2) (he16 : Fork G r 1 3) (he17 : Fork G r 2 3) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he16
  obtain ⟨i1,f1,q1,w1⟩ := he17
  refine exclude ha hr hv (o := ![i0, i1, r 0]) ?_ gap34
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,q0⟩]
  · intro x y h k dx dh
    change (x 0 && h 1) = (y 0 && k 1)
    rw [dx 0 he1, dh 1 ⟨f1,q1⟩]
  · intro x y h k dx dh
    change (h 0 && h 1) = (k 0 && k 1)
    rw [dh 0 ⟨f0,w0⟩, dh 1 ⟨f1,w1⟩]

def gate35 : Gate := ![fun _ _ => true, fun _ _ => true, fun x _ => x 1, fun x _ => x 0 && x 2]
theorem gap35 : fails gate35 := by unfold fails; decide +kernel
theorem bad35 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he2 : D G r 0 3) (he4 : D G r 1 2) (he8 : D G r 2 3) : False := by
  refine exclude ha hr hv (o := ![r 0, r 0, r 0]) ?_ gap35
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intros; rfl
  · intro x y h k dx dh
    change (x 1) = (y 1)
    rw [dx 1 he4]
  · intro x y h k dx dh
    change (x 0 && x 2) = (y 0 && y 2)
    rw [dx 0 he2, dx 2 he8]

def gate36 : Gate := ![fun _ _ => true, fun _ _ => true, fun x h => x 1 && h 0, fun x h => x 0 && h 0]
theorem gap36 : fails gate36 := by unfold fails; decide +kernel
theorem bad36 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he2 : D G r 0 3) (he4 : D G r 1 2) (he17 : Fork G r 2 3) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he17
  refine exclude ha hr hv (o := ![i0, r 0, r 0]) ?_ gap36
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intros; rfl
  · intro x y h k dx dh
    change (x 1 && h 0) = (y 1 && k 0)
    rw [dx 1 he4, dh 0 ⟨f0,q0⟩]
  · intro x y h k dx dh
    change (x 0 && h 0) = (y 0 && k 0)
    rw [dx 0 he2, dh 0 ⟨f0,w0⟩]

def gate37 : Gate := ![fun _ _ => true, fun x _ => x 2, fun _ _ => true, fun x _ => x 0 && x 2]
theorem gap37 : fails gate37 := by unfold fails; decide +kernel
theorem bad37 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he2 : D G r 0 3) (he7 : D G r 2 1) (he8 : D G r 2 3) : False := by
  refine exclude ha hr hv (o := ![r 0, r 0, r 0]) ?_ gap37
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intro x y h k dx dh
    change (x 2) = (y 2)
    rw [dx 2 he7]
  · intros; rfl
  · intro x y h k dx dh
    change (x 0 && x 2) = (y 0 && y 2)
    rw [dx 0 he2, dx 2 he8]

def gate38 : Gate := ![fun _ _ => true, fun x _ => x 2, fun x _ => x 3, fun x _ => x 0]
theorem gap38 : fails gate38 := by unfold fails; decide +kernel
theorem bad38 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he2 : D G r 0 3) (he7 : D G r 2 1) (he11 : D G r 3 2) : False := by
  refine exclude ha hr hv (o := ![r 0, r 0, r 0]) ?_ gap38
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intro x y h k dx dh
    change (x 2) = (y 2)
    rw [dx 2 he7]
  · intro x y h k dx dh
    change (x 3) = (y 3)
    rw [dx 3 he11]
  · intro x y h k dx dh
    change (x 0) = (y 0)
    rw [dx 0 he2]

def gate39 : Gate := ![fun _ _ => true, fun x _ => x 2, fun _ h => h 0, fun x h => x 0 && h 0]
theorem gap39 : fails gate39 := by unfold fails; decide +kernel
theorem bad39 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he2 : D G r 0 3) (he7 : D G r 2 1) (he17 : Fork G r 2 3) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he17
  refine exclude ha hr hv (o := ![i0, r 0, r 0]) ?_ gap39
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intro x y h k dx dh
    change (x 2) = (y 2)
    rw [dx 2 he7]
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,q0⟩]
  · intro x y h k dx dh
    change (x 0 && h 0) = (y 0 && k 0)
    rw [dx 0 he2, dh 0 ⟨f0,w0⟩]

def gate40 : Gate := ![fun _ _ => true, fun _ h => h 0, fun _ h => h 0, fun x _ => x 0 && x 2]
theorem gap40 : fails gate40 := by unfold fails; decide +kernel
theorem bad40 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he2 : D G r 0 3) (he8 : D G r 2 3) (he15 : Fork G r 1 2) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he15
  refine exclude ha hr hv (o := ![i0, r 0, r 0]) ?_ gap40
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,q0⟩]
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,w0⟩]
  · intro x y h k dx dh
    change (x 0 && x 2) = (y 0 && y 2)
    rw [dx 0 he2, dx 2 he8]

def gate41 : Gate := ![fun _ _ => true, fun _ h => h 0, fun _ h => h 0 && h 1, fun x h => x 0 && h 1]
theorem gap41 : fails gate41 := by unfold fails; decide +kernel
theorem bad41 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he2 : D G r 0 3) (he15 : Fork G r 1 2) (he17 : Fork G r 2 3) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he15
  obtain ⟨i1,f1,q1,w1⟩ := he17
  refine exclude ha hr hv (o := ![i0, i1, r 0]) ?_ gap41
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,q0⟩]
  · intro x y h k dx dh
    change (h 0 && h 1) = (k 0 && k 1)
    rw [dh 0 ⟨f0,w0⟩, dh 1 ⟨f1,q1⟩]
  · intro x y h k dx dh
    change (x 0 && h 1) = (y 0 && k 1)
    rw [dx 0 he2, dh 1 ⟨f1,w1⟩]

def gate42 : Gate := ![fun x h => x 1 && h 0, fun _ _ => true, fun x h => x 3 && h 0, fun _ _ => true]
theorem gap42 : fails gate42 := by unfold fails; decide +kernel
theorem bad42 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he3 : D G r 1 0) (he11 : D G r 3 2) (he13 : Fork G r 0 2) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he13
  refine exclude ha hr hv (o := ![i0, r 0, r 0]) ?_ gap42
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (x 1 && h 0) = (y 1 && k 0)
    rw [dx 1 he3, dh 0 ⟨f0,q0⟩]
  · intros; rfl
  · intro x y h k dx dh
    change (x 3 && h 0) = (y 3 && k 0)
    rw [dx 3 he11, dh 0 ⟨f0,w0⟩]
  · intros; rfl

def gate43 : Gate := ![fun x h => x 1 && h 0, fun _ _ => true, fun _ h => h 0 && h 1, fun _ h => h 1]
theorem gap43 : fails gate43 := by unfold fails; decide +kernel
theorem bad43 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he3 : D G r 1 0) (he13 : Fork G r 0 2) (he17 : Fork G r 2 3) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he13
  obtain ⟨i1,f1,q1,w1⟩ := he17
  refine exclude ha hr hv (o := ![i0, i1, r 0]) ?_ gap43
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (x 1 && h 0) = (y 1 && k 0)
    rw [dx 1 he3, dh 0 ⟨f0,q0⟩]
  · intros; rfl
  · intro x y h k dx dh
    change (h 0 && h 1) = (k 0 && k 1)
    rw [dh 0 ⟨f0,w0⟩, dh 1 ⟨f1,q1⟩]
  · intro x y h k dx dh
    change (h 1) = (k 1)
    rw [dh 1 ⟨f1,w1⟩]

def gate44 : Gate := ![fun _ h => h 0, fun _ _ => true, fun x _ => x 1, fun x h => x 2 && h 0]
theorem gap44 : fails gate44 := by unfold fails; decide +kernel
theorem bad44 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he4 : D G r 1 2) (he8 : D G r 2 3) (he14 : Fork G r 0 3) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he14
  refine exclude ha hr hv (o := ![i0, r 0, r 0]) ?_ gap44
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,q0⟩]
  · intros; rfl
  · intro x y h k dx dh
    change (x 1) = (y 1)
    rw [dx 1 he4]
  · intro x y h k dx dh
    change (x 2 && h 0) = (y 2 && k 0)
    rw [dx 2 he8, dh 0 ⟨f0,w0⟩]

def gate45 : Gate := ![fun _ h => h 0, fun _ _ => true, fun x h => x 1 && h 1, fun _ h => h 0 && h 1]
theorem gap45 : fails gate45 := by unfold fails; decide +kernel
theorem bad45 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he4 : D G r 1 2) (he14 : Fork G r 0 3) (he17 : Fork G r 2 3) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he14
  obtain ⟨i1,f1,q1,w1⟩ := he17
  refine exclude ha hr hv (o := ![i0, i1, r 0]) ?_ gap45
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,q0⟩]
  · intros; rfl
  · intro x y h k dx dh
    change (x 1 && h 1) = (y 1 && k 1)
    rw [dx 1 he4, dh 1 ⟨f1,q1⟩]
  · intro x y h k dx dh
    change (h 0 && h 1) = (k 0 && k 1)
    rw [dh 0 ⟨f0,w0⟩, dh 1 ⟨f1,w1⟩]

def gate46 : Gate := ![fun x _ => x 2, fun _ _ => true, fun _ _ => true, fun x _ => x 1 && x 2]
theorem gap46 : fails gate46 := by unfold fails; decide +kernel
theorem bad46 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he5 : D G r 1 3) (he6 : D G r 2 0) (he8 : D G r 2 3) : False := by
  refine exclude ha hr hv (o := ![r 0, r 0, r 0]) ?_ gap46
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (x 2) = (y 2)
    rw [dx 2 he6]
  · intros; rfl
  · intros; rfl
  · intro x y h k dx dh
    change (x 1 && x 2) = (y 1 && y 2)
    rw [dx 1 he5, dx 2 he8]

def gate47 : Gate := ![fun x _ => x 2, fun _ _ => true, fun _ h => h 0, fun x h => x 1 && h 0]
theorem gap47 : fails gate47 := by unfold fails; decide +kernel
theorem bad47 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he5 : D G r 1 3) (he6 : D G r 2 0) (he17 : Fork G r 2 3) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he17
  refine exclude ha hr hv (o := ![i0, r 0, r 0]) ?_ gap47
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (x 2) = (y 2)
    rw [dx 2 he6]
  · intros; rfl
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,q0⟩]
  · intro x y h k dx dh
    change (x 1 && h 0) = (y 1 && k 0)
    rw [dx 1 he5, dh 0 ⟨f0,w0⟩]

def gate48 : Gate := ![fun _ h => h 0, fun _ _ => true, fun _ h => h 0, fun x _ => x 1 && x 2]
theorem gap48 : fails gate48 := by unfold fails; decide +kernel
theorem bad48 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he5 : D G r 1 3) (he8 : D G r 2 3) (he13 : Fork G r 0 2) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he13
  refine exclude ha hr hv (o := ![i0, r 0, r 0]) ?_ gap48
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,q0⟩]
  · intros; rfl
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,w0⟩]
  · intro x y h k dx dh
    change (x 1 && x 2) = (y 1 && y 2)
    rw [dx 1 he5, dx 2 he8]

def gate49 : Gate := ![fun _ h => h 0, fun _ _ => true, fun _ h => h 0 && h 1, fun x h => x 1 && h 1]
theorem gap49 : fails gate49 := by unfold fails; decide +kernel
theorem bad49 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he5 : D G r 1 3) (he13 : Fork G r 0 2) (he17 : Fork G r 2 3) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he13
  obtain ⟨i1,f1,q1,w1⟩ := he17
  refine exclude ha hr hv (o := ![i0, i1, r 0]) ?_ gap49
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,q0⟩]
  · intros; rfl
  · intro x y h k dx dh
    change (h 0 && h 1) = (k 0 && k 1)
    rw [dh 0 ⟨f0,w0⟩, dh 1 ⟨f1,q1⟩]
  · intro x y h k dx dh
    change (x 1 && h 1) = (y 1 && k 1)
    rw [dx 1 he5, dh 1 ⟨f1,w1⟩]

def gate50 : Gate := ![fun x _ => x 2, fun _ h => h 0, fun _ _ => true, fun x h => x 2 && h 0]
theorem gap50 : fails gate50 := by unfold fails; decide +kernel
theorem bad50 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he6 : D G r 2 0) (he8 : D G r 2 3) (he16 : Fork G r 1 3) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he16
  refine exclude ha hr hv (o := ![i0, r 0, r 0]) ?_ gap50
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (x 2) = (y 2)
    rw [dx 2 he6]
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,q0⟩]
  · intros; rfl
  · intro x y h k dx dh
    change (x 2 && h 0) = (y 2 && k 0)
    rw [dx 2 he8, dh 0 ⟨f0,w0⟩]

def gate51 : Gate := ![fun x _ => x 2, fun _ h => h 0, fun _ h => h 1, fun _ h => h 0 && h 1]
theorem gap51 : fails gate51 := by unfold fails; decide +kernel
theorem bad51 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he6 : D G r 2 0) (he16 : Fork G r 1 3) (he17 : Fork G r 2 3) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he16
  obtain ⟨i1,f1,q1,w1⟩ := he17
  refine exclude ha hr hv (o := ![i0, i1, r 0]) ?_ gap51
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (x 2) = (y 2)
    rw [dx 2 he6]
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,q0⟩]
  · intro x y h k dx dh
    change (h 1) = (k 1)
    rw [dh 1 ⟨f1,q1⟩]
  · intro x y h k dx dh
    change (h 0 && h 1) = (k 0 && k 1)
    rw [dh 0 ⟨f0,w0⟩, dh 1 ⟨f1,w1⟩]

def gate52 : Gate := ![fun _ h => h 0, fun x _ => x 2, fun _ _ => true, fun x h => x 2 && h 0]
theorem gap52 : fails gate52 := by unfold fails; decide +kernel
theorem bad52 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he7 : D G r 2 1) (he8 : D G r 2 3) (he14 : Fork G r 0 3) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he14
  refine exclude ha hr hv (o := ![i0, r 0, r 0]) ?_ gap52
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,q0⟩]
  · intro x y h k dx dh
    change (x 2) = (y 2)
    rw [dx 2 he7]
  · intros; rfl
  · intro x y h k dx dh
    change (x 2 && h 0) = (y 2 && k 0)
    rw [dx 2 he8, dh 0 ⟨f0,w0⟩]

def gate53 : Gate := ![fun _ h => h 0, fun x _ => x 2, fun _ h => h 1, fun _ h => h 0 && h 1]
theorem gap53 : fails gate53 := by unfold fails; decide +kernel
theorem bad53 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he7 : D G r 2 1) (he14 : Fork G r 0 3) (he17 : Fork G r 2 3) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he14
  obtain ⟨i1,f1,q1,w1⟩ := he17
  refine exclude ha hr hv (o := ![i0, i1, r 0]) ?_ gap53
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,q0⟩]
  · intro x y h k dx dh
    change (x 2) = (y 2)
    rw [dx 2 he7]
  · intro x y h k dx dh
    change (h 1) = (k 1)
    rw [dh 1 ⟨f1,q1⟩]
  · intro x y h k dx dh
    change (h 0 && h 1) = (k 0 && k 1)
    rw [dh 0 ⟨f0,w0⟩, dh 1 ⟨f1,w1⟩]

def gate54 : Gate := ![fun _ h => h 0, fun _ h => h 1, fun _ h => h 0, fun x h => x 2 && h 1]
theorem gap54 : fails gate54 := by unfold fails; decide +kernel
theorem bad54 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he8 : D G r 2 3) (he13 : Fork G r 0 2) (he16 : Fork G r 1 3) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he13
  obtain ⟨i1,f1,q1,w1⟩ := he16
  refine exclude ha hr hv (o := ![i0, i1, r 0]) ?_ gap54
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,q0⟩]
  · intro x y h k dx dh
    change (h 1) = (k 1)
    rw [dh 1 ⟨f1,q1⟩]
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,w0⟩]
  · intro x y h k dx dh
    change (x 2 && h 1) = (y 2 && k 1)
    rw [dx 2 he8, dh 1 ⟨f1,w1⟩]

def gate55 : Gate := ![fun _ h => h 0, fun _ h => h 1, fun _ h => h 1, fun x h => x 2 && h 0]
theorem gap55 : fails gate55 := by unfold fails; decide +kernel
theorem bad55 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he8 : D G r 2 3) (he14 : Fork G r 0 3) (he15 : Fork G r 1 2) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he14
  obtain ⟨i1,f1,q1,w1⟩ := he15
  refine exclude ha hr hv (o := ![i0, i1, r 0]) ?_ gap55
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,q0⟩]
  · intro x y h k dx dh
    change (h 1) = (k 1)
    rw [dh 1 ⟨f1,q1⟩]
  · intro x y h k dx dh
    change (h 1) = (k 1)
    rw [dh 1 ⟨f1,w1⟩]
  · intro x y h k dx dh
    change (x 2 && h 0) = (y 2 && k 0)
    rw [dx 2 he8, dh 0 ⟨f0,w0⟩]

def gate56 : Gate := ![fun _ h => h 0 && h 1, fun _ h => h 0, fun x h => x 3 && h 1, fun _ _ => true]
theorem gap56 : fails gate56 := by unfold fails; decide +kernel
theorem bad56 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he11 : D G r 3 2) (he12 : Fork G r 0 1) (he13 : Fork G r 0 2) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he12
  obtain ⟨i1,f1,q1,w1⟩ := he13
  refine exclude ha hr hv (o := ![i0, i1, r 0]) ?_ gap56
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (h 0 && h 1) = (k 0 && k 1)
    rw [dh 0 ⟨f0,q0⟩, dh 1 ⟨f1,q1⟩]
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,w0⟩]
  · intro x y h k dx dh
    change (x 3 && h 1) = (y 3 && k 1)
    rw [dx 3 he11, dh 1 ⟨f1,w1⟩]
  · intros; rfl

def gate57 : Gate := ![fun _ h => h 0 && h 1, fun _ h => h 0, fun _ h => h 1 && h 2, fun _ h => h 2]
theorem gap57 : fails gate57 := by unfold fails; decide +kernel
theorem bad57 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he12 : Fork G r 0 1) (he13 : Fork G r 0 2) (he17 : Fork G r 2 3) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he12
  obtain ⟨i1,f1,q1,w1⟩ := he13
  obtain ⟨i2,f2,q2,w2⟩ := he17
  refine exclude ha hr hv (o := ![i0, i1, i2]) ?_ gap57
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (h 0 && h 1) = (k 0 && k 1)
    rw [dh 0 ⟨f0,q0⟩, dh 1 ⟨f1,q1⟩]
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,w0⟩]
  · intro x y h k dx dh
    change (h 1 && h 2) = (k 1 && k 2)
    rw [dh 1 ⟨f1,w1⟩, dh 2 ⟨f2,q2⟩]
  · intro x y h k dx dh
    change (h 2) = (k 2)
    rw [dh 2 ⟨f2,w2⟩]

def gate58 : Gate := ![fun _ h => h 0, fun _ h => h 1, fun _ h => h 0 && h 2, fun _ h => h 1 && h 2]
theorem gap58 : fails gate58 := by unfold fails; decide +kernel
theorem bad58 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he13 : Fork G r 0 2) (he16 : Fork G r 1 3) (he17 : Fork G r 2 3) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he13
  obtain ⟨i1,f1,q1,w1⟩ := he16
  obtain ⟨i2,f2,q2,w2⟩ := he17
  refine exclude ha hr hv (o := ![i0, i1, i2]) ?_ gap58
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,q0⟩]
  · intro x y h k dx dh
    change (h 1) = (k 1)
    rw [dh 1 ⟨f1,q1⟩]
  · intro x y h k dx dh
    change (h 0 && h 2) = (k 0 && k 2)
    rw [dh 0 ⟨f0,w0⟩, dh 2 ⟨f2,q2⟩]
  · intro x y h k dx dh
    change (h 1 && h 2) = (k 1 && k 2)
    rw [dh 1 ⟨f1,w1⟩, dh 2 ⟨f2,w2⟩]

def gate59 : Gate := ![fun _ h => h 0, fun _ h => h 1, fun _ h => h 1 && h 2, fun _ h => h 0 && h 2]
theorem gap59 : fails gate59 := by unfold fails; decide +kernel
theorem bad59 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he14 : Fork G r 0 3) (he15 : Fork G r 1 2) (he17 : Fork G r 2 3) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he14
  obtain ⟨i1,f1,q1,w1⟩ := he15
  obtain ⟨i2,f2,q2,w2⟩ := he17
  refine exclude ha hr hv (o := ![i0, i1, i2]) ?_ gap59
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,q0⟩]
  · intro x y h k dx dh
    change (h 1) = (k 1)
    rw [dh 1 ⟨f1,q1⟩]
  · intro x y h k dx dh
    change (h 1 && h 2) = (k 1 && k 2)
    rw [dh 1 ⟨f1,w1⟩, dh 2 ⟨f2,q2⟩]
  · intro x y h k dx dh
    change (h 0 && h 2) = (k 0 && k 2)
    rw [dh 0 ⟨f0,w0⟩, dh 2 ⟨f2,w2⟩]

def gate60 : Gate := ![fun x _ => x 1, fun _ _ => true, fun x h => x 3 && h 0, fun x h => x 0 && h 0]
theorem gap60 : fails gate60 := by unfold fails; decide +kernel
theorem bad60 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he2 : D G r 0 3) (he3 : D G r 1 0) (he11 : D G r 3 2) (he17 : Fork G r 2 3) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he17
  refine exclude ha hr hv (o := ![i0, r 0, r 0]) ?_ gap60
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (x 1) = (y 1)
    rw [dx 1 he3]
  · intros; rfl
  · intro x y h k dx dh
    change (x 3 && h 0) = (y 3 && k 0)
    rw [dx 3 he11, dh 0 ⟨f0,q0⟩]
  · intro x y h k dx dh
    change (x 0 && h 0) = (y 0 && k 0)
    rw [dx 0 he2, dh 0 ⟨f0,w0⟩]

def gate61 : Gate := ![fun _ h => h 0, fun _ h => h 0 && h 1, fun x h => x 3 && h 1, fun x _ => x 0]
theorem gap61 : fails gate61 := by unfold fails; decide +kernel
theorem bad61 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he2 : D G r 0 3) (he11 : D G r 3 2) (he12 : Fork G r 0 1) (he15 : Fork G r 1 2) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he12
  obtain ⟨i1,f1,q1,w1⟩ := he15
  refine exclude ha hr hv (o := ![i0, i1, r 0]) ?_ gap61
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,q0⟩]
  · intro x y h k dx dh
    change (h 0 && h 1) = (k 0 && k 1)
    rw [dh 0 ⟨f0,w0⟩, dh 1 ⟨f1,q1⟩]
  · intro x y h k dx dh
    change (x 3 && h 1) = (y 3 && k 1)
    rw [dx 3 he11, dh 1 ⟨f1,w1⟩]
  · intro x y h k dx dh
    change (x 0) = (y 0)
    rw [dx 0 he2]

def gate62 : Gate := ![fun _ h => h 0, fun _ h => h 0, fun x h => x 3 && h 1, fun x h => x 0 && h 1]
theorem gap62 : fails gate62 := by unfold fails; decide +kernel
theorem bad62 (ha : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (he2 : D G r 0 3) (he11 : D G r 3 2) (he12 : Fork G r 0 1) (he17 : Fork G r 2 3) : False := by
  obtain ⟨i0,f0,q0,w0⟩ := he12
  obtain ⟨i1,f1,q1,w1⟩ := he17
  refine exclude ha hr hv (o := ![i0, i1, r 0]) ?_ gap62
  unfold Reads
  refine four ?_ ?_ ?_ ?_
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,q0⟩]
  · intro x y h k dx dh
    change (h 0) = (k 0)
    rw [dh 0 ⟨f0,w0⟩]
  · intro x y h k dx dh
    change (x 3 && h 1) = (y 3 && k 1)
    rw [dx 3 he11, dh 1 ⟨f1,q1⟩]
  · intro x y h k dx dh
    change (x 0 && h 1) = (y 0 && k 1)
    rw [dx 0 he2, dh 1 ⟨f1,w1⟩]
end

/- Sufficient conditions for the individual separation atoms. Each listed
coloring is checked on the role indices and applied to the arbitrary DAG. -/
noncomputable section

theorem cut_0_0 (hr : Function.Injective r)
    (he0 : ¬ D G r 0 1) (he1 : ¬ D G r 0 2) (he2 : ¬ D G r 0 3) (he3 : ¬ D G r 1 0) (he12 : ¬ Fork G r 0 1) (he13 : ¬ Fork G r 0 2) (he14 : ¬ Fork G r 0 3)
    : Crit.Holds G r (.dsep ⟨[], []⟩ [0] [1] [2, 3]) := by
  refine certify hr ⟨[], []⟩ 0 1 [2, 3] ![1, 2, 2, 2] [(0, 1), (0, 2), (0, 3), (1, 0)] [(0, 1), (0, 2), (0, 3)] ?_ (by decide +kernel)
  simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨⟨he0, he1, he2, he3⟩, ⟨he12, he13, he14⟩⟩
theorem cut_0_1 (hr : Function.Injective r)
    (he0 : ¬ D G r 0 1) (he3 : ¬ D G r 1 0) (he4 : ¬ D G r 1 2) (he5 : ¬ D G r 1 3) (he12 : ¬ Fork G r 0 1) (he15 : ¬ Fork G r 1 2) (he16 : ¬ Fork G r 1 3)
    : Crit.Holds G r (.dsep ⟨[], []⟩ [0] [1] [2, 3]) := by
  refine certify hr ⟨[], []⟩ 0 1 [2, 3] ![1, 2, 1, 1] [(0, 1), (1, 0), (1, 2), (1, 3)] [(0, 1), (1, 2), (1, 3)] ?_ (by decide +kernel)
  simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨⟨he0, he3, he4, he5⟩, ⟨he12, he15, he16⟩⟩
theorem cut_0_2 (hr : Function.Injective r)
    (he0 : ¬ D G r 0 1) (he1 : ¬ D G r 0 2) (he3 : ¬ D G r 1 0) (he5 : ¬ D G r 1 3) (he12 : ¬ Fork G r 0 1) (he13 : ¬ Fork G r 0 2) (he16 : ¬ Fork G r 1 3) (he17 : ¬ Fork G r 2 3)
    : Crit.Holds G r (.dsep ⟨[], []⟩ [0] [1] [2, 3]) := by
  refine certify hr ⟨[], []⟩ 0 1 [2, 3] ![1, 2, 2, 1] [(0, 1), (0, 2), (1, 0), (1, 3)] [(0, 1), (0, 2), (1, 3), (2, 3)] ?_ (by decide +kernel)
  simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨⟨he0, he1, he3, he5⟩, ⟨he12, he13, he16, he17⟩⟩
theorem cut_0_3 (hr : Function.Injective r)
    (he0 : ¬ D G r 0 1) (he2 : ¬ D G r 0 3) (he3 : ¬ D G r 1 0) (he4 : ¬ D G r 1 2) (he12 : ¬ Fork G r 0 1) (he14 : ¬ Fork G r 0 3) (he15 : ¬ Fork G r 1 2) (he17 : ¬ Fork G r 2 3)
    : Crit.Holds G r (.dsep ⟨[], []⟩ [0] [1] [2, 3]) := by
  refine certify hr ⟨[], []⟩ 0 1 [2, 3] ![1, 2, 1, 2] [(0, 1), (0, 3), (1, 0), (1, 2)] [(0, 1), (0, 3), (1, 2), (2, 3)] ?_ (by decide +kernel)
  simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨⟨he0, he2, he3, he4⟩, ⟨he12, he14, he15, he17⟩⟩
theorem cut_1_0 (hr : Function.Injective r)
    (he0 : ¬ D G r 0 1) (he1 : ¬ D G r 0 2) (he2 : ¬ D G r 0 3)
    : Crit.Holds G r (.dsep ⟨[0], []⟩ [0] [3] []) := by
  refine certify hr ⟨[0], []⟩ 0 3 [] ![1, 2, 2, 2] [(0, 1), (0, 2), (0, 3)] [] ?_ (by decide +kernel)
  simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨he0, he1, he2⟩
theorem cut_1_1 (hr : Function.Injective r)
    (he2 : ¬ D G r 0 3) (he5 : ¬ D G r 1 3) (he8 : ¬ D G r 2 3)
    : Crit.Holds G r (.dsep ⟨[0], []⟩ [0] [3] []) := by
  refine certify hr ⟨[0], []⟩ 0 3 [] ![1, 0, 0, 2] [(0, 3), (1, 3), (2, 3)] [] ?_ (by decide +kernel)
  simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨he2, he5, he8⟩
theorem cut_1_2 (hr : Function.Injective r)
    (he0 : ¬ D G r 0 1) (he2 : ¬ D G r 0 3) (he7 : ¬ D G r 2 1) (he8 : ¬ D G r 2 3)
    : Crit.Holds G r (.dsep ⟨[0], []⟩ [0] [3] []) := by
  refine certify hr ⟨[0], []⟩ 0 3 [] ![1, 2, 0, 2] [(0, 1), (0, 3), (2, 1), (2, 3)] [] ?_ (by decide +kernel)
  simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨he0, he2, he7, he8⟩
theorem cut_2_0 (hr : Function.Injective r)
    (he3 : ¬ D G r 1 0) (he6 : ¬ D G r 2 0) (he12 : ¬ Fork G r 0 1) (he13 : ¬ Fork G r 0 2) (he14 : ¬ Fork G r 0 3)
    : Crit.Holds G r (.dsep ⟨[], [0]⟩ [0] [1] [3]) := by
  refine certify hr ⟨[], [0]⟩ 0 1 [3] ![1, 2, 2, 2] [(1, 0), (2, 0)] [(0, 1), (0, 2), (0, 3)] ?_ (by decide +kernel)
  simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨⟨he3, he6⟩, ⟨he12, he13, he14⟩⟩
theorem cut_2_1 (hr : Function.Injective r)
    (he3 : ¬ D G r 1 0) (he6 : ¬ D G r 2 0) (he7 : ¬ D G r 2 1) (he8 : ¬ D G r 2 3) (he12 : ¬ Fork G r 0 1) (he14 : ¬ Fork G r 0 3)
    : Crit.Holds G r (.dsep ⟨[], [0]⟩ [0] [1] [3]) := by
  refine certify hr ⟨[], [0]⟩ 0 1 [3] ![1, 2, 0, 2] [(1, 0), (2, 0), (2, 1), (2, 3)] [(0, 1), (0, 3)] ?_ (by decide +kernel)
  simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨⟨he3, he6, he7, he8⟩, ⟨he12, he14⟩⟩
theorem cut_2_2 (hr : Function.Injective r)
    (he3 : ¬ D G r 1 0) (he4 : ¬ D G r 1 2) (he5 : ¬ D G r 1 3) (he7 : ¬ D G r 2 1) (he12 : ¬ Fork G r 0 1) (he15 : ¬ Fork G r 1 2) (he16 : ¬ Fork G r 1 3)
    : Crit.Holds G r (.dsep ⟨[], [0]⟩ [0] [1] [3]) := by
  refine certify hr ⟨[], [0]⟩ 0 1 [3] ![1, 2, 1, 1] [(1, 0), (1, 2), (1, 3), (2, 1)] [(0, 1), (1, 2), (1, 3)] ?_ (by decide +kernel)
  simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨⟨he3, he4, he5, he7⟩, ⟨he12, he15, he16⟩⟩
theorem cut_2_3 (hr : Function.Injective r)
    (he3 : ¬ D G r 1 0) (he5 : ¬ D G r 1 3) (he6 : ¬ D G r 2 0) (he7 : ¬ D G r 2 1) (he8 : ¬ D G r 2 3) (he12 : ¬ Fork G r 0 1) (he16 : ¬ Fork G r 1 3)
    : Crit.Holds G r (.dsep ⟨[], [0]⟩ [0] [1] [3]) := by
  refine certify hr ⟨[], [0]⟩ 0 1 [3] ![1, 2, 0, 1] [(1, 0), (1, 3), (2, 0), (2, 1), (2, 3)] [(0, 1), (1, 3)] ?_ (by decide +kernel)
  simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨⟨he3, he5, he6, he7, he8⟩, ⟨he12, he16⟩⟩
theorem cut_2_4 (hr : Function.Injective r)
    (he3 : ¬ D G r 1 0) (he4 : ¬ D G r 1 2) (he7 : ¬ D G r 2 1) (he8 : ¬ D G r 2 3) (he12 : ¬ Fork G r 0 1) (he14 : ¬ Fork G r 0 3) (he15 : ¬ Fork G r 1 2) (he17 : ¬ Fork G r 2 3)
    : Crit.Holds G r (.dsep ⟨[], [0]⟩ [0] [1] [3]) := by
  refine certify hr ⟨[], [0]⟩ 0 1 [3] ![1, 2, 1, 2] [(1, 0), (1, 2), (2, 1), (2, 3)] [(0, 1), (0, 3), (1, 2), (2, 3)] ?_ (by decide +kernel)
  simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨⟨he3, he4, he7, he8⟩, ⟨he12, he14, he15, he17⟩⟩
theorem cut_2_5 (hr : Function.Injective r)
    (he3 : ¬ D G r 1 0) (he5 : ¬ D G r 1 3) (he6 : ¬ D G r 2 0) (he8 : ¬ D G r 2 3) (he12 : ¬ Fork G r 0 1) (he13 : ¬ Fork G r 0 2) (he16 : ¬ Fork G r 1 3) (he17 : ¬ Fork G r 2 3)
    : Crit.Holds G r (.dsep ⟨[], [0]⟩ [0] [1] [3]) := by
  refine certify hr ⟨[], [0]⟩ 0 1 [3] ![1, 2, 2, 1] [(1, 0), (1, 3), (2, 0), (2, 3)] [(0, 1), (0, 2), (1, 3), (2, 3)] ?_ (by decide +kernel)
  simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨⟨he3, he5, he6, he8⟩, ⟨he12, he13, he16, he17⟩⟩
theorem cut_3_1 (hr : Function.Injective r)
    (he3 : ¬ D G r 1 0) (he5 : ¬ D G r 1 3) (he6 : ¬ D G r 2 0) (he7 : ¬ D G r 2 1) (he8 : ¬ D G r 2 3) (he10 : ¬ D G r 3 1) (he12 : ¬ Fork G r 0 1) (he16 : ¬ Fork G r 1 3)
    : Crit.Holds G r (.dsep ⟨[], []⟩ [1] [3] [0]) := by
  refine certify hr ⟨[], []⟩ 1 3 [0] ![2, 1, 0, 2] [(1, 0), (1, 3), (2, 0), (2, 1), (2, 3), (3, 1)] [(0, 1), (1, 3)] ?_ (by decide +kernel)
  simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨⟨he3, he5, he6, he7, he8, he10⟩, ⟨he12, he16⟩⟩
theorem cut_3_4 (hr : Function.Injective r)
    (he3 : ¬ D G r 1 0) (he5 : ¬ D G r 1 3) (he6 : ¬ D G r 2 0) (he8 : ¬ D G r 2 3) (he10 : ¬ D G r 3 1) (he11 : ¬ D G r 3 2) (he12 : ¬ Fork G r 0 1) (he13 : ¬ Fork G r 0 2) (he16 : ¬ Fork G r 1 3) (he17 : ¬ Fork G r 2 3)
    : Crit.Holds G r (.dsep ⟨[], []⟩ [1] [3] [0]) := by
  refine certify hr ⟨[], []⟩ 1 3 [0] ![2, 1, 1, 2] [(1, 0), (1, 3), (2, 0), (2, 3), (3, 1), (3, 2)] [(0, 1), (0, 2), (1, 3), (2, 3)] ?_ (by decide +kernel)
  simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨⟨he3, he5, he6, he8, he10, he11⟩, ⟨he12, he13, he16, he17⟩⟩
theorem cut_4_6 (hr : Function.Injective r)
    (he3 : ¬ D G r 1 0) (he5 : ¬ D G r 1 3) (he6 : ¬ D G r 2 0) (he7 : ¬ D G r 2 1) (he8 : ¬ D G r 2 3) (he10 : ¬ D G r 3 1) (he12 : ¬ Fork G r 0 1) (he16 : ¬ Fork G r 1 3)
    : Crit.Holds G r (.dsep ⟨[], [0]⟩ [0] [1] []) := by
  refine certify hr ⟨[], [0]⟩ 0 1 [] ![1, 2, 0, 1] [(1, 0), (1, 3), (2, 0), (2, 1), (2, 3), (3, 1)] [(0, 1), (1, 3)] ?_ (by decide +kernel)
  simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨⟨he3, he5, he6, he7, he8, he10⟩, ⟨he12, he16⟩⟩
theorem cut_4_8 (hr : Function.Injective r)
    (he3 : ¬ D G r 1 0) (he5 : ¬ D G r 1 3) (he6 : ¬ D G r 2 0) (he8 : ¬ D G r 2 3) (he10 : ¬ D G r 3 1) (he11 : ¬ D G r 3 2) (he12 : ¬ Fork G r 0 1) (he13 : ¬ Fork G r 0 2) (he16 : ¬ Fork G r 1 3) (he17 : ¬ Fork G r 2 3)
    : Crit.Holds G r (.dsep ⟨[], [0]⟩ [0] [1] []) := by
  refine certify hr ⟨[], [0]⟩ 0 1 [] ![1, 2, 2, 1] [(1, 0), (1, 3), (2, 0), (2, 3), (3, 1), (3, 2)] [(0, 1), (0, 2), (1, 3), (2, 3)] ?_ (by decide +kernel)
  simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨⟨he3, he5, he6, he8, he10, he11⟩, ⟨he12, he13, he16, he17⟩⟩
theorem cut_5_0 (hr : Function.Injective r)
    (he0 : ¬ D G r 0 1) (he1 : ¬ D G r 0 2) (he2 : ¬ D G r 0 3)
    : Crit.Holds G r (.dsep ⟨[0], []⟩ [0] [1] []) := by
  refine certify hr ⟨[0], []⟩ 0 1 [] ![1, 2, 2, 2] [(0, 1), (0, 2), (0, 3)] [] ?_ (by decide +kernel)
  simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨he0, he1, he2⟩
theorem cut_5_1 (hr : Function.Injective r)
    (he0 : ¬ D G r 0 1) (he7 : ¬ D G r 2 1) (he10 : ¬ D G r 3 1)
    : Crit.Holds G r (.dsep ⟨[0], []⟩ [0] [1] []) := by
  refine certify hr ⟨[0], []⟩ 0 1 [] ![1, 2, 0, 0] [(0, 1), (2, 1), (3, 1)] [] ?_ (by decide +kernel)
  simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨he0, he7, he10⟩
theorem cut_5_2 (hr : Function.Injective r)
    (he0 : ¬ D G r 0 1) (he1 : ¬ D G r 0 2) (he10 : ¬ D G r 3 1) (he11 : ¬ D G r 3 2)
    : Crit.Holds G r (.dsep ⟨[0], []⟩ [0] [1] []) := by
  refine certify hr ⟨[0], []⟩ 0 1 [] ![1, 2, 2, 0] [(0, 1), (0, 2), (3, 1), (3, 2)] [] ?_ (by decide +kernel)
  simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨he0, he1, he10, he11⟩
theorem cut_6_1 (hr : Function.Injective r)
    (he1 : ¬ D G r 0 2) (he2 : ¬ D G r 0 3) (he3 : ¬ D G r 1 0) (he4 : ¬ D G r 1 2) (he5 : ¬ D G r 1 3) (he9 : ¬ D G r 3 0) (he13 : ¬ Fork G r 0 2) (he14 : ¬ Fork G r 0 3)
    : Crit.Holds G r (.dsep ⟨[], []⟩ [0] [3] [2]) := by
  refine certify hr ⟨[], []⟩ 0 3 [2] ![1, 0, 2, 2] [(0, 2), (0, 3), (1, 0), (1, 2), (1, 3), (3, 0)] [(0, 2), (0, 3)] ?_ (by decide +kernel)
  simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨⟨he1, he2, he3, he4, he5, he9⟩, ⟨he13, he14⟩⟩
theorem cut_6_2 (hr : Function.Injective r)
    (he2 : ¬ D G r 0 3) (he3 : ¬ D G r 1 0) (he4 : ¬ D G r 1 2) (he5 : ¬ D G r 1 3) (he9 : ¬ D G r 3 0) (he11 : ¬ D G r 3 2) (he14 : ¬ Fork G r 0 3) (he17 : ¬ Fork G r 2 3)
    : Crit.Holds G r (.dsep ⟨[], []⟩ [0] [3] [2]) := by
  refine certify hr ⟨[], []⟩ 0 3 [2] ![1, 0, 1, 2] [(0, 3), (1, 0), (1, 2), (1, 3), (3, 0), (3, 2)] [(0, 3), (2, 3)] ?_ (by decide +kernel)
  simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨⟨he2, he3, he4, he5, he9, he11⟩, ⟨he14, he17⟩⟩
theorem cut_6_3 (hr : Function.Injective r)
    (he2 : ¬ D G r 0 3) (he5 : ¬ D G r 1 3) (he9 : ¬ D G r 3 0) (he10 : ¬ D G r 3 1) (he11 : ¬ D G r 3 2) (he14 : ¬ Fork G r 0 3) (he16 : ¬ Fork G r 1 3) (he17 : ¬ Fork G r 2 3)
    : Crit.Holds G r (.dsep ⟨[], []⟩ [0] [3] [2]) := by
  refine certify hr ⟨[], []⟩ 0 3 [2] ![1, 1, 1, 2] [(0, 3), (1, 3), (3, 0), (3, 1), (3, 2)] [(0, 3), (1, 3), (2, 3)] ?_ (by decide +kernel)
  simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨⟨he2, he5, he9, he10, he11⟩, ⟨he14, he16, he17⟩⟩
theorem cut_6_5 (hr : Function.Injective r)
    (he1 : ¬ D G r 0 2) (he2 : ¬ D G r 0 3) (he4 : ¬ D G r 1 2) (he5 : ¬ D G r 1 3) (he9 : ¬ D G r 3 0) (he10 : ¬ D G r 3 1) (he13 : ¬ Fork G r 0 2) (he14 : ¬ Fork G r 0 3) (he15 : ¬ Fork G r 1 2) (he16 : ¬ Fork G r 1 3)
    : Crit.Holds G r (.dsep ⟨[], []⟩ [0] [3] [2]) := by
  refine certify hr ⟨[], []⟩ 0 3 [2] ![1, 1, 2, 2] [(0, 2), (0, 3), (1, 2), (1, 3), (3, 0), (3, 1)] [(0, 2), (0, 3), (1, 2), (1, 3)] ?_ (by decide +kernel)
  simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨⟨he1, he2, he4, he5, he9, he10⟩, ⟨he13, he14, he15, he16⟩⟩
theorem cut_7_1 (hr : Function.Injective r)
    (he1 : ¬ D G r 0 2) (he2 : ¬ D G r 0 3) (he3 : ¬ D G r 1 0) (he4 : ¬ D G r 1 2) (he5 : ¬ D G r 1 3) (he6 : ¬ D G r 2 0) (he13 : ¬ Fork G r 0 2) (he14 : ¬ Fork G r 0 3)
    : Crit.Holds G r (.dsep ⟨[], []⟩ [0] [2] [3]) := by
  refine certify hr ⟨[], []⟩ 0 2 [3] ![1, 0, 2, 2] [(0, 2), (0, 3), (1, 0), (1, 2), (1, 3), (2, 0)] [(0, 2), (0, 3)] ?_ (by decide +kernel)
  simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨⟨he1, he2, he3, he4, he5, he6⟩, ⟨he13, he14⟩⟩
theorem cut_7_2 (hr : Function.Injective r)
    (he1 : ¬ D G r 0 2) (he3 : ¬ D G r 1 0) (he4 : ¬ D G r 1 2) (he5 : ¬ D G r 1 3) (he6 : ¬ D G r 2 0) (he8 : ¬ D G r 2 3) (he13 : ¬ Fork G r 0 2) (he17 : ¬ Fork G r 2 3)
    : Crit.Holds G r (.dsep ⟨[], []⟩ [0] [2] [3]) := by
  refine certify hr ⟨[], []⟩ 0 2 [3] ![1, 0, 2, 1] [(0, 2), (1, 0), (1, 2), (1, 3), (2, 0), (2, 3)] [(0, 2), (2, 3)] ?_ (by decide +kernel)
  simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨⟨he1, he3, he4, he5, he6, he8⟩, ⟨he13, he17⟩⟩
theorem cut_7_3 (hr : Function.Injective r)
    (he1 : ¬ D G r 0 2) (he4 : ¬ D G r 1 2) (he6 : ¬ D G r 2 0) (he7 : ¬ D G r 2 1) (he8 : ¬ D G r 2 3) (he13 : ¬ Fork G r 0 2) (he15 : ¬ Fork G r 1 2) (he17 : ¬ Fork G r 2 3)
    : Crit.Holds G r (.dsep ⟨[], []⟩ [0] [2] [3]) := by
  refine certify hr ⟨[], []⟩ 0 2 [3] ![1, 1, 2, 1] [(0, 2), (1, 2), (2, 0), (2, 1), (2, 3)] [(0, 2), (1, 2), (2, 3)] ?_ (by decide +kernel)
  simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨⟨he1, he4, he6, he7, he8⟩, ⟨he13, he15, he17⟩⟩
theorem cut_7_4 (hr : Function.Injective r)
    (he0 : ¬ D G r 0 1) (he1 : ¬ D G r 0 2) (he3 : ¬ D G r 1 0) (he5 : ¬ D G r 1 3) (he6 : ¬ D G r 2 0) (he8 : ¬ D G r 2 3) (he12 : ¬ Fork G r 0 1) (he13 : ¬ Fork G r 0 2) (he16 : ¬ Fork G r 1 3) (he17 : ¬ Fork G r 2 3)
    : Crit.Holds G r (.dsep ⟨[], []⟩ [0] [2] [3]) := by
  refine certify hr ⟨[], []⟩ 0 2 [3] ![1, 2, 2, 1] [(0, 1), (0, 2), (1, 0), (1, 3), (2, 0), (2, 3)] [(0, 1), (0, 2), (1, 3), (2, 3)] ?_ (by decide +kernel)
  simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨⟨he0, he1, he3, he5, he6, he8⟩, ⟨he12, he13, he16, he17⟩⟩
theorem cut_8_0 (hr : Function.Injective r)
    (he0 : ¬ D G r 0 1) (he1 : ¬ D G r 0 2) (he2 : ¬ D G r 0 3) (he4 : ¬ D G r 1 2) (he5 : ¬ D G r 1 3) (he7 : ¬ D G r 2 1) (he15 : ¬ Fork G r 1 2) (he16 : ¬ Fork G r 1 3)
    : Crit.Holds G r (.dsep ⟨[], []⟩ [1] [2] [3]) := by
  refine certify hr ⟨[], []⟩ 1 2 [3] ![0, 1, 2, 2] [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 1)] [(1, 2), (1, 3)] ?_ (by decide +kernel)
  simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨⟨he0, he1, he2, he4, he5, he7⟩, ⟨he15, he16⟩⟩
theorem cut_8_1 (hr : Function.Injective r)
    (he0 : ¬ D G r 0 1) (he1 : ¬ D G r 0 2) (he2 : ¬ D G r 0 3) (he4 : ¬ D G r 1 2) (he7 : ¬ D G r 2 1) (he8 : ¬ D G r 2 3) (he15 : ¬ Fork G r 1 2) (he17 : ¬ Fork G r 2 3)
    : Crit.Holds G r (.dsep ⟨[], []⟩ [1] [2] [3]) := by
  refine certify hr ⟨[], []⟩ 1 2 [3] ![0, 1, 2, 1] [(0, 1), (0, 2), (0, 3), (1, 2), (2, 1), (2, 3)] [(1, 2), (2, 3)] ?_ (by decide +kernel)
  simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨⟨he0, he1, he2, he4, he7, he8⟩, ⟨he15, he17⟩⟩
theorem cut_9_0 (hr : Function.Injective r)
    (he3 : ¬ D G r 1 0) (he4 : ¬ D G r 1 2) (he5 : ¬ D G r 1 3) (he10 : ¬ D G r 3 1) (he12 : ¬ Fork G r 0 1) (he15 : ¬ Fork G r 1 2) (he16 : ¬ Fork G r 1 3)
    : Crit.Holds G r (.dsep ⟨[], []⟩ [1] [3] [2, 0]) := by
  refine certify hr ⟨[], []⟩ 1 3 [2, 0] ![2, 1, 2, 2] [(1, 0), (1, 2), (1, 3), (3, 1)] [(0, 1), (1, 2), (1, 3)] ?_ (by decide +kernel)
  simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨⟨he3, he4, he5, he10⟩, ⟨he12, he15, he16⟩⟩
theorem cut_9_1 (hr : Function.Injective r)
    (he5 : ¬ D G r 1 3) (he9 : ¬ D G r 3 0) (he10 : ¬ D G r 3 1) (he11 : ¬ D G r 3 2) (he14 : ¬ Fork G r 0 3) (he16 : ¬ Fork G r 1 3) (he17 : ¬ Fork G r 2 3)
    : Crit.Holds G r (.dsep ⟨[], []⟩ [1] [3] [2, 0]) := by
  refine certify hr ⟨[], []⟩ 1 3 [2, 0] ![1, 1, 1, 2] [(1, 3), (3, 0), (3, 1), (3, 2)] [(0, 3), (1, 3), (2, 3)] ?_ (by decide +kernel)
  simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨⟨he5, he9, he10, he11⟩, ⟨he14, he16, he17⟩⟩
theorem cut_9_2 (hr : Function.Injective r)
    (he3 : ¬ D G r 1 0) (he5 : ¬ D G r 1 3) (he10 : ¬ D G r 3 1) (he11 : ¬ D G r 3 2) (he12 : ¬ Fork G r 0 1) (he13 : ¬ Fork G r 0 2) (he16 : ¬ Fork G r 1 3) (he17 : ¬ Fork G r 2 3)
    : Crit.Holds G r (.dsep ⟨[], []⟩ [1] [3] [2, 0]) := by
  refine certify hr ⟨[], []⟩ 1 3 [2, 0] ![2, 1, 1, 2] [(1, 0), (1, 3), (3, 1), (3, 2)] [(0, 1), (0, 2), (1, 3), (2, 3)] ?_ (by decide +kernel)
  simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨⟨he3, he5, he10, he11⟩, ⟨he12, he13, he16, he17⟩⟩
theorem cut_9_3 (hr : Function.Injective r)
    (he4 : ¬ D G r 1 2) (he5 : ¬ D G r 1 3) (he9 : ¬ D G r 3 0) (he10 : ¬ D G r 3 1) (he13 : ¬ Fork G r 0 2) (he14 : ¬ Fork G r 0 3) (he15 : ¬ Fork G r 1 2) (he16 : ¬ Fork G r 1 3)
    : Crit.Holds G r (.dsep ⟨[], []⟩ [1] [3] [2, 0]) := by
  refine certify hr ⟨[], []⟩ 1 3 [2, 0] ![1, 1, 2, 2] [(1, 2), (1, 3), (3, 0), (3, 1)] [(0, 2), (0, 3), (1, 2), (1, 3)] ?_ (by decide +kernel)
  simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨⟨he4, he5, he9, he10⟩, ⟨he13, he14, he15, he16⟩⟩
theorem cut_11_0 (hr : Function.Injective r)
    (he0 : ¬ D G r 0 1) (he1 : ¬ D G r 0 2) (he4 : ¬ D G r 1 2) (he7 : ¬ D G r 2 1) (he10 : ¬ D G r 3 1) (he11 : ¬ D G r 3 2) (he15 : ¬ Fork G r 1 2)
    : Crit.Holds G r (.dsep ⟨[], []⟩ [1] [2] []) := by
  refine certify hr ⟨[], []⟩ 1 2 [] ![0, 1, 2, 0] [(0, 1), (0, 2), (1, 2), (2, 1), (3, 1), (3, 2)] [(1, 2)] ?_ (by decide +kernel)
  simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨⟨he0, he1, he4, he7, he10, he11⟩, he15⟩
theorem cut_11_3 (hr : Function.Injective r)
    (he0 : ¬ D G r 0 1) (he3 : ¬ D G r 1 0) (he4 : ¬ D G r 1 2) (he5 : ¬ D G r 1 3) (he7 : ¬ D G r 2 1) (he10 : ¬ D G r 3 1) (he12 : ¬ Fork G r 0 1) (he15 : ¬ Fork G r 1 2) (he16 : ¬ Fork G r 1 3)
    : Crit.Holds G r (.dsep ⟨[], []⟩ [1] [2] []) := by
  refine certify hr ⟨[], []⟩ 1 2 [] ![2, 1, 2, 2] [(0, 1), (1, 0), (1, 2), (1, 3), (2, 1), (3, 1)] [(0, 1), (1, 2), (1, 3)] ?_ (by decide +kernel)
  simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨⟨he0, he3, he4, he5, he7, he10⟩, ⟨he12, he15, he16⟩⟩
end

/- Propositional consequence of the obstruction and separation lemmas.
The first twelve e variables denote directed paths in lexicographic order.
The remaining six denote forks on unordered pairs. p variables denote the
separation atoms in formula order, with the repeated atom shared. -/
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n} {g : Gate}

theorem combine (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p11 : Prop)
    (b0 : e0 → False)
    (b1 : e1 → e3 → False)
    (b2 : e1 → e4 → False)
    (b3 : e1 → e12 → False)
    (b4 : e1 → e15 → False)
    (b5 : e2 → e5 → False)
    (b6 : e2 → e10 → False)
    (b7 : e2 → e16 → False)
    (b8 : e3 → e4 → False)
    (b9 : e3 → e5 → False)
    (b10 : e3 → e7 → False)
    (b11 : e3 → e9 → False)
    (b12 : e3 → e10 → False)
    (b13 : e3 → e14 → False)
    (b14 : e3 → e15 → False)
    (b15 : e3 → e16 → False)
    (b16 : e4 → e6 → False)
    (b17 : e4 → e12 → False)
    (b18 : e4 → e13 → False)
    (b19 : e5 → e12 → False)
    (b20 : e5 → e14 → False)
    (b21 : e6 → e7 → False)
    (b22 : e6 → e15 → False)
    (b23 : e7 → e13 → False)
    (b24 : e9 → e12 → False)
    (b25 : e12 → e14 → False)
    (b26 : e13 → e15 → False)
    (b27 : e14 → e16 → False)
    (b28 : e1 → e5 → e7 → False)
    (b29 : e1 → e5 → e8 → False)
    (b30 : e1 → e5 → e17 → False)
    (b31 : e1 → e7 → e8 → False)
    (b32 : e1 → e8 → e10 → False)
    (b33 : e1 → e8 → e16 → False)
    (b34 : e1 → e16 → e17 → False)
    (b35 : e2 → e4 → e8 → False)
    (b36 : e2 → e4 → e17 → False)
    (b37 : e2 → e7 → e8 → False)
    (b38 : e2 → e7 → e11 → False)
    (b39 : e2 → e7 → e17 → False)
    (b40 : e2 → e8 → e15 → False)
    (b41 : e2 → e15 → e17 → False)
    (b42 : e3 → e11 → e13 → False)
    (b43 : e3 → e13 → e17 → False)
    (b44 : e4 → e8 → e14 → False)
    (b45 : e4 → e14 → e17 → False)
    (b46 : e5 → e6 → e8 → False)
    (b47 : e5 → e6 → e17 → False)
    (b48 : e5 → e8 → e13 → False)
    (b49 : e5 → e13 → e17 → False)
    (b50 : e6 → e8 → e16 → False)
    (b51 : e6 → e16 → e17 → False)
    (b52 : e7 → e8 → e14 → False)
    (b53 : e7 → e14 → e17 → False)
    (b54 : e8 → e13 → e16 → False)
    (b55 : e8 → e14 → e15 → False)
    (b56 : e11 → e12 → e13 → False)
    (b57 : e12 → e13 → e17 → False)
    (b58 : e13 → e16 → e17 → False)
    (b59 : e14 → e15 → e17 → False)
    (b60 : e2 → e3 → e11 → e17 → False)
    (b61 : e2 → e11 → e12 → e15 → False)
    (b62 : e2 → e11 → e12 → e17 → False)
    (y0 : e8 → e11 → False)
    (y1 : e2 → e11 → e6 → False)
    (cut_0_0 : ¬ e0 → ¬ e1 → ¬ e2 → ¬ e3 → ¬ e12 → ¬ e13 → ¬ e14 → p0)
    (cut_0_1 : ¬ e0 → ¬ e3 → ¬ e4 → ¬ e5 → ¬ e12 → ¬ e15 → ¬ e16 → p0)
    (cut_0_2 : ¬ e0 → ¬ e1 → ¬ e3 → ¬ e5 → ¬ e12 → ¬ e13 → ¬ e16 → ¬ e17 → p0)
    (cut_0_3 : ¬ e0 → ¬ e2 → ¬ e3 → ¬ e4 → ¬ e12 → ¬ e14 → ¬ e15 → ¬ e17 → p0)
    (cut_1_0 : ¬ e0 → ¬ e1 → ¬ e2 → p1)
    (cut_1_1 : ¬ e2 → ¬ e5 → ¬ e8 → p1)
    (cut_1_2 : ¬ e0 → ¬ e2 → ¬ e7 → ¬ e8 → p1)
    (cut_2_0 : ¬ e3 → ¬ e6 → ¬ e12 → ¬ e13 → ¬ e14 → p2)
    (cut_2_1 : ¬ e3 → ¬ e6 → ¬ e7 → ¬ e8 → ¬ e12 → ¬ e14 → p2)
    (cut_2_2 : ¬ e3 → ¬ e4 → ¬ e5 → ¬ e7 → ¬ e12 → ¬ e15 → ¬ e16 → p2)
    (cut_2_3 : ¬ e3 → ¬ e5 → ¬ e6 → ¬ e7 → ¬ e8 → ¬ e12 → ¬ e16 → p2)
    (cut_2_4 : ¬ e3 → ¬ e4 → ¬ e7 → ¬ e8 → ¬ e12 → ¬ e14 → ¬ e15 → ¬ e17 → p2)
    (cut_2_5 : ¬ e3 → ¬ e5 → ¬ e6 → ¬ e8 → ¬ e12 → ¬ e13 → ¬ e16 → ¬ e17 → p2)
    (cut_3_1 : ¬ e3 → ¬ e5 → ¬ e6 → ¬ e7 → ¬ e8 → ¬ e10 → ¬ e12 → ¬ e16 → p3)
    (cut_3_4 : ¬ e3 → ¬ e5 → ¬ e6 → ¬ e8 → ¬ e10 → ¬ e11 → ¬ e12 → ¬ e13 → ¬ e16 → ¬ e17 → p3)
    (cut_4_6 : ¬ e3 → ¬ e5 → ¬ e6 → ¬ e7 → ¬ e8 → ¬ e10 → ¬ e12 → ¬ e16 → p4)
    (cut_4_8 : ¬ e3 → ¬ e5 → ¬ e6 → ¬ e8 → ¬ e10 → ¬ e11 → ¬ e12 → ¬ e13 → ¬ e16 → ¬ e17 → p4)
    (cut_5_0 : ¬ e0 → ¬ e1 → ¬ e2 → p5)
    (cut_5_1 : ¬ e0 → ¬ e7 → ¬ e10 → p5)
    (cut_5_2 : ¬ e0 → ¬ e1 → ¬ e10 → ¬ e11 → p5)
    (cut_6_1 : ¬ e1 → ¬ e2 → ¬ e3 → ¬ e4 → ¬ e5 → ¬ e9 → ¬ e13 → ¬ e14 → p6)
    (cut_6_2 : ¬ e2 → ¬ e3 → ¬ e4 → ¬ e5 → ¬ e9 → ¬ e11 → ¬ e14 → ¬ e17 → p6)
    (cut_6_3 : ¬ e2 → ¬ e5 → ¬ e9 → ¬ e10 → ¬ e11 → ¬ e14 → ¬ e16 → ¬ e17 → p6)
    (cut_6_5 : ¬ e1 → ¬ e2 → ¬ e4 → ¬ e5 → ¬ e9 → ¬ e10 → ¬ e13 → ¬ e14 → ¬ e15 → ¬ e16 → p6)
    (cut_7_1 : ¬ e1 → ¬ e2 → ¬ e3 → ¬ e4 → ¬ e5 → ¬ e6 → ¬ e13 → ¬ e14 → p7)
    (cut_7_2 : ¬ e1 → ¬ e3 → ¬ e4 → ¬ e5 → ¬ e6 → ¬ e8 → ¬ e13 → ¬ e17 → p7)
    (cut_7_3 : ¬ e1 → ¬ e4 → ¬ e6 → ¬ e7 → ¬ e8 → ¬ e13 → ¬ e15 → ¬ e17 → p7)
    (cut_7_4 : ¬ e0 → ¬ e1 → ¬ e3 → ¬ e5 → ¬ e6 → ¬ e8 → ¬ e12 → ¬ e13 → ¬ e16 → ¬ e17 → p7)
    (cut_8_0 : ¬ e0 → ¬ e1 → ¬ e2 → ¬ e4 → ¬ e5 → ¬ e7 → ¬ e15 → ¬ e16 → p8)
    (cut_8_1 : ¬ e0 → ¬ e1 → ¬ e2 → ¬ e4 → ¬ e7 → ¬ e8 → ¬ e15 → ¬ e17 → p8)
    (cut_9_0 : ¬ e3 → ¬ e4 → ¬ e5 → ¬ e10 → ¬ e12 → ¬ e15 → ¬ e16 → p9)
    (cut_9_1 : ¬ e5 → ¬ e9 → ¬ e10 → ¬ e11 → ¬ e14 → ¬ e16 → ¬ e17 → p9)
    (cut_9_2 : ¬ e3 → ¬ e5 → ¬ e10 → ¬ e11 → ¬ e12 → ¬ e13 → ¬ e16 → ¬ e17 → p9)
    (cut_9_3 : ¬ e4 → ¬ e5 → ¬ e9 → ¬ e10 → ¬ e13 → ¬ e14 → ¬ e15 → ¬ e16 → p9)
    (cut_11_0 : ¬ e0 → ¬ e1 → ¬ e4 → ¬ e7 → ¬ e10 → ¬ e11 → ¬ e15 → p11)
    (cut_11_3 : ¬ e0 → ¬ e3 → ¬ e4 → ¬ e5 → ¬ e7 → ¬ e10 → ¬ e12 → ¬ e15 → ¬ e16 → p11)
    : ((p0 ∧ ((p1 ∧ p2) ∨ (p3 ∧ p4))) ∨ (p5 ∧ ((p6 ∧ (p7 ∨ p8)) ∨ (p9 ∧ (p7 ∨ p11))))) := by
    exact (Classical.byCases (p := e2)
    (fun h2 => (Classical.byCases (p := e7)
      (fun h7 => (Classical.byCases (p := e12)
        (fun h12 => (Or.inr ⟨(cut_5_2 b0 (fun h1 => b3 h1 h12) (b6 h2) (b38 h2 h7)), (Or.inr ⟨(cut_9_1 (fun h5 => b19 h5 h12) (fun h9 => b24 h9 h12) (b6 h2) (b38 h2 h7) (b25 h12) (b7 h2) (b39 h2 h7)), (Or.inl (cut_7_2 (fun h1 => b3 h1 h12) (fun h3 => b10 h3 h7) (fun h4 => b17 h4 h12) (fun h5 => b19 h5 h12) (fun h6 => b21 h6 h7) (b37 h2 h7) (b23 h7) (b39 h2 h7)))⟩)⟩))
        (fun n12 => (Classical.byCases (p := e1)
          (fun h1 => (Or.inl ⟨(cut_0_1 b0 (fun h3 => b10 h3 h7) (b2 h1) (fun h5 => b28 h1 h5 h7) n12 (b4 h1) (b7 h2)), (Or.inr ⟨(cut_3_4 (fun h3 => b10 h3 h7) (fun h5 => b28 h1 h5 h7) (fun h6 => b21 h6 h7) (b37 h2 h7) (b6 h2) (b38 h2 h7) n12 (b23 h7) (b7 h2) (b39 h2 h7)), (cut_4_8 (fun h3 => b10 h3 h7) (fun h5 => b28 h1 h5 h7) (fun h6 => b21 h6 h7) (b37 h2 h7) (b6 h2) (b38 h2 h7) n12 (b23 h7) (b7 h2) (b39 h2 h7))⟩)⟩))
          (fun n1 => (Or.inr ⟨(cut_5_2 b0 n1 (b6 h2) (b38 h2 h7)), (Or.inr ⟨(cut_9_2 (fun h3 => b10 h3 h7) (b5 h2) (b6 h2) (b38 h2 h7) n12 (b23 h7) (b7 h2) (b39 h2 h7)), (Or.inl (cut_7_4 b0 n1 (fun h3 => b10 h3 h7) (b5 h2) (fun h6 => b21 h6 h7) (b37 h2 h7) n12 (b23 h7) (b7 h2) (b39 h2 h7)))⟩)⟩))))))
      (fun n7 => (Classical.byCases (p := e3)
        (fun h3 => (Classical.byCases (p := e11)
          (fun h11 => (Or.inr ⟨(cut_5_1 b0 n7 (b12 h3)), (Or.inr ⟨(cut_9_3 (b8 h3) (b9 h3) (b11 h3) (b12 h3) (b42 h3 h11) (b13 h3) (b14 h3) (b15 h3)), (Or.inl (cut_7_3 (fun h1 => b1 h1 h3) (b8 h3) (y1 h2 h11) n7 (fun h8 => y0 h8 h11) (b42 h3 h11) (b14 h3) (b60 h2 h3 h11)))⟩)⟩))
          (fun n11 => (Classical.byCases (p := e13)
            (fun h13 => (Or.inr ⟨(cut_5_1 b0 n7 (b12 h3)), (Or.inr ⟨(cut_9_1 (b9 h3) (b11 h3) (b12 h3) n11 (b13 h3) (b15 h3) (b43 h3 h13)), (Or.inr (cut_11_0 b0 (fun h1 => b1 h1 h3) (fun h4 => b18 h4 h13) n7 (b12 h3) n11 (b26 h13)))⟩)⟩))
            (fun n13 => (Or.inr ⟨(cut_5_1 b0 n7 (b12 h3)), (Or.inr ⟨(cut_9_3 (b8 h3) (b9 h3) (b11 h3) (b12 h3) n13 (b13 h3) (b14 h3) (b15 h3)), (Or.inr (cut_11_0 b0 (fun h1 => b1 h1 h3) (b8 h3) n7 (b12 h3) n11 (b14 h3)))⟩)⟩))))))
        (fun n3 => (Classical.byCases (p := e12)
          (fun h12 => (Classical.byCases (p := e11)
            (fun h11 => (Or.inr ⟨(cut_5_1 b0 n7 (b6 h2)), (Or.inr ⟨(cut_9_3 (fun h4 => b17 h4 h12) (fun h5 => b19 h5 h12) (fun h9 => b24 h9 h12) (b6 h2) (b56 h11 h12) (b25 h12) (b61 h2 h11 h12) (b7 h2)), (Or.inl (cut_7_3 (fun h1 => b3 h1 h12) (fun h4 => b17 h4 h12) (y1 h2 h11) n7 (fun h8 => y0 h8 h11) (b56 h11 h12) (b61 h2 h11 h12) (b62 h2 h11 h12)))⟩)⟩))
            (fun n11 => (Classical.byCases (p := e15)
              (fun h15 => (Or.inr ⟨(cut_5_1 b0 n7 (b6 h2)), (Or.inr ⟨(cut_9_1 (fun h5 => b19 h5 h12) (fun h9 => b24 h9 h12) (b6 h2) n11 (b25 h12) (b7 h2) (b41 h2 h15)), (Or.inl (cut_7_2 (fun h1 => b4 h1 h15) n3 (fun h4 => b17 h4 h12) (fun h5 => b19 h5 h12) (fun h6 => b22 h6 h15) (fun h8 => b40 h2 h8 h15) (fun h13 => b26 h13 h15) (b41 h2 h15)))⟩)⟩))
              (fun n15 => (Classical.byCases (p := e13)
                (fun h13 => (Or.inr ⟨(cut_5_1 b0 n7 (b6 h2)), (Or.inr ⟨(cut_9_1 (fun h5 => b19 h5 h12) (fun h9 => b24 h9 h12) (b6 h2) n11 (b25 h12) (b7 h2) (b57 h12 h13)), (Or.inr (cut_11_0 b0 (fun h1 => b3 h1 h12) (fun h4 => b18 h4 h13) n7 (b6 h2) n11 n15))⟩)⟩))
                (fun n13 => (Or.inr ⟨(cut_5_1 b0 n7 (b6 h2)), (Or.inr ⟨(cut_9_3 (fun h4 => b17 h4 h12) (fun h5 => b19 h5 h12) (fun h9 => b24 h9 h12) (b6 h2) n13 (b25 h12) n15 (b7 h2)), (Or.inr (cut_11_0 b0 (fun h1 => b3 h1 h12) (fun h4 => b17 h4 h12) n7 (b6 h2) n11 n15))⟩)⟩))))))))
          (fun n12 => (Classical.byCases (p := e4)
            (fun h4 => (Or.inl ⟨(cut_0_2 b0 (fun h1 => b2 h1 h4) n3 (b5 h2) n12 (b18 h4) (b7 h2) (b36 h2 h4)), (Or.inr ⟨(cut_3_1 n3 (b5 h2) (b16 h4) n7 (b35 h2 h4) (b6 h2) n12 (b7 h2)), (cut_4_6 n3 (b5 h2) (b16 h4) n7 (b35 h2 h4) (b6 h2) n12 (b7 h2))⟩)⟩))
            (fun n4 => (Classical.byCases (p := e15)
              (fun h15 => (Or.inl ⟨(cut_0_2 b0 (fun h1 => b4 h1 h15) n3 (b5 h2) n12 (fun h13 => b26 h13 h15) (b7 h2) (b41 h2 h15)), (Or.inr ⟨(cut_3_1 n3 (b5 h2) (fun h6 => b22 h6 h15) n7 (fun h8 => b40 h2 h8 h15) (b6 h2) n12 (b7 h2)), (cut_4_6 n3 (b5 h2) (fun h6 => b22 h6 h15) n7 (fun h8 => b40 h2 h8 h15) (b6 h2) n12 (b7 h2))⟩)⟩))
              (fun n15 => (Or.inr ⟨(cut_5_1 b0 n7 (b6 h2)), (Or.inr ⟨(cut_9_0 n3 n4 (b5 h2) (b6 h2) n12 n15 (b7 h2)), (Or.inr (cut_11_3 b0 n3 n4 (b5 h2) n7 (b6 h2) n12 n15 (b7 h2)))⟩)⟩))))))))))))
    (fun n2 => (Classical.byCases (p := e1)
      (fun h1 => (Classical.byCases (p := e7)
        (fun h7 => (Classical.byCases (p := e14)
          (fun h14 => (Or.inl ⟨(cut_0_1 b0 (fun h3 => b13 h3 h14) (b2 h1) (fun h5 => b28 h1 h5 h7) (fun h12 => b25 h12 h14) (b4 h1) (b27 h14)), (Or.inl ⟨(cut_1_1 n2 (fun h5 => b28 h1 h5 h7) (fun h8 => b52 h7 h8 h14)), (cut_2_5 (fun h3 => b13 h3 h14) (fun h5 => b28 h1 h5 h7) (fun h6 => b21 h6 h7) (fun h8 => b52 h7 h8 h14) (fun h12 => b25 h12 h14) (b23 h7) (b27 h14) (b53 h7 h14))⟩)⟩))
          (fun n14 => (Classical.byCases (p := e16)
            (fun h16 => (Or.inl ⟨(cut_0_3 b0 n2 (fun h3 => b15 h3 h16) (b2 h1) (b3 h1) n14 (b4 h1) (b34 h1 h16)), (Or.inl ⟨(cut_1_1 n2 (fun h5 => b28 h1 h5 h7) (fun h8 => b33 h1 h8 h16)), (cut_2_0 (fun h3 => b15 h3 h16) (fun h6 => b21 h6 h7) (b3 h1) (b23 h7) n14)⟩)⟩))
            (fun n16 => (Or.inl ⟨(cut_0_1 b0 (fun h3 => b10 h3 h7) (b2 h1) (fun h5 => b28 h1 h5 h7) (b3 h1) (b4 h1) n16), (Or.inl ⟨(cut_1_1 n2 (fun h5 => b28 h1 h5 h7) (b31 h1 h7)), (cut_2_0 (fun h3 => b10 h3 h7) (fun h6 => b21 h6 h7) (b3 h1) (b23 h7) n14)⟩)⟩))))))
        (fun n7 => (Classical.byCases (p := e8)
          (fun h8 => (Or.inr ⟨(cut_5_1 b0 n7 (b32 h1 h8)), (Or.inr ⟨(cut_9_0 (b1 h1) (b2 h1) (fun h5 => b29 h1 h5 h8) (b32 h1 h8) (b3 h1) (b4 h1) (b33 h1 h8)), (Or.inr (cut_11_3 b0 (b1 h1) (b2 h1) (fun h5 => b29 h1 h5 h8) n7 (b32 h1 h8) (b3 h1) (b4 h1) (b33 h1 h8)))⟩)⟩))
          (fun n8 => (Classical.byCases (p := e5)
            (fun h5 => (Or.inl ⟨(cut_0_3 b0 n2 (fun h3 => b9 h3 h5) (b2 h1) (b19 h5) (b20 h5) (b4 h1) (b30 h1 h5)), (Or.inl ⟨(cut_1_2 b0 n2 n7 n8), (cut_2_4 (fun h3 => b9 h3 h5) (b2 h1) n7 n8 (b19 h5) (b20 h5) (b4 h1) (b30 h1 h5))⟩)⟩))
            (fun n5 => (Classical.byCases (p := e16)
              (fun h16 => (Or.inl ⟨(cut_0_3 b0 n2 (fun h3 => b15 h3 h16) (b2 h1) (b3 h1) (fun h14 => b27 h14 h16) (b4 h1) (b34 h1 h16)), (Or.inl ⟨(cut_1_1 n2 n5 n8), (cut_2_4 (fun h3 => b15 h3 h16) (b2 h1) n7 n8 (b3 h1) (fun h14 => b27 h14 h16) (b4 h1) (b34 h1 h16))⟩)⟩))
              (fun n16 => (Or.inl ⟨(cut_0_1 b0 (b1 h1) (b2 h1) n5 (b3 h1) (b4 h1) n16), (Or.inl ⟨(cut_1_1 n2 n5 n8), (cut_2_2 (b1 h1) (b2 h1) n5 n7 (b3 h1) (b4 h1) n16)⟩)⟩))))))))))
      (fun n1 => (Classical.byCases (p := e7)
        (fun h7 => (Classical.byCases (p := e14)
          (fun h14 => (Or.inl ⟨(cut_0_2 b0 n1 (fun h3 => b13 h3 h14) (fun h5 => b20 h5 h14) (fun h12 => b25 h12 h14) (b23 h7) (b27 h14) (b53 h7 h14)), (Or.inl ⟨(cut_1_0 b0 n1 n2), (cut_2_5 (fun h3 => b13 h3 h14) (fun h5 => b20 h5 h14) (fun h6 => b21 h6 h7) (fun h8 => b52 h7 h8 h14) (fun h12 => b25 h12 h14) (b23 h7) (b27 h14) (b53 h7 h14))⟩)⟩))
          (fun n14 => (Classical.byCases (p := e12)
            (fun h12 => (Or.inr ⟨(cut_5_0 b0 n1 n2), (Or.inl ⟨(cut_6_1 n1 n2 (fun h3 => b10 h3 h7) (fun h4 => b17 h4 h12) (fun h5 => b19 h5 h12) (fun h9 => b24 h9 h12) (b23 h7) n14), (Or.inl (cut_7_1 n1 n2 (fun h3 => b10 h3 h7) (fun h4 => b17 h4 h12) (fun h5 => b19 h5 h12) (fun h6 => b21 h6 h7) (b23 h7) n14))⟩)⟩))
            (fun n12 => (Or.inl ⟨(cut_0_0 b0 n1 n2 (fun h3 => b10 h3 h7) n12 (b23 h7) n14), (Or.inl ⟨(cut_1_0 b0 n1 n2), (cut_2_0 (fun h3 => b10 h3 h7) (fun h6 => b21 h6 h7) n12 (b23 h7) n14)⟩)⟩))))))
        (fun n7 => (Classical.byCases (p := e8)
          (fun h8 => (Classical.byCases (p := e10)
            (fun h10 => (Classical.byCases (p := e14)
              (fun h14 => (Or.inl ⟨(cut_0_1 b0 (fun h3 => b13 h3 h14) (fun h4 => b44 h4 h8 h14) (fun h5 => b20 h5 h14) (fun h12 => b25 h12 h14) (b55 h8 h14) (b27 h14)), (Or.inl ⟨(cut_1_0 b0 n1 n2), (cut_2_2 (fun h3 => b13 h3 h14) (fun h4 => b44 h4 h8 h14) (fun h5 => b20 h5 h14) n7 (fun h12 => b25 h12 h14) (b55 h8 h14) (b27 h14))⟩)⟩))
              (fun n14 => (Classical.byCases (p := e13)
                (fun h13 => (Classical.byCases (p := e12)
                  (fun h12 => (Or.inr ⟨(cut_5_0 b0 n1 n2), (Or.inl ⟨(cut_6_2 n2 (fun h3 => b12 h3 h10) (fun h4 => b18 h4 h13) (fun h5 => b48 h5 h8 h13) (fun h9 => b24 h9 h12) (y0 h8) n14 (b57 h12 h13)), (Or.inr (cut_8_0 b0 n1 n2 (fun h4 => b18 h4 h13) (fun h5 => b48 h5 h8 h13) n7 (b26 h13) (b54 h8 h13)))⟩)⟩))
                  (fun n12 => (Or.inl ⟨(cut_0_1 b0 (fun h3 => b12 h3 h10) (fun h4 => b18 h4 h13) (fun h5 => b48 h5 h8 h13) n12 (b26 h13) (b54 h8 h13)), (Or.inl ⟨(cut_1_0 b0 n1 n2), (cut_2_2 (fun h3 => b12 h3 h10) (fun h4 => b18 h4 h13) (fun h5 => b48 h5 h8 h13) n7 n12 (b26 h13) (b54 h8 h13))⟩)⟩))))
                (fun n13 => (Classical.byCases (p := e12)
                  (fun h12 => (Classical.byCases (p := e6)
                    (fun h6 => (Or.inr ⟨(cut_5_0 b0 n1 n2), (Or.inl ⟨(cut_6_1 n1 n2 (fun h3 => b12 h3 h10) (fun h4 => b17 h4 h12) (fun h5 => b46 h5 h6 h8) (fun h9 => b24 h9 h12) n13 n14), (Or.inr (cut_8_0 b0 n1 n2 (fun h4 => b17 h4 h12) (fun h5 => b46 h5 h6 h8) n7 (b22 h6) (b50 h6 h8)))⟩)⟩))
                    (fun n6 => (Or.inr ⟨(cut_5_0 b0 n1 n2), (Or.inl ⟨(cut_6_1 n1 n2 (fun h3 => b12 h3 h10) (fun h4 => b17 h4 h12) (fun h5 => b19 h5 h12) (fun h9 => b24 h9 h12) n13 n14), (Or.inl (cut_7_1 n1 n2 (fun h3 => b12 h3 h10) (fun h4 => b17 h4 h12) (fun h5 => b19 h5 h12) n6 n13 n14))⟩)⟩))))
                  (fun n12 => (Classical.byCases (p := e6)
                    (fun h6 => (Or.inl ⟨(cut_0_0 b0 n1 n2 (fun h3 => b12 h3 h10) n12 n13 n14), (Or.inl ⟨(cut_1_0 b0 n1 n2), (cut_2_2 (fun h3 => b12 h3 h10) (fun h4 => b16 h4 h6) (fun h5 => b46 h5 h6 h8) n7 n12 (b22 h6) (b50 h6 h8))⟩)⟩))
                    (fun n6 => (Or.inl ⟨(cut_0_0 b0 n1 n2 (fun h3 => b12 h3 h10) n12 n13 n14), (Or.inl ⟨(cut_1_0 b0 n1 n2), (cut_2_0 (fun h3 => b12 h3 h10) n6 n12 n13 n14)⟩)⟩))))))))))
            (fun n10 => (Classical.byCases (p := e4)
              (fun h4 => (Or.inl ⟨(cut_0_0 b0 n1 n2 (fun h3 => b8 h3 h4) (b17 h4) (b18 h4) (b44 h4 h8)), (Or.inl ⟨(cut_1_0 b0 n1 n2), (cut_2_0 (fun h3 => b8 h3 h4) (b16 h4) (b17 h4) (b18 h4) (b44 h4 h8))⟩)⟩))
              (fun n4 => (Classical.byCases (p := e5)
                (fun h5 => (Or.inl ⟨(cut_0_0 b0 n1 n2 (fun h3 => b9 h3 h5) (b19 h5) (b48 h5 h8) (b20 h5)), (Or.inl ⟨(cut_1_0 b0 n1 n2), (cut_2_0 (fun h3 => b9 h3 h5) (fun h6 => b46 h5 h6 h8) (b19 h5) (b48 h5 h8) (b20 h5))⟩)⟩))
                (fun n5 => (Classical.byCases (p := e15)
                  (fun h15 => (Classical.byCases (p := e12)
                    (fun h12 => (Or.inr ⟨(cut_5_0 b0 n1 n2), (Or.inl ⟨(cut_6_1 n1 n2 (fun h3 => b14 h3 h15) n4 n5 (fun h9 => b24 h9 h12) (fun h13 => b26 h13 h15) (fun h14 => b55 h8 h14 h15)), (Or.inl (cut_7_1 n1 n2 (fun h3 => b14 h3 h15) n4 n5 (fun h6 => b22 h6 h15) (fun h13 => b26 h13 h15) (fun h14 => b55 h8 h14 h15)))⟩)⟩))
                    (fun n12 => (Or.inl ⟨(cut_0_0 b0 n1 n2 (fun h3 => b14 h3 h15) n12 (fun h13 => b26 h13 h15) (fun h14 => b55 h8 h14 h15)), (Or.inl ⟨(cut_1_0 b0 n1 n2), (cut_2_0 (fun h3 => b14 h3 h15) (fun h6 => b22 h6 h15) n12 (fun h13 => b26 h13 h15) (fun h14 => b55 h8 h14 h15))⟩)⟩))))
                  (fun n15 => (Classical.byCases (p := e16)
                    (fun h16 => (Classical.byCases (p := e12)
                      (fun h12 => (Or.inr ⟨(cut_5_0 b0 n1 n2), (Or.inl ⟨(cut_6_1 n1 n2 (fun h3 => b15 h3 h16) n4 n5 (fun h9 => b24 h9 h12) (fun h13 => b54 h8 h13 h16) (fun h14 => b27 h14 h16)), (Or.inl (cut_7_1 n1 n2 (fun h3 => b15 h3 h16) n4 n5 (fun h6 => b50 h6 h8 h16) (fun h13 => b54 h8 h13 h16) (fun h14 => b27 h14 h16)))⟩)⟩))
                      (fun n12 => (Or.inl ⟨(cut_0_0 b0 n1 n2 (fun h3 => b15 h3 h16) n12 (fun h13 => b54 h8 h13 h16) (fun h14 => b27 h14 h16)), (Or.inl ⟨(cut_1_0 b0 n1 n2), (cut_2_0 (fun h3 => b15 h3 h16) (fun h6 => b50 h6 h8 h16) n12 (fun h13 => b54 h8 h13 h16) (fun h14 => b27 h14 h16))⟩)⟩))))
                    (fun n16 => (Classical.byCases (p := e3)
                      (fun h3 => (Classical.byCases (p := e13)
                        (fun h13 => (Or.inr ⟨(cut_5_0 b0 n1 n2), (Or.inl ⟨(cut_6_3 n2 n5 (b11 h3) n10 (y0 h8) (b13 h3) n16 (b43 h3 h13)), (Or.inr (cut_8_0 b0 n1 n2 n4 n5 n7 n15 n16))⟩)⟩))
                        (fun n13 => (Or.inr ⟨(cut_5_0 b0 n1 n2), (Or.inr ⟨(cut_9_3 n4 n5 (b11 h3) n10 n13 (b13 h3) n15 n16), (Or.inr (cut_11_0 b0 n1 n4 n7 n10 (y0 h8) n15))⟩)⟩))))
                      (fun n3 => (Classical.byCases (p := e12)
                        (fun h12 => (Classical.byCases (p := e13)
                          (fun h13 => (Or.inr ⟨(cut_5_0 b0 n1 n2), (Or.inl ⟨(cut_6_2 n2 n3 n4 n5 (fun h9 => b24 h9 h12) (y0 h8) (b25 h12) (b57 h12 h13)), (Or.inr (cut_8_0 b0 n1 n2 n4 n5 n7 n15 n16))⟩)⟩))
                          (fun n13 => (Or.inr ⟨(cut_5_0 b0 n1 n2), (Or.inl ⟨(cut_6_1 n1 n2 n3 n4 n5 (fun h9 => b24 h9 h12) n13 (b25 h12)), (Or.inr (cut_8_0 b0 n1 n2 n4 n5 n7 n15 n16))⟩)⟩))))
                        (fun n12 => (Or.inl ⟨(cut_0_1 b0 n3 n4 n5 n12 n15 n16), (Or.inl ⟨(cut_1_0 b0 n1 n2), (cut_2_2 n3 n4 n5 n7 n12 n15 n16)⟩)⟩))))))))))))))))
          (fun n8 => (Classical.byCases (p := e5)
            (fun h5 => (Classical.byCases (p := e6)
              (fun h6 => (Or.inl ⟨(cut_0_3 b0 n2 (fun h3 => b9 h3 h5) (fun h4 => b16 h4 h6) (b19 h5) (b20 h5) (b22 h6) (b47 h5 h6)), (Or.inl ⟨(cut_1_0 b0 n1 n2), (cut_2_4 (fun h3 => b9 h3 h5) (fun h4 => b16 h4 h6) n7 n8 (b19 h5) (b20 h5) (b22 h6) (b47 h5 h6))⟩)⟩))
              (fun n6 => (Classical.byCases (p := e13)
                (fun h13 => (Or.inl ⟨(cut_0_3 b0 n2 (fun h3 => b9 h3 h5) (fun h4 => b18 h4 h13) (b19 h5) (b20 h5) (b26 h13) (b49 h5 h13)), (Or.inl ⟨(cut_1_0 b0 n1 n2), (cut_2_1 (fun h3 => b9 h3 h5) n6 n7 n8 (b19 h5) (b20 h5))⟩)⟩))
                (fun n13 => (Or.inl ⟨(cut_0_0 b0 n1 n2 (fun h3 => b9 h3 h5) (b19 h5) n13 (b20 h5)), (Or.inl ⟨(cut_1_0 b0 n1 n2), (cut_2_0 (fun h3 => b9 h3 h5) n6 (b19 h5) n13 (b20 h5))⟩)⟩))))))
            (fun n5 => (Classical.byCases (p := e4)
              (fun h4 => (Classical.byCases (p := e14)
                (fun h14 => (Or.inl ⟨(cut_0_2 b0 n1 (fun h3 => b13 h3 h14) n5 (fun h12 => b25 h12 h14) (b18 h4) (b27 h14) (b45 h4 h14)), (Or.inl ⟨(cut_1_0 b0 n1 n2), (cut_2_3 (fun h3 => b13 h3 h14) n5 (b16 h4) n7 n8 (fun h12 => b25 h12 h14) (b27 h14))⟩)⟩))
                (fun n14 => (Or.inl ⟨(cut_0_0 b0 n1 n2 (fun h3 => b8 h3 h4) (b17 h4) (b18 h4) n14), (Or.inl ⟨(cut_1_0 b0 n1 n2), (cut_2_1 (fun h3 => b8 h3 h4) (b16 h4) n7 n8 (b17 h4) n14)⟩)⟩))))
              (fun n4 => (Classical.byCases (p := e15)
                (fun h15 => (Classical.byCases (p := e12)
                  (fun h12 => (Or.inr ⟨(cut_5_0 b0 n1 n2), (Or.inl ⟨(cut_6_1 n1 n2 (fun h3 => b14 h3 h15) n4 n5 (fun h9 => b24 h9 h12) (fun h13 => b26 h13 h15) (b25 h12)), (Or.inl (cut_7_1 n1 n2 (fun h3 => b14 h3 h15) n4 n5 (fun h6 => b22 h6 h15) (fun h13 => b26 h13 h15) (b25 h12)))⟩)⟩))
                  (fun n12 => (Classical.byCases (p := e14)
                    (fun h14 => (Or.inl ⟨(cut_0_2 b0 n1 (fun h3 => b14 h3 h15) n5 n12 (fun h13 => b26 h13 h15) (b27 h14) (b59 h14 h15)), (Or.inl ⟨(cut_1_0 b0 n1 n2), (cut_2_3 (fun h3 => b14 h3 h15) n5 (fun h6 => b22 h6 h15) n7 n8 n12 (b27 h14))⟩)⟩))
                    (fun n14 => (Or.inl ⟨(cut_0_0 b0 n1 n2 (fun h3 => b14 h3 h15) n12 (fun h13 => b26 h13 h15) n14), (Or.inl ⟨(cut_1_0 b0 n1 n2), (cut_2_1 (fun h3 => b14 h3 h15) (fun h6 => b22 h6 h15) n7 n8 n12 n14)⟩)⟩))))))
                (fun n15 => (Classical.byCases (p := e16)
                  (fun h16 => (Classical.byCases (p := e17)
                    (fun h17 => (Classical.byCases (p := e12)
                      (fun h12 => (Or.inr ⟨(cut_5_0 b0 n1 n2), (Or.inl ⟨(cut_6_1 n1 n2 (fun h3 => b15 h3 h16) n4 n5 (fun h9 => b24 h9 h12) (fun h13 => b58 h13 h16 h17) (fun h14 => b27 h14 h16)), (Or.inl (cut_7_1 n1 n2 (fun h3 => b15 h3 h16) n4 n5 (fun h6 => b51 h6 h16 h17) (fun h13 => b58 h13 h16 h17) (fun h14 => b27 h14 h16)))⟩)⟩))
                      (fun n12 => (Or.inl ⟨(cut_0_0 b0 n1 n2 (fun h3 => b15 h3 h16) n12 (fun h13 => b58 h13 h16 h17) (fun h14 => b27 h14 h16)), (Or.inl ⟨(cut_1_0 b0 n1 n2), (cut_2_1 (fun h3 => b15 h3 h16) (fun h6 => b51 h6 h16 h17) n7 n8 n12 (fun h14 => b27 h14 h16))⟩)⟩))))
                    (fun n17 => (Classical.byCases (p := e12)
                      (fun h12 => (Classical.byCases (p := e11)
                        (fun h11 => (Or.inr ⟨(cut_5_0 b0 n1 n2), (Or.inl ⟨(cut_6_1 n1 n2 (fun h3 => b15 h3 h16) n4 n5 (fun h9 => b24 h9 h12) (b56 h11 h12) (fun h14 => b27 h14 h16)), (Or.inr (cut_8_1 b0 n1 n2 n4 n7 n8 n15 n17))⟩)⟩))
                        (fun n11 => (Or.inr ⟨(cut_5_0 b0 n1 n2), (Or.inl ⟨(cut_6_2 n2 (fun h3 => b15 h3 h16) n4 n5 (fun h9 => b24 h9 h12) n11 (fun h14 => b27 h14 h16) n17), (Or.inr (cut_8_1 b0 n1 n2 n4 n7 n8 n15 n17))⟩)⟩))))
                      (fun n12 => (Or.inl ⟨(cut_0_3 b0 n2 (fun h3 => b15 h3 h16) n4 n12 (fun h14 => b27 h14 h16) n15 n17), (Or.inl ⟨(cut_1_0 b0 n1 n2), (cut_2_4 (fun h3 => b15 h3 h16) n4 n7 n8 n12 (fun h14 => b27 h14 h16) n15 n17)⟩)⟩))))))
                  (fun n16 => (Classical.byCases (p := e3)
                    (fun h3 => (Classical.byCases (p := e13)
                      (fun h13 => (Or.inr ⟨(cut_5_0 b0 n1 n2), (Or.inl ⟨(cut_6_3 n2 n5 (b11 h3) (b12 h3) (fun h11 => b42 h3 h11 h13) (b13 h3) n16 (b43 h3 h13)), (Or.inr (cut_8_0 b0 n1 n2 n4 n5 n7 n15 n16))⟩)⟩))
                      (fun n13 => (Or.inr ⟨(cut_5_0 b0 n1 n2), (Or.inl ⟨(cut_6_5 n1 n2 n4 n5 (b11 h3) (b12 h3) n13 (b13 h3) n15 n16), (Or.inr (cut_8_0 b0 n1 n2 n4 n5 n7 n15 n16))⟩)⟩))))
                    (fun n3 => (Classical.byCases (p := e12)
                      (fun h12 => (Classical.byCases (p := e13)
                          (fun h13 => (Or.inr ⟨(cut_5_0 b0 n1 n2), (Or.inl ⟨(cut_6_2 n2 n3 n4 n5 (fun h9 => b24 h9 h12) (fun h11 => b56 h11 h12 h13) (b25 h12) (b57 h12 h13)), (Or.inr (cut_8_0 b0 n1 n2 n4 n5 n7 n15 n16))⟩)⟩))
                          (fun n13 => (Or.inr ⟨(cut_5_0 b0 n1 n2), (Or.inl ⟨(cut_6_1 n1 n2 n3 n4 n5 (fun h9 => b24 h9 h12) n13 (b25 h12)), (Or.inr (cut_8_0 b0 n1 n2 n4 n5 n7 n15 n16))⟩)⟩))))
                      (fun n12 => (Or.inl ⟨(cut_0_1 b0 n3 n4 n5 n12 n15 n16), (Or.inl ⟨(cut_1_0 b0 n1 n2), (cut_2_2 n3 n4 n5 n7 n12 n15 n16)⟩)⟩)))))))))))))))))))))
end


theorem necessary : Formula.Necessary F C := by
  intro n G ha r hr hv
  have rank : ∃ ρ : Fin n → ℕ, ∀ a b, D G r a b → ρ (r a) < ρ (r b) := by
    obtain ⟨ρ,hρ⟩ := ha
    exact ⟨ρ,fun _ _ d => Path.rank d hρ⟩
  obtain ⟨ρ,hρ⟩ := rank
  have y0 : D G r 2 3 → D G r 3 2 → False :=
    fun a b => lt_asymm (hρ _ _ a) (hρ _ _ b)
  have y1 : D G r 0 3 → D G r 3 2 → D G r 2 0 → False :=
    fun a b c => lt_asymm (lt_trans (hρ _ _ a) (hρ _ _ b)) (hρ _ _ c)
  exact combine
    (D G r 0 1) (D G r 0 2) (D G r 0 3) (D G r 1 0)
    (D G r 1 2) (D G r 1 3) (D G r 2 0) (D G r 2 1)
    (D G r 2 3) (D G r 3 0) (D G r 3 1) (D G r 3 2)
    (Fork G r 0 1) (Fork G r 0 2) (Fork G r 0 3) (Fork G r 1 2)
    (Fork G r 1 3) (Fork G r 2 3)
    (Crit.Holds G r (.dsep ⟨[], []⟩ [0] [1] [2, 3]))
    (Crit.Holds G r (.dsep ⟨[0], []⟩ [0] [3] []))
    (Crit.Holds G r (.dsep ⟨[], [0]⟩ [0] [1] [3]))
    (Crit.Holds G r (.dsep ⟨[], []⟩ [1] [3] [0]))
    (Crit.Holds G r (.dsep ⟨[], [0]⟩ [0] [1] []))
    (Crit.Holds G r (.dsep ⟨[0], []⟩ [0] [1] []))
    (Crit.Holds G r (.dsep ⟨[], []⟩ [0] [3] [2]))
    (Crit.Holds G r (.dsep ⟨[], []⟩ [0] [2] [3]))
    (Crit.Holds G r (.dsep ⟨[], []⟩ [1] [2] [3]))
    (Crit.Holds G r (.dsep ⟨[], []⟩ [1] [3] [2, 0]))
    (Crit.Holds G r (.dsep ⟨[], []⟩ [1] [2] []))
    (bad0 ha hr hv) (bad1 ha hr hv) (bad2 ha hr hv) (bad3 ha hr hv)
    (bad4 ha hr hv) (bad5 ha hr hv) (bad6 ha hr hv) (bad7 ha hr hv)
    (bad8 ha hr hv) (bad9 ha hr hv) (bad10 ha hr hv) (bad11 ha hr hv)
    (bad12 ha hr hv) (bad13 ha hr hv) (bad14 ha hr hv) (bad15 ha hr hv)
    (bad16 ha hr hv) (bad17 ha hr hv) (bad18 ha hr hv) (bad19 ha hr hv)
    (bad20 ha hr hv) (bad21 ha hr hv) (bad22 ha hr hv) (bad23 ha hr hv)
    (bad24 ha hr hv) (bad25 ha hr hv) (bad26 ha hr hv) (bad27 ha hr hv)
    (bad28 ha hr hv) (bad29 ha hr hv) (bad30 ha hr hv) (bad31 ha hr hv)
    (bad32 ha hr hv) (bad33 ha hr hv) (bad34 ha hr hv) (bad35 ha hr hv)
    (bad36 ha hr hv) (bad37 ha hr hv) (bad38 ha hr hv) (bad39 ha hr hv)
    (bad40 ha hr hv) (bad41 ha hr hv) (bad42 ha hr hv) (bad43 ha hr hv)
    (bad44 ha hr hv) (bad45 ha hr hv) (bad46 ha hr hv) (bad47 ha hr hv)
    (bad48 ha hr hv) (bad49 ha hr hv) (bad50 ha hr hv) (bad51 ha hr hv)
    (bad52 ha hr hv) (bad53 ha hr hv) (bad54 ha hr hv) (bad55 ha hr hv)
    (bad56 ha hr hv) (bad57 ha hr hv) (bad58 ha hr hv) (bad59 ha hr hv)
    (bad60 ha hr hv) (bad61 ha hr hv) (bad62 ha hr hv)
    y0 y1
    (cut_0_0 (G := G) hr) (cut_0_1 (G := G) hr) (cut_0_2 (G := G) hr) (cut_0_3 (G := G) hr)
    (cut_1_0 (G := G) hr) (cut_1_1 (G := G) hr) (cut_1_2 (G := G) hr) (cut_2_0 (G := G) hr)
    (cut_2_1 (G := G) hr) (cut_2_2 (G := G) hr) (cut_2_3 (G := G) hr) (cut_2_4 (G := G) hr)
    (cut_2_5 (G := G) hr) (cut_3_1 (G := G) hr) (cut_3_4 (G := G) hr) (cut_4_6 (G := G) hr)
    (cut_4_8 (G := G) hr) (cut_5_0 (G := G) hr) (cut_5_1 (G := G) hr) (cut_5_2 (G := G) hr)
    (cut_6_1 (G := G) hr) (cut_6_2 (G := G) hr) (cut_6_3 (G := G) hr) (cut_6_5 (G := G) hr)
    (cut_7_1 (G := G) hr) (cut_7_2 (G := G) hr) (cut_7_3 (G := G) hr) (cut_7_4 (G := G) hr)
    (cut_8_0 (G := G) hr) (cut_8_1 (G := G) hr) (cut_9_0 (G := G) hr) (cut_9_1 (G := G) hr)
    (cut_9_2 (G := G) hr) (cut_9_3 (G := G) hr) (cut_11_0 (G := G) hr) (cut_11_3 (G := G) hr)

end IdTheory.Discovered.Shape42

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape42.F IdTheory.Discovered.Shape42.C :=
  IdTheory.Discovered.Shape42.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape42.F IdTheory.Discovered.Shape42.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape42.necessary

#print axioms IdTheory.Discovered.Shape42.necessary
