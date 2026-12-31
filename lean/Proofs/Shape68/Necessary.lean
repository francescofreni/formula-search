import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape68

open IdTheory Finset

/-- The shape: (sum_{a} P(a) ((sum_{b} P(b | a) P(t | a, y) P(y | b))) / ((sum_{b, y} P(b | a) P(t | a, y) P(y | b)))). -/
def F : Formula (Fin 4) := (.sum {2} (.mul (.prob 2 ∅) (.div (.sum {3} (.mul (.prob 3 {2}) (.mul (.prob 0 {1, 2}) (.prob 1 {3})))) (.sum {1, 3} (.mul (.prob 3 {2}) (.mul (.prob 0 {1, 2}) (.prob 1 {3})))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {A} in G)) ∨ (({A} ⊥ {Y} | {B} in G) ∧ ((¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G[under T])) ∨ (({A} ⊥ {Y} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])))) ∨ (({T} ⊥ {A} | {Y} in G) ∧ (({A} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {B} | {} in G)) ∧ ({T} ⊥ {Y} | {} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [1] [2])) (.or (.and (.dsep ⟨[], []⟩ [2] [1] [3]) (.or (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [0] [1] [2])) (.and (.dsep ⟨[], []⟩ [2] [1] [0]) (.dsep ⟨[], [0]⟩ [0] [1] [])))) (.and (.dsep ⟨[], []⟩ [0] [2] [1]) (.and (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [1] [3] [])) (.dsep ⟨[], [0]⟩ [0] [1] [])))))
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

/-!
The proof uses two kinds of local information about an arbitrary binding.
A directed path with unbound interior vertices transmits a role bit.
Two such paths from the same unbound source transmit a shared random bit.

The first part proves that validity excludes certain combinations of these
paths. We use binary tables on the roles and finite packets elsewhere.
The second part proves criterion clauses by exhibiting disjoint sets in
the ancestral moral graph. The final case split uses only path and fork
propositions. No bound on the size of the graph is needed.
-/

abbrev R := Fin 4
abbrev Z := R → Bool
abbrev Wire := Sum R Bool
abbrev Plan := R → List Wire
def four {α : Type} (t y a b : α) (i : R) : α :=
  if i = 0 then t else if i = 1 then y else if i = 2 then a else b

-- A plan lists each role's inputs. With k true inputs the probability
-- of true is (1+k)/6. At most four inputs ensures positivity for both bits.
def score (l : List Wire) (u : Wire → Bool) (v : Bool) : ℕ :=
  let k := (l.filter u).length
  if v then 1 + k else 5 - k
def raw (p : Plan) (cut : Bool) (t y a b c d : Bool) : ℕ :=
  let u := Sum.elim (four t y a b) (fun i => if i then c else d)
  (if cut then 1 else score (p 0) u t) * score (p 1) u y *
     score (p 2) u a * score (p 3) u b
def countW (p : Plan) (cut t y a b : Bool) : ℕ :=
  raw p cut t y a b true true + raw p cut t y a b true false +
  (raw p cut t y a b false true + raw p cut t y a b false false)
-- Average over four equally likely noise settings and divide by 6
-- for every role factor. Cutting T drops one of the four factors.
def lawQ (p : Plan) (cut t y a b : Bool) : ℚ :=
  (countW p cut t y a b : ℚ) / (if cut then 864 else 5184)

abbrev Table (K : Type) := Bool → Bool → Bool → Bool → K
def both {K : Type} [Add K] (f : Bool → K) := f true + f false
section
variable {K : Type} [Field K] (w : Table K)
def yab (y a b : Bool) := both fun t => w t y a b
def ab (a b : Bool) := both fun y => yab w y a b
def yb (y b : Bool) := both fun a => yab w y a b
def ma (a : Bool) := both (ab w a)
def mb (b : Bool) := both fun a => ab w a b
def tya (t y a : Bool) := both (w t y a)
def ya (y a : Bool) := both fun t => tya w t y a
def summand (a y b : Bool) :=
  ab w a b / ma w a * (tya w true y a / ya w y a * (yb w y b / mb w b))
def value := both fun a => ma w a / both (ma w) *
  (both (summand w a true) / both fun b => both fun y => summand w a y b)
def target := both fun a => both (w true true a)
end
def Diff (p : Plan) := value (lawQ p false) ≠ target (lawQ p true)
instance (p : Plan) : Decidable (Diff p) := by unfold Diff; infer_instance
theorem cast_diff {p : Plan} (h : Diff p) :
    value (K := ℝ) (fun t y a b => (lawQ p false t y a b : ℝ)) ≠
      target (K := ℝ) (fun t y a b => (lawQ p true t y a b : ℝ)) := by
  have e : (value (K := ℚ) (lawQ p false) : ℝ) ≠ (target (K := ℚ) (lawQ p true) : ℝ) :=
    fun he => h (Rat.cast_injective he)
  simp only [value, target, both, summand, ma, mb, ab, ya, tya, yb, yab,
    Rat.cast_mul, Rat.cast_div, Rat.cast_add] at e ⊢
  exact e

theorem score_pos {l : List Wire} (hl : l.length ≤ 4) (u : Wire → Bool) (v : Bool) :
    0 < score l u v := by
  have := List.length_filter_le u l
  simp only [score]
  split <;> omega

theorem obs_pos {p : Plan} (hl : ∀ i, (p i).length ≤ 4) (t y a b : Bool) :
    0 < (lawQ p false t y a b : ℝ) := by
  have hr : ∀ c d, 0 < raw p false t y a b c d := by
    intro c d
    simp only [raw, Bool.false_eq_true, ite_false]
    repeat' first | apply Nat.mul_pos | exact score_pos (hl _) _ _
  have h : 0 < countW p false t y a b :=
    Nat.add_pos_left (Nat.add_pos_left (hr true true) _) _
  simp only [lawQ, Bool.false_eq_true, ite_false, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_ofNat]
  exact div_pos (Nat.cast_pos.mpr h) (by norm_num)

-- Right continuity at zero, for the perturbation of a finite table.
def Rc (f : ℝ → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ x : ℝ, 0 < x → x < d → |f x - f 0| < e
namespace Rc
variable {f g : ℝ → ℝ}
theorem const (c : ℝ) : Rc (fun _ => c) :=
  fun _ he => ⟨1, one_pos, fun _ _ _ => by simpa using he⟩
theorem arg : Rc (fun x => x) :=
  fun e he => ⟨e, he, fun x hx h => by simpa [abs_of_pos hx] using h⟩
theorem add (hf : Rc f) (hg : Rc g) : Rc (fun x => f x + g x) := by
  intro e he
  obtain ⟨a, ha, h⟩ := hf _ (half_pos he)
  obtain ⟨b, hb, k⟩ := hg _ (half_pos he)
  refine ⟨min a b, lt_min ha hb, fun x hx hx' => ?_⟩
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans_lt (by linarith [h x hx (lt_min_iff.mp hx').1, k x hx (lt_min_iff.mp hx').2])
theorem mul (hf : Rc f) (hg : Rc g) : Rc (fun x => f x * g x) := by
  intro e he
  have u : 0 < |f 0| + 1 := by linarith [abs_nonneg (f 0)]
  have v : 0 < |g 0| + 1 := by linarith [abs_nonneg (g 0)]
  obtain ⟨a, ha, h⟩ := hf _ (lt_min one_pos (div_pos (half_pos he) v))
  obtain ⟨b, hb, k⟩ := hg _ (div_pos (half_pos he) u)
  refine ⟨min a b, lt_min ha hb, fun x hx hx' => ?_⟩
  obtain ⟨i,j⟩ := lt_min_iff.mp (h x hx (lt_min_iff.mp hx').1)
  have q := (lt_div_iff₀ u).mp (k x hx (lt_min_iff.mp hx').2)
  have r := (lt_div_iff₀ v).mp j
  have s : |f x| ≤ |f 0| + 1 := by linarith [abs_sub_abs_le_abs_sub (f x) (f 0)]
  rw [show f x * g x - f 0 * g 0 = (g x - g 0) * f x + (f x - f 0) * g 0 by ring]
  apply (abs_add_le _ _).trans_lt
  rw [abs_mul, abs_mul]
  linarith [mul_le_mul_of_nonneg_left s (abs_nonneg (g x - g 0)), abs_nonneg (f x - f 0)]
theorem inv (hf : Rc f) (h0 : f 0 ≠ 0) : Rc (fun x => (f x)⁻¹) := by
  intro e he
  have u := abs_pos.mpr h0
  obtain ⟨a, ha, h⟩ := hf _ (lt_min (half_pos u) (mul_pos he (mul_pos (half_pos u) u)))
  refine ⟨a, ha, fun x hx hx' => ?_⟩
  obtain ⟨j,k⟩ := lt_min_iff.mp (h x hx hx')
  have s : |f 0| / 2 < |f x| := by
    rw [abs_sub_comm] at j
    linarith [abs_sub_abs_le_abs_sub (f 0) (f x)]
  have w := (half_pos u).trans s
  dsimp only
  rw [← one_div, ← one_div, div_sub_div _ _ (abs_pos.mp w) h0, one_mul, mul_one,
    abs_div, abs_mul, abs_sub_comm, div_lt_iff₀ (mul_pos w u)]
  exact k.trans (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right s u) he)
theorem div (hf : Rc f) (hg : Rc g) (h0 : g 0 ≠ 0) : Rc (fun x => f x / g x) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv h0)
theorem sum {α : Type} (s : Finset α) {p : ℝ → α → ℝ} (h : ∀ i, Rc (fun x => p x i)) :
    Rc (fun x => ∑ i ∈ s, p x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [const]
  | @insert i s hi ih => simp only [sum_insert hi]; exact (h i).add ih
theorem prod {α : Type} (s : Finset α) {p : ℝ → α → ℝ} (h : ∀ i, Rc (fun x => p x i)) :
    Rc (fun x => ∏ i ∈ s, p x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [const]
  | @insert i s hi ih => simp only [prod_insert hi]; exact (h i).mul ih
theorem eq0 (hf : Rc f) (hg : Rc g) (h : ∀ x, 0 < x → x < 1 → f x = g x) :
    f 0 = g 0 := by
  by_contra hn
  have he := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨a, ha, h1⟩ := hf _ (half_pos he)
  obtain ⟨b, hb, h2⟩ := hg _ (half_pos he)
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min one_pos (lt_min ha hb))
  obtain ⟨i,j⟩ := lt_min_iff.mp hx'
  have u := h1 x hx (lt_min_iff.mp j).1
  have v := h2 x hx (lt_min_iff.mp j).2
  rw [← h x hx i] at v
  rw [abs_sub_comm (f x)] at u
  linarith [abs_sub_le (f 0) (f x) (g 0)]
end Rc

def Regular (f : ℝ → ℝ) := Rc f ∧ 0 < f 0
namespace Regular
variable {f g : ℝ → ℝ}
theorem mul (hf : Regular f) (hg : Regular g) : Regular (fun x => f x * g x) :=
  ⟨hf.1.mul hg.1, mul_pos hf.2 hg.2⟩
theorem div (hf : Regular f) (hg : Regular g) : Regular (fun x => f x / g x) :=
  ⟨hf.1.div hg.1 hg.2.ne', div_pos hf.2 hg.2⟩
theorem pair {p : ℝ → Bool → ℝ} (h : ∀ i, Regular (fun x => p x i)) :
    Regular (fun x => both (p x)) :=
  ⟨(h true).1.add (h false).1, add_pos (h true).2 (h false).2⟩
theorem valRc {w : ℝ → Table ℝ} (h : ∀ t y a b, Regular (fun x => w x t y a b)) :
    Rc (fun x => value (w x)) := by
  have h1 (y a b) : Regular (fun x => yab (w x) y a b) := pair fun t => h t y a b
  have h2 (a b) : Regular (fun x => ab (w x) a b) := pair fun y => h1 y a b
  have h3 (a) : Regular (fun x => ma (w x) a) := pair fun b => h2 a b
  have h4 (y b) : Regular (fun x => yb (w x) y b) := pair fun a => h1 y a b
  have h5 (b) : Regular (fun x => mb (w x) b) := pair fun a => h2 a b
  have h6 (t y a) : Regular (fun x => tya (w x) t y a) := pair fun b => h t y a b
  have h7 (y a) : Regular (fun x => ya (w x) y a) := pair fun t => h6 t y a
  have h8 (a y b) : Regular (fun x => summand (w x) a y b) :=
    ((h2 a b).div (h3 a)).mul (((h6 true y a).div (h7 y a)).mul ((h4 y b).div (h5 b)))
  suffices Regular (fun x => value (w x)) from this.1
  unfold value
  apply pair
  intro a
  apply mul
  · exact (h3 a).div (pair h3)
  · apply div
    · exact pair (h8 a true)
    · apply pair
      intro b
      exact pair fun y => h8 a y b
end Regular

-- Relate the small table calculation to Formula.eval by summing over
-- fibers of the role assignment. No restriction is made on the other spaces.
section Observables
variable {n : ℕ} {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  {r : R → Fin n} (hr : Function.Injective r) (e : ∀ i, Bool ≃ V (r i))
  (w : (∀ j, V j) → ℝ)
def view (x : ∀ j, V j) : Z := fun i => (e i).symm (x (r i))
def tab (t y a b : Bool) : ℝ :=
  ∑ x ∈ univ.filter (fun x => view e x = four t y a b), w x
def changeBit (x : ∀ j, V j) (i : R) (b : Bool) := Function.update x (r i) (e i b)

omit [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
include hr in
theorem see (x : ∀ j, V j) (i j : R) (b : Bool) :
    view e (changeBit e x i b) j = if j = i then b else view e x j := by
  by_cases h : j = i
  · subst j; simp [view, changeBit]
  · simp [view, changeBit, h, hr.ne h]

theorem splitM (S : Finset (Fin n)) (i : R) (hi : r i ∉ S) (x : ∀ j, V j) :
    marg w S x = both (fun b => marg w (insert (r i) S) (changeBit e x i b)) := by
  rw [← sum_marg_insert w hi, ← Equiv.sum_comp (e i), Fintype.sum_bool]
  rfl

theorem fullM (x : ∀ j, V j) :
    marg w {r 0,r 1,r 2,r 3} x =
      tab e w (view e x 0) (view e x 1) (view e x 2) (view e x 3) := by
  have h : four (view e x 0) (view e x 1) (view e x 2) (view e x 3) = view e x := by
    funext i
    revert i
    simp [Fin.forall_fin_succ, four]
  unfold tab marg
  rw [h]
  congr 1
  ext z
  simp [funext_iff, Fin.forall_fin_succ, view]
include hr
theorem yabM (x : ∀ j, V j) :
    marg w {r 1,r 2,r 3} x = yab (tab e w) (view e x 1) (view e x 2) (view e x 3) := by
  rw [splitM e w _ 0 (by simp [hr.eq_iff])]
  simp [fullM e w, see hr, both, yab]
theorem abM (x : ∀ j, V j) :
    marg w {r 2,r 3} x = ab (tab e w) (view e x 2) (view e x 3) := by
  rw [splitM e w _ 1 (by simp [hr.eq_iff])]
  simp [yabM hr e w, see hr, both, ab]
theorem ybM (x : ∀ j, V j) :
    marg w {r 1,r 3} x = yb (tab e w) (view e x 1) (view e x 3) := by
  rw [splitM e w _ 2 (by simp [hr.eq_iff])]
  have hs : insert (r 2) ({r 1,r 3} : Finset (Fin n)) = {r 1,r 2,r 3} := by ext; simp; tauto
  simp [hs, yabM hr e w, see hr, both, yb]
theorem maM (x : ∀ j, V j) :
    marg w {r 2} x = ma (tab e w) (view e x 2) := by
  rw [splitM e w _ 3 (by simp [hr.eq_iff])]
  have hs : insert (r 3) ({r 2} : Finset (Fin n)) = {r 2,r 3} := by ext; simp; tauto
  simp [hs, abM hr e w, see hr, both, ma]
theorem mbM (x : ∀ j, V j) :
    marg w {r 3} x = mb (tab e w) (view e x 3) := by
  rw [splitM e w _ 2 (by simp [hr.eq_iff])]
  simp [abM hr e w, see hr, both, mb]
theorem tyaM (x : ∀ j, V j) :
    marg w {r 0,r 1,r 2} x = tya (tab e w) (view e x 0) (view e x 1) (view e x 2) := by
  rw [splitM e w _ 3 (by simp [hr.eq_iff])]
  have hs : insert (r 3) ({r 0,r 1,r 2} : Finset (Fin n)) = {r 0,r 1,r 2,r 3} := by ext; simp; tauto
  simp [hs, fullM e w, see hr, both, tya]
theorem yaM (x : ∀ j, V j) :
    marg w {r 1,r 2} x = ya (tab e w) (view e x 1) (view e x 2) := by
  rw [splitM e w _ 0 (by simp [hr.eq_iff])]
  simp [tyaM hr e w, see hr, both, ya]
theorem allM (x : ∀ j, V j) :
    marg w ∅ x = both (ma (tab e w)) := by
  rw [splitM e w _ 2 (by simp)]
  have hs : insert (r 2) (∅ : Finset (Fin n)) = {r 2} := rfl
  simp [hs, maM hr e w, see hr, both]
theorem tyM (x : ∀ j, V j) :
    marg w {r 0,r 1} x = both (tya (tab e w) (view e x 0) (view e x 1)) := by
  rw [splitM e w _ 2 (by simp [hr.eq_iff])]
  have hs : insert (r 2) ({r 0,r 1} : Finset (Fin n)) = {r 0,r 1,r 2} := by ext; simp; tauto
  simp [hs, tyaM hr e w, see hr, both]

omit hr in
theorem offB (i : R) (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off {r i} x, f z = both fun b => f (changeBit e x i b) := by
  rw [← insert_empty_eq, sum_off_insert (notMem_empty _), off_empty, sum_singleton,
    ← Equiv.sum_comp (e i), Fintype.sum_bool]
  rfl

theorem offBY (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off {r 1,r 3} x, f z =
      both fun b => both fun y => f (changeBit e (changeBit e x 3 b) 1 y) := by
  rw [sum_off_insert (by simp [hr.eq_iff]), offB e]
  have h (z : ∀ j, V j) : (∑ u, f (Function.update z (r 1) u)) =
      both fun y => f (changeBit e z 1 y) := by
    rw [← Equiv.sum_comp (e 1), Fintype.sum_bool]
    rfl
  simp only [h]

theorem observe (x : ∀ j, V j) (ht : view e x 0 = true) (hy : view e x 1 = true) :
    (F.map r).eval w x = value (tab e w) := by
  have hs : ({r 3,r 2} : Finset (Fin n)) = {r 2,r 3} := by ext; simp [or_comm]
  simp only [F, Formula.map, image_insert, image_singleton, image_empty,
    Formula.eval_mul, Formula.eval_sum, Formula.eval_div, Formula.eval_prob, ← off.eq_def,
    offB e, offBY hr e, cond, ← Finset.insert_eq, hs, insert_empty_eq,
    maM hr e, allM hr e, abM hr e, tyaM hr e, yaM hr e, ybM hr e, mbM hr e]
  simp [value, both, summand, see hr, ht, hy]

abbrev CPT (V : Fin n → Type) := ∀ i, (∀ j, V j) → V i → ℝ
def wt (r : R → Fin n) (k : CPT V) (cut : Bool) (x : ∀ j, V j) : ℝ :=
  ∏ i, if cut = true ∧ i = r 0 then 1 else k i x (x i)
theorem intervene {G : Graph (Fin n)} (M : Model G V)
    (x : ∀ j, V j) (ht : view e x 0 = true) (hy : view e x 1 = true) :
    M.effect (r 0) (r 1) x = target (tab e (wt r M.cpt true)) := by
  have h : ∀ z, wt r M.cpt true z = ∏ i ∈ univ \ {r 0}, M.cpt i z (z i) := by
    intro z
    rw [show univ \ {r 0} = (univ.filter fun i => i ≠ r 0) by ext; simp, prod_filter]
    simp [wt, ite_not]
  have he := tyM hr e (wt r M.cpt true) x
  rw [ht, hy] at he
  change _ = both (tya (tab e (wt r M.cpt true)) true true)
  rw [← he]
  simp [Model.effect, marg, Model.doJoint, h, ← sum_filter, filter_filter, and_comm]
end Observables

-- A nonnegative model may have deterministic tables. Mixing each with
-- uniform noise gives a positive model. The role table being positive at
-- zero makes every division in the observed formula continuous there.
section Boundary
variable {n : ℕ} {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  {r : R → Fin n} {G : Graph (Fin n)}

structure Weak (G : Graph (Fin n)) (V : Fin n → Type) [∀ i, Fintype (V i)] where
  k : CPT V
  loc : ∀ i x z, (∀ j ∈ G i, x j = z j) → k i x = k i z
  nn : ∀ i x b, 0 ≤ k i x b
  norm : ∀ i x, ∑ b, k i x b = 1

noncomputable def noisy (M : Weak G V) (d : ℝ) : CPT V :=
  fun i x b => (1 + (-1) * d) * M.k i x b + d / Fintype.card (V i)

theorem boundary (hr : Function.Injective r) (e : ∀ i, Bool ≃ V (r i))
    (M : Weak G V) (x : ∀ j, V j) (ht : view e x 0 = true) (hy : view e x 1 = true)
    (hp : ∀ t y a b, 0 < tab e (wt r M.k false) t y a b)
    (hv : Formula.Valid G V (F.map r) (r 0) (r 1)) :
    value (tab e (wt r M.k false)) = target (tab e (wt r M.k true)) := by
  have hc (i : Fin n) : (0 : ℝ) < Fintype.card (V i) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x i⟩)
  let w := fun d c => tab e (wt r (noisy M d) c)
  have h0 : noisy M 0 = M.k := by funext i z b; simp [noisy]
  have h (c t y a b : Bool) : Rc (fun d => w d c t y a b) := by
    unfold w tab wt
    apply Rc.sum
    intro z
    apply Rc.prod
    intro i
    by_cases hi : c = true ∧ i = r 0
    · simp only [hi]; exact Rc.const _
    · simp only [hi, ite_false, noisy]
      exact (((Rc.const 1).add ((Rc.const (-1)).mul Rc.arg)).mul (Rc.const _)).add
        (Rc.arg.div (Rc.const _) (hc i).ne')
  have h1 : Rc (fun d => value (w d false)) := by
    apply Regular.valRc
    intro t y a b
    exact ⟨h false t y a b, by simp only [w,h0]; exact hp t y a b⟩
  have h2 : Rc (fun d => target (w d true)) :=
    ((h true true true true true).add (h true true true true false)).add
      ((h true true true false true).add (h true true true false false))
  suffices value (w 0 false) = target (w 0 true) by simpa only [w,h0] using this
  apply h1.eq0 h2
  intro d hd hd1
  let N : Model G V := {
    cpt := noisy M d
    local_ := by
      intro i z z' hh
      funext b
      simp [noisy, M.loc i z z' hh]
    pos := by
      intro i z b
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (M.nn i z b))
        (div_pos hd (hc i))
    norm := by
      intro i z
      simp only [noisy, sum_add_distrib, ← mul_sum, M.norm, sum_const, card_univ,
        nsmul_eq_mul, mul_div_cancel₀ _ (hc i).ne']
      ring }
  have he := hv N x
  rw [observe hr e _ x ht hy, intervene hr e N x ht hy] at he
  have hn : wt r (noisy M d) false = N.joint := by
    funext z
    simp [wt, Model.joint, N]
  simp only [w,hn]
  exact he
end Boundary

-- Paths internal to the unbound vertices.
def Hidden {n : ℕ} (r : R → Fin n) (i : Fin n) : Prop := ∀ a, r a ≠ i
instance {n : ℕ} (r : R → Fin n) (i : Fin n) : Decidable (Hidden r i) := by
  unfold Hidden
  infer_instance
theorem bound {n : ℕ} (r : R → Fin n) (a : R) : ¬ Hidden r (r a) := fun h => h a rfl

inductive Path {n : ℕ} (G : Graph (Fin n)) (r : R → Fin n) (s : Fin n) : Fin n → Prop
  | edge {i} : s ∈ G i → Path G r s i
  | more {i j} : Path G r s j → Hidden r j → j ∈ G i → Path G r s i

section
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n} {i j s : Fin n}
theorem Path.prepend (h : Path G r j i) (hj : Hidden r j) (he : s ∈ G j) :
    Path G r s i := by
  induction h with
  | edge e => exact .more (.edge he) hj e
  | more _ hk e ih => exact .more ih hk e
theorem Path.lt (h : Path G r s i) {rank : Fin n → ℕ}
    (hrank : ∀ v, ∀ u ∈ G v, rank u < rank v) : rank s < rank i := by
  induction h with
  | edge e => exact hrank _ _ e
  | more _ _ e ih => exact ih.trans (hrank _ _ e)
theorem Path.last (h : Path G r s i) :
    ∃ j ∈ G i, j = s ∨ Hidden r j ∧ Path G r s j := by
  cases h with
  | edge e => exact ⟨_,e,.inl rfl⟩
  | more h hj e => exact ⟨_,e,.inr ⟨hj,h⟩⟩
end

def Dir {n : ℕ} (G : Graph (Fin n)) (r : R → Fin n) (a b : R) :=
  Path G r (r a) (r b)
def Fork {n : ℕ} (G : Graph (Fin n)) (r : R → Fin n) (a b : R) :=
  ∃ i, Hidden r i ∧ Path G r i (r a) ∧ Path G r i (r b)

-- Each unbound vertex has one bit per possible transmitted signal.
abbrev Packet := Wire → Bool
structure Sim (n : ℕ) where
  G : Graph (Fin n)
  r : R → Fin n
  hr : Function.Injective r
  p : Plan
  short : ∀ a, (p a).length ≤ 4
  src : Bool → Fin n
  wired : ∀ a c, c ∈ p a → match c with
    | .inl b => Dir G r b a
    | .inr d => Hidden r (src d) ∧ Path G r (src d) (r a)

namespace Sim
noncomputable section
open Classical
variable {n : ℕ} (s : Sim n)
def sizes (i : Fin n) := if Hidden s.r i then Fintype.card Packet else Fintype.card Bool
abbrev V (i : Fin n) := Fin (s.sizes i)
abbrev X := ∀ i, s.V i
def er (a : R) : Bool ≃ s.V (s.r a) :=
  Fintype.equivFinOfCardEq (by simp [sizes,bound])
def eh (i : Fin n) (hi : Hidden s.r i) : Packet ≃ s.V i :=
  Fintype.equivFinOfCardEq (by simp [sizes,hi])
def idx (i : Fin n) := Function.invFun s.r i
theorem idx_r (a : R) : s.idx (s.r a) = a := Function.leftInverse_invFun s.hr a

def source : Wire → Fin n := Sum.elim s.r s.src
def live (c : Wire) : Prop := match c with
  | .inl _ => True
  | .inr b => Hidden s.r (s.src b)
def send (x : s.X) (j : Fin n) (c : Wire) : Bool :=
  if h : Hidden s.r j then (s.eh j h).symm (x j) c
  else view s.er x (s.idx j)
def recv (x : s.X) (i : Fin n) (c : Wire) : Bool :=
  if h : s.live c ∧ Path s.G s.r (s.source c) i then
    s.send x h.2.last.choose c else false
-- Copy a signal from a chosen parent, except at the source of a
-- noise bit, where that bit is generated locally.
def packet (x : s.X) (i : Fin n) (u : Bool → Bool) (c : Wire) : Bool :=
  match c with
  | .inl a => s.recv x i (.inl a)
  | .inr b => if s.src b = i then u b else s.recv x i (.inr b)

theorem send_loc (x z : s.X) (j : Fin n) (hj : x j = z j) (c : Wire) :
    s.send x j c = s.send z j c := by
  unfold send
  split
  · rw [hj]
  · rename_i h
    unfold Hidden at h
    push Not at h
    obtain ⟨a, rfl⟩ := h
    rw [idx_r]; simp [view,hj]
theorem recv_loc (x z : s.X) (i : Fin n) (he : ∀ j ∈ s.G i, x j = z j) :
    s.recv x i = s.recv z i := by
  funext c
  unfold recv
  split
  · rename_i h
    exact s.send_loc x z _ (he _ h.2.last.choose_spec.1) _
  · rfl
theorem packet_loc (x z : s.X) (i : Fin n) (he : ∀ j ∈ s.G i, x j = z j) (u : Bool → Bool) :
    s.packet x i u = s.packet z i u := by
  funext c
  cases c <;> simp only [packet, s.recv_loc x z i he]

def state (u : Packet) : s.X := fun i =>
  if h : Hidden s.r i then
    s.eh i h fun c =>
      if s.live c ∧ (s.source c = i ∨ Path s.G s.r (s.source c) i) then u c else false
  else
    let a := s.idx i
    have eq : s.r a = i := Function.invFun_eq (by
      unfold Hidden at h
      push Not at h
      exact h)
    eq ▸ s.er a (u (.inl a))

theorem state_r (u : Packet) (a : R) :
    s.state u (s.r a) = s.er a (u (.inl a)) := by
  simp only [state, dite_eq_right (bound s.r a)]
  suffices ∀ (j : R) (h : s.r j = s.r a), (h ▸ s.er j (u (.inl j)) : s.V (s.r a)) = s.er a (u (.inl a)) from this _ (Function.invFun_eq ⟨a,rfl⟩)
  intro j h
  obtain rfl := s.hr h
  rfl

theorem view_state (u : Packet) (a : R) : view s.er (s.state u) a = u (.inl a) := by
  simp [view, state_r]

theorem send_ok (u : Packet) (j : Fin n) (c : Wire) (hl : s.live c)
    (h : j = s.source c ∨ Hidden s.r j ∧ Path s.G s.r (s.source c) j) :
    s.send (s.state u) j c = u c := by
  by_cases hj : Hidden s.r j
  · have hw : s.source c = j ∨ Path s.G s.r (s.source c) j :=
      h.elim (fun a => .inl a.symm) (fun a => .inr a.2)
    simp [send,hj,state,hl,hw]
  · rw [send, dite_eq_right hj, view_state]
    have he := h.resolve_right (fun a => hj a.1)
    subst j
    cases c with
    | inl a => simp [source,idx_r]
    | inr b => exact False.elim (hj hl)
theorem recv_ok (u : Packet) (i : Fin n) (c : Wire) :
    s.recv (s.state u) i c =
      if s.live c ∧ Path s.G s.r (s.source c) i then u c else false := by
  unfold recv
  split
  · rename_i h
    exact s.send_ok _ _ _ h.1 h.2.last.choose_spec.2
  · rfl

theorem state_h (u : Packet) (i : Fin n) (hi : Hidden s.r i) :
    s.state u i = s.eh i hi (s.packet (s.state u) i (fun b => u (.inr b))) := by
  conv => lhs; unfold state; rw [dite_eq_left hi]
  apply congrArg (s.eh i hi)
  funext c
  cases c with
  | inl a =>
    rw [packet, recv_ok]
    simp only [source, Sum.elim_inl,hi a, false_or]
    congr 1
  | inr b =>
    rw [packet, recv_ok]
    by_cases e : s.src b = i
    · simp [source,live,e,hi]
    · simp only [source, Sum.elim_inr, e, false_or,ite_false]
      congr 1

theorem score_ok (u : Packet) (a : R) (v : Bool) :
    score (s.p a) (s.recv (s.state u) (s.r a)) v = score (s.p a) u v := by
  have he : (s.p a).filter (s.recv (s.state u) (s.r a)) = (s.p a).filter u := by
    apply List.filter_congr
    intro c hc
    rw [recv_ok, ite_eq_left]
    have hw := s.wired a c hc
    cases c with
    | inl b => exact ⟨trivial,hw⟩
    | inr b => exact hw
  simp [score,he]
end
end Sim

-- Averages over the two independent fork bits. For each bit only
-- its source can depend on it when the assignment is held fixed.
abbrev Noise := Bool → Bool
def pairBits (c d : Bool) : Noise := fun i => if i then c else d
noncomputable def avg (f : Bool → ℝ) := (f true + f false) / 2
noncomputable def mean (f : Noise → ℝ) := avg fun c => avg fun d => f (pairBits c d)
theorem mean_const (x : ℝ) : mean (fun _ => x) = x := by unfold mean avg; ring

theorem avg_prod {n : ℕ} (f : Fin n → Bool → ℝ) (j : Fin n)
    (h : ∀ i, i ≠ j → f i true = f i false) :
    ∏ i, avg (f i) = avg fun b => ∏ i, f i b := by
  have he (b) : ∏ i ∈ univ.erase j, f i b = ∏ i ∈ univ.erase j, avg (f i) := by
    refine prod_congr rfl fun i hi => ?_
    cases b <;> unfold avg <;> rw [h i (ne_of_mem_erase hi)] <;> ring
  simp only [avg] at he ⊢
  rw [← prod_erase_mul _ _ (mem_univ j), ← prod_erase_mul _ (fun i => f i true) (mem_univ j),
    ← prod_erase_mul _ (fun i => f i false) (mem_univ j), he true, he false]
  ring

theorem mean_prod {n : ℕ} (f : Fin n → Noise → ℝ) (src : Bool → Fin n)
    (h : ∀ i u v, (∀ b, src b = i → u b = v b) → f i u = f i v) :
    ∏ i, mean (f i) = mean fun u => ∏ i, f i u := by
  unfold mean
  rw [avg_prod _ (src true)]
  · apply congrArg avg
    funext c
    apply avg_prod _ (src false)
    intro i hi
    apply h
    intro b hb
    cases b
    · exact False.elim (hi hb.symm)
    · rfl
  · intro i hi
    apply congrArg avg
    funext d
    apply h
    intro b hb
    cases b
    · rfl
    · exact False.elim (hi hb.symm)

theorem mean_sum {α : Type} (S : Finset α) (f : α → Noise → ℝ) :
    ∑ i ∈ S, mean (f i) = mean fun u => ∑ i ∈ S, f i u := by
  simp only [mean,avg,← sum_div, sum_add_distrib]

namespace Sim
noncomputable section
open Classical
variable {n : ℕ} (s : Sim n)
def roleK (a : R) (x : s.X) (v : s.V (s.r a)) : ℝ :=
  (score (s.p a) (s.recv x (s.r a)) ((s.er a).symm v) : ℝ) / 6

def det (i : Fin n) (x : s.X) (v : s.V i) (u : Noise) : ℝ :=
  if h : Hidden s.r i then
    if v = s.eh i h (s.packet x i u) then 1 else 0
  else
    have eq : s.r (s.idx i) = i := Function.invFun_eq (by
      unfold Hidden at h
      push Not at h
      exact h)
    s.roleK (s.idx i) x (eq.symm ▸ v)

theorem det_r (a : R) (x : s.X) (v : s.V (s.r a)) (u : Noise) :
    s.det (s.r a) x v u = s.roleK a x v := by
  rw [det, dite_eq_right (bound _ _)]
  suffices ∀ (j : R) (h : s.r j = s.r a),
      s.roleK j x (h.symm ▸ v) = s.roleK a x v from
    this _ (Function.invFun_eq ⟨a,rfl⟩)
  intro j h
  obtain rfl := s.hr h
  rfl
theorem det_h (i : Fin n) (hi : Hidden s.r i) (x : s.X) (v : s.V i) (u : Noise) :
    s.det i x v u = if v = s.eh i hi (s.packet x i u) then 1 else 0 := by
  rw [det, dite_eq_left hi]

theorem det_norm (i : Fin n) (x : s.X) (u : Noise) :
    ∑ v, s.det i x v u = 1 := by
  by_cases hi : Hidden s.r i
  · simp [det_h s i hi]
  unfold Hidden at hi
  push Not at hi
  obtain ⟨a,rfl⟩ := hi
  rw [← Equiv.sum_comp (s.er a), Fintype.sum_bool]
  have h := (List.length_filter_le (s.recv x (s.r a)) (s.p a)).trans (s.short a)
  simp [det_r,roleK,score,Nat.cast_sub (show ((s.p a).filter (s.recv x (s.r a))).length ≤ 5 by omega)]
  ring
theorem det_ind (i : Fin n) (x : s.X) (v : s.V i) (u w : Noise)
    (h : ∀ b, s.src b = i → u b = w b) : s.det i x v u = s.det i x v w := by
  have he : s.packet x i u = s.packet x i w := by
    funext c
    cases c with
    | inl => rfl
    | inr b =>
      by_cases hb : s.src b = i
      · simp [packet,hb,h b hb]
      · simp [packet,hb]
  unfold det
  rw [he]

def model : Weak s.G s.V where
  k i x v := mean (s.det i x v)
  loc := by
    intro i x z he
    funext v
    apply congrArg mean
    funext u
    by_cases hi : Hidden s.r i
    · simp only [det_h s i hi, s.packet_loc x z i he]
    unfold Hidden at hi
    push Not at hi
    obtain ⟨a,rfl⟩ := hi
    simp only [det_r,roleK,s.recv_loc x z _ he]
  nn := by
    intro i x v
    have hd (u : Noise) : 0 ≤ s.det i x v u := by
      unfold det roleK
      split_ifs <;> first | exact div_nonneg (Nat.cast_nonneg _) (by norm_num) | norm_num
    have havg (f : Bool → ℝ) (h : ∀ b, 0 ≤ f b) : 0 ≤ avg f :=
      div_nonneg (add_nonneg (h true) (h false)) (by norm_num)
    apply havg
    intro c
    apply havg
    intro d
    exact hd _
  norm := by
    intro i x
    rw [mean_sum]
    simp only [det_norm,mean_const]

def fac (cut : Bool) (x : s.X) (i : Fin n) (u : Noise) :=
  if cut = true ∧ i = s.r 0 then (1 : ℝ) else s.det i x (x i) u
def fixedWt (cut : Bool) (x : s.X) (u : Noise) := ∏ i, s.fac cut x i u
theorem wt_mean (cut : Bool) (x : s.X) :
    wt s.r s.model.k cut x = mean (s.fixedWt cut x) := by
  have he (i : Fin n) : (if cut = true ∧ i = s.r 0 then 1 else s.model.k i x (x i)) =
      mean (s.fac cut x i) := by
    unfold fac
    by_cases h : cut = true ∧ i = s.r 0
    · simp [h,mean_const]
    · simp only [h,ite_false]; rfl
  simp only [wt,he]
  apply mean_prod _ s.src
  intro i u v h
  simp only [fac, s.det_ind i x (x i) u v h]

theorem fac_h (cut : Bool) (x : s.X) (i : Fin n) (hi : Hidden s.r i) (u : Noise) :
    s.fac cut x i u = if x i = s.eh i hi (s.packet x i u) then 1 else 0 := by
  simp [fac, det_h s i hi, (hi 0).symm]

-- Fixing the noise and the role assignment leaves just one possible
-- assignment of packets, by induction on a topological ranking.
theorem fixed_unique (hg : Acyclic s.G) (cut : Bool) (z : Z) (x : s.X) (u : Noise)
    (hx : view s.er x = z) (hw : s.fixedWt cut x u ≠ 0) :
    x = s.state (Sum.elim z u) := by
  obtain ⟨rank, h⟩ := hg
  funext i
  induction i using (measure rank).wf.induction with
  | h i ih =>
    by_cases hi : Hidden s.r i
    · have hne : s.fac cut x i u ≠ 0 :=
        fun he => hw (prod_eq_zero (mem_univ i) he)
      rw [s.fac_h cut x i hi u] at hne
      split at hne
      · rename_i hh
        rw [hh, s.state_h _ i hi, s.packet_loc x (s.state (Sum.elim z u)) i
          (fun j hj => ih j (h i j hj))]
        rfl
      · contradiction
    unfold Hidden at hi
    push Not at hi
    obtain ⟨a,rfl⟩ := hi
    rw [s.state_r]
    exact ((s.er a).symm_apply_eq.mp (congrFun hx a))

theorem fixed_prod (cut : Bool) (z : Z) (u : Noise) :
    s.fixedWt cut (s.state (Sum.elim z u)) u =
    ∏ a : R, if cut = true ∧ a = 0 then (1 : ℝ) else
      (score (s.p a) (Sum.elim z u) (z a) : ℝ) / 6 := by
  let x := s.state (Sum.elim z u)
  unfold fixedWt
  rw [← prod_subset (s₁ := univ.image s.r) (subset_univ _) (f := fun i => s.fac cut x i u)
    (by
      intro i _ hi
      have hh : Hidden s.r i := by simpa [Hidden] using hi
      rw [fac_h s cut x i hh u, ite_eq_left (show x i = s.eh i hh (s.packet x i u) from s.state_h (Sum.elim z u) i hh)]),
    prod_image s.hr.injOn]
  apply prod_congr rfl
  intro a _
  rw [fac,det_r,roleK,score_ok]
  simp only [x,s.hr.eq_iff, state_r,Equiv.symm_apply_apply,Sum.elim_inl]

theorem fixed_sum (hg : Acyclic s.G) (cut : Bool) (z : Z) (u : Noise) :
    ∑ x ∈ univ.filter (fun x => view s.er x = z), s.fixedWt cut x u =
      s.fixedWt cut (s.state (Sum.elim z u)) u := by
  apply sum_eq_single
  · intro x hx hn
    by_contra he
    exact hn (s.fixed_unique hg cut z x u (mem_filter.mp hx).2 he)
  · intro h
    exact False.elim (h (mem_filter.mpr ⟨mem_univ _,funext fun a => s.view_state _ a⟩))

theorem fixed_raw (cut t y a b c d : Bool) :
    s.fixedWt cut (s.state (Sum.elim (four t y a b) (pairBits c d))) (pairBits c d) =
      (raw s.p cut t y a b c d : ℝ) / (if cut then 216 else 1296) := by
  rw [fixed_prod, Fin.prod_univ_four]
  unfold pairBits
  cases cut <;> norm_num [raw, four] <;> ring

theorem tab_eq (hg : Acyclic s.G) (cut : Bool) :
    tab s.er (wt s.r s.model.k cut) =
      fun t y a b => (lawQ s.p cut t y a b : ℝ) := by
  funext t y a b
  unfold tab
  simp only [wt_mean,mean_sum,fixed_sum s hg]
  unfold mean avg
  simp only [fixed_raw,lawQ,countW,Rat.cast_div,Nat.cast_add]
  cases cut <;> norm_num <;> ring

theorem invalid (hg : Acyclic s.G) (hd : Diff s.p) :
    ¬ Formula.ValidAll s.G (F.map s.r) (s.r 0) (s.r 1) := by
  intro hv
  let x := s.state (fun _ => true)
  have h := boundary s.hr s.er s.model x (s.view_state _ 0) (s.view_state _ 1)
    (by rw [s.tab_eq hg]; exact obs_pos s.short) (hv s.sizes)
  rw [s.tab_eq hg,s.tab_eq hg] at h
  exact cast_diff hd h
end
end Sim

-- Parent-closed sets trap every ancestor computed by the framework.
section Separation
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

theorem anc_closed (G : Graph (Fin n)) (S : Finset (Fin n)) (P : Fin n → Prop)
    (hs : ∀ i ∈ S, P i) (hp : ∀ i j, P i → j ∈ G i → P j) :
    ∀ i ∈ ancestors G S, P i := by
  unfold ancestors
  generalize Fintype.card (Fin n) = k
  induction k with
  | zero => exact hs
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro j hj
    rcases mem_union.mp hj with h | h
    · exact ih j h
    simp only [mem_filter] at h
    obtain ⟨i,hi,he⟩ := h.2
    exact hp i j (ih _ hi) he

theorem trapped (G : Graph (Fin n)) (x y : Fin n) (Z : Finset (Fin n))
    (L H : Fin n → Prop)
    (hx : L x) (hy : H y) (hz : ∀ i ∈ Z, L i ∨ H i)
    (hl : ∀ i j, L i → j ∈ G i → j ∉ Z → L j)
    (hh : ∀ i j, H i → j ∈ G i → j ∉ Z → H j)
    (hd : ∀ i, L i → H i → False) : DSepDir G {x} {y} Z := by
  let A := ancestors G ({x} ∪ {y} ∪ Z)
  have ha : ∀ i ∈ A, L i ∨ H i := by
    apply anc_closed
    · intro i hi
      simp only [mem_union,mem_singleton] at hi
      rcases hi with (rfl | rfl) | hi
      · exact .inl hx
      · exact .inr hy
      · exact hz i hi
    intro i j hi he
    by_cases hj : j ∈ Z
    · exact hz j hj
    exact hi.imp (fun h => hl i j h he hj) (fun h => hh i j h he hj)
  have step : ∀ i j, i ∉ Z → L i → j ∉ Z → moralAdj G A i j → L j := by
    rintro i j hi hli hj ⟨_,ha',he|he|⟨k,hk,ei,ej⟩⟩
    · exact hl i j hli he hj
    · exact (ha j ha').resolve_right fun h => hd i hli (hh j i h he hi)
    · have hk' := (ha k hk).resolve_right fun h => hd i hli (hh k i h ei hi)
      exact hl k j hk' ej hj
  have reach (k : ℕ) : ∀ i ∈ (addNeighbours G A Z)^[k] ({x} \ Z), i ∉ Z ∧ L i := by
    induction k with
    | zero =>
      intro i hi
      obtain ⟨he,hz'⟩ := mem_sdiff.mp hi
      exact ⟨hz', (mem_singleton.mp he).symm ▸ hx⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with h | h
      · exact ih j h
      simp only [mem_filter] at h
      obtain ⟨hz',i,hi,he⟩ := h.2
      exact ⟨hz',step i j (ih i hi).1 (ih i hi).2 hz' he⟩
  apply disjoint_left.mpr
  intro i hi hi'
  obtain rfl := mem_singleton.mp (mem_sdiff.mp hi').1
  exact hd _ (reach _ _ hi).2 hy

-- Extend a side of a cut to all unbound vertices with paths into it.
-- Crossings by a single such vertex would witness a forbidden fork.
def zone (G : Graph (Fin n)) (r : R → Fin n) (L : List R) (i : Fin n) : Prop :=
  ∃ a ∈ L, i = r a ∨ Hidden r i ∧ Path G r i (r a)

theorem zone_r (G : Graph (Fin n)) (r : R → Fin n) {L : List R} {a : R} (ha : a ∈ L) :
    zone G r L (r a) := ⟨a,ha,.inl rfl⟩

def Every {α : Type} (P : α → Prop) : List α → Prop
  | [] => True
  | a :: t => P a ∧ Every P t

theorem useEvery {α : Type} {P : α → Prop} {l : List α} (h : Every P l) {a : α}
    (ha : a ∈ l) : P a := by
  induction l with
  | nil => contradiction
  | cons b t ih =>
    rcases List.mem_cons.mp ha with rfl | ht
    · exact h.1
    · exact ih h.2 ht

def Apart (D : R → R → Prop) (K L : List R) :=
  Every (fun i => Every (fun j => ¬ D i j) L) K
theorem useApart {D : R → R → Prop} {K L : List R} {i j : R}
    (h : Apart D K L) (hi : i ∈ K) (hj : j ∈ L) : ¬ D i j :=
  useEvery (useEvery h hi) hj

theorem zone_closed (G : Graph (Fin n)) (r : R → Fin n) (L K U Z : List R)
    (cover : ∀ i : R, i ∈ L ∨ i ∈ K ∨ i ∈ U ∨ i ∈ Z)
    (h : Apart (Dir G r) K L) :
    ∀ i j, zone G r L i → j ∈ under G (roleSet r U) i →
      j ∉ roleSet r Z → zone G r L j := by
  rintro i j ⟨a,ha,hi⟩ he hz
  obtain ⟨hji,hu⟩ := mem_sdiff.mp he
  have hp : Path G r j (r a) := by
    rcases hi with rfl | ⟨hh,hp⟩
    · exact .edge hji
    · exact hp.prepend hh hji
  by_cases hj : Hidden r j
  · exact ⟨a,ha,.inr ⟨hj,hp⟩⟩
  unfold Hidden at hj
  push Not at hj
  obtain ⟨b,rfl⟩ := hj
  rcases cover b with hb|hb|hb|hb
  · exact zone_r G r hb
  · exact False.elim (useApart h hb ha hp)
  · exact False.elim (hu (List.mem_toFinset.mpr (List.mem_map_of_mem hb)))
  · exact False.elim (hz (List.mem_toFinset.mpr (List.mem_map_of_mem hb)))

theorem noAnc (G : Graph (Fin n)) (r : R → Fin n) (hr : Function.Injective r)
    (x y : R) (L K : List R)
    (info : x ∉ L ∧ y ∈ L ∧ ∀ i : R, i ∈ L ∨ i ∈ K)
    (h : Apart (Dir G r) K L) : r x ∉ ancestors G {r y} := by
  have hc := zone_closed G r L K [] [] (by simpa using info.2.2) h
  simp only [roleSet_nil, under_empty] at hc
  intro ha
  obtain ⟨a,hm,he|⟨he,_⟩⟩ := anc_closed G {r y} (zone G r L)
    (by simpa using zone_r G r info.2.1) (fun i j hi hj => hc i j hi hj (notMem_empty _)) _ ha
  · exact info.1 (hr he ▸ hm)
  · exact bound _ _ he

theorem cutSep (G : Graph (Fin n)) (r : R → Fin n) (hr : Function.Injective r)
    (x y : R) (U Z L H K J : List R)
    (info : x ∈ L ∧ y ∈ H ∧ (∀ i ∈ Z, i ∈ L ∨ i ∈ H) ∧
      (∀ i : R, i ∈ L → i ∉ H) ∧
      (∀ i : R, i ∈ L ∨ i ∈ K ∨ i ∈ U ∨ i ∈ Z) ∧
      (∀ i : R, i ∈ H ∨ i ∈ J ∨ i ∈ U ∨ i ∈ Z))
    (hl : Apart (Dir G r) K L) (hh : Apart (Dir G r) J H)
    (hd : Apart (Fork G r) L H) :
    DSep (under G (roleSet r U)) {r x} {r y} (roleSet r Z) := by
  obtain ⟨hx,hy,hz,hdis,c1,c2⟩ := info
  have p := zone_closed G r L K U Z c1 hl
  have q := zone_closed G r H J U Z c2 hh
  have a := zone_r G r hx
  have b := zone_r G r hy
  have z : ∀ i ∈ roleSet r Z, zone G r L i ∨ zone G r H i := by
    intro i hi
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    exact (hz c hc).imp (zone_r G r) (zone_r G r)
  have d : ∀ i, zone G r L i → zone G r H i → False := by
    rintro i ⟨v,hv,ev|⟨iv,pv⟩⟩ ⟨w,hw,ew|⟨iw,pw⟩⟩
    · exact hdis v hv (hr (ev.symm.trans ew) ▸ hw)
    · exact iw v ev.symm
    · exact iv w ew.symm
    · exact useApart hd hv hw ⟨i,iv,pv,pw⟩
  exact ⟨trapped _ _ _ _ _ _ a b z p q d,
    trapped _ _ _ _ _ _ b a (fun i hi => (z i hi).symm) q p (fun i h k => d i k h)⟩

theorem flipFork (a b : R) (h : ¬ Fork G r a b) : ¬ Fork G r b a := by
  rintro ⟨i,hi,hb,ha⟩
  exact h ⟨i,hi,ha,hb⟩
end Separation

-- Connect the separation and countermodel lemmas to the trusted statement.
section Certificates
variable {n : ℕ} (G : Graph (Fin n)) (r : R → Fin n) (hr : Function.Injective r)
def Accept (G : Graph (Fin n)) (r : R → Fin n) :=
  (r 0 ∉ ancestors G {r 1} ∧ DSep G {r 0} {r 1} {r 2}) ∨
  (DSep G {r 2} {r 1} {r 3} ∧
    ((r 0 ∉ ancestors G {r 2} ∧ DSep (under G {r 0}) {r 0} {r 1} {r 2}) ∨
     (DSep G {r 2} {r 1} {r 0} ∧ DSep (under G {r 0}) {r 0} {r 1} ∅))) ∨
  (DSep G {r 0} {r 2} {r 1} ∧
    (DSep G {r 2} {r 3} ∅ ∨ DSep G {r 1} {r 3} ∅) ∧
    DSep (under G {r 0}) {r 0} {r 1} ∅)

theorem crit_of_accept (ha : Accept G r) : C.Holds G r := by
  simpa [C,Crit.Holds,Mut.graph,Accept] using ha

theorem refute (hr : Function.Injective r) (hg : Acyclic G)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (p : Plan) (src : Bool → Fin n)
    (short : ∀ a, (p a).length ≤ 4)
    (hd : Diff p)
    (w : ∀ a, Every (fun c => match c with
      | .inl b => Dir G r b a
      | .inr d => Hidden r (src d) ∧ Path G r (src d) (r a)) (p a)) : False := by
  let s : Sim n := ⟨G,r,hr,p,short,src,fun a _ hc => useEvery (w a) hc⟩
  exact s.invalid hg hd hv
theorem four_all (P : R → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ a, P a := by
  intro a
  have h : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by revert a; decide
  rcases h with rfl|rfl|rfl|rfl <;> assumption
include hr

-- Each certificate lists the absent paths and forks needed for its cuts.
-- The lists passed to cutSep give the intervention, conditioning set,
-- two sides, and the possible outside parents of each side.
theorem accept1
    (nd01 : ¬ Dir G r 0 1) (nd10 : ¬ Dir G r 1 0) (nd12 : ¬ Dir G r 1 2)
    (nd21 : ¬ Dir G r 2 1) (nd30 : ¬ Dir G r 3 0) (nd31 : ¬ Dir G r 3 1)
    (nd32 : ¬ Dir G r 3 2) (nf01 : ¬ Fork G r 0 1) (nf12 : ¬ Fork G r 1 2) : Accept G r := by
  have e0 := noAnc G r hr 0 1 [1] [0,2,3] (by decide)
    ⟨⟨nd01, trivial⟩, ⟨nd21, trivial⟩, ⟨nd31, trivial⟩, trivial⟩
  have e1 := cutSep G r hr 0 1 [] [2] [0,2] [1] [1,3] [0,3]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd10, nd12, trivial⟩, ⟨nd30, nd32, trivial⟩, trivial⟩
    ⟨⟨nd01, trivial⟩, ⟨nd31, trivial⟩, trivial⟩
    ⟨⟨nf01, trivial⟩, ⟨flipFork 1 2 nf12, trivial⟩, trivial⟩
  simp only [roleSet_nil, roleSet_cons, insert_empty_eq, under_empty] at e1
  exact .inl ⟨e0,e1⟩

theorem accept2
    (nd01 : ¬ Dir G r 0 1) (nd10 : ¬ Dir G r 1 0) (nd12 : ¬ Dir G r 1 2)
    (nd13 : ¬ Dir G r 1 3) (nd21 : ¬ Dir G r 2 1) (nd31 : ¬ Dir G r 3 1)
    (nf01 : ¬ Fork G r 0 1) (nf12 : ¬ Fork G r 1 2) (nf13 : ¬ Fork G r 1 3) : Accept G r := by
  have e0 := cutSep G r hr 2 1 [] [3] [0,2,3] [1] [1] [0,2]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd10, nd12, nd13, trivial⟩, trivial⟩
    ⟨⟨nd01, trivial⟩, ⟨nd21, trivial⟩, trivial⟩
    ⟨⟨nf01, trivial⟩, ⟨flipFork 1 2 nf12, trivial⟩, ⟨flipFork 1 3 nf13, trivial⟩, trivial⟩
  simp only [roleSet_nil, roleSet_cons, insert_empty_eq, under_empty] at e0
  have e1 := cutSep G r hr 2 1 [] [0] [0,2,3] [1] [1] [2,3]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd10, nd12, nd13, trivial⟩, trivial⟩
    ⟨⟨nd21, trivial⟩, ⟨nd31, trivial⟩, trivial⟩
    ⟨⟨nf01, trivial⟩, ⟨flipFork 1 2 nf12, trivial⟩, ⟨flipFork 1 3 nf13, trivial⟩, trivial⟩
  simp only [roleSet_nil, roleSet_cons, insert_empty_eq, under_empty] at e1
  have e2 := cutSep G r hr 0 1 [0] [] [0,2,3] [1] [1] [2,3]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd10, nd12, nd13, trivial⟩, trivial⟩
    ⟨⟨nd21, trivial⟩, ⟨nd31, trivial⟩, trivial⟩
    ⟨⟨nf01, trivial⟩, ⟨flipFork 1 2 nf12, trivial⟩, ⟨flipFork 1 3 nf13, trivial⟩, trivial⟩
  simp only [roleSet_nil, roleSet_cons, insert_empty_eq] at e2
  exact .inr (.inl ⟨e0,.inr ⟨e1,e2⟩⟩)

theorem accept3
    (nd01 : ¬ Dir G r 0 1) (nd02 : ¬ Dir G r 0 2) (nd10 : ¬ Dir G r 1 0)
    (nd30 : ¬ Dir G r 3 0) (nd31 : ¬ Dir G r 3 1) (nd32 : ¬ Dir G r 3 2)
    (nf01 : ¬ Fork G r 0 1) (nf02 : ¬ Fork G r 0 2) : Accept G r := by
  have e0 := noAnc G r hr 0 1 [1,2] [0,3] (by decide)
    ⟨⟨nd01, nd02, trivial⟩, ⟨nd31, nd32, trivial⟩, trivial⟩
  have e1 := cutSep G r hr 0 1 [] [2] [0] [1,2] [1,3] [0,3]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd10, trivial⟩, ⟨nd30, trivial⟩, trivial⟩
    ⟨⟨nd01, nd02, trivial⟩, ⟨nd31, nd32, trivial⟩, trivial⟩
    ⟨⟨nf01, nf02, trivial⟩, trivial⟩
  simp only [roleSet_nil, roleSet_cons, insert_empty_eq, under_empty] at e1
  exact .inl ⟨e0,e1⟩

theorem accept4
    (nd01 : ¬ Dir G r 0 1) (nd02 : ¬ Dir G r 0 2) (nd10 : ¬ Dir G r 1 0)
    (nd12 : ¬ Dir G r 1 2) (nd30 : ¬ Dir G r 3 0) (nd31 : ¬ Dir G r 3 1)
    (nd32 : ¬ Dir G r 3 2) (nf01 : ¬ Fork G r 0 1) (nf12 : ¬ Fork G r 1 2) : Accept G r := by
  have e0 := noAnc G r hr 0 1 [1,2] [0,3] (by decide)
    ⟨⟨nd01, nd02, trivial⟩, ⟨nd31, nd32, trivial⟩, trivial⟩
  have e1 := cutSep G r hr 0 1 [] [2] [0,2] [1] [1,3] [0,3]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd10, nd12, trivial⟩, ⟨nd30, nd32, trivial⟩, trivial⟩
    ⟨⟨nd01, trivial⟩, ⟨nd31, trivial⟩, trivial⟩
    ⟨⟨nf01, trivial⟩, ⟨flipFork 1 2 nf12, trivial⟩, trivial⟩
  simp only [roleSet_nil, roleSet_cons, insert_empty_eq, under_empty] at e1
  exact .inl ⟨e0,e1⟩

theorem accept5
    (nd01 : ¬ Dir G r 0 1) (nd02 : ¬ Dir G r 0 2) (nd10 : ¬ Dir G r 1 0)
    (nd13 : ¬ Dir G r 1 3) (nd31 : ¬ Dir G r 3 1) (nd32 : ¬ Dir G r 3 2)
    (nf01 : ¬ Fork G r 0 1) (nf02 : ¬ Fork G r 0 2) (nf13 : ¬ Fork G r 1 3)
    (nf23 : ¬ Fork G r 2 3) : Accept G r := by
  have e0 := noAnc G r hr 0 1 [1,2] [0,3] (by decide)
    ⟨⟨nd01, nd02, trivial⟩, ⟨nd31, nd32, trivial⟩, trivial⟩
  have e1 := cutSep G r hr 0 1 [] [2] [0,3] [1,2] [1] [0,3]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd10, nd13, trivial⟩, trivial⟩
    ⟨⟨nd01, nd02, trivial⟩, ⟨nd31, nd32, trivial⟩, trivial⟩
    ⟨⟨nf01, nf02, trivial⟩, ⟨flipFork 1 3 nf13, flipFork 2 3 nf23, trivial⟩, trivial⟩
  simp only [roleSet_nil, roleSet_cons, insert_empty_eq, under_empty] at e1
  exact .inl ⟨e0,e1⟩

theorem accept6
    (nd01 : ¬ Dir G r 0 1) (nd02 : ¬ Dir G r 0 2) (nd10 : ¬ Dir G r 1 0)
    (nd12 : ¬ Dir G r 1 2) (nd13 : ¬ Dir G r 1 3) (nd31 : ¬ Dir G r 3 1)
    (nd32 : ¬ Dir G r 3 2) (nf01 : ¬ Fork G r 0 1) (nf12 : ¬ Fork G r 1 2)
    (nf13 : ¬ Fork G r 1 3) : Accept G r := by
  have e0 := noAnc G r hr 0 1 [1,2] [0,3] (by decide)
    ⟨⟨nd01, nd02, trivial⟩, ⟨nd31, nd32, trivial⟩, trivial⟩
  have e1 := cutSep G r hr 0 1 [] [2] [0,2,3] [1] [1] [0,3]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd10, nd12, nd13, trivial⟩, trivial⟩
    ⟨⟨nd01, trivial⟩, ⟨nd31, trivial⟩, trivial⟩
    ⟨⟨nf01, trivial⟩, ⟨flipFork 1 2 nf12, trivial⟩, ⟨flipFork 1 3 nf13, trivial⟩, trivial⟩
  simp only [roleSet_nil, roleSet_cons, insert_empty_eq, under_empty] at e1
  exact .inl ⟨e0,e1⟩

theorem accept7
    (nd01 : ¬ Dir G r 0 1) (nd03 : ¬ Dir G r 0 3) (nd10 : ¬ Dir G r 1 0)
    (nd12 : ¬ Dir G r 1 2) (nd21 : ¬ Dir G r 2 1) (nd23 : ¬ Dir G r 2 3)
    (nd30 : ¬ Dir G r 3 0) (nd32 : ¬ Dir G r 3 2) (nf01 : ¬ Fork G r 0 1)
    (nf03 : ¬ Fork G r 0 3) (nf12 : ¬ Fork G r 1 2) (nf23 : ¬ Fork G r 2 3) : Accept G r := by
  have e0 := cutSep G r hr 2 1 [] [3] [0,2] [1,3] [1] [0,2]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd10, nd12, trivial⟩, trivial⟩
    ⟨⟨nd01, nd03, trivial⟩, ⟨nd21, nd23, trivial⟩, trivial⟩
    ⟨⟨nf01, nf03, trivial⟩, ⟨flipFork 1 2 nf12, nf23, trivial⟩, trivial⟩
  simp only [roleSet_nil, roleSet_cons, insert_empty_eq, under_empty] at e0
  have e1 := cutSep G r hr 2 1 [] [0] [0,2] [1,3] [1,3] [2]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd10, nd12, trivial⟩, ⟨nd30, nd32, trivial⟩, trivial⟩
    ⟨⟨nd21, nd23, trivial⟩, trivial⟩
    ⟨⟨nf01, nf03, trivial⟩, ⟨flipFork 1 2 nf12, nf23, trivial⟩, trivial⟩
  simp only [roleSet_nil, roleSet_cons, insert_empty_eq, under_empty] at e1
  have e2 := cutSep G r hr 0 1 [0] [] [0,2] [1,3] [1,3] [2]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd10, nd12, trivial⟩, ⟨nd30, nd32, trivial⟩, trivial⟩
    ⟨⟨nd21, nd23, trivial⟩, trivial⟩
    ⟨⟨nf01, nf03, trivial⟩, ⟨flipFork 1 2 nf12, nf23, trivial⟩, trivial⟩
  simp only [roleSet_nil, roleSet_cons, insert_empty_eq] at e2
  exact .inr (.inl ⟨e0,.inr ⟨e1,e2⟩⟩)

theorem accept8
    (nd01 : ¬ Dir G r 0 1) (nd02 : ¬ Dir G r 0 2) (nd03 : ¬ Dir G r 0 3)
    (nd10 : ¬ Dir G r 1 0) (nd30 : ¬ Dir G r 3 0) (nf01 : ¬ Fork G r 0 1)
    (nf02 : ¬ Fork G r 0 2) (nf03 : ¬ Fork G r 0 3) : Accept G r := by
  have e0 := noAnc G r hr 0 1 [1,2,3] [0] (by decide)
    ⟨⟨nd01, nd02, nd03, trivial⟩, trivial⟩
  have e1 := cutSep G r hr 0 1 [] [2] [0] [1,2,3] [1,3] [0]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd10, trivial⟩, ⟨nd30, trivial⟩, trivial⟩
    ⟨⟨nd01, nd02, nd03, trivial⟩, trivial⟩
    ⟨⟨nf01, nf02, nf03, trivial⟩, trivial⟩
  simp only [roleSet_nil, roleSet_cons, insert_empty_eq, under_empty] at e1
  exact .inl ⟨e0,e1⟩

theorem accept9
    (nd01 : ¬ Dir G r 0 1) (nd02 : ¬ Dir G r 0 2) (nd03 : ¬ Dir G r 0 3)
    (nd10 : ¬ Dir G r 1 0) (nd12 : ¬ Dir G r 1 2) (nd30 : ¬ Dir G r 3 0)
    (nd32 : ¬ Dir G r 3 2) (nf01 : ¬ Fork G r 0 1) (nf03 : ¬ Fork G r 0 3)
    (nf12 : ¬ Fork G r 1 2) (nf23 : ¬ Fork G r 2 3) : Accept G r := by
  have e0 := noAnc G r hr 0 1 [1,2,3] [0] (by decide)
    ⟨⟨nd01, nd02, nd03, trivial⟩, trivial⟩
  have e1 := cutSep G r hr 0 1 [] [2] [0,2] [1,3] [1,3] [0]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd10, nd12, trivial⟩, ⟨nd30, nd32, trivial⟩, trivial⟩
    ⟨⟨nd01, nd03, trivial⟩, trivial⟩
    ⟨⟨nf01, nf03, trivial⟩, ⟨flipFork 1 2 nf12, nf23, trivial⟩, trivial⟩
  simp only [roleSet_nil, roleSet_cons, insert_empty_eq, under_empty] at e1
  exact .inl ⟨e0,e1⟩

theorem accept10
    (nd01 : ¬ Dir G r 0 1) (nd02 : ¬ Dir G r 0 2) (nd03 : ¬ Dir G r 0 3)
    (nd10 : ¬ Dir G r 1 0) (nd12 : ¬ Dir G r 1 2) (nd13 : ¬ Dir G r 1 3)
    (nd31 : ¬ Dir G r 3 1) (nf01 : ¬ Fork G r 0 1) (nf12 : ¬ Fork G r 1 2)
    (nf13 : ¬ Fork G r 1 3) : Accept G r := by
  have e0 := noAnc G r hr 0 1 [1,2,3] [0] (by decide)
    ⟨⟨nd01, nd02, nd03, trivial⟩, trivial⟩
  have e1 := cutSep G r hr 0 1 [] [2] [0,2,3] [1] [1] [0,3]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd10, nd12, nd13, trivial⟩, trivial⟩
    ⟨⟨nd01, trivial⟩, ⟨nd31, trivial⟩, trivial⟩
    ⟨⟨nf01, trivial⟩, ⟨flipFork 1 2 nf12, trivial⟩, ⟨flipFork 1 3 nf13, trivial⟩, trivial⟩
  simp only [roleSet_nil, roleSet_cons, insert_empty_eq, under_empty] at e1
  exact .inl ⟨e0,e1⟩

theorem accept11
    (nd02 : ¬ Dir G r 0 2) (nd10 : ¬ Dir G r 1 0) (nd12 : ¬ Dir G r 1 2)
    (nd20 : ¬ Dir G r 2 0) (nd21 : ¬ Dir G r 2 1) (nd23 : ¬ Dir G r 2 3)
    (nd30 : ¬ Dir G r 3 0) (nd31 : ¬ Dir G r 3 1) (nd32 : ¬ Dir G r 3 2)
    (nf01 : ¬ Fork G r 0 1) (nf02 : ¬ Fork G r 0 2) (nf12 : ¬ Fork G r 1 2)
    (nf23 : ¬ Fork G r 2 3) : Accept G r := by
  have e0 := cutSep G r hr 0 2 [] [1] [0,1,3] [2] [2] [0,3]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd20, nd21, nd23, trivial⟩, trivial⟩
    ⟨⟨nd02, trivial⟩, ⟨nd32, trivial⟩, trivial⟩
    ⟨⟨nf02, trivial⟩, ⟨nf12, trivial⟩, ⟨flipFork 2 3 nf23, trivial⟩, trivial⟩
  simp only [roleSet_nil, roleSet_cons, insert_empty_eq, under_empty] at e0
  have e1 := cutSep G r hr 2 3 [] [] [2] [0,1,3] [0,1,3] [2]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd02, trivial⟩, ⟨nd12, trivial⟩, ⟨nd32, trivial⟩, trivial⟩
    ⟨⟨nd20, nd21, nd23, trivial⟩, trivial⟩
    ⟨⟨flipFork 0 2 nf02, flipFork 1 2 nf12, nf23, trivial⟩, trivial⟩
  simp only [roleSet_nil, under_empty] at e1
  have e2 := cutSep G r hr 0 1 [0] [] [0,2] [1] [1,3] [2,3]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd10, nd12, trivial⟩, ⟨nd30, nd32, trivial⟩, trivial⟩
    ⟨⟨nd21, trivial⟩, ⟨nd31, trivial⟩, trivial⟩
    ⟨⟨nf01, trivial⟩, ⟨flipFork 1 2 nf12, trivial⟩, trivial⟩
  simp only [roleSet_nil, roleSet_cons, insert_empty_eq] at e2
  exact .inr (.inr ⟨e0,.inl e1,e2⟩)

theorem accept12
    (nd02 : ¬ Dir G r 0 2) (nd10 : ¬ Dir G r 1 0) (nd12 : ¬ Dir G r 1 2)
    (nd20 : ¬ Dir G r 2 0) (nd21 : ¬ Dir G r 2 1) (nd23 : ¬ Dir G r 2 3)
    (nd30 : ¬ Dir G r 3 0) (nd32 : ¬ Dir G r 3 2) (nf01 : ¬ Fork G r 0 1)
    (nf02 : ¬ Fork G r 0 2) (nf03 : ¬ Fork G r 0 3) (nf12 : ¬ Fork G r 1 2)
    (nf23 : ¬ Fork G r 2 3) : Accept G r := by
  have e0 := cutSep G r hr 0 2 [] [1] [0,1,3] [2] [2] [0,3]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd20, nd21, nd23, trivial⟩, trivial⟩
    ⟨⟨nd02, trivial⟩, ⟨nd32, trivial⟩, trivial⟩
    ⟨⟨nf02, trivial⟩, ⟨nf12, trivial⟩, ⟨flipFork 2 3 nf23, trivial⟩, trivial⟩
  simp only [roleSet_nil, roleSet_cons, insert_empty_eq, under_empty] at e0
  have e1 := cutSep G r hr 2 3 [] [] [2] [0,1,3] [0,1,3] [2]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd02, trivial⟩, ⟨nd12, trivial⟩, ⟨nd32, trivial⟩, trivial⟩
    ⟨⟨nd20, nd21, nd23, trivial⟩, trivial⟩
    ⟨⟨flipFork 0 2 nf02, flipFork 1 2 nf12, nf23, trivial⟩, trivial⟩
  simp only [roleSet_nil, under_empty] at e1
  have e2 := cutSep G r hr 0 1 [0] [] [0,2] [1,3] [1,3] [2]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd10, nd12, trivial⟩, ⟨nd30, nd32, trivial⟩, trivial⟩
    ⟨⟨nd21, nd23, trivial⟩, trivial⟩
    ⟨⟨nf01, nf03, trivial⟩, ⟨flipFork 1 2 nf12, nf23, trivial⟩, trivial⟩
  simp only [roleSet_nil, roleSet_cons, insert_empty_eq] at e2
  exact .inr (.inr ⟨e0,.inl e1,e2⟩)

theorem accept13
    (nd02 : ¬ Dir G r 0 2) (nd03 : ¬ Dir G r 0 3) (nd10 : ¬ Dir G r 1 0)
    (nd12 : ¬ Dir G r 1 2) (nd13 : ¬ Dir G r 1 3) (nd20 : ¬ Dir G r 2 0)
    (nd21 : ¬ Dir G r 2 1) (nd23 : ¬ Dir G r 2 3) (nd30 : ¬ Dir G r 3 0)
    (nf01 : ¬ Fork G r 0 1) (nf02 : ¬ Fork G r 0 2) (nf03 : ¬ Fork G r 0 3)
    (nf12 : ¬ Fork G r 1 2) (nf23 : ¬ Fork G r 2 3) : Accept G r := by
  have e0 := cutSep G r hr 2 1 [] [3] [2] [0,1,3] [0,1] [2]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd02, trivial⟩, ⟨nd12, trivial⟩, trivial⟩
    ⟨⟨nd20, nd21, nd23, trivial⟩, trivial⟩
    ⟨⟨flipFork 0 2 nf02, flipFork 1 2 nf12, nf23, trivial⟩, trivial⟩
  simp only [roleSet_nil, roleSet_cons, insert_empty_eq, under_empty] at e0
  have e1 := noAnc G r hr 0 2 [2,3] [0,1] (by decide)
    ⟨⟨nd02, nd03, trivial⟩, ⟨nd12, nd13, trivial⟩, trivial⟩
  have e2 := cutSep G r hr 0 1 [0] [2] [0] [1,2,3] [1,3] []
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd10, trivial⟩, ⟨nd30, trivial⟩, trivial⟩
    trivial
    ⟨⟨nf01, nf02, nf03, trivial⟩, trivial⟩
  simp only [roleSet_nil, roleSet_cons, insert_empty_eq] at e2
  exact .inr (.inl ⟨e0,.inl ⟨e1,e2⟩⟩)

theorem accept14
    (nd02 : ¬ Dir G r 0 2) (nd03 : ¬ Dir G r 0 3) (nd10 : ¬ Dir G r 1 0)
    (nd12 : ¬ Dir G r 1 2) (nd13 : ¬ Dir G r 1 3) (nd20 : ¬ Dir G r 2 0)
    (nd21 : ¬ Dir G r 2 1) (nd30 : ¬ Dir G r 3 0) (nf01 : ¬ Fork G r 0 1)
    (nf02 : ¬ Fork G r 0 2) (nf03 : ¬ Fork G r 0 3) (nf12 : ¬ Fork G r 1 2)
    (nf13 : ¬ Fork G r 1 3) : Accept G r := by
  have e0 := cutSep G r hr 2 1 [] [3] [2,3] [0,1] [0,1] [2]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd02, nd03, trivial⟩, ⟨nd12, nd13, trivial⟩, trivial⟩
    ⟨⟨nd20, nd21, trivial⟩, trivial⟩
    ⟨⟨flipFork 0 2 nf02, flipFork 1 2 nf12, trivial⟩, ⟨flipFork 0 3 nf03, flipFork 1 3 nf13, trivial⟩, trivial⟩
  simp only [roleSet_nil, roleSet_cons, insert_empty_eq, under_empty] at e0
  have e1 := noAnc G r hr 0 2 [2,3] [0,1] (by decide)
    ⟨⟨nd02, nd03, trivial⟩, ⟨nd12, nd13, trivial⟩, trivial⟩
  have e2 := cutSep G r hr 0 1 [0] [2] [0] [1,2,3] [1,3] []
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd10, trivial⟩, ⟨nd30, trivial⟩, trivial⟩
    trivial
    ⟨⟨nf01, nf02, nf03, trivial⟩, trivial⟩
  simp only [roleSet_nil, roleSet_cons, insert_empty_eq] at e2
  exact .inr (.inl ⟨e0,.inl ⟨e1,e2⟩⟩)

theorem accept15
    (nd02 : ¬ Dir G r 0 2) (nd03 : ¬ Dir G r 0 3) (nd10 : ¬ Dir G r 1 0)
    (nd12 : ¬ Dir G r 1 2) (nd13 : ¬ Dir G r 1 3) (nd20 : ¬ Dir G r 2 0)
    (nd21 : ¬ Dir G r 2 1) (nd31 : ¬ Dir G r 3 1) (nf01 : ¬ Fork G r 0 1)
    (nf02 : ¬ Fork G r 0 2) (nf03 : ¬ Fork G r 0 3) (nf12 : ¬ Fork G r 1 2)
    (nf13 : ¬ Fork G r 1 3) : Accept G r := by
  have e0 := cutSep G r hr 2 1 [] [3] [2,3] [0,1] [0,1] [2]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd02, nd03, trivial⟩, ⟨nd12, nd13, trivial⟩, trivial⟩
    ⟨⟨nd20, nd21, trivial⟩, trivial⟩
    ⟨⟨flipFork 0 2 nf02, flipFork 1 2 nf12, trivial⟩, ⟨flipFork 0 3 nf03, flipFork 1 3 nf13, trivial⟩, trivial⟩
  simp only [roleSet_nil, roleSet_cons, insert_empty_eq, under_empty] at e0
  have e1 := cutSep G r hr 2 1 [] [0] [0,2,3] [1] [1] [2,3]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd10, nd12, nd13, trivial⟩, trivial⟩
    ⟨⟨nd21, trivial⟩, ⟨nd31, trivial⟩, trivial⟩
    ⟨⟨nf01, trivial⟩, ⟨flipFork 1 2 nf12, trivial⟩, ⟨flipFork 1 3 nf13, trivial⟩, trivial⟩
  simp only [roleSet_nil, roleSet_cons, insert_empty_eq, under_empty] at e1
  have e2 := cutSep G r hr 0 1 [0] [] [0,2,3] [1] [1] [2,3]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd10, nd12, nd13, trivial⟩, trivial⟩
    ⟨⟨nd21, trivial⟩, ⟨nd31, trivial⟩, trivial⟩
    ⟨⟨nf01, trivial⟩, ⟨flipFork 1 2 nf12, trivial⟩, ⟨flipFork 1 3 nf13, trivial⟩, trivial⟩
  simp only [roleSet_nil, roleSet_cons, insert_empty_eq] at e2
  exact .inr (.inl ⟨e0,.inr ⟨e1,e2⟩⟩)

theorem accept16
    (nd01 : ¬ Dir G r 0 1) (nd02 : ¬ Dir G r 0 2) (nd10 : ¬ Dir G r 1 0)
    (nd12 : ¬ Dir G r 1 2) (nd13 : ¬ Dir G r 1 3) (nd21 : ¬ Dir G r 2 1)
    (nd30 : ¬ Dir G r 3 0) (nd32 : ¬ Dir G r 3 2) (nf01 : ¬ Fork G r 0 1)
    (nf02 : ¬ Fork G r 0 2) (nf03 : ¬ Fork G r 0 3) (nf12 : ¬ Fork G r 1 2)
    (nf13 : ¬ Fork G r 1 3) : Accept G r := by
  have e0 := cutSep G r hr 2 1 [] [3] [0,2,3] [1] [1] [0,2]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd10, nd12, nd13, trivial⟩, trivial⟩
    ⟨⟨nd01, trivial⟩, ⟨nd21, trivial⟩, trivial⟩
    ⟨⟨nf01, trivial⟩, ⟨flipFork 1 2 nf12, trivial⟩, ⟨flipFork 1 3 nf13, trivial⟩, trivial⟩
  simp only [roleSet_nil, roleSet_cons, insert_empty_eq, under_empty] at e0
  have e1 := noAnc G r hr 0 2 [2] [0,1,3] (by decide)
    ⟨⟨nd02, trivial⟩, ⟨nd12, trivial⟩, ⟨nd32, trivial⟩, trivial⟩
  have e2 := cutSep G r hr 0 1 [0] [2] [0] [1,2,3] [1,3] []
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd10, trivial⟩, ⟨nd30, trivial⟩, trivial⟩
    trivial
    ⟨⟨nf01, nf02, nf03, trivial⟩, trivial⟩
  simp only [roleSet_nil, roleSet_cons, insert_empty_eq] at e2
  exact .inr (.inl ⟨e0,.inl ⟨e1,e2⟩⟩)

theorem accept17
    (nd01 : ¬ Dir G r 0 1) (nd02 : ¬ Dir G r 0 2) (nd10 : ¬ Dir G r 1 0)
    (nd12 : ¬ Dir G r 1 2) (nd13 : ¬ Dir G r 1 3) (nd21 : ¬ Dir G r 2 1)
    (nd30 : ¬ Dir G r 3 0) (nd32 : ¬ Dir G r 3 2) (nf01 : ¬ Fork G r 0 1)
    (nf03 : ¬ Fork G r 0 3) (nf12 : ¬ Fork G r 1 2) (nf13 : ¬ Fork G r 1 3)
    (nf23 : ¬ Fork G r 2 3) : Accept G r := by
  have e0 := cutSep G r hr 2 1 [] [3] [0,2,3] [1] [1] [0,2]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd10, nd12, nd13, trivial⟩, trivial⟩
    ⟨⟨nd01, trivial⟩, ⟨nd21, trivial⟩, trivial⟩
    ⟨⟨nf01, trivial⟩, ⟨flipFork 1 2 nf12, trivial⟩, ⟨flipFork 1 3 nf13, trivial⟩, trivial⟩
  simp only [roleSet_nil, roleSet_cons, insert_empty_eq, under_empty] at e0
  have e1 := noAnc G r hr 0 2 [2] [0,1,3] (by decide)
    ⟨⟨nd02, trivial⟩, ⟨nd12, trivial⟩, ⟨nd32, trivial⟩, trivial⟩
  have e2 := cutSep G r hr 0 1 [0] [2] [0,2] [1,3] [1,3] []
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd10, nd12, trivial⟩, ⟨nd30, nd32, trivial⟩, trivial⟩
    trivial
    ⟨⟨nf01, nf03, trivial⟩, ⟨flipFork 1 2 nf12, nf23, trivial⟩, trivial⟩
  simp only [roleSet_nil, roleSet_cons, insert_empty_eq] at e2
  exact .inr (.inl ⟨e0,.inl ⟨e1,e2⟩⟩)

theorem accept18
    (nd02 : ¬ Dir G r 0 2) (nd10 : ¬ Dir G r 1 0) (nd12 : ¬ Dir G r 1 2)
    (nd13 : ¬ Dir G r 1 3) (nd20 : ¬ Dir G r 2 0) (nd21 : ¬ Dir G r 2 1)
    (nd23 : ¬ Dir G r 2 3) (nd31 : ¬ Dir G r 3 1) (nf01 : ¬ Fork G r 0 1)
    (nf02 : ¬ Fork G r 0 2) (nf12 : ¬ Fork G r 1 2) (nf13 : ¬ Fork G r 1 3)
    (nf23 : ¬ Fork G r 2 3) : Accept G r := by
  have e0 := cutSep G r hr 2 1 [] [3] [2] [0,1,3] [0,1] [2]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd02, trivial⟩, ⟨nd12, trivial⟩, trivial⟩
    ⟨⟨nd20, nd21, nd23, trivial⟩, trivial⟩
    ⟨⟨flipFork 0 2 nf02, flipFork 1 2 nf12, nf23, trivial⟩, trivial⟩
  simp only [roleSet_nil, roleSet_cons, insert_empty_eq, under_empty] at e0
  have e1 := cutSep G r hr 2 1 [] [0] [0,2,3] [1] [1] [2,3]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd10, nd12, nd13, trivial⟩, trivial⟩
    ⟨⟨nd21, trivial⟩, ⟨nd31, trivial⟩, trivial⟩
    ⟨⟨nf01, trivial⟩, ⟨flipFork 1 2 nf12, trivial⟩, ⟨flipFork 1 3 nf13, trivial⟩, trivial⟩
  simp only [roleSet_nil, roleSet_cons, insert_empty_eq, under_empty] at e1
  have e2 := cutSep G r hr 0 1 [0] [] [0,2,3] [1] [1] [2,3]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd10, nd12, nd13, trivial⟩, trivial⟩
    ⟨⟨nd21, trivial⟩, ⟨nd31, trivial⟩, trivial⟩
    ⟨⟨nf01, trivial⟩, ⟨flipFork 1 2 nf12, trivial⟩, ⟨flipFork 1 3 nf13, trivial⟩, trivial⟩
  simp only [roleSet_nil, roleSet_cons, insert_empty_eq] at e2
  exact .inr (.inl ⟨e0,.inr ⟨e1,e2⟩⟩)

theorem accept19
    (nd01 : ¬ Dir G r 0 1) (nd10 : ¬ Dir G r 1 0) (nd12 : ¬ Dir G r 1 2)
    (nd13 : ¬ Dir G r 1 3) (nd21 : ¬ Dir G r 2 1) (nd23 : ¬ Dir G r 2 3)
    (nd30 : ¬ Dir G r 3 0) (nd32 : ¬ Dir G r 3 2) (nf01 : ¬ Fork G r 0 1)
    (nf03 : ¬ Fork G r 0 3) (nf12 : ¬ Fork G r 1 2) (nf13 : ¬ Fork G r 1 3)
    (nf23 : ¬ Fork G r 2 3) : Accept G r := by
  have e0 := cutSep G r hr 2 1 [] [3] [0,2,3] [1] [1] [0,2]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd10, nd12, nd13, trivial⟩, trivial⟩
    ⟨⟨nd01, trivial⟩, ⟨nd21, trivial⟩, trivial⟩
    ⟨⟨nf01, trivial⟩, ⟨flipFork 1 2 nf12, trivial⟩, ⟨flipFork 1 3 nf13, trivial⟩, trivial⟩
  simp only [roleSet_nil, roleSet_cons, insert_empty_eq, under_empty] at e0
  have e1 := cutSep G r hr 2 1 [] [0] [0,2] [1,3] [1,3] [2]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd10, nd12, trivial⟩, ⟨nd30, nd32, trivial⟩, trivial⟩
    ⟨⟨nd21, nd23, trivial⟩, trivial⟩
    ⟨⟨nf01, nf03, trivial⟩, ⟨flipFork 1 2 nf12, nf23, trivial⟩, trivial⟩
  simp only [roleSet_nil, roleSet_cons, insert_empty_eq, under_empty] at e1
  have e2 := cutSep G r hr 0 1 [0] [] [0,2] [1,3] [1,3] [2]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd10, nd12, trivial⟩, ⟨nd30, nd32, trivial⟩, trivial⟩
    ⟨⟨nd21, nd23, trivial⟩, trivial⟩
    ⟨⟨nf01, nf03, trivial⟩, ⟨flipFork 1 2 nf12, nf23, trivial⟩, trivial⟩
  simp only [roleSet_nil, roleSet_cons, insert_empty_eq] at e2
  exact .inr (.inl ⟨e0,.inr ⟨e1,e2⟩⟩)

theorem accept20
    (nd02 : ¬ Dir G r 0 2) (nd03 : ¬ Dir G r 0 3) (nd10 : ¬ Dir G r 1 0)
    (nd13 : ¬ Dir G r 1 3) (nd20 : ¬ Dir G r 2 0) (nd21 : ¬ Dir G r 2 1)
    (nd23 : ¬ Dir G r 2 3) (nd30 : ¬ Dir G r 3 0) (nd31 : ¬ Dir G r 3 1)
    (nf01 : ¬ Fork G r 0 1) (nf02 : ¬ Fork G r 0 2) (nf03 : ¬ Fork G r 0 3)
    (nf12 : ¬ Fork G r 1 2) (nf13 : ¬ Fork G r 1 3) : Accept G r := by
  have e0 := cutSep G r hr 0 2 [] [1] [0,1] [2,3] [2,3] [0]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd20, nd21, trivial⟩, ⟨nd30, nd31, trivial⟩, trivial⟩
    ⟨⟨nd02, nd03, trivial⟩, trivial⟩
    ⟨⟨nf02, nf03, trivial⟩, ⟨nf12, nf13, trivial⟩, trivial⟩
  simp only [roleSet_nil, roleSet_cons, insert_empty_eq, under_empty] at e0
  have e1 := cutSep G r hr 1 3 [] [] [0,1] [3] [2,3] [0,1,2]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd20, nd21, trivial⟩, ⟨nd30, nd31, trivial⟩, trivial⟩
    ⟨⟨nd03, trivial⟩, ⟨nd13, trivial⟩, ⟨nd23, trivial⟩, trivial⟩
    ⟨⟨nf03, trivial⟩, ⟨nf13, trivial⟩, trivial⟩
  simp only [roleSet_nil, under_empty] at e1
  have e2 := cutSep G r hr 0 1 [0] [] [0,3] [1] [1,2] [2,3]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide)
    ⟨⟨nd10, nd13, trivial⟩, ⟨nd20, nd23, trivial⟩, trivial⟩
    ⟨⟨nd21, trivial⟩, ⟨nd31, trivial⟩, trivial⟩
    ⟨⟨nf01, trivial⟩, ⟨flipFork 1 3 nf13, trivial⟩, trivial⟩
  simp only [roleSet_nil, roleSet_cons, insert_empty_eq] at e2
  exact .inr (.inr ⟨e0,.inr e1,e2⟩)

variable (hg : Acyclic G) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
include hg hv

-- In the names below, XtoY denotes a directed path and XwithY a fork.
-- Each refutation checks a rational inequality by kernel reduction.
-- The two directed cycles are excluded by the ranking alone.
theorem exclude_YtoT
    (d10 : Dir G r 1 0) : False := by
  refine refute G r hr hg hv (four [.inl 1] [] [] []) (fun _ => r 0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact ⟨d10, trivial⟩
  · exact trivial
  · exact trivial
  · exact trivial

theorem exclude_TwithY
    (f01 : Fork G r 0 1) : False := by
  obtain ⟨s0, u0, p00, p01⟩ := f01
  refine refute G r hr hg hv (four [.inr true] [.inr true] [] []) (fun _ => s0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact ⟨⟨u0, p00⟩, trivial⟩
  · exact ⟨⟨u0, p01⟩, trivial⟩
  · exact trivial
  · exact trivial

theorem exclude_TtoY_TtoA
    (d01 : Dir G r 0 1) (d02 : Dir G r 0 2) : False := by
  refine refute G r hr hg hv (four [] [.inl 0] [.inl 0] []) (fun _ => r 0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact trivial
  · exact ⟨d01, trivial⟩
  · exact ⟨d02, trivial⟩
  · exact trivial

theorem exclude_TtoY_AtoT
    (d01 : Dir G r 0 1) (d20 : Dir G r 2 0) : False := by
  refine refute G r hr hg hv (four [.inl 2] [.inl 0] [] []) (fun _ => r 0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact ⟨d20, trivial⟩
  · exact ⟨d01, trivial⟩
  · exact trivial
  · exact trivial

theorem exclude_TtoY_AtoY
    (d01 : Dir G r 0 1) (d21 : Dir G r 2 1) : False := by
  refine refute G r hr hg hv (four [] [.inl 0, .inl 2] [] []) (fun _ => r 0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact trivial
  · exact ⟨d01, d21, trivial⟩
  · exact trivial
  · exact trivial

theorem exclude_TtoY_TwithA
    (d01 : Dir G r 0 1) (f02 : Fork G r 0 2) : False := by
  obtain ⟨s0, u0, p00, p02⟩ := f02
  refine refute G r hr hg hv (four [.inr true] [.inl 0] [.inr true] []) (fun _ => s0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact ⟨⟨u0, p00⟩, trivial⟩
  · exact ⟨d01, trivial⟩
  · exact ⟨⟨u0, p02⟩, trivial⟩
  · exact trivial

theorem exclude_TtoY_YwithA
    (d01 : Dir G r 0 1) (f12 : Fork G r 1 2) : False := by
  obtain ⟨s0, u0, p01, p02⟩ := f12
  refine refute G r hr hg hv (four [] [.inl 0, .inr true] [.inr true] []) (fun _ => s0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact trivial
  · exact ⟨d01, ⟨u0, p01⟩, trivial⟩
  · exact ⟨⟨u0, p02⟩, trivial⟩
  · exact trivial

theorem exclude_TtoA_YtoA
    (d02 : Dir G r 0 2) (d12 : Dir G r 1 2) : False := by
  refine refute G r hr hg hv (four [] [] [.inl 0, .inl 1] []) (fun _ => r 0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact trivial
  · exact trivial
  · exact ⟨d02, d12, trivial⟩
  · exact trivial

theorem exclude_TtoA_AtoY
    (d02 : Dir G r 0 2) (d21 : Dir G r 2 1) : False := by
  refine refute G r hr hg hv (four [] [.inl 2] [.inl 0] []) (fun _ => r 0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact trivial
  · exact ⟨d21, trivial⟩
  · exact ⟨d02, trivial⟩
  · exact trivial

theorem exclude_TtoA_YwithA
    (d02 : Dir G r 0 2) (f12 : Fork G r 1 2) : False := by
  obtain ⟨s0, u0, p01, p02⟩ := f12
  refine refute G r hr hg hv (four [] [.inr true] [.inl 0, .inr true] []) (fun _ => s0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact trivial
  · exact ⟨⟨u0, p01⟩, trivial⟩
  · exact ⟨d02, ⟨u0, p02⟩, trivial⟩
  · exact trivial

omit hr hv in
theorem cycle_TtoB_BtoT
    (d03 : Dir G r 0 3) (d30 : Dir G r 3 0) : False := by
  obtain ⟨rank, hk⟩ := hg
  have := Path.lt d03 hk
  have := Path.lt d30 hk
  omega

theorem exclude_YtoA_TwithA
    (d12 : Dir G r 1 2) (f02 : Fork G r 0 2) : False := by
  obtain ⟨s0, u0, p00, p02⟩ := f02
  refine refute G r hr hg hv (four [.inr true] [] [.inl 1, .inr true] []) (fun _ => s0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact ⟨⟨u0, p00⟩, trivial⟩
  · exact trivial
  · exact ⟨d12, ⟨u0, p02⟩, trivial⟩
  · exact trivial

theorem exclude_YtoB_BtoT
    (d13 : Dir G r 1 3) (d30 : Dir G r 3 0) : False := by
  refine refute G r hr hg hv (four [.inl 3] [] [] [.inl 1]) (fun _ => r 0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact ⟨d30, trivial⟩
  · exact trivial
  · exact trivial
  · exact ⟨d13, trivial⟩

omit hr hv in
theorem cycle_YtoB_BtoY
    (d13 : Dir G r 1 3) (d31 : Dir G r 3 1) : False := by
  obtain ⟨rank, hk⟩ := hg
  have := Path.lt d13 hk
  have := Path.lt d31 hk
  omega

theorem exclude_BtoT_BtoY
    (d30 : Dir G r 3 0) (d31 : Dir G r 3 1) : False := by
  refine refute G r hr hg hv (four [.inl 3] [.inl 3] [] []) (fun _ => r 0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact ⟨d30, trivial⟩
  · exact ⟨d31, trivial⟩
  · exact trivial
  · exact trivial

theorem exclude_BtoT_YwithB
    (d30 : Dir G r 3 0) (f13 : Fork G r 1 3) : False := by
  obtain ⟨s0, u0, p01, p03⟩ := f13
  refine refute G r hr hg hv (four [.inl 3] [.inr true] [] [.inr true]) (fun _ => s0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact ⟨d30, trivial⟩
  · exact ⟨⟨u0, p01⟩, trivial⟩
  · exact trivial
  · exact ⟨⟨u0, p03⟩, trivial⟩

theorem exclude_BtoY_TwithB
    (d31 : Dir G r 3 1) (f03 : Fork G r 0 3) : False := by
  obtain ⟨s0, u0, p00, p03⟩ := f03
  refine refute G r hr hg hv (four [.inr true] [.inl 3] [] [.inr true]) (fun _ => s0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact ⟨⟨u0, p00⟩, trivial⟩
  · exact ⟨d31, trivial⟩
  · exact trivial
  · exact ⟨⟨u0, p03⟩, trivial⟩

theorem exclude_TwithA_YwithA
    (f02 : Fork G r 0 2) (f12 : Fork G r 1 2) : False := by
  obtain ⟨s0, u0, p00, p02⟩ := f02
  obtain ⟨s1, u1, p11, p12⟩ := f12
  refine refute G r hr hg hv (four [.inr true] [.inr false] [.inr true, .inr false] []) (fun i => if i then s0 else s1)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact ⟨⟨u0, p00⟩, trivial⟩
  · exact ⟨⟨u1, p11⟩, trivial⟩
  · exact ⟨⟨u0, p02⟩, ⟨u1, p12⟩, trivial⟩
  · exact trivial

theorem exclude_TtoY_TtoB_YtoA
    (d01 : Dir G r 0 1) (d03 : Dir G r 0 3) (d12 : Dir G r 1 2) : False := by
  refine refute G r hr hg hv (four [] [.inl 0] [.inl 1] [.inl 0]) (fun _ => r 0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact trivial
  · exact ⟨d01, trivial⟩
  · exact ⟨d12, trivial⟩
  · exact ⟨d03, trivial⟩

theorem exclude_TtoY_TtoB_AtoB
    (d01 : Dir G r 0 1) (d03 : Dir G r 0 3) (d23 : Dir G r 2 3) : False := by
  refine refute G r hr hg hv (four [] [.inl 0] [] [.inl 0, .inl 2]) (fun _ => r 0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact trivial
  · exact ⟨d01, trivial⟩
  · exact trivial
  · exact ⟨d03, d23, trivial⟩

theorem exclude_TtoY_TtoB_AwithB
    (d01 : Dir G r 0 1) (d03 : Dir G r 0 3) (f23 : Fork G r 2 3) : False := by
  obtain ⟨s0, u0, p02, p03⟩ := f23
  refine refute G r hr hg hv (four [] [.inl 0] [.inr true] [.inl 0, .inr true]) (fun _ => s0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact trivial
  · exact ⟨d01, trivial⟩
  · exact ⟨⟨u0, p02⟩, trivial⟩
  · exact ⟨d03, ⟨u0, p03⟩, trivial⟩

theorem exclude_TtoY_YtoA_YtoB
    (d01 : Dir G r 0 1) (d12 : Dir G r 1 2) (d13 : Dir G r 1 3) : False := by
  refine refute G r hr hg hv (four [] [.inl 0] [.inl 1] [.inl 1]) (fun _ => r 0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact trivial
  · exact ⟨d01, trivial⟩
  · exact ⟨d12, trivial⟩
  · exact ⟨d13, trivial⟩

theorem exclude_TtoY_YtoA_AtoB
    (d01 : Dir G r 0 1) (d12 : Dir G r 1 2) (d23 : Dir G r 2 3) : False := by
  refine refute G r hr hg hv (four [] [.inl 0] [.inl 1] [.inl 2]) (fun _ => r 0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact trivial
  · exact ⟨d01, trivial⟩
  · exact ⟨d12, trivial⟩
  · exact ⟨d23, trivial⟩

theorem exclude_TtoY_YtoA_BtoT
    (d01 : Dir G r 0 1) (d12 : Dir G r 1 2) (d30 : Dir G r 3 0) : False := by
  refine refute G r hr hg hv (four [.inl 3] [.inl 0] [.inl 1] []) (fun _ => r 0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact ⟨d30, trivial⟩
  · exact ⟨d01, trivial⟩
  · exact ⟨d12, trivial⟩
  · exact trivial

theorem exclude_TtoY_YtoA_BtoY
    (d01 : Dir G r 0 1) (d12 : Dir G r 1 2) (d31 : Dir G r 3 1) : False := by
  refine refute G r hr hg hv (four [] [.inl 0, .inl 3] [.inl 1] []) (fun _ => r 0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact trivial
  · exact ⟨d01, d31, trivial⟩
  · exact ⟨d12, trivial⟩
  · exact trivial

theorem exclude_TtoY_YtoA_TwithB
    (d01 : Dir G r 0 1) (d12 : Dir G r 1 2) (f03 : Fork G r 0 3) : False := by
  obtain ⟨s0, u0, p00, p03⟩ := f03
  refine refute G r hr hg hv (four [.inr true] [.inl 0] [.inl 1] [.inr true]) (fun _ => s0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact ⟨⟨u0, p00⟩, trivial⟩
  · exact ⟨d01, trivial⟩
  · exact ⟨d12, trivial⟩
  · exact ⟨⟨u0, p03⟩, trivial⟩

theorem exclude_TtoY_YtoA_YwithB
    (d01 : Dir G r 0 1) (d12 : Dir G r 1 2) (f13 : Fork G r 1 3) : False := by
  obtain ⟨s0, u0, p01, p03⟩ := f13
  refine refute G r hr hg hv (four [] [.inl 0, .inr true] [.inl 1] [.inr true]) (fun _ => s0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact trivial
  · exact ⟨d01, ⟨u0, p01⟩, trivial⟩
  · exact ⟨d12, trivial⟩
  · exact ⟨⟨u0, p03⟩, trivial⟩

theorem exclude_TtoY_YtoB_AtoB
    (d01 : Dir G r 0 1) (d13 : Dir G r 1 3) (d23 : Dir G r 2 3) : False := by
  refine refute G r hr hg hv (four [] [.inl 0] [] [.inl 1, .inl 2]) (fun _ => r 0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact trivial
  · exact ⟨d01, trivial⟩
  · exact trivial
  · exact ⟨d13, d23, trivial⟩

theorem exclude_TtoY_YtoB_BtoA
    (d01 : Dir G r 0 1) (d13 : Dir G r 1 3) (d32 : Dir G r 3 2) : False := by
  refine refute G r hr hg hv (four [] [.inl 0] [.inl 3] [.inl 1]) (fun _ => r 0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact trivial
  · exact ⟨d01, trivial⟩
  · exact ⟨d32, trivial⟩
  · exact ⟨d13, trivial⟩

theorem exclude_TtoY_YtoB_AwithB
    (d01 : Dir G r 0 1) (d13 : Dir G r 1 3) (f23 : Fork G r 2 3) : False := by
  obtain ⟨s0, u0, p02, p03⟩ := f23
  refine refute G r hr hg hv (four [] [.inl 0] [.inr true] [.inl 1, .inr true]) (fun _ => s0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact trivial
  · exact ⟨d01, trivial⟩
  · exact ⟨⟨u0, p02⟩, trivial⟩
  · exact ⟨d13, ⟨u0, p03⟩, trivial⟩

theorem exclude_TtoY_AtoB_TwithB
    (d01 : Dir G r 0 1) (d23 : Dir G r 2 3) (f03 : Fork G r 0 3) : False := by
  obtain ⟨s0, u0, p00, p03⟩ := f03
  refine refute G r hr hg hv (four [.inr true] [.inl 0] [] [.inl 2, .inr true]) (fun _ => s0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact ⟨⟨u0, p00⟩, trivial⟩
  · exact ⟨d01, trivial⟩
  · exact trivial
  · exact ⟨d23, ⟨u0, p03⟩, trivial⟩

theorem exclude_TtoY_AtoB_YwithB
    (d01 : Dir G r 0 1) (d23 : Dir G r 2 3) (f13 : Fork G r 1 3) : False := by
  obtain ⟨s0, u0, p01, p03⟩ := f13
  refine refute G r hr hg hv (four [] [.inl 0, .inr true] [] [.inl 2, .inr true]) (fun _ => s0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact trivial
  · exact ⟨d01, ⟨u0, p01⟩, trivial⟩
  · exact trivial
  · exact ⟨d23, ⟨u0, p03⟩, trivial⟩

theorem exclude_TtoY_TwithB_AwithB
    (d01 : Dir G r 0 1) (f03 : Fork G r 0 3) (f23 : Fork G r 2 3) : False := by
  obtain ⟨s0, u0, p00, p03⟩ := f03
  obtain ⟨s1, u1, p12, p13⟩ := f23
  refine refute G r hr hg hv (four [.inr true] [.inl 0] [.inr false] [.inr true, .inr false]) (fun i => if i then s0 else s1)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact ⟨⟨u0, p00⟩, trivial⟩
  · exact ⟨d01, trivial⟩
  · exact ⟨⟨u1, p12⟩, trivial⟩
  · exact ⟨⟨u0, p03⟩, ⟨u1, p13⟩, trivial⟩

theorem exclude_TtoY_YwithB_AwithB
    (d01 : Dir G r 0 1) (f13 : Fork G r 1 3) (f23 : Fork G r 2 3) : False := by
  obtain ⟨s0, u0, p01, p03⟩ := f13
  obtain ⟨s1, u1, p12, p13⟩ := f23
  refine refute G r hr hg hv (four [] [.inl 0, .inr true] [.inr false] [.inr true, .inr false]) (fun i => if i then s0 else s1)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact trivial
  · exact ⟨d01, ⟨u0, p01⟩, trivial⟩
  · exact ⟨⟨u1, p12⟩, trivial⟩
  · exact ⟨⟨u0, p03⟩, ⟨u1, p13⟩, trivial⟩

theorem exclude_TtoA_YtoB_BtoA
    (d02 : Dir G r 0 2) (d13 : Dir G r 1 3) (d32 : Dir G r 3 2) : False := by
  refine refute G r hr hg hv (four [] [] [.inl 0, .inl 3] [.inl 1]) (fun _ => r 0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact trivial
  · exact trivial
  · exact ⟨d02, d32, trivial⟩
  · exact ⟨d13, trivial⟩

theorem exclude_TtoA_AtoB_BtoY
    (d02 : Dir G r 0 2) (d23 : Dir G r 2 3) (d31 : Dir G r 3 1) : False := by
  refine refute G r hr hg hv (four [] [.inl 3] [.inl 0] [.inl 2]) (fun _ => r 0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact trivial
  · exact ⟨d31, trivial⟩
  · exact ⟨d02, trivial⟩
  · exact ⟨d23, trivial⟩

theorem exclude_TtoA_BtoY_BtoA
    (d02 : Dir G r 0 2) (d31 : Dir G r 3 1) (d32 : Dir G r 3 2) : False := by
  refine refute G r hr hg hv (four [] [.inl 3] [.inl 0, .inl 3] []) (fun _ => r 0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact trivial
  · exact ⟨d31, trivial⟩
  · exact ⟨d02, d32, trivial⟩
  · exact trivial

theorem exclude_TtoA_BtoY_AwithB
    (d02 : Dir G r 0 2) (d31 : Dir G r 3 1) (f23 : Fork G r 2 3) : False := by
  obtain ⟨s0, u0, p02, p03⟩ := f23
  refine refute G r hr hg hv (four [] [.inl 3] [.inl 0, .inr true] [.inr true]) (fun _ => s0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact trivial
  · exact ⟨d31, trivial⟩
  · exact ⟨d02, ⟨u0, p02⟩, trivial⟩
  · exact ⟨⟨u0, p03⟩, trivial⟩

theorem exclude_TtoA_BtoA_YwithB
    (d02 : Dir G r 0 2) (d32 : Dir G r 3 2) (f13 : Fork G r 1 3) : False := by
  obtain ⟨s0, u0, p01, p03⟩ := f13
  refine refute G r hr hg hv (four [] [.inr true] [.inl 0, .inl 3] [.inr true]) (fun _ => s0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact trivial
  · exact ⟨⟨u0, p01⟩, trivial⟩
  · exact ⟨d02, d32, trivial⟩
  · exact ⟨⟨u0, p03⟩, trivial⟩

theorem exclude_TtoB_YtoA_BtoY
    (d03 : Dir G r 0 3) (d12 : Dir G r 1 2) (d31 : Dir G r 3 1) : False := by
  refine refute G r hr hg hv (four [] [.inl 3] [.inl 1] [.inl 0]) (fun _ => r 0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact trivial
  · exact ⟨d31, trivial⟩
  · exact ⟨d12, trivial⟩
  · exact ⟨d03, trivial⟩

theorem exclude_TtoB_YtoA_BtoA
    (d03 : Dir G r 0 3) (d12 : Dir G r 1 2) (d32 : Dir G r 3 2) : False := by
  refine refute G r hr hg hv (four [] [] [.inl 1, .inl 3] [.inl 0]) (fun _ => r 0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact trivial
  · exact trivial
  · exact ⟨d12, d32, trivial⟩
  · exact ⟨d03, trivial⟩

theorem exclude_TtoB_YtoB_BtoA
    (d03 : Dir G r 0 3) (d13 : Dir G r 1 3) (d32 : Dir G r 3 2) : False := by
  refine refute G r hr hg hv (four [] [] [.inl 3] [.inl 0, .inl 1]) (fun _ => r 0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact trivial
  · exact trivial
  · exact ⟨d32, trivial⟩
  · exact ⟨d03, d13, trivial⟩

theorem exclude_TtoB_AtoY_BtoY
    (d03 : Dir G r 0 3) (d21 : Dir G r 2 1) (d31 : Dir G r 3 1) : False := by
  refine refute G r hr hg hv (four [] [.inl 2, .inl 3] [] [.inl 0]) (fun _ => r 0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact trivial
  · exact ⟨d21, d31, trivial⟩
  · exact trivial
  · exact ⟨d03, trivial⟩

theorem exclude_TtoB_AtoY_BtoA
    (d03 : Dir G r 0 3) (d21 : Dir G r 2 1) (d32 : Dir G r 3 2) : False := by
  refine refute G r hr hg hv (four [] [.inl 2] [.inl 3] [.inl 0]) (fun _ => r 0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact trivial
  · exact ⟨d21, trivial⟩
  · exact ⟨d32, trivial⟩
  · exact ⟨d03, trivial⟩

theorem exclude_TtoB_BtoY_BtoA
    (d03 : Dir G r 0 3) (d31 : Dir G r 3 1) (d32 : Dir G r 3 2) : False := by
  refine refute G r hr hg hv (four [] [.inl 3] [.inl 3] [.inl 0]) (fun _ => r 0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact trivial
  · exact ⟨d31, trivial⟩
  · exact ⟨d32, trivial⟩
  · exact ⟨d03, trivial⟩

theorem exclude_TtoB_BtoY_YwithA
    (d03 : Dir G r 0 3) (d31 : Dir G r 3 1) (f12 : Fork G r 1 2) : False := by
  obtain ⟨s0, u0, p01, p02⟩ := f12
  refine refute G r hr hg hv (four [] [.inl 3, .inr true] [.inr true] [.inl 0]) (fun _ => s0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact trivial
  · exact ⟨d31, ⟨u0, p01⟩, trivial⟩
  · exact ⟨⟨u0, p02⟩, trivial⟩
  · exact ⟨d03, trivial⟩

theorem exclude_TtoB_BtoA_YwithA
    (d03 : Dir G r 0 3) (d32 : Dir G r 3 2) (f12 : Fork G r 1 2) : False := by
  obtain ⟨s0, u0, p01, p02⟩ := f12
  refine refute G r hr hg hv (four [] [.inr true] [.inl 3, .inr true] [.inl 0]) (fun _ => s0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact trivial
  · exact ⟨⟨u0, p01⟩, trivial⟩
  · exact ⟨d32, ⟨u0, p02⟩, trivial⟩
  · exact ⟨d03, trivial⟩

theorem exclude_TtoB_BtoA_YwithB
    (d03 : Dir G r 0 3) (d32 : Dir G r 3 2) (f13 : Fork G r 1 3) : False := by
  obtain ⟨s0, u0, p01, p03⟩ := f13
  refine refute G r hr hg hv (four [] [.inr true] [.inl 3] [.inl 0, .inr true]) (fun _ => s0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact trivial
  · exact ⟨⟨u0, p01⟩, trivial⟩
  · exact ⟨d32, trivial⟩
  · exact ⟨d03, ⟨u0, p03⟩, trivial⟩

theorem exclude_YtoA_BtoT_BtoA
    (d12 : Dir G r 1 2) (d30 : Dir G r 3 0) (d32 : Dir G r 3 2) : False := by
  refine refute G r hr hg hv (four [.inl 3] [] [.inl 1, .inl 3] []) (fun _ => r 0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact ⟨d30, trivial⟩
  · exact trivial
  · exact ⟨d12, d32, trivial⟩
  · exact trivial

theorem exclude_YtoA_BtoT_AwithB
    (d12 : Dir G r 1 2) (d30 : Dir G r 3 0) (f23 : Fork G r 2 3) : False := by
  obtain ⟨s0, u0, p02, p03⟩ := f23
  refine refute G r hr hg hv (four [.inl 3] [] [.inl 1, .inr true] [.inr true]) (fun _ => s0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact ⟨d30, trivial⟩
  · exact trivial
  · exact ⟨d12, ⟨u0, p02⟩, trivial⟩
  · exact ⟨⟨u0, p03⟩, trivial⟩

theorem exclude_YtoA_BtoA_TwithB
    (d12 : Dir G r 1 2) (d32 : Dir G r 3 2) (f03 : Fork G r 0 3) : False := by
  obtain ⟨s0, u0, p00, p03⟩ := f03
  refine refute G r hr hg hv (four [.inr true] [] [.inl 1, .inl 3] [.inr true]) (fun _ => s0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact ⟨⟨u0, p00⟩, trivial⟩
  · exact trivial
  · exact ⟨d12, d32, trivial⟩
  · exact ⟨⟨u0, p03⟩, trivial⟩

theorem exclude_YtoB_BtoA_TwithA
    (d13 : Dir G r 1 3) (d32 : Dir G r 3 2) (f02 : Fork G r 0 2) : False := by
  obtain ⟨s0, u0, p00, p02⟩ := f02
  refine refute G r hr hg hv (four [.inr true] [] [.inl 3, .inr true] [.inl 1]) (fun _ => s0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact ⟨⟨u0, p00⟩, trivial⟩
  · exact trivial
  · exact ⟨d32, ⟨u0, p02⟩, trivial⟩
  · exact ⟨d13, trivial⟩

theorem exclude_YtoB_BtoA_TwithB
    (d13 : Dir G r 1 3) (d32 : Dir G r 3 2) (f03 : Fork G r 0 3) : False := by
  obtain ⟨s0, u0, p00, p03⟩ := f03
  refine refute G r hr hg hv (four [.inr true] [] [.inl 3] [.inl 1, .inr true]) (fun _ => s0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact ⟨⟨u0, p00⟩, trivial⟩
  · exact trivial
  · exact ⟨d32, trivial⟩
  · exact ⟨d13, ⟨u0, p03⟩, trivial⟩

theorem exclude_BtoT_BtoA_YwithA
    (d30 : Dir G r 3 0) (d32 : Dir G r 3 2) (f12 : Fork G r 1 2) : False := by
  obtain ⟨s0, u0, p01, p02⟩ := f12
  refine refute G r hr hg hv (four [.inl 3] [.inr true] [.inl 3, .inr true] []) (fun _ => s0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact ⟨d30, trivial⟩
  · exact ⟨⟨u0, p01⟩, trivial⟩
  · exact ⟨d32, ⟨u0, p02⟩, trivial⟩
  · exact trivial

theorem exclude_BtoT_YwithA_AwithB
    (d30 : Dir G r 3 0) (f12 : Fork G r 1 2) (f23 : Fork G r 2 3) : False := by
  obtain ⟨s0, u0, p01, p02⟩ := f12
  obtain ⟨s1, u1, p12, p13⟩ := f23
  refine refute G r hr hg hv (four [.inl 3] [.inr true] [.inr true, .inr false] [.inr false]) (fun i => if i then s0 else s1)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact ⟨d30, trivial⟩
  · exact ⟨⟨u0, p01⟩, trivial⟩
  · exact ⟨⟨u0, p02⟩, ⟨u1, p12⟩, trivial⟩
  · exact ⟨⟨u1, p13⟩, trivial⟩

theorem exclude_BtoY_BtoA_TwithA
    (d31 : Dir G r 3 1) (d32 : Dir G r 3 2) (f02 : Fork G r 0 2) : False := by
  obtain ⟨s0, u0, p00, p02⟩ := f02
  refine refute G r hr hg hv (four [.inr true] [.inl 3] [.inl 3, .inr true] []) (fun _ => s0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact ⟨⟨u0, p00⟩, trivial⟩
  · exact ⟨d31, trivial⟩
  · exact ⟨d32, ⟨u0, p02⟩, trivial⟩
  · exact trivial

theorem exclude_BtoY_TwithA_AwithB
    (d31 : Dir G r 3 1) (f02 : Fork G r 0 2) (f23 : Fork G r 2 3) : False := by
  obtain ⟨s0, u0, p00, p02⟩ := f02
  obtain ⟨s1, u1, p12, p13⟩ := f23
  refine refute G r hr hg hv (four [.inr true] [.inl 3] [.inr true, .inr false] [.inr false]) (fun i => if i then s0 else s1)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact ⟨⟨u0, p00⟩, trivial⟩
  · exact ⟨d31, trivial⟩
  · exact ⟨⟨u0, p02⟩, ⟨u1, p12⟩, trivial⟩
  · exact ⟨⟨u1, p13⟩, trivial⟩

theorem exclude_BtoA_TwithA_YwithB
    (d32 : Dir G r 3 2) (f02 : Fork G r 0 2) (f13 : Fork G r 1 3) : False := by
  obtain ⟨s0, u0, p00, p02⟩ := f02
  obtain ⟨s1, u1, p11, p13⟩ := f13
  refine refute G r hr hg hv (four [.inr true] [.inr false] [.inl 3, .inr true] [.inr false]) (fun i => if i then s0 else s1)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact ⟨⟨u0, p00⟩, trivial⟩
  · exact ⟨⟨u1, p11⟩, trivial⟩
  · exact ⟨d32, ⟨u0, p02⟩, trivial⟩
  · exact ⟨⟨u1, p13⟩, trivial⟩

theorem exclude_BtoA_TwithB_YwithA
    (d32 : Dir G r 3 2) (f03 : Fork G r 0 3) (f12 : Fork G r 1 2) : False := by
  obtain ⟨s0, u0, p00, p03⟩ := f03
  obtain ⟨s1, u1, p11, p12⟩ := f12
  refine refute G r hr hg hv (four [.inr true] [.inr false] [.inl 3, .inr false] [.inr true]) (fun i => if i then s0 else s1)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact ⟨⟨u0, p00⟩, trivial⟩
  · exact ⟨⟨u1, p11⟩, trivial⟩
  · exact ⟨d32, ⟨u1, p12⟩, trivial⟩
  · exact ⟨⟨u0, p03⟩, trivial⟩

theorem exclude_BtoA_TwithB_YwithB
    (d32 : Dir G r 3 2) (f03 : Fork G r 0 3) (f13 : Fork G r 1 3) : False := by
  obtain ⟨s0, u0, p00, p03⟩ := f03
  obtain ⟨s1, u1, p11, p13⟩ := f13
  refine refute G r hr hg hv (four [.inr true] [.inr false] [.inl 3] [.inr true, .inr false]) (fun i => if i then s0 else s1)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact ⟨⟨u0, p00⟩, trivial⟩
  · exact ⟨⟨u1, p11⟩, trivial⟩
  · exact ⟨d32, trivial⟩
  · exact ⟨⟨u0, p03⟩, ⟨u1, p13⟩, trivial⟩

theorem exclude_TtoA_TtoB_BtoY_YwithB
    (d02 : Dir G r 0 2) (d03 : Dir G r 0 3) (d31 : Dir G r 3 1)
    (f13 : Fork G r 1 3) : False := by
  obtain ⟨s0, u0, p01, p03⟩ := f13
  refine refute G r hr hg hv (four [] [.inl 3, .inr true] [.inl 0] [.inl 0, .inr true]) (fun _ => s0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact trivial
  · exact ⟨d31, ⟨u0, p01⟩, trivial⟩
  · exact ⟨d02, trivial⟩
  · exact ⟨d03, ⟨u0, p03⟩, trivial⟩

theorem exclude_TtoB_AtoT_BtoY_YwithB
    (d03 : Dir G r 0 3) (d20 : Dir G r 2 0) (d31 : Dir G r 3 1)
    (f13 : Fork G r 1 3) : False := by
  obtain ⟨s0, u0, p01, p03⟩ := f13
  refine refute G r hr hg hv (four [.inl 2] [.inl 3, .inr true] [] [.inl 0, .inr true]) (fun _ => s0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact ⟨d20, trivial⟩
  · exact ⟨d31, ⟨u0, p01⟩, trivial⟩
  · exact trivial
  · exact ⟨d03, ⟨u0, p03⟩, trivial⟩

theorem exclude_TtoB_AtoB_BtoY_YwithB
    (d03 : Dir G r 0 3) (d23 : Dir G r 2 3) (d31 : Dir G r 3 1)
    (f13 : Fork G r 1 3) : False := by
  obtain ⟨s0, u0, p01, p03⟩ := f13
  refine refute G r hr hg hv (four [] [.inl 3, .inr true] [] [.inl 0, .inl 2, .inr true]) (fun _ => s0)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact trivial
  · exact ⟨d31, ⟨u0, p01⟩, trivial⟩
  · exact trivial
  · exact ⟨d03, d23, ⟨u0, p03⟩, trivial⟩

theorem exclude_TtoB_BtoY_TwithA_YwithB
    (d03 : Dir G r 0 3) (d31 : Dir G r 3 1) (f02 : Fork G r 0 2)
    (f13 : Fork G r 1 3) : False := by
  obtain ⟨s0, u0, p00, p02⟩ := f02
  obtain ⟨s1, u1, p11, p13⟩ := f13
  refine refute G r hr hg hv (four [.inr true] [.inl 3, .inr false] [.inr true] [.inl 0, .inr false]) (fun i => if i then s0 else s1)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact ⟨⟨u0, p00⟩, trivial⟩
  · exact ⟨d31, ⟨u1, p11⟩, trivial⟩
  · exact ⟨⟨u0, p02⟩, trivial⟩
  · exact ⟨d03, ⟨u1, p13⟩, trivial⟩

theorem exclude_TtoB_BtoY_YwithB_AwithB
    (d03 : Dir G r 0 3) (d31 : Dir G r 3 1) (f13 : Fork G r 1 3)
    (f23 : Fork G r 2 3) : False := by
  obtain ⟨s0, u0, p01, p03⟩ := f13
  obtain ⟨s1, u1, p12, p13⟩ := f23
  refine refute G r hr hg hv (four [] [.inl 3, .inr true] [.inr false] [.inl 0, .inr true, .inr false]) (fun i => if i then s0 else s1)
    (by decide) (by decide +kernel) ?_
  apply four_all
  · exact trivial
  · exact ⟨d31, ⟨u0, p01⟩, trivial⟩
  · exact ⟨⟨u1, p12⟩, trivial⟩
  · exact ⟨d03, ⟨u0, p03⟩, ⟨u1, p13⟩, trivial⟩

end Certificates

theorem necessary : Formula.Necessary F C := by
  intro n G hg r hr hv
  apply crit_of_accept
  by_cases d01 : Dir G r 0 1
  · by_cases d12 : Dir G r 1 2
    · by_cases d03 : Dir G r 0 3
      · exact False.elim (exclude_TtoY_TtoB_YtoA G r hr hg hv d01 d03 d12)
      · by_cases d02 : Dir G r 0 2
        · exact False.elim (exclude_TtoY_TtoA G r hr hg hv d01 d02)
        · by_cases d13 : Dir G r 1 3
          · exact False.elim (exclude_TtoY_YtoA_YtoB G r hr hg hv d01 d12 d13)
          · by_cases d30 : Dir G r 3 0
            · exact False.elim (exclude_TtoY_YtoA_BtoT G r hr hg hv d01 d12 d30)
            · by_cases f03 : Fork G r 0 3
              · exact False.elim (exclude_TtoY_YtoA_TwithB G r hr hg hv d01 d12 f03)
              · by_cases f02 : Fork G r 0 2
                · exact False.elim (exclude_TtoY_TwithA G r hr hg hv d01 f02)
                · by_cases d23 : Dir G r 2 3
                  · exact False.elim (exclude_TtoY_YtoA_AtoB G r hr hg hv d01 d12 d23)
                  · by_cases d21 : Dir G r 2 1
                    · exact False.elim (exclude_TtoY_AtoY G r hr hg hv d01 d21)
                    · by_cases f13 : Fork G r 1 3
                      · exact False.elim (exclude_TtoY_YtoA_YwithB G r hr hg hv d01 d12 f13)
                      · by_cases d10 : Dir G r 1 0
                        · exact False.elim (exclude_YtoT G r hr hg hv d10)
                        · by_cases d20 : Dir G r 2 0
                          · exact False.elim (exclude_TtoY_AtoT G r hr hg hv d01 d20)
                          · by_cases d31 : Dir G r 3 1
                            · exact False.elim (exclude_TtoY_YtoA_BtoY G r hr hg hv d01 d12 d31)
                            · by_cases f01 : Fork G r 0 1
                              · exact False.elim (exclude_TwithY G r hr hg hv f01)
                              · by_cases f12 : Fork G r 1 2
                                · exact False.elim (exclude_TtoY_YwithA G r hr hg hv d01 f12)
                                · exact accept20 G r hr d02 d03 d10 d13 d20 d21 d23 d30 d31 f01 f02 f03 f12 f13
    · by_cases d02 : Dir G r 0 2
      · exact False.elim (exclude_TtoY_TtoA G r hr hg hv d01 d02)
      · by_cases f12 : Fork G r 1 2
        · exact False.elim (exclude_TtoY_YwithA G r hr hg hv d01 f12)
        · by_cases d13 : Dir G r 1 3
          · by_cases d32 : Dir G r 3 2
            · exact False.elim (exclude_TtoY_YtoB_BtoA G r hr hg hv d01 d13 d32)
            · by_cases f23 : Fork G r 2 3
              · exact False.elim (exclude_TtoY_YtoB_AwithB G r hr hg hv d01 d13 f23)
              · by_cases d23 : Dir G r 2 3
                · exact False.elim (exclude_TtoY_YtoB_AtoB G r hr hg hv d01 d13 d23)
                · by_cases d30 : Dir G r 3 0
                  · exact False.elim (exclude_YtoB_BtoT G r hr hg hv d13 d30)
                  · by_cases d21 : Dir G r 2 1
                    · exact False.elim (exclude_TtoY_AtoY G r hr hg hv d01 d21)
                    · by_cases d20 : Dir G r 2 0
                      · exact False.elim (exclude_TtoY_AtoT G r hr hg hv d01 d20)
                      · by_cases f02 : Fork G r 0 2
                        · exact False.elim (exclude_TtoY_TwithA G r hr hg hv d01 f02)
                        · by_cases d10 : Dir G r 1 0
                          · exact False.elim (exclude_YtoT G r hr hg hv d10)
                          · by_cases f01 : Fork G r 0 1
                            · exact False.elim (exclude_TwithY G r hr hg hv f01)
                            · by_cases d31 : Dir G r 3 1
                              · exact False.elim (cycle_YtoB_BtoY G r hg d13 d31)
                              · exact accept11 G r hr d02 d10 d12 d20 d21 d23 d30 d31 d32 f01 f02 f12 f23
          · by_cases d03 : Dir G r 0 3
            · by_cases d23 : Dir G r 2 3
              · exact False.elim (exclude_TtoY_TtoB_AtoB G r hr hg hv d01 d03 d23)
              · by_cases f23 : Fork G r 2 3
                · exact False.elim (exclude_TtoY_TtoB_AwithB G r hr hg hv d01 d03 f23)
                · by_cases d31 : Dir G r 3 1
                  · by_cases d32 : Dir G r 3 2
                    · exact False.elim (exclude_TtoB_BtoY_BtoA G r hr hg hv d03 d31 d32)
                    · by_cases d30 : Dir G r 3 0
                      · exact False.elim (cycle_TtoB_BtoT G r hg d03 d30)
                      · by_cases d21 : Dir G r 2 1
                        · exact False.elim (exclude_TtoY_AtoY G r hr hg hv d01 d21)
                        · by_cases d20 : Dir G r 2 0
                          · exact False.elim (exclude_TtoY_AtoT G r hr hg hv d01 d20)
                          · by_cases f02 : Fork G r 0 2
                            · exact False.elim (exclude_TtoY_TwithA G r hr hg hv d01 f02)
                            · by_cases d10 : Dir G r 1 0
                              · exact False.elim (exclude_YtoT G r hr hg hv d10)
                              · by_cases f01 : Fork G r 0 1
                                · exact False.elim (exclude_TwithY G r hr hg hv f01)
                                · by_cases f03 : Fork G r 0 3
                                  · exact False.elim (exclude_BtoY_TwithB G r hr hg hv d31 f03)
                                  · exact accept12 G r hr d02 d10 d12 d20 d21 d23 d30 d32 f01 f02 f03 f12 f23
                  · by_cases d20 : Dir G r 2 0
                    · exact False.elim (exclude_TtoY_AtoT G r hr hg hv d01 d20)
                    · by_cases d21 : Dir G r 2 1
                      · exact False.elim (exclude_TtoY_AtoY G r hr hg hv d01 d21)
                      · by_cases f02 : Fork G r 0 2
                        · exact False.elim (exclude_TtoY_TwithA G r hr hg hv d01 f02)
                        · by_cases d10 : Dir G r 1 0
                          · exact False.elim (exclude_YtoT G r hr hg hv d10)
                          · by_cases f01 : Fork G r 0 1
                            · exact False.elim (exclude_TwithY G r hr hg hv f01)
                            · by_cases f13 : Fork G r 1 3
                              · by_cases d30 : Dir G r 3 0
                                · exact False.elim (cycle_TtoB_BtoT G r hg d03 d30)
                                · by_cases d32 : Dir G r 3 2
                                  · exact False.elim (exclude_TtoB_BtoA_YwithB G r hr hg hv d03 d32 f13)
                                  · exact accept11 G r hr d02 d10 d12 d20 d21 d23 d30 d31 d32 f01 f02 f12 f23
                              · exact accept18 G r hr d02 d10 d12 d13 d20 d21 d23 d31 f01 f02 f12 f13 f23
            · by_cases f02 : Fork G r 0 2
              · exact False.elim (exclude_TtoY_TwithA G r hr hg hv d01 f02)
              · by_cases f03 : Fork G r 0 3
                · by_cases d23 : Dir G r 2 3
                  · exact False.elim (exclude_TtoY_AtoB_TwithB G r hr hg hv d01 d23 f03)
                  · by_cases d31 : Dir G r 3 1
                    · exact False.elim (exclude_BtoY_TwithB G r hr hg hv d31 f03)
                    · by_cases f23 : Fork G r 2 3
                      · exact False.elim (exclude_TtoY_TwithB_AwithB G r hr hg hv d01 f03 f23)
                      · by_cases d10 : Dir G r 1 0
                        · exact False.elim (exclude_YtoT G r hr hg hv d10)
                        · by_cases d20 : Dir G r 2 0
                          · exact False.elim (exclude_TtoY_AtoT G r hr hg hv d01 d20)
                          · by_cases d21 : Dir G r 2 1
                            · exact False.elim (exclude_TtoY_AtoY G r hr hg hv d01 d21)
                            · by_cases f01 : Fork G r 0 1
                              · exact False.elim (exclude_TwithY G r hr hg hv f01)
                              · by_cases f13 : Fork G r 1 3
                                · by_cases d30 : Dir G r 3 0
                                  · exact False.elim (exclude_BtoT_YwithB G r hr hg hv d30 f13)
                                  · by_cases d32 : Dir G r 3 2
                                    · exact False.elim (exclude_BtoA_TwithB_YwithB G r hr hg hv d32 f03 f13)
                                    · exact accept11 G r hr d02 d10 d12 d20 d21 d23 d30 d31 d32 f01 f02 f12 f23
                                · exact accept18 G r hr d02 d10 d12 d13 d20 d21 d23 d31 f01 f02 f12 f13 f23
                · by_cases f13 : Fork G r 1 3
                  · by_cases d23 : Dir G r 2 3
                    · exact False.elim (exclude_TtoY_AtoB_YwithB G r hr hg hv d01 d23 f13)
                    · by_cases d30 : Dir G r 3 0
                      · exact False.elim (exclude_BtoT_YwithB G r hr hg hv d30 f13)
                      · by_cases d10 : Dir G r 1 0
                        · exact False.elim (exclude_YtoT G r hr hg hv d10)
                        · by_cases d20 : Dir G r 2 0
                          · exact False.elim (exclude_TtoY_AtoT G r hr hg hv d01 d20)
                          · by_cases d21 : Dir G r 2 1
                            · exact False.elim (exclude_TtoY_AtoY G r hr hg hv d01 d21)
                            · by_cases f01 : Fork G r 0 1
                              · exact False.elim (exclude_TwithY G r hr hg hv f01)
                              · by_cases f23 : Fork G r 2 3
                                · exact False.elim (exclude_TtoY_YwithB_AwithB G r hr hg hv d01 f13 f23)
                                · exact accept13 G r hr d02 d03 d10 d12 d13 d20 d21 d23 d30 f01 f02 f03 f12 f23
                  · by_cases d10 : Dir G r 1 0
                    · exact False.elim (exclude_YtoT G r hr hg hv d10)
                    · by_cases d20 : Dir G r 2 0
                      · exact False.elim (exclude_TtoY_AtoT G r hr hg hv d01 d20)
                      · by_cases d21 : Dir G r 2 1
                        · exact False.elim (exclude_TtoY_AtoY G r hr hg hv d01 d21)
                        · by_cases f01 : Fork G r 0 1
                          · exact False.elim (exclude_TwithY G r hr hg hv f01)
                          · by_cases d30 : Dir G r 3 0
                            · by_cases d31 : Dir G r 3 1
                              · exact False.elim (exclude_BtoT_BtoY G r hr hg hv d30 d31)
                              · exact accept15 G r hr d02 d03 d10 d12 d13 d20 d21 d31 f01 f02 f03 f12 f13
                            · exact accept14 G r hr d02 d03 d10 d12 d13 d20 d21 d30 f01 f02 f03 f12 f13
  · by_cases d32 : Dir G r 3 2
    · by_cases d03 : Dir G r 0 3
      · by_cases d31 : Dir G r 3 1
        · exact False.elim (exclude_TtoB_BtoY_BtoA G r hr hg hv d03 d31 d32)
        · by_cases d12 : Dir G r 1 2
          · exact False.elim (exclude_TtoB_YtoA_BtoA G r hr hg hv d03 d12 d32)
          · by_cases d13 : Dir G r 1 3
            · exact False.elim (exclude_TtoB_YtoB_BtoA G r hr hg hv d03 d13 d32)
            · by_cases f12 : Fork G r 1 2
              · exact False.elim (exclude_TtoB_BtoA_YwithA G r hr hg hv d03 d32 f12)
              · by_cases f13 : Fork G r 1 3
                · exact False.elim (exclude_TtoB_BtoA_YwithB G r hr hg hv d03 d32 f13)
                · by_cases d21 : Dir G r 2 1
                  · exact False.elim (exclude_TtoB_AtoY_BtoA G r hr hg hv d03 d21 d32)
                  · by_cases d10 : Dir G r 1 0
                    · exact False.elim (exclude_YtoT G r hr hg hv d10)
                    · by_cases f01 : Fork G r 0 1
                      · exact False.elim (exclude_TwithY G r hr hg hv f01)
                      · exact accept2 G r hr d01 d10 d12 d13 d21 d31 f01 f12 f13
      · by_cases d02 : Dir G r 0 2
        · by_cases d31 : Dir G r 3 1
          · exact False.elim (exclude_TtoA_BtoY_BtoA G r hr hg hv d02 d31 d32)
          · by_cases d12 : Dir G r 1 2
            · exact False.elim (exclude_TtoA_YtoA G r hr hg hv d02 d12)
            · by_cases d13 : Dir G r 1 3
              · exact False.elim (exclude_TtoA_YtoB_BtoA G r hr hg hv d02 d13 d32)
              · by_cases f12 : Fork G r 1 2
                · exact False.elim (exclude_TtoA_YwithA G r hr hg hv d02 f12)
                · by_cases f13 : Fork G r 1 3
                  · exact False.elim (exclude_TtoA_BtoA_YwithB G r hr hg hv d02 d32 f13)
                  · by_cases d10 : Dir G r 1 0
                    · exact False.elim (exclude_YtoT G r hr hg hv d10)
                    · by_cases d21 : Dir G r 2 1
                      · exact False.elim (exclude_TtoA_AtoY G r hr hg hv d02 d21)
                      · by_cases f01 : Fork G r 0 1
                        · exact False.elim (exclude_TwithY G r hr hg hv f01)
                        · exact accept2 G r hr d01 d10 d12 d13 d21 d31 f01 f12 f13
        · by_cases d30 : Dir G r 3 0
          · by_cases d12 : Dir G r 1 2
            · exact False.elim (exclude_YtoA_BtoT_BtoA G r hr hg hv d12 d30 d32)
            · by_cases d13 : Dir G r 1 3
              · exact False.elim (exclude_YtoB_BtoT G r hr hg hv d13 d30)
              · by_cases f12 : Fork G r 1 2
                · exact False.elim (exclude_BtoT_BtoA_YwithA G r hr hg hv d30 d32 f12)
                · by_cases d31 : Dir G r 3 1
                  · exact False.elim (exclude_BtoT_BtoY G r hr hg hv d30 d31)
                  · by_cases f13 : Fork G r 1 3
                    · exact False.elim (exclude_BtoT_YwithB G r hr hg hv d30 f13)
                    · by_cases d10 : Dir G r 1 0
                      · exact False.elim (exclude_YtoT G r hr hg hv d10)
                      · by_cases f01 : Fork G r 0 1
                        · exact False.elim (exclude_TwithY G r hr hg hv f01)
                        · exact accept10 G r hr d01 d02 d03 d10 d12 d13 d31 f01 f12 f13
          · by_cases f02 : Fork G r 0 2
            · by_cases d31 : Dir G r 3 1
              · exact False.elim (exclude_BtoY_BtoA_TwithA G r hr hg hv d31 d32 f02)
              · by_cases d12 : Dir G r 1 2
                · exact False.elim (exclude_YtoA_TwithA G r hr hg hv d12 f02)
                · by_cases d13 : Dir G r 1 3
                  · exact False.elim (exclude_YtoB_BtoA_TwithA G r hr hg hv d13 d32 f02)
                  · by_cases f12 : Fork G r 1 2
                    · exact False.elim (exclude_TwithA_YwithA G r hr hg hv f02 f12)
                    · by_cases f13 : Fork G r 1 3
                      · exact False.elim (exclude_BtoA_TwithA_YwithB G r hr hg hv d32 f02 f13)
                      · by_cases d10 : Dir G r 1 0
                        · exact False.elim (exclude_YtoT G r hr hg hv d10)
                        · by_cases f01 : Fork G r 0 1
                          · exact False.elim (exclude_TwithY G r hr hg hv f01)
                          · exact accept10 G r hr d01 d02 d03 d10 d12 d13 d31 f01 f12 f13
            · by_cases f03 : Fork G r 0 3
              · by_cases d13 : Dir G r 1 3
                · exact False.elim (exclude_YtoB_BtoA_TwithB G r hr hg hv d13 d32 f03)
                · by_cases d12 : Dir G r 1 2
                  · exact False.elim (exclude_YtoA_BtoA_TwithB G r hr hg hv d12 d32 f03)
                  · by_cases d10 : Dir G r 1 0
                    · exact False.elim (exclude_YtoT G r hr hg hv d10)
                    · by_cases d31 : Dir G r 3 1
                      · exact False.elim (exclude_BtoY_TwithB G r hr hg hv d31 f03)
                      · by_cases f01 : Fork G r 0 1
                        · exact False.elim (exclude_TwithY G r hr hg hv f01)
                        · by_cases f12 : Fork G r 1 2
                          · exact False.elim (exclude_BtoA_TwithB_YwithA G r hr hg hv d32 f03 f12)
                          · by_cases f13 : Fork G r 1 3
                            · exact False.elim (exclude_BtoA_TwithB_YwithB G r hr hg hv d32 f03 f13)
                            · exact accept10 G r hr d01 d02 d03 d10 d12 d13 d31 f01 f12 f13
              · by_cases d10 : Dir G r 1 0
                · exact False.elim (exclude_YtoT G r hr hg hv d10)
                · by_cases f01 : Fork G r 0 1
                  · exact False.elim (exclude_TwithY G r hr hg hv f01)
                  · exact accept8 G r hr d01 d02 d03 d10 d30 f01 f02 f03
    · by_cases d31 : Dir G r 3 1
      · by_cases d30 : Dir G r 3 0
        · exact False.elim (exclude_BtoT_BtoY G r hr hg hv d30 d31)
        · by_cases d02 : Dir G r 0 2
          · by_cases d12 : Dir G r 1 2
            · exact False.elim (exclude_TtoA_YtoA G r hr hg hv d02 d12)
            · by_cases f12 : Fork G r 1 2
              · exact False.elim (exclude_TtoA_YwithA G r hr hg hv d02 f12)
              · by_cases f23 : Fork G r 2 3
                · exact False.elim (exclude_TtoA_BtoY_AwithB G r hr hg hv d02 d31 f23)
                · by_cases d21 : Dir G r 2 1
                  · exact False.elim (exclude_TtoA_AtoY G r hr hg hv d02 d21)
                  · by_cases d23 : Dir G r 2 3
                    · exact False.elim (exclude_TtoA_AtoB_BtoY G r hr hg hv d02 d23 d31)
                    · by_cases d10 : Dir G r 1 0
                      · exact False.elim (exclude_YtoT G r hr hg hv d10)
                      · by_cases f01 : Fork G r 0 1
                        · exact False.elim (exclude_TwithY G r hr hg hv f01)
                        · by_cases f03 : Fork G r 0 3
                          · exact False.elim (exclude_BtoY_TwithB G r hr hg hv d31 f03)
                          · by_cases d03 : Dir G r 0 3
                            · by_cases f13 : Fork G r 1 3
                              · exact False.elim (exclude_TtoA_TtoB_BtoY_YwithB G r hr hg hv d02 d03 d31 f13)
                              · by_cases d13 : Dir G r 1 3
                                · exact False.elim (cycle_YtoB_BtoY G r hg d13 d31)
                                · exact accept19 G r hr d01 d10 d12 d13 d21 d23 d30 d32 f01 f03 f12 f13 f23
                            · exact accept7 G r hr d01 d03 d10 d12 d21 d23 d30 d32 f01 f03 f12 f23
          · by_cases d03 : Dir G r 0 3
            · by_cases d12 : Dir G r 1 2
              · exact False.elim (exclude_TtoB_YtoA_BtoY G r hr hg hv d03 d12 d31)
              · by_cases f13 : Fork G r 1 3
                · by_cases f02 : Fork G r 0 2
                  · exact False.elim (exclude_TtoB_BtoY_TwithA_YwithB G r hr hg hv d03 d31 f02 f13)
                  · by_cases d10 : Dir G r 1 0
                    · exact False.elim (exclude_YtoT G r hr hg hv d10)
                    · by_cases d20 : Dir G r 2 0
                      · exact False.elim (exclude_TtoB_AtoT_BtoY_YwithB G r hr hg hv d03 d20 d31 f13)
                      · by_cases d21 : Dir G r 2 1
                        · exact False.elim (exclude_TtoB_AtoY_BtoY G r hr hg hv d03 d21 d31)
                        · by_cases d23 : Dir G r 2 3
                          · exact False.elim (exclude_TtoB_AtoB_BtoY_YwithB G r hr hg hv d03 d23 d31 f13)
                          · by_cases f01 : Fork G r 0 1
                            · exact False.elim (exclude_TwithY G r hr hg hv f01)
                            · by_cases f03 : Fork G r 0 3
                              · exact False.elim (exclude_BtoY_TwithB G r hr hg hv d31 f03)
                              · by_cases f12 : Fork G r 1 2
                                · exact False.elim (exclude_TtoB_BtoY_YwithA G r hr hg hv d03 d31 f12)
                                · by_cases f23 : Fork G r 2 3
                                  · exact False.elim (exclude_TtoB_BtoY_YwithB_AwithB G r hr hg hv d03 d31 f13 f23)
                                  · exact accept12 G r hr d02 d10 d12 d20 d21 d23 d30 d32 f01 f02 f03 f12 f23
                · by_cases f12 : Fork G r 1 2
                  · exact False.elim (exclude_TtoB_BtoY_YwithA G r hr hg hv d03 d31 f12)
                  · by_cases d10 : Dir G r 1 0
                    · exact False.elim (exclude_YtoT G r hr hg hv d10)
                    · by_cases d21 : Dir G r 2 1
                      · exact False.elim (exclude_TtoB_AtoY_BtoY G r hr hg hv d03 d21 d31)
                      · by_cases f01 : Fork G r 0 1
                        · exact False.elim (exclude_TwithY G r hr hg hv f01)
                        · by_cases f03 : Fork G r 0 3
                          · exact False.elim (exclude_BtoY_TwithB G r hr hg hv d31 f03)
                          · by_cases d13 : Dir G r 1 3
                            · exact False.elim (cycle_YtoB_BtoY G r hg d13 d31)
                            · by_cases f23 : Fork G r 2 3
                              · by_cases f02 : Fork G r 0 2
                                · exact False.elim (exclude_BtoY_TwithA_AwithB G r hr hg hv d31 f02 f23)
                                · exact accept16 G r hr d01 d02 d10 d12 d13 d21 d30 d32 f01 f02 f03 f12 f13
                              · exact accept17 G r hr d01 d02 d10 d12 d13 d21 d30 d32 f01 f03 f12 f13 f23
            · by_cases f02 : Fork G r 0 2
              · by_cases d12 : Dir G r 1 2
                · exact False.elim (exclude_YtoA_TwithA G r hr hg hv d12 f02)
                · by_cases d10 : Dir G r 1 0
                  · exact False.elim (exclude_YtoT G r hr hg hv d10)
                  · by_cases f01 : Fork G r 0 1
                    · exact False.elim (exclude_TwithY G r hr hg hv f01)
                    · by_cases f03 : Fork G r 0 3
                      · exact False.elim (exclude_BtoY_TwithB G r hr hg hv d31 f03)
                      · by_cases f12 : Fork G r 1 2
                        · exact False.elim (exclude_TwithA_YwithA G r hr hg hv f02 f12)
                        · by_cases f23 : Fork G r 2 3
                          · exact False.elim (exclude_BtoY_TwithA_AwithB G r hr hg hv d31 f02 f23)
                          · exact accept9 G r hr d01 d02 d03 d10 d12 d30 d32 f01 f03 f12 f23
              · by_cases d10 : Dir G r 1 0
                · exact False.elim (exclude_YtoT G r hr hg hv d10)
                · by_cases f01 : Fork G r 0 1
                  · exact False.elim (exclude_TwithY G r hr hg hv f01)
                  · by_cases f03 : Fork G r 0 3
                    · exact False.elim (exclude_BtoY_TwithB G r hr hg hv d31 f03)
                    · exact accept8 G r hr d01 d02 d03 d10 d30 f01 f02 f03
      · by_cases d02 : Dir G r 0 2
        · by_cases d12 : Dir G r 1 2
          · exact False.elim (exclude_TtoA_YtoA G r hr hg hv d02 d12)
          · by_cases f12 : Fork G r 1 2
            · exact False.elim (exclude_TtoA_YwithA G r hr hg hv d02 f12)
            · by_cases d30 : Dir G r 3 0
              · by_cases d10 : Dir G r 1 0
                · exact False.elim (exclude_YtoT G r hr hg hv d10)
                · by_cases d13 : Dir G r 1 3
                  · exact False.elim (exclude_YtoB_BtoT G r hr hg hv d13 d30)
                  · by_cases d21 : Dir G r 2 1
                    · exact False.elim (exclude_TtoA_AtoY G r hr hg hv d02 d21)
                    · by_cases f01 : Fork G r 0 1
                      · exact False.elim (exclude_TwithY G r hr hg hv f01)
                      · by_cases f13 : Fork G r 1 3
                        · exact False.elim (exclude_BtoT_YwithB G r hr hg hv d30 f13)
                        · exact accept2 G r hr d01 d10 d12 d13 d21 d31 f01 f12 f13
              · by_cases d10 : Dir G r 1 0
                · exact False.elim (exclude_YtoT G r hr hg hv d10)
                · by_cases d21 : Dir G r 2 1
                  · exact False.elim (exclude_TtoA_AtoY G r hr hg hv d02 d21)
                  · by_cases f01 : Fork G r 0 1
                    · exact False.elim (exclude_TwithY G r hr hg hv f01)
                    · exact accept1 G r hr d01 d10 d12 d21 d30 d31 d32 f01 f12
        · by_cases d30 : Dir G r 3 0
          · by_cases d12 : Dir G r 1 2
            · by_cases f02 : Fork G r 0 2
              · exact False.elim (exclude_YtoA_TwithA G r hr hg hv d12 f02)
              · by_cases f23 : Fork G r 2 3
                · exact False.elim (exclude_YtoA_BtoT_AwithB G r hr hg hv d12 d30 f23)
                · by_cases d10 : Dir G r 1 0
                  · exact False.elim (exclude_YtoT G r hr hg hv d10)
                  · by_cases d13 : Dir G r 1 3
                    · exact False.elim (exclude_YtoB_BtoT G r hr hg hv d13 d30)
                    · by_cases f01 : Fork G r 0 1
                      · exact False.elim (exclude_TwithY G r hr hg hv f01)
                      · by_cases f13 : Fork G r 1 3
                        · exact False.elim (exclude_BtoT_YwithB G r hr hg hv d30 f13)
                        · exact accept5 G r hr d01 d02 d10 d13 d31 d32 f01 f02 f13 f23
            · by_cases d10 : Dir G r 1 0
              · exact False.elim (exclude_YtoT G r hr hg hv d10)
              · by_cases d13 : Dir G r 1 3
                · exact False.elim (exclude_YtoB_BtoT G r hr hg hv d13 d30)
                · by_cases f01 : Fork G r 0 1
                  · exact False.elim (exclude_TwithY G r hr hg hv f01)
                  · by_cases f13 : Fork G r 1 3
                    · exact False.elim (exclude_BtoT_YwithB G r hr hg hv d30 f13)
                    · by_cases f12 : Fork G r 1 2
                      · by_cases f02 : Fork G r 0 2
                        · exact False.elim (exclude_TwithA_YwithA G r hr hg hv f02 f12)
                        · by_cases f23 : Fork G r 2 3
                          · exact False.elim (exclude_BtoT_YwithA_AwithB G r hr hg hv d30 f12 f23)
                          · exact accept5 G r hr d01 d02 d10 d13 d31 d32 f01 f02 f13 f23
                      · exact accept6 G r hr d01 d02 d10 d12 d13 d31 d32 f01 f12 f13
          · by_cases d10 : Dir G r 1 0
            · exact False.elim (exclude_YtoT G r hr hg hv d10)
            · by_cases f01 : Fork G r 0 1
              · exact False.elim (exclude_TwithY G r hr hg hv f01)
              · by_cases f02 : Fork G r 0 2
                · by_cases d12 : Dir G r 1 2
                  · exact False.elim (exclude_YtoA_TwithA G r hr hg hv d12 f02)
                  · by_cases f12 : Fork G r 1 2
                    · exact False.elim (exclude_TwithA_YwithA G r hr hg hv f02 f12)
                    · exact accept4 G r hr d01 d02 d10 d12 d30 d31 d32 f01 f12
                · exact accept3 G r hr d01 d02 d10 d30 d31 d32 f01 f02

end IdTheory.Discovered.Shape68

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape68.F IdTheory.Discovered.Shape68.C :=
  IdTheory.Discovered.Shape68.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape68.F IdTheory.Discovered.Shape68.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape68.necessary

#print axioms IdTheory.Discovered.Shape68.necessary
