import IdTheory
import IdTheory.Formula
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace IdTheory.Discovered.Shape22

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b | t) (sum_{t} P(t | a) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 {2}) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((({Y} ⊥ {T} | {} in G[under T]) ∧ ({Y} ⊥ {T} | {A, B} in G) ∧ (({Y} ⊥ {A} | {B, T} in G) ∨ ({Y} ⊥ {B} | {A, T} in G) ∨ ({A} ⊥ {B} | {T} in G))) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({Y} ⊥ {B} | {A, T} in G) ∧ (({A} ⊥ {T} | {} in G) ∨ ({Y} ⊥ {A} | {} in G))) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {B} | {A} in G) ∧ ({B} ⊥ {T} | {} in G) ∧ (({Y} ⊥ {A} | {B} in G) ∨ (({A} ⊥ {T} | {} in G) ∧ ({A} ⊥ {B} | {} in G)))) ∨ (({T} ⊥ {Y} | {} in G[bar T,B]) ∧ ({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {} in G[bar T; under B]) ∧ ({B} ⊥ {Y} | {T, A} in G[under B]) ∧ ({B} ⊥ {A, T} | {} in G[bar B]) ∧ (({A} ⊥ {T} | {} in G) ∨ ({A} ⊥ {Y} | {} in G[bar B])))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [1] [0] []) (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.or (.dsep ⟨[], []⟩ [1] [2] [3, 0]) (.or (.dsep ⟨[], []⟩ [1] [3] [2, 0]) (.dsep ⟨[], []⟩ [2] [3] [0]))))) (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.and (.dsep ⟨[], []⟩ [1] [3] [2, 0]) (.or (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [1] [2] [])))) (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.and (.dsep ⟨[], []⟩ [0] [3] [2]) (.and (.dsep ⟨[], []⟩ [3] [0] []) (.or (.dsep ⟨[], []⟩ [1] [2] [3]) (.and (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [2] [3] [])))))) (.and (.dsep ⟨[0, 3], []⟩ [0] [1] []) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.and (.dsep ⟨[0], [3]⟩ [3] [1] []) (.and (.dsep ⟨[], [3]⟩ [3] [1] [0, 2]) (.and (.dsep ⟨[3], []⟩ [3] [2, 0] []) (.or (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[3], []⟩ [2] [1] []))))))))))
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
noncomputable section

/-
We use two kinds of facts about the four roles. An arrow is a directed path
whose internal nodes are outside the roles. A fork transmits one bit from
a non-role source to two roles along such paths. The first part of the
proof lifts small countermodels using these facts. The second part proves
d-separation by colouring the ancestral moral graph. The final resolution
proof combines the resulting implications.
-/

-- Net lists the input signals at each role. Left inputs are role values
-- and right inputs are independent fair bits. The integer weights sum to
-- 40 at each role. For the intervention we omit the treatment factor
-- and fix T when taking the margin.
abbrev R := Fin 4
abbrev Bits (k : ℕ) := Fin k → Bool
abbrev Row := Bits 4
abbrev Env (k : ℕ) := Row × Bits k
abbrev Wire (k : ℕ) := R ⊕ Fin k
abbrev Net (k : ℕ) := R → List (Wire k)
variable {k : ℕ}

def signal (u : Env k) : Wire k → Bool := Sum.elim u.1 u.2
def hit (p : Net k) (a : R) (u : Env k) : ℕ :=
  1 + (min 5 ((p a).map (fun s => (signal u s).toNat)).sum)^2
def wt (p : Net k) (a : R) (u : Env k) (b : Bool) : ℕ :=
  if b then hit p a u else 40 - hit p a u
def row (t y a b : Bool) : Row := ![t,y,a,b]
def enumB : (n : ℕ) → (Bits n → ℕ) → ℕ
  | 0, f => f (fun _ => false)
  | n+1, f => enumB n (fun u => f (Fin.cons (α := fun _ => Bool) true u)) +
               enumB n (fun u => f (Fin.cons (α := fun _ => Bool) false u))

def count (p : Net k) (d : Bool) (x : Row) : ℕ :=
  enumB k fun h =>
    let w := fun i => wt p i (x,h) (x i)
    (if d then 40 else w 0) * w 1 * w 2 * w 3

def cell (p : Net k) (d t y a b : Bool) : ℕ := count p d (row t y a b)
def two {M : Type} [Add M] (f : Bool → M) := f true + f false
def tab (p : Net k) (t a b : Bool) := two fun y => cell p false t y a b
def ta (p : Net k) (t a : Bool) := two fun b => tab p t a b
def tb (p : Net k) (t b : Bool) := two fun a => tab p t a b
def tt (p : Net k) (t : Bool) := two fun a => ta p t a
def aa (p : Net k) (a : Bool) := two fun t => ta p t a
def lhs (p : Net k) : ℚ :=
  two fun a => two fun b =>
    (ta p true a : ℚ) / tt p true * ((tb p true b : ℚ) / tt p true *
      two fun t => (ta p t a : ℚ) / aa p a * ((cell p false t true a b : ℚ) / tab p t a b))
def scale (k : ℕ) := 2^k * 40^4
def rhs (p : Net k) : ℚ :=
  ((two fun a => two fun b => cell p true true true a b : ℕ) : ℚ) / scale k

theorem enum_sum (n : ℕ) (f : Bits n → ℕ) : enumB n f = ∑ h, f h := by
  induction n with
  | zero =>
    rw [enumB, Fintype.sum_unique]
    congr 1
    exact Subsingleton.elim _ _
  | succ n ih =>
    rw [enumB, ih, ih, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)) f,
      Fintype.sum_prod_type, Fintype.sum_bool]
    rfl

def law (p : Net k) (d : Bool) (x : Row) : ℚ := (count p d x : ℚ) / scale k

theorem scale_ne (k : ℕ) : (scale k : ℚ) ≠ 0 := by unfold scale; positivity

-- Convert the binary sums to the marginals in the definition of F.
theorem etaR (x : Row) : row (x 0) (x 1) (x 2) (x 3) = x := by
  funext i; fin_cases i <;> rfl

theorem marg_t (p : Net k) (t y a b : Bool) :
    marg (law p false) {0} (row t y a b) = ((tt p t : ℕ) : ℚ) / (scale k : ℚ) := by
  unfold marg
  symm
  trans ∑ z : Bool × Bool × Bool, law p false (row t z.2.2 z.1 z.2.1)
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, law, tt, ta, tab, cell, two, Nat.cast_add, add_div]
  refine sum_bij' (fun z _ => row t z.2.2 z.1 z.2.1) (fun x _ => (x 2, x 3, x 1))
    ?_ (fun _ _ => mem_univ _) (fun _ _ => rfl) ?_ (fun _ _ => rfl)
  · intro z _
    simp only [mem_filter, mem_univ, true_and]
    intro i hi
    simp only [mem_singleton] at hi
    rcases hi with rfl; rfl
  · intro x hx
    simp only [mem_filter] at hx
    have ht : x 0 = t := hx.2 0 (by decide)
    rw [← ht]
    exact etaR x

theorem marg_a (p : Net k) (t y a b : Bool) :
    marg (law p false) {2} (row t y a b) = ((aa p a : ℕ) : ℚ) / (scale k : ℚ) := by
  unfold marg
  symm
  trans ∑ z : Bool × Bool × Bool, law p false (row z.1 z.2.2 a z.2.1)
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, law, aa, ta, tab, cell, two, Nat.cast_add, add_div]
  refine sum_bij' (fun z _ => row z.1 z.2.2 a z.2.1) (fun x _ => (x 0, x 3, x 1))
    ?_ (fun _ _ => mem_univ _) (fun _ _ => rfl) ?_ (fun _ _ => rfl)
  · intro z _
    simp only [mem_filter, mem_univ, true_and]
    intro i hi
    simp only [mem_singleton] at hi
    rcases hi with rfl; rfl
  · intro x hx
    simp only [mem_filter] at hx
    have ha : x 2 = a := hx.2 2 (by decide)
    rw [← ha]
    exact etaR x

theorem marg_ta (p : Net k) (t y a b : Bool) :
    marg (law p false) {0, 2} (row t y a b) = ((ta p t a : ℕ) : ℚ) / (scale k : ℚ) := by
  unfold marg
  symm
  trans ∑ z : Bool × Bool, law p false (row t z.2 a z.1)
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, law, ta, tab, cell, two, Nat.cast_add, add_div]
  refine sum_bij' (fun z _ => row t z.2 a z.1) (fun x _ => (x 3, x 1))
    ?_ (fun _ _ => mem_univ _) (fun _ _ => rfl) ?_ (fun _ _ => rfl)
  · intro z _
    simp only [mem_filter, mem_univ, true_and]
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;> rfl
  · intro x hx
    simp only [mem_filter] at hx
    have ht : x 0 = t := hx.2 0 (by decide)
    have ha : x 2 = a := hx.2 2 (by decide)
    rw [← ht, ← ha]
    exact etaR x

theorem marg_tb (p : Net k) (t y a b : Bool) :
    marg (law p false) {0, 3} (row t y a b) = ((tb p t b : ℕ) : ℚ) / (scale k : ℚ) := by
  unfold marg
  symm
  trans ∑ z : Bool × Bool, law p false (row t z.2 z.1 b)
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, law, tb, tab, cell, two, Nat.cast_add, add_div]
  refine sum_bij' (fun z _ => row t z.2 z.1 b) (fun x _ => (x 2, x 1))
    ?_ (fun _ _ => mem_univ _) (fun _ _ => rfl) ?_ (fun _ _ => rfl)
  · intro z _
    simp only [mem_filter, mem_univ, true_and]
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;> rfl
  · intro x hx
    simp only [mem_filter] at hx
    have ht : x 0 = t := hx.2 0 (by decide)
    have hb : x 3 = b := hx.2 3 (by decide)
    rw [← ht, ← hb]
    exact etaR x

theorem marg_tab (p : Net k) (t y a b : Bool) :
    marg (law p false) {0, 2, 3} (row t y a b) = ((tab p t a b : ℕ) : ℚ) / (scale k : ℚ) := by
  unfold marg
  symm
  trans ∑ z : Bool, law p false (row t z a b)
  · simp only [Fintype.sum_bool, law, tab, cell, two, Nat.cast_add, add_div]
  refine sum_bij' (fun z _ => row t z a b) (fun x _ => (x 1))
    ?_ (fun _ _ => mem_univ _) (fun _ _ => rfl) ?_ (fun _ _ => rfl)
  · intro z _
    simp only [mem_filter, mem_univ, true_and]
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> rfl
  · intro x hx
    simp only [mem_filter] at hx
    have ht : x 0 = t := hx.2 0 (by decide)
    have ha : x 2 = a := hx.2 2 (by decide)
    have hb : x 3 = b := hx.2 3 (by decide)
    rw [← ht, ← ha, ← hb]
    exact etaR x

theorem marg_tyab (p : Net k) (t y a b : Bool) :
    marg (law p false) {0, 1, 2, 3} (row t y a b) = ((cell p false t y a b : ℕ) : ℚ) / (scale k : ℚ) := by
  unfold marg
  symm
  trans ∑ z : Unit, law p false (row t y a b)
  · simp only [Fintype.sum_unique, law, cell]
  refine sum_bij' (fun z _ => row t y a b) (fun x _ => ())
    ?_ (fun _ _ => mem_univ _) (fun _ _ => rfl) ?_ (fun _ _ => rfl)
  · intro z _
    simp only [mem_filter, mem_univ, true_and]
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> trivial
  · intro x hx
    simp only [mem_filter] at hx
    have ht : x 0 = t := hx.2 0 (by decide)
    have hy : x 1 = y := hx.2 1 (by decide)
    have ha : x 2 = a := hx.2 2 (by decide)
    have hb : x 3 = b := hx.2 3 (by decide)
    rw [← ht, ← hy, ← ha, ← hb]
    exact etaR x

theorem marg_ty (p : Net k) (t y a b : Bool) :
    marg (law p true) {0, 1} (row t y a b) = ((two fun a => two fun b => cell p true t y a b : ℕ) : ℚ) / (scale k : ℚ) := by
  unfold marg
  symm
  trans ∑ z : Bool × Bool, law p true (row t y z.1 z.2)
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, law, cell, two, Nat.cast_add, add_div]
  refine sum_bij' (fun z _ => row t y z.1 z.2) (fun x _ => (x 2, x 3))
    ?_ (fun _ _ => mem_univ _) (fun _ _ => rfl) ?_ (fun _ _ => rfl)
  · intro z _
    simp only [mem_filter, mem_univ, true_and]
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;> rfl
  · intro x hx
    simp only [mem_filter] at hx
    have ht : x 0 = t := hx.2 0 (by decide)
    have hy : x 1 = y := hx.2 1 (by decide)
    rw [← ht, ← hy]
    exact etaR x

theorem eval_ab (P : Row → ℚ) (f : Formula R) (t y a b : Bool) :
    (Formula.sum {2, 3} f).eval P (row t y a b) =
      two fun a => two fun b => f.eval P (row t y a b) := by
  rw [Formula.eval_sum]
  symm
  trans ∑ z : Bool × Bool, f.eval P (row t y z.1 z.2)
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, two]
  refine sum_bij' (fun z _ => row t y z.1 z.2) (fun x _ => (x 2, x 3))
    ?_ (fun _ _ => mem_univ _) (fun _ _ => rfl) ?_ (fun _ _ => rfl)
  · intro z _
    simp only [mem_filter, mem_univ, true_and]
    intro i hi
    fin_cases i <;> first | rfl | exact (hi (by decide)).elim
  · intro x hx
    simp only [mem_filter] at hx
    have ht : x 0 = t := hx.2 0 (by decide)
    have hy : x 1 = y := hx.2 1 (by decide)
    rw [← ht, ← hy]
    exact etaR x

theorem eval_t (P : Row → ℚ) (f : Formula R) (t y a b : Bool) :
    (Formula.sum {0} f).eval P (row t y a b) =
      two fun t => f.eval P (row t y a b) := by
  rw [Formula.eval_sum]
  symm
  trans ∑ z : Bool, f.eval P (row z y a b)
  · simp only [Fintype.sum_bool, two]
  refine sum_bij' (fun z _ => row z y a b) (fun x _ => (x 0))
    ?_ (fun _ _ => mem_univ _) (fun _ _ => rfl) ?_ (fun _ _ => rfl)
  · intro z _
    simp only [mem_filter, mem_univ, true_and]
    intro i hi
    fin_cases i <;> first | rfl | exact (hi (by decide)).elim
  · intro x hx
    simp only [mem_filter] at hx
    have hy : x 1 = y := hx.2 1 (by decide)
    have ha : x 2 = a := hx.2 2 (by decide)
    have hb : x 3 = b := hx.2 3 (by decide)
    rw [← hy, ← ha, ← hb]
    exact etaR x

theorem numeric (p : Net k) :
    F.eval (law p false) (row true true true true) = lhs p := by
  simp only [F, eval_ab, Formula.eval_mul, eval_t, Formula.eval_prob, cond,
    singleton_union, insert_comm, show ({2,0} : Finset R) = {0,2} by decide,
    show ({3,0} : Finset R) = {0,3} by decide, marg_t, marg_ta, marg_tb, marg_a, marg_tab, marg_tyab, div_div_div_cancel_right₀ (scale_ne k), lhs]
open Filter Topology

-- Restrict to the role values via a bijection at each role. In the
-- limiting model, the joint on the roles is strictly positive, even
-- though the full joint may assign zero mass to some configurations.
section Transfer
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}
variable {V : Fin n → Type}
abbrev Vec (V : Fin n → Type) := ∀ i, V i
abbrev Tables (V : Fin n → Type) := ∀ i, Vec V → V i → ℝ
abbrev View (r : R → Fin n) (V : Fin n → Type) := ∀ a, V (r a) ≃ Bool
def see (e : View r V) (x : Vec V) : Row := fun a => e a (x (r a))
def total (T : Fin n) (c : Tables V) (d : Bool) (x : Vec V) :=
  ∏ i, if d = true ∧ i = T then (1 : ℝ) else c i x (x i)

theorem liftRow (ir : Function.Injective r) (e : View r V) (x : Vec V) (u : Row) :
    ∃ z : Vec V, see e z = u ∧ ∀ i, i ∉ Set.range r → z i = x i := by
  classical
  let val (i : Fin n) (h : i ∈ Set.range r) : V i :=
    (show r h.choose = i from h.choose_spec) ▸ (e h.choose).symm (u h.choose)
  refine ⟨fun i => if h : i ∈ Set.range r then val i h else x i, ?_, ?_⟩
  · funext a
    have h : r a ∈ Set.range r := ⟨a,rfl⟩
    simp only [see, dite_eq_left h]
    have hval : ∀ (b : R) (hb : r b = r a),
        e a (hb ▸ (e b).symm (u b)) = u a := by
      intro b hb
      obtain rfl := ir hb
      exact (e b).apply_symm_apply _
    exact hval h.choose h.choose_spec
  · intro i hi
    exact dite_eq_right hi

theorem seeImage (e : View r V) (S : Finset R) (x z : Vec V) :
    (∀ i ∈ S.image r, z i = x i) ↔ ∀ a ∈ S, see e z a = see e x a := by
  simp [see]

variable [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem sumSee (ir : Function.Injective r) (e : View r V) (S : Finset R) (x : Vec V)
    (f : Vec V → ℝ) (g : Row → ℝ) (eq : ∀ x, f x = g (see e x)) :
    ∑ z ∈ @Finset.filter _ (fun z : Vec V => ∀ i ∉ S.image r, z i = x i) (fun _ => Fintype.decidableForallFintype) univ, f z =
    ∑ u ∈ @Finset.filter _ (fun u : Row => ∀ a ∉ S, u a = see e x a) (fun _ => Fintype.decidableForallFintype) univ, g u := by
  refine sum_bij (fun z _ => see e z) ?_ ?_ ?_ (fun z _ => eq z)
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    intro a ha
    exact congrArg (e a) (hz (r a) (by simpa [ir.eq_iff]))
  · intro z hz w hw h
    simp only [mem_filter, mem_univ, true_and] at hz hw
    funext i
    by_cases hi : i ∈ S.image r
    · obtain ⟨a,_,rfl⟩ := mem_image.mp hi
      exact (e a).injective (congrFun h a)
    · exact (hz i hi).trans (hw i hi).symm
  · intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    obtain ⟨z,hz,hx⟩ := liftRow ir e x u
    refine ⟨z,?_,hz⟩
    intro i hi
    by_cases hr : i ∈ Set.range r
    · obtain ⟨a,rfl⟩ := hr
      apply (e a).injective
      exact (congrFun hz a).trans (hu a (fun ha => hi (mem_image_of_mem r ha)))
    · exact hx i hr

def simple : Formula R → Prop
  | .prob _ _ => True
  | .mul f g => simple f ∧ simple g
  | .sum _ f => simple f
  | .div _ _ => False

theorem tendEval {P : ℝ → Vec V → ℝ} {L : Row → ℝ}
    (e : View r V)
    (h : ∀ (S : Finset R) x,
      Tendsto (fun ε => marg (P ε) (S.image r) x) (𝓝[>] 0) (𝓝 (marg L S (see e x))))
    (hp : ∀ u, 0 < L u) (ir : Function.Injective r) (f : Formula R)
    (nd : simple f) (x : Vec V) :
    Tendsto (fun ε => (f.map r).eval (P ε) x) (𝓝[>] 0) (𝓝 (f.eval L (see e x))) := by
  induction f generalizing x with
  | prob v S =>
    have hn : 0 < marg L S (see e x) :=
      sum_pos (fun z _ => hp z) ⟨see e x, by simp⟩
    have h1 := h ({v} ∪ S) x
    rw [image_union, image_singleton] at h1
    exact h1.div (h S x) hn.ne'
  | mul f g hf hg => exact (hf nd.1 x).mul (hg nd.2 x)
  | sum S f ih =>
    simp only [Formula.map, Formula.eval_sum]
    rw [← sumSee ir e S x (fun z => f.eval L (see e z)) (f.eval L) (fun _ => rfl)]
    exact tendsto_finsetSum _ (fun z _ => ih nd z)
  | div => exact False.elim nd

theorem total_effect (m : Model G V) (T Y : Fin n) (x : Vec V) :
    m.effect T Y x = marg (total T m.cpt true) {T,Y} x := by
  unfold Model.effect marg
  rw [sum_filter, sum_filter]
  apply sum_congr rfl
  intro z _
  have eq : total T m.cpt true z = ∏ i ∈ univ \ {T}, m.cpt i z (z i) := by
    rw [show univ \ {T} = univ.filter (fun i => i ≠ T) by ext; simp, prod_filter]
    simp [total, ite_not]
  simp only [Model.doJoint, mem_insert, mem_singleton, forall_eq, forall_eq_or_imp, eq]
  split_ifs <;> simp_all

structure Loose (G : Graph (Fin n)) (V : Fin n → Type) [∀ i, Fintype (V i)] where
  c : Tables V
  loc : ∀ i x z, (∀ j ∈ G i, x j = z j) → c i x = c i z
  nn : ∀ i x v, 0 ≤ c i x v
  norm : ∀ i x, ∑ v, c i x v = 1

def mix (m : Loose G V) (ε : ℝ) : Tables V :=
  fun i x v => (1 - ε) * m.c i x v + ε / Fintype.card (V i)

def noisy [∀ i, Nonempty (V i)] (m : Loose G V) (ε : ℝ) (he : ε ∈ Set.Ioo 0 1) :
    Model G V where
  cpt := mix m ε
  local_ i x z h := by funext v; simp only [mix, m.loc i x z h]
  pos i x v := add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr he.2.le) (m.nn i x v))
    (div_pos he.1 (by exact_mod_cast Fintype.card_pos))
  norm i x := by
    have h : (Fintype.card (V i) : ℝ) ≠ 0 := by positivity
    simp only [mix, sum_add_distrib, ← mul_sum, m.norm, sum_const, card_univ, nsmul_eq_mul]
    field_simp
    ring

theorem tendTotal (m : Loose G V) (T : Fin n) (d : Bool) (S : Finset (Fin n)) (x : Vec V) :
    Tendsto (fun ε => marg (total T (mix m ε) d) S x) (𝓝[>] 0)
      (𝓝 (marg (total T m.c d) S x)) := by
  unfold marg
  apply tendsto_finsetSum
  intro z _
  unfold total
  apply tendsto_finsetProd
  intro i _
  by_cases hi : d = true ∧ i = T
  · simp only [ite_eq_left hi]; exact tendsto_const_nhds
  simp only [ite_eq_right hi, mix]
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub ht).mul_const (m.c i z (z i))).add
    (ht.div_const (Fintype.card (V i) : ℝ))

-- Apply validity to the mixtures for 0 < ε < 1, then use uniqueness
-- of the right limit at zero.
theorem pass [∀ i, Nonempty (V i)] (ir : Function.Injective r)
    (hv : Formula.Valid G V (F.map r) (r 0) (r 1))
    (m : Loose G V) (e : View r V) (L : Bool → Row → ℝ)
    (hp : ∀ u, 0 < L false u)
    (hm : ∀ d S x, marg (total (r 0) m.c d) (S.image r) x = marg (L d) S (see e x))
    (x : Vec V) :
    F.eval (L false) (see e x) = marg (L true) {0,1} (see e x) := by
  have h1 := tendEval (P := fun ε => total (r 0) (mix m ε) false) e
    (fun S z => by rw [← hm]; exact tendTotal m _ _ _ _) hp ir F
    ⟨trivial,trivial,trivial,trivial⟩ x
  have h2 := tendTotal m (r 0) true (image r {0,1}) x
  rw [hm, image_insert, image_singleton] at h2
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε he
  exact (hv (noisy m ε he) x).trans (total_effect _ _ _ _)

end Transfer
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

-- Flow stops at the first role after the source. A port ends with
-- one more edge, which is allowed to enter a role.
inductive Flow (G : Graph (Fin n)) (r : R → Fin n) (s : Fin n) : Fin n → Prop where
  | start : Flow G r s s
  | step {i j} : i ∉ Set.range r → j ∈ G i → Flow G r s j → Flow G r s i

def port (G : Graph (Fin n)) (r : R → Fin n) (s i : Fin n) :=
  ∃ j ∈ G i, Flow G r s j
def arrow (G : Graph (Fin n)) (r : R → Fin n) (a b : R) := port G r (r a) (r b)
def fork (G : Graph (Fin n)) (r : R → Fin n) (a b : R) :=
  ∃ s, s ∉ Set.range r ∧ port G r s (r a) ∧ port G r s (r b)

theorem arrow_lt {ρ : Fin n → ℕ} (rank : ∀ i, ∀ j ∈ G i, ρ j < ρ i)
    {a b : R} (h : arrow G r a b) : ρ (r a) < ρ (r b) := by
  obtain ⟨j,hj,hf⟩ := h
  have le : ρ (r a) ≤ ρ j := by
    clear hj
    induction hf with
    | start => exact le_rfl
    | step _ he _ ih => exact ih.trans (rank _ _ he).le
  exact le.trans_lt (rank _ _ hj)

def src (r : R → Fin n) (w : Fin k → Fin n) : Wire k → Fin n := Sum.elim r w
def feeds (G : Graph (Fin n)) (r : R → Fin n) (p : Net k) (w : Fin k → Fin n) :=
  ∀ a, ∀ s ∈ p a, port G r (src r w s) (r a)

theorem hit_lt (p : Net k) (a : R) (u : Env k) : hit p a u < 40 := by
  unfold hit
  have h := min_le_left 5 ((p a).map (fun s => (signal u s).toNat)).sum
  have ht := Nat.pow_le_pow_left h 2
  omega
theorem wt_pos (p : Net k) (a : R) (u : Env k) (b : Bool) : 0 < wt p a u b := by
  cases b
  · exact Nat.sub_pos_of_lt (hit_lt p a u)
  · exact Nat.add_pos_left Nat.one_pos _

def prob (p : Net k) (a : R) (u : Env k) (b : Bool) : ℝ := wt p a u b / (40 : ℝ)

theorem prob_sum (p : Net k) (a : R) (u : Env k) : ∑ b, prob p a u b = 1 := by
  rw [Fintype.sum_bool]
  simp only [prob, wt, ite_true, Bool.false_eq_true, ite_false, Nat.cast_sub (hit_lt p a u).le]
  push_cast
  ring

abbrev Dice (w : Fin k → Fin n) (i : Fin n) := {j // w j = i} → Bool
def splitD (w : Fin k → Fin n) : Bits k ≃ (∀ i, Dice w i) where
  toFun h _ j := h j.val
  invFun d j := d (w j) ⟨j,rfl⟩
  left_inv _ := rfl
  right_inv d := by funext i j; rcases j with ⟨j,rfl⟩; rfl

section Sim
variable {V : Fin n → Type}
structure Design (G : Graph (Fin n)) (r : R → Fin n) (V : Fin n → Type) (p : Net k) where
  inj : Function.Injective r
  e : View r V
  enc : ∀ i, i ∉ Set.range r → Env k ≃ V i
  w : Fin k → Fin n
  out : ∀ j, w j ∉ Set.range r
  good : feeds G r p w

namespace Design
variable {p : Net k} (D : Design G r V p)
open scoped Classical

-- A non-role node carries all signals it can receive. Coordinates
-- for unreachable signals are set to false. This also allows multiple
-- fork bits to originate at the same node.
def mask (i : Fin n) (u : Env k) : Env k :=
  (fun a => if Flow G r (r a) i then u.1 a else false,
   fun j => if Flow G r (D.w j) i then u.2 j else false)

def atRole (a : R) (i : Fin n) (ha : r a = i) (b : Bool) : V i :=
  ha ▸ (D.e a).symm b

def pack (u : Env k) : Vec V := fun i =>
  if h : i ∈ Set.range r then
    D.atRole h.choose i h.choose_spec (u.1 h.choose)
  else D.enc i h (D.mask i u)

theorem pack_r (a : R) (u : Env k) :
    D.pack u (r a) = (D.e a).symm (u.1 a) := by
  have h : r a ∈ Set.range r := ⟨a,rfl⟩
  rw [pack, dite_eq_left h]
  have aux : ∀ (b : R) (hb : r b = r a), D.atRole b (r a) hb (u.1 b) = (D.e a).symm (u.1 a) := by
    intro b hb
    obtain rfl := D.inj hb
    rfl
  exact aux _ h.choose_spec

theorem see_pack (u : Env k) : see D.e (D.pack u) = u.1 := by
  funext a; simp [see, pack_r]

theorem fromRole {s i : Fin n} (hi : i ∈ Set.range r) (hf : Flow G r s i) : s = i := by
  cases hf with
  | start => rfl
  | step hn => exact (hn hi).elim

theorem read {i : Fin n} {u v : Env k} (eq : D.pack u i = D.pack v i)
    {s : Wire k} (hf : Flow G r (src r D.w s) i) : signal u s = signal v s := by
  by_cases hi : i ∈ Set.range r
  · obtain ⟨a,rfl⟩ := hi
    cases s with
    | inl b =>
      have hb : r b = r a := fromRole ⟨a,rfl⟩ hf
      obtain rfl := D.inj hb
      rw [D.pack_r, D.pack_r] at eq
      exact (D.e _).symm.injective eq
    | inr j =>
      have hj : D.w j = r a := fromRole ⟨a,rfl⟩ hf
      exact (D.out j ⟨a,hj.symm⟩).elim
  · simp only [pack, dite_eq_right hi] at eq
    have he := (D.enc i hi).injective eq
    cases s with
    | inl a =>
      change Flow G r (r a) i at hf
      simpa only [mask, ite_eq_left hf, signal, Sum.elim_inl, Sum.elim_inr] using congrFun (congrArg Prod.fst he) a
    | inr j =>
      change Flow G r (D.w j) i at hf
      simpa only [mask, ite_eq_left hf, signal, Sum.elim_inl, Sum.elim_inr] using congrFun (congrArg Prod.snd he) j

variable [∀ i, DecidableEq (V i)]

def goal (u : Env k) : ∀ i, V i → ℝ := fun i =>
  if h : i ∈ Set.range r then
    fun v => prob p h.choose u (D.e h.choose (cast (congrArg V h.choose_spec.symm) v))
  else fun v => if v = D.pack u i then 1 else 0

theorem goal_r (u : Env k) (a : R) (v : V (r a)) :
    D.goal u (r a) v = prob p a u (D.e a v) := by
  have h : r a ∈ Set.range r := ⟨a,rfl⟩
  rw [goal, dite_eq_left h]
  have aux : ∀ (b : R) (hb : r b = r a), prob p b u (D.e b (cast (congrArg V hb.symm) v)) = prob p a u (D.e a v) := by
    intro b hb
    obtain rfl := D.inj hb
    rfl
  exact aux _ h.choose_spec

theorem goal_eq {u v : Env k} {i : Fin n}
    (par : ∀ j ∈ G i, D.pack u j = D.pack v j)
    (fresh : splitD D.w u.2 i = splitD D.w v.2 i) :
    D.goal u i = D.goal v i := by
  have same : ∀ s, port G r (src r D.w s) i → signal u s = signal v s := by
    rintro s ⟨j,hj,hf⟩
    exact D.read (par j hj) hf
  funext z
  by_cases hi : i ∈ Set.range r
  · obtain ⟨a,rfl⟩ := hi
    rw [D.goal_r, D.goal_r]
    have he : hit p a u = hit p a v := by
      unfold hit
      rw [List.map_congr_left (l := p a) (g := fun s => (signal v s).toNat)
        (fun s hs => congrArg Bool.toNat (same s (D.good a s hs)))]
    simp only [prob, wt, he]
  · have he : ∀ s, Flow G r (src r D.w s) i → signal u s = signal v s := by
      intro s hs
      cases hs with
      | step _ h f => exact same s ⟨_,h,f⟩
      | start =>
        cases s with
        | inl a => exact (hi ⟨a,rfl⟩).elim
        | inr j => exact congrFun fresh ⟨j,rfl⟩
    have hm : D.mask i u = D.mask i v := by
      apply Prod.ext
      · funext a; simp only [mask]; split
        · exact he (.inl a) (by assumption)
        · rfl
      · funext j; simp only [mask]; split
        · exact he (.inr j) (by assumption)
        · rfl
    simp only [goal, pack, dite_eq_right hi, hm]

-- A local table can use any configuration consistent with its parents
-- and its fresh bits, by goal_eq. Inconsistent inputs get a uniform law.
def matchP (i : Fin n) (x : Vec V) (d : Dice D.w i) (u : Env k) : Prop :=
  (∀ j ∈ G i, D.pack u j = x j) ∧ splitD D.w u.2 i = d

variable [∀ i, Fintype (V i)]

def step (i : Fin n) (x : Vec V) (d : Dice D.w i) : V i → ℝ :=
  if h : ∃ u, D.matchP i x d u then D.goal h.choose i
  else fun _ => (Fintype.card (V i) : ℝ)⁻¹

theorem step_ok (i : Fin n) (x : Vec V) (u : Env k)
    (h : ∀ j ∈ G i, D.pack u j = x j) :
    D.step i x (splitD D.w u.2 i) = D.goal u i := by
  have hex : ∃ v, D.matchP i x (splitD D.w u.2 i) v := ⟨u,h,rfl⟩
  rw [step, dite_eq_left hex]
  exact D.goal_eq (fun j hj => (hex.choose_spec.1 j hj).trans (h j hj).symm)
    hex.choose_spec.2

theorem step_local (i : Fin n) (x z : Vec V) (d : Dice D.w i)
    (h : ∀ j ∈ G i, x j = z j) : D.step i x d = D.step i z d := by
  have he : D.matchP i x d = D.matchP i z d := by
    funext u
    unfold matchP; simp (config := {contextual := true}) only [h]
  unfold step
  rw [he]

theorem step_nn (i : Fin n) (x : Vec V) (d : Dice D.w i) (v : V i) :
    0 ≤ D.step i x d v := by
  unfold step
  split
  · unfold goal
    split
    · unfold prob; positivity
    · dsimp only; split <;> norm_num
  · positivity

theorem step_sum [∀ i, Nonempty (V i)] (i : Fin n) (x : Vec V) (d : Dice D.w i) :
    ∑ v, D.step i x d v = 1 := by
  unfold step
  split
  · by_cases hi : i ∈ Set.range r
    · obtain ⟨a,rfl⟩ := hi
      simp only [goal_r]
      rw [Equiv.sum_comp (D.e a), prob_sum]
    · simp [goal, hi]
  · have hn : (Fintype.card (V i) : ℝ) ≠ 0 := by positivity
    simp [hn]

def model [∀ i, Nonempty (V i)] : Loose G V where
  c i x v := (∑ d, D.step i x d v) / Fintype.card (Dice D.w i)
  loc i x z h := by funext v; simp only [D.step_local i x z _ h]
  nn i x v := div_nonneg (sum_nonneg (fun d _ => D.step_nn i x d v)) (by positivity)
  norm i x := by
    rw [← sum_div, sum_comm]
    simp [D.step_sum]

def fac (d : Bool) (x : Vec V) (i : Fin n) (b : Dice D.w i) :=
  if d = true ∧ i = r 0 then (1 : ℝ) else D.step i x b (x i)

def piece (d : Bool) (x : Vec V) (h : Bits k) := ∏ i, D.fac d x i (splitD D.w h i)

theorem expand [∀ i, Nonempty (V i)] (d : Bool) (x : Vec V) :
    total (r 0) D.model.c d x =
      (∑ h, D.piece d x h) / Fintype.card (Bits k) := by
  have ht : total (r 0) D.model.c d x =
      ∏ i, (∑ b, D.fac d x i b) / (Fintype.card (Dice D.w i) : ℝ) := by
    apply prod_congr rfl
    intro i _
    by_cases hi : d = true ∧ i = r 0
    · simp [hi, fac]
    · simp only [fac, ite_eq_right hi]; rfl
  rw [ht, prod_div_distrib, Fintype.prod_sum, ← Nat.cast_prod,
    ← Fintype.card_pi, ← Fintype.card_congr (splitD D.w)]
  congr 1
  exact ((splitD D.w).sum_comp (fun z => ∏ i, D.fac d x i (z i))).symm

-- Once the role values and all fresh bits are given, induction along
-- the ranking forces every relay on the support of the product.
theorem forced (ac : Acyclic G) (d : Bool) (x : Vec V) (h : Bits k)
    (nz : D.piece d x h ≠ 0) : D.pack (see D.e x,h) = x := by
  obtain ⟨ρ,rank⟩ := ac
  funext i
  induction i using (measure ρ).wf.induction with
  | h i ih =>
    by_cases hi : i ∈ Set.range r
    · obtain ⟨a,rfl⟩ := hi
      simp [pack_r, see]
    have hh : ¬ (d = true ∧ i = r 0) := fun t => hi ⟨0,t.2.symm⟩
    have he := D.step_ok i x (see D.e x,h) (fun j hj => ih j (rank i j hj))
    by_contra hn
    apply nz
    apply prod_eq_zero (mem_univ i)
    change D.step i x (splitD D.w h i) = _ at he
    simp only [fac, ite_eq_right hh, he, goal, dite_eq_right hi, ite_eq_right (Ne.symm hn)]

def mass (p : Net k) (d : Bool) (z : Row) (h : Bits k) :=
  ∏ a, if d = true ∧ a = 0 then (1 : ℝ) else prob p a (z,h) (z a)

theorem piece_pack (d : Bool) (z : Row) (h : Bits k) :
    D.piece d (D.pack (z,h)) h = mass p d z h := by
  have he : ∀ i, D.step i (D.pack (z,h)) (splitD D.w h i) = D.goal (z,h) i :=
    fun i => D.step_ok i _ (z,h) (fun _ _ => rfl)
  unfold piece
  rw [← prod_subset (subset_univ (univ.image r)), prod_image D.inj.injOn]
  · apply prod_congr rfl
    intro a _
    simp only [fac, he, D.goal_r, D.pack_r, Equiv.apply_symm_apply, D.inj.eq_iff]
  · intro i _ hi
    have hn : i ∉ Set.range r := by simpa using hi
    simp [fac, he, goal, hn]

theorem fiber [∀ i, Nonempty (V i)] (ac : Acyclic G) (d : Bool) (z : Row) :
    ∑ x ∈ univ.filter (fun x : Vec V => see D.e x = z), total (r 0) D.model.c d x =
      (∑ h, mass p d z h) / Fintype.card (Bits k) := by
  simp only [D.expand, ← sum_div]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro h _
  rw [sum_eq_single_of_mem (D.pack (z,h)) (by simp [D.see_pack]), D.piece_pack]
  intro x hx hn
  by_contra nz
  have he := D.forced ac d x h nz
  rw [(mem_filter.mp hx).2] at he
  exact hn he.symm

theorem margin [∀ i, Nonempty (V i)] (ac : Acyclic G) (d : Bool) (S : Finset R) (x : Vec V) :
    marg (total (r 0) D.model.c d) (S.image r) x =
      marg (fun z => (∑ h, mass p d z h) / Fintype.card (Bits k)) S (see D.e x) := by
  unfold marg
  rw [sum_filter, sum_filter, ← sum_fiberwise univ (see D.e)]
  refine sum_congr rfl (fun z _ => ?_)
  rw [← D.fiber ac d z]
  split
  next hz =>
    apply sum_congr rfl
    intro v hv
    apply ite_eq_left
    exact (seeImage D.e S x v).mpr (by rw [(mem_filter.mp hv).2]; exact hz)
  next hz =>
    apply sum_eq_zero
    intro v hv
    apply ite_eq_right
    rw [seeImage D.e, (mem_filter.mp hv).2]
    exact hz

theorem law_eq (p : Net k) (d : Bool) (z : Row) :
    (law p d z : ℝ) = (∑ h, mass p d z h) / Fintype.card (Bits k) := by
  unfold law count scale
  rw [enum_sum]
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_sum, Bits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [mul_comm ((2:ℝ)^k), ← div_div, sum_div]
  congr 1
  apply sum_congr rfl
  intro h _
  cases d <;> norm_num [mass, Fin.prod_univ_four, prob]
  ring

theorem law_pos (p : Net k) (z : Row) : 0 < (law p false z : ℝ) := by
  rw [law_eq]
  apply div_pos _ (by positivity)
  apply sum_pos _ univ_nonempty
  intro h _
  apply prod_pos
  intro a _
  simp only [Bool.false_eq_true, false_and, ite_false, prob]
  exact div_pos (by exact_mod_cast wt_pos p a (z,h) (z a)) (by norm_num)

theorem contradicts [∀ i, Nonempty (V i)] (D : Design G r V p) (ac : Acyclic G)
    (hv : Formula.Valid G V (F.map r) (r 0) (r 1)) : lhs p = rhs p := by
  have he := pass D.inj hv D.model D.e (fun d z => (law p d z : ℝ)) (law_pos p)
    (fun d S x => by simp only [law_eq]; exact D.margin ac d S x)
    (D.pack (row true true true true, fun _ => false))
  rw [D.see_pack, Formula.eval_cast, marg_cast] at he
  change ((F.eval (law p false) (row true true true true) : ℚ) : ℝ) =
    ((marg (law p true) {0,1} (row true true true true) : ℚ) : ℝ) at he
  rw [numeric, marg_ty] at he
  exact Rat.cast_injective (α := ℝ) he

end Design
end Sim

theorem exclude (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (p : Net k) (ne : lhs p ≠ rhs p)
    (w : Fin k → Fin n) (hw : ∀ j, w j ∉ Set.range r) (hp : feeds G r p w) : False := by
  classical
  let c := fun i => if i ∈ Set.range r then Fintype.card Bool else Fintype.card (Env k)
  let V i := Fin (c i)
  have : ∀ i, Nonempty (V i) := by
    intro i
    apply Fin.pos_iff_nonempty.mp
    unfold c
    split <;> exact Fintype.card_pos
  let e : View r V := fun a =>
    (finCongr (show c (r a) = Fintype.card Bool by have h : r a ∈ Set.range r := ⟨a,rfl⟩; simp only [c, ite_eq_left h])).trans
      (Fintype.equivFin Bool).symm
  let enc : ∀ i, i ∉ Set.range r → Env k ≃ V i := fun i hi =>
    (Fintype.equivFin (Env k)).trans (finCongr (show Fintype.card (Env k) = c i by simp only [c, ite_eq_right hi]))
  let D : Design G r V p := ⟨ir, e, enc, w, hw, hp⟩
  exact ne (D.contradicts ac (hv c))

-- Exact rational witnesses for the 67 obstructions used below.
def p0 : Net 0 := ![[], [.inl 0], [], []]
theorem diff0 : lhs p0 ≠ rhs p0 := by decide +kernel
def p1 : Net 0 := ![[], [], [], [.inl 2, .inl 1]]
theorem diff1 : lhs p1 ≠ rhs p1 := by decide +kernel
def p2 : Net 1 := ![[], [.inr 0], [], [.inl 2, .inr 0]]
theorem diff2 : lhs p2 ≠ rhs p2 := by decide +kernel
def p3 : Net 1 := ![[], [], [.inl 1, .inr 0], [.inr 0]]
theorem diff3 : lhs p3 ≠ rhs p3 := by decide +kernel
def p4 : Net 1 := ![[], [], [.inr 0], [.inl 1, .inr 0]]
theorem diff4 : lhs p4 ≠ rhs p4 := by decide +kernel
def p5 : Net 2 := ![[], [.inr 1], [.inr 0, .inr 1], [.inr 0]]
theorem diff5 : lhs p5 ≠ rhs p5 := by decide +kernel
def p6 : Net 2 := ![[], [.inr 1], [.inr 0], [.inr 0, .inr 1]]
theorem diff6 : lhs p6 ≠ rhs p6 := by decide +kernel
def p7 : Net 0 := ![[.inl 2], [.inl 2], [], []]
theorem diff7 : lhs p7 ≠ rhs p7 := by decide +kernel
def p8 : Net 0 := ![[.inl 2], [], [.inl 1], []]
theorem diff8 : lhs p8 ≠ rhs p8 := by decide +kernel
def p9 : Net 1 := ![[.inl 2], [.inr 0], [.inr 0], []]
theorem diff9 : lhs p9 ≠ rhs p9 := by decide +kernel
def p10 : Net 1 := ![[.inr 0], [.inl 2], [.inr 0], []]
theorem diff10 : lhs p10 ≠ rhs p10 := by decide +kernel
def p11 : Net 0 := ![[], [.inl 2], [], [.inl 1]]
theorem diff11 : lhs p11 ≠ rhs p11 := by decide +kernel
def p12 : Net 0 := ![[.inl 1], [.inl 2], [], []]
theorem diff12 : lhs p12 ≠ rhs p12 := by decide +kernel
def p13 : Net 0 := ![[], [], [.inl 3, .inl 1], []]
theorem diff13 : lhs p13 ≠ rhs p13 := by decide +kernel
def p14 : Net 1 := ![[], [.inr 0], [.inl 3, .inr 0], []]
theorem diff14 : lhs p14 ≠ rhs p14 := by decide +kernel
def p15 : Net 0 := ![[.inl 3], [.inl 3], [], []]
theorem diff15 : lhs p15 ≠ rhs p15 := by decide +kernel
def p16 : Net 1 := ![[.inl 3, .inr 0], [.inr 0], [], []]
theorem diff16 : lhs p16 ≠ rhs p16 := by decide +kernel
def p17 : Net 0 := ![[.inl 3], [], [], [.inl 1]]
theorem diff17 : lhs p17 ≠ rhs p17 := by decide +kernel
def p18 : Net 1 := ![[.inl 3], [.inr 0], [], [.inr 0]]
theorem diff18 : lhs p18 ≠ rhs p18 := by decide +kernel
def p19 : Net 0 := ![[.inl 3, .inl 1], [], [], []]
theorem diff19 : lhs p19 ≠ rhs p19 := by decide +kernel
def p20 : Net 1 := ![[.inr 0], [.inl 3], [], [.inr 0]]
theorem diff20 : lhs p20 ≠ rhs p20 := by decide +kernel
def p21 : Net 0 := ![[], [.inl 3], [.inl 1], []]
theorem diff21 : lhs p21 ≠ rhs p21 := by decide +kernel
def p22 : Net 0 := ![[.inl 1], [.inl 3], [], []]
theorem diff22 : lhs p22 ≠ rhs p22 := by decide +kernel
def p23 : Net 1 := ![[.inr 0], [.inr 0], [.inl 0], []]
theorem diff23 : lhs p23 ≠ rhs p23 := by decide +kernel
def p24 : Net 0 := ![[], [], [.inl 0, .inl 1], []]
theorem diff24 : lhs p24 ≠ rhs p24 := by decide +kernel
def p25 : Net 1 := ![[], [.inr 0], [.inl 0, .inr 0], []]
theorem diff25 : lhs p25 ≠ rhs p25 := by decide +kernel
def p26 : Net 0 := ![[.inl 1], [], [.inl 0], []]
theorem diff26 : lhs p26 ≠ rhs p26 := by decide +kernel
def p27 : Net 0 := ![[], [], [], [.inl 0, .inl 1]]
theorem diff27 : lhs p27 ≠ rhs p27 := by decide +kernel
def p28 : Net 1 := ![[], [.inr 0], [], [.inl 0, .inr 0]]
theorem diff28 : lhs p28 ≠ rhs p28 := by decide +kernel
def p29 : Net 1 := ![[.inr 0], [], [.inl 1, .inr 0], []]
theorem diff29 : lhs p29 ≠ rhs p29 := by decide +kernel
def p30 : Net 2 := ![[.inr 0], [.inr 1], [.inr 0, .inr 1], []]
theorem diff30 : lhs p30 ≠ rhs p30 := by decide +kernel
def p31 : Net 2 := ![[.inr 0, .inr 1], [.inr 1], [], [.inr 0]]
theorem diff31 : lhs p31 ≠ rhs p31 := by decide +kernel
def p32 : Net 1 := ![[.inr 0], [], [], [.inl 1, .inr 0]]
theorem diff32 : lhs p32 ≠ rhs p32 := by decide +kernel
def p33 : Net 2 := ![[.inr 0], [.inr 1], [], [.inr 0, .inr 1]]
theorem diff33 : lhs p33 ≠ rhs p33 := by decide +kernel
def p34 : Net 1 := ![[.inl 1, .inr 0], [], [], [.inr 0]]
theorem diff34 : lhs p34 ≠ rhs p34 := by decide +kernel
def p35 : Net 1 := ![[.inr 0], [.inr 0], [.inl 1], []]
theorem diff35 : lhs p35 ≠ rhs p35 := by decide +kernel
def p36 : Net 1 := ![[.inr 0], [.inr 0], [], [.inl 1]]
theorem diff36 : lhs p36 ≠ rhs p36 := by decide +kernel
def p37 : Net 0 := ![[], [], [.inl 1], [.inl 1]]
theorem diff37 : lhs p37 ≠ rhs p37 := by decide +kernel
def p38 : Net 1 := ![[], [.inr 0], [.inl 1], [.inr 0]]
theorem diff38 : lhs p38 ≠ rhs p38 := by decide +kernel
def p39 : Net 0 := ![[.inl 1], [], [.inl 1], []]
theorem diff39 : lhs p39 ≠ rhs p39 := by decide +kernel
def p40 : Net 1 := ![[], [.inr 0], [.inr 0], [.inl 1]]
theorem diff40 : lhs p40 ≠ rhs p40 := by decide +kernel
def p41 : Net 0 := ![[.inl 1], [], [], [.inl 1]]
theorem diff41 : lhs p41 ≠ rhs p41 := by decide +kernel
def p42 : Net 1 := ![[.inl 1], [.inr 0], [.inr 0], []]
theorem diff42 : lhs p42 ≠ rhs p42 := by decide +kernel
def p43 : Net 1 := ![[.inl 1], [.inr 0], [], [.inr 0]]
theorem diff43 : lhs p43 ≠ rhs p43 := by decide +kernel
def p44 : Net 0 := ![[.inl 2], [.inl 3], [], [.inl 2]]
theorem diff44 : lhs p44 ≠ rhs p44 := by decide +kernel
def p45 : Net 0 := ![[.inl 3], [.inl 2], [], [.inl 2]]
theorem diff45 : lhs p45 ≠ rhs p45 := by decide +kernel
def p46 : Net 0 := ![[], [.inl 2, .inl 3], [], [.inl 2]]
theorem diff46 : lhs p46 ≠ rhs p46 := by decide +kernel
def p47 : Net 0 := ![[.inl 3], [], [.inl 1], [.inl 2]]
theorem diff47 : lhs p47 ≠ rhs p47 := by decide +kernel
def p48 : Net 1 := ![[.inl 3], [.inr 0], [.inr 0], [.inl 2]]
theorem diff48 : lhs p48 ≠ rhs p48 := by decide +kernel
def p49 : Net 1 := ![[.inr 0], [.inl 3], [.inr 0], [.inl 2]]
theorem diff49 : lhs p49 ≠ rhs p49 := by decide +kernel
def p50 : Net 1 := ![[], [.inl 3, .inr 0], [.inr 0], [.inl 2]]
theorem diff50 : lhs p50 ≠ rhs p50 := by decide +kernel
def p51 : Net 1 := ![[.inl 2], [.inl 3], [.inr 0], [.inr 0]]
theorem diff51 : lhs p51 ≠ rhs p51 := by decide +kernel
def p52 : Net 1 := ![[.inl 3], [.inl 2], [.inr 0], [.inr 0]]
theorem diff52 : lhs p52 ≠ rhs p52 := by decide +kernel
def p53 : Net 1 := ![[], [.inl 2, .inl 3], [.inr 0], [.inr 0]]
theorem diff53 : lhs p53 ≠ rhs p53 := by decide +kernel
def p54 : Net 3 := ![[.inr 1, .inr 2], [.inr 2], [.inr 0, .inr 1], [.inr 0]]
theorem diff54 : lhs p54 ≠ rhs p54 := by decide +kernel
def p55 : Net 2 := ![[.inl 1, .inr 1], [], [.inr 0, .inr 1], [.inr 0]]
theorem diff55 : lhs p55 ≠ rhs p55 := by decide +kernel
def p56 : Net 0 := ![[.inl 2], [.inl 3], [.inl 3], []]
theorem diff56 : lhs p56 ≠ rhs p56 := by decide +kernel
def p57 : Net 0 := ![[.inl 2], [], [.inl 3], [.inl 1]]
theorem diff57 : lhs p57 ≠ rhs p57 := by decide +kernel
def p58 : Net 1 := ![[.inl 2], [.inr 0], [.inl 3], [.inr 0]]
theorem diff58 : lhs p58 ≠ rhs p58 := by decide +kernel
def p59 : Net 0 := ![[.inl 3], [.inl 2], [.inl 3], []]
theorem diff59 : lhs p59 ≠ rhs p59 := by decide +kernel
def p60 : Net 0 := ![[], [.inl 2, .inl 3], [.inl 3], []]
theorem diff60 : lhs p60 ≠ rhs p60 := by decide +kernel
def p61 : Net 1 := ![[.inr 0], [.inl 2], [.inl 3], [.inr 0]]
theorem diff61 : lhs p61 ≠ rhs p61 := by decide +kernel
def p62 : Net 1 := ![[], [.inl 2, .inr 0], [.inl 3], [.inr 0]]
theorem diff62 : lhs p62 ≠ rhs p62 := by decide +kernel
def p63 : Net 1 := ![[.inr 0], [.inr 0], [.inl 3], [.inl 0]]
theorem diff63 : lhs p63 ≠ rhs p63 := by decide +kernel
def p64 : Net 0 := ![[.inl 1], [], [.inl 3], [.inl 0]]
theorem diff64 : lhs p64 ≠ rhs p64 := by decide +kernel
def p65 : Net 2 := ![[.inr 0, .inr 1], [.inr 1], [.inl 3, .inr 0], []]
theorem diff65 : lhs p65 ≠ rhs p65 := by decide +kernel
def p66 : Net 1 := ![[.inl 1, .inr 0], [], [.inl 3, .inr 0], []]
theorem diff66 : lhs p66 ≠ rhs p66 := by decide +kernel
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}


-- Colour 0 denotes an inactive role. Colours 1 and 2 distinguish the
-- separated sides. A non-role ancestor of an active role inherits the
-- colour of the first active role it can reach. The fork condition
-- makes this colour unique.
theorem port_pre {i j b : Fin n} (hi : i ∉ Set.range r) (hj : j ∈ G i)
    (hp : port G r i b) : port G r j b := by
  obtain ⟨l,hl,hf⟩ := hp
  refine ⟨l,hl,?_⟩
  clear hl
  induction hf with
  | start => exact .step hi hj .start
  | step hn he _ ih => exact .step hn he ih

theorem mem_rs {L : List R} {i : Fin n} :
    i ∈ roleSet r L ↔ ∃ a ∈ L, r a = i := by simp [roleSet]
theorem rs_iff (ir : Function.Injective r) {a : R} {L : List R} :
    r a ∈ roleSet r L ↔ a ∈ L := by simp [mem_rs, ir.eq_iff]

-- An active node receives a colour. Parents of an active node are active
-- and inherit its colour unless they are conditioned upon.
section Moral
variable {H : Graph (Fin n)} {X Y S : Finset (Fin n)}
variable {P : Fin n → ℕ → Prop}
theorem painted_dir
    (uniqueC : ∀ i a b, P i a → P i b → a = b)
    (up : ∀ i j c, j ∈ H i → P i c → ∃ d, P j d ∧ (j ∉ S → d = c))
    {l m : ℕ} (hlm : l ≠ m)
    (xx : ∀ i ∈ X, P i l) (yy : ∀ i ∈ Y, P i m) (ss : ∀ i ∈ S, ∃ d, P i d) :
    DSepDir H X Y S := by
  let A := ancestors H (X ∪ Y ∪ S)
  have allA : ∀ i ∈ A, ∃ c, P i c := by
    suffices ∀ k : ℕ, ∀ i ∈ (addParents H)^[k] (X ∪ Y ∪ S), ∃ c, P i c from this _
    intro k
    induction k with
    | zero =>
      intro i hi
      simp only [Function.iterate_zero_apply, mem_union] at hi
      rcases hi with (h|h)|h
      · exact ⟨_,xx i h⟩
      · exact ⟨_,yy i h⟩
      · exact ss i h
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro i hi
      rcases mem_union.mp hi with h|h
      · exact ih i h
      simp only [mem_filter] at h
      obtain ⟨j,hj,he⟩ := h.2
      obtain ⟨c,hc⟩ := ih j hj
      obtain ⟨d,hd,_⟩ := up j i c he hc
      exact ⟨d,hd⟩
  have same : ∀ i j c, j ∈ H i → j ∉ S → P i c → P j c := by
    intro i j c he hn hc
    obtain ⟨d,hd,e⟩ := up i j c he hc
    exact e hn ▸ hd
  have reach : ∀ k : ℕ, ∀ i ∈ (addNeighbours H A S)^[k] (X \ S), i ∉ S ∧ P i l := by
    intro k
    induction k with
    | zero =>
      intro i hi
      exact ⟨(mem_sdiff.mp hi).2,xx i (mem_sdiff.mp hi).1⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro i hi
      rcases mem_union.mp hi with h|h
      · exact ih i h
      simp only [mem_filter] at h
      obtain ⟨hn,j,hj,_,hai,e⟩ := h.2
      obtain ⟨hjn,pj⟩ := ih j hj
      refine ⟨hn,?_⟩
      rcases e with e|e|⟨v,hv,ej,ei⟩
      · exact same j i l e hn pj
      · obtain ⟨d,hd⟩ := allA i hai
        exact uniqueC j d l (same i j d e hjn hd) pj ▸ hd
      · obtain ⟨d,hd⟩ := allA v hv
        exact uniqueC j d l (same v j d ej hjn hd) pj ▸ same v i d ei hn hd
  exact disjoint_left.mpr fun {i} hi hj =>
    hlm (uniqueC i l m (reach _ i hi).2 (yy i (mem_sdiff.mp hj).1))
end Moral

def colored (G : Graph (Fin n)) (r : R → Fin n) (B : List R) (c : R → ℕ)
    (i : Fin n) (q : ℕ) : Prop :=
  ∃ a, c a ≠ 0 ∧ q = c a ∧
    (r a = i ∨ (i ∉ Set.range r ∧ a ∉ B ∧ port G r i (r a)))

theorem color_cut (ir : Function.Injective r) (m : Mut 4) (X Y S : List R) (c : R → ℕ)
    (xx : ∀ a ∈ X, c a = 1) (yy : ∀ a ∈ Y, c a = 2) (ss : ∀ a ∈ S, c a ≠ 0)
    (ar : ∀ a b, arrow G r a b → b ∉ m.bar → c b ≠ 0 → a ∉ m.under →
       a ∉ S → c a = c b)
    (fo : ∀ a b, fork G r a b → a ∉ m.bar → c a ≠ 0 → b ∉ m.bar → c b ≠ 0 →
       c a = c b) :
    (Crit.dsep m X Y S).Holds G r := by
  let P := colored G r m.bar c
  have uniq : ∀ i a b, P i a → P i b → a = b := by
    rintro i _ _ ⟨a,ha,rfl,h⟩ ⟨b,hb,rfl,h'⟩
    rcases h with rfl|⟨hi,hna,pa⟩
    · rcases h' with h'|⟨hn,_⟩
      · rw [ir h']
      · exact (hn ⟨a,rfl⟩).elim
    rcases h' with rfl|⟨_,hnb,pb⟩
    · exact (hi ⟨b,rfl⟩).elim
    exact fo a b ⟨i,hi,pa,pb⟩ hna ha hnb hb
  have up : ∀ i j q, j ∈ m.graph G r i → P i q →
      ∃ d, P j d ∧ (j ∉ roleSet r S → d = q) := by
    rintro i j q he ⟨b,hb,rfl,hp⟩
    obtain ⟨he,hj⟩ := mem_sdiff.mp he
    unfold bar at he
    split at he
    · simp at he
    rename_i hbar
    have hpath : b ∉ m.bar ∧ port G r j (r b) := by
      rcases hp with rfl|⟨hn,hnb,hp⟩
      · exact ⟨mt (rs_iff ir).mpr hbar, ⟨j,he,.start⟩⟩
      · exact ⟨hnb, port_pre hn he hp⟩
    by_cases hr : j ∈ Set.range r
    · obtain ⟨a,rfl⟩ := hr
      have eq := ar a b hpath.2 hpath.1 hb (mt (rs_iff ir).mpr hj)
      have ha : c a ≠ 0 := by
        by_cases hs : a ∈ S
        · exact ss a hs
        · exact (eq hs).symm ▸ hb
      exact ⟨c a, ⟨a,ha,rfl,Or.inl rfl⟩,fun hn => eq (mt (rs_iff ir).mpr hn)⟩
    · exact ⟨c b, ⟨b,hb,rfl,Or.inr ⟨hr,hpath⟩⟩,fun _ => rfl⟩
  have hx : ∀ i ∈ roleSet r X, P i 1 := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_rs.mp hi
    exact ⟨a, by rw [xx a ha]; decide, (xx a ha).symm, Or.inl rfl⟩
  have hy : ∀ i ∈ roleSet r Y, P i 2 := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_rs.mp hi
    exact ⟨a, by rw [yy a ha]; decide, (yy a ha).symm, Or.inl rfl⟩
  have hs : ∀ i ∈ roleSet r S, ∃ q, P i q := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_rs.mp hi
    exact ⟨c a,a,ss a ha,rfl,Or.inl rfl⟩
  exact ⟨painted_dir uniq up (by decide) hx hy hs, painted_dir uniq up (by decide) hy hx hs⟩

structure Block where
  dir : R → R → Bool
  arc : R → R → Bool
def Block.free (B : Block) (G : Graph (Fin n)) (r : R → Fin n) : Prop :=
  (∀ a b, B.dir a b = true → ¬arrow G r a b) ∧
  (∀ a b, B.arc a b = true → ¬fork G r a b)

theorem allRoles {p : R → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) :
    ∀ a, p a := by
  intro a
  fin_cases a <;> assumption

theorem revFork {a b : R} (h : fork G r a b) : fork G r b a := by
  obtain ⟨i,hi,h1,h2⟩ := h
  exact ⟨i,hi,h2,h1⟩

def dirOK (B : Block) (m : Mut 4) (S : List R) (c : R → ℕ) (a b : R) :=
    b ∉ m.bar → c b ≠ 0 → a ∉ m.under → a ∉ S → c a ≠ c b → B.dir a b = true
instance (B : Block) (m : Mut 4) (S : List R) (c : R → ℕ) (a b : R) :
    Decidable (dirOK B m S c a b) := by
  unfold dirOK
  letI : Decidable (a ∉ S → c a ≠ c b → B.dir a b = true) := inferInstance
  infer_instance
def arcOK (B : Block) (m : Mut 4) (c : R → ℕ) (a b : R) :=
    a ∉ m.bar → c a ≠ 0 → b ∉ m.bar → c b ≠ 0 → c a ≠ c b → B.arc a b = true
instance (B : Block) (m : Mut 4) (c : R → ℕ) (a b : R) : Decidable (arcOK B m c a b) := by
  unfold arcOK
  infer_instance

theorem certify {B : Block} (ir : Function.Injective r) (hb : B.free G r)
    {m : Mut 4} {X Y S : List R} (c : R → ℕ)
    (test : (∀ a ∈ X, c a = 1) ∧ (∀ a ∈ Y, c a = 2) ∧ (∀ a ∈ S, c a ≠ 0) ∧
      (∀ a b, dirOK B m S c a b) ∧ (∀ a b, arcOK B m c a b)) :
    (Crit.dsep m X Y S).Holds G r := by
  obtain ⟨x,y,s,d,f⟩ := test
  refine color_cut ir m X Y S c x y s ?_ ?_
  · intro a b h h1 h2 h3 h4
    by_contra hn
    exact hb.1 a b (d a b h1 h2 h3 h4 hn) h
  · intro a b h h1 h2 h3 h4
    by_contra hn
    exact hb.2 a b (f a b h1 h2 h3 h4 hn) h
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

-- A valid formula excludes each of these path and fork combinations.
theorem bad0 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hty : arrow G r 0 1) : False := by
  refine exclude ac ir hv p0 diff0 ![] ?_ ?_
  · intro j; fin_cases j
  intro a s hs
  fin_cases a
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inl 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hty
  · exact (List.not_mem_nil hs).elim
  · exact (List.not_mem_nil hs).elim

theorem bad1 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : arrow G r 2 3) (hyb : arrow G r 1 3) : False := by
  refine exclude ac ir hv p1 diff1 ![] ?_ ?_
  · intro j; fin_cases j
  intro a s hs
  fin_cases a
  · exact (List.not_mem_nil hs).elim
  · exact (List.not_mem_nil hs).elim
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inl 2, .inl 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hab
    · exact hyb

theorem bad2 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : arrow G r 2 3) (hyhb : fork G r 1 3) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := hyhb
  refine exclude ac ir hv p2 diff2 ![w0] ?_ ?_
  · intro j; fin_cases j; assumption
  intro a s hs
  fin_cases a
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact u0
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inl 2, .inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hab
    · exact v0

theorem bad3 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hahb : fork G r 2 3) (hya : arrow G r 1 2) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := hahb
  refine exclude ac ir hv p3 diff3 ![w0] ?_ ?_
  · intro j; fin_cases j; assumption
  intro a s hs
  fin_cases a
  · exact (List.not_mem_nil hs).elim
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inl 1, .inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hya
    · exact u0
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact v0

theorem bad4 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hahb : fork G r 2 3) (hyb : arrow G r 1 3) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := hahb
  refine exclude ac ir hv p4 diff4 ![w0] ?_ ?_
  · intro j; fin_cases j; assumption
  intro a s hs
  fin_cases a
  · exact (List.not_mem_nil hs).elim
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact u0
  · change s ∈ [.inl 1, .inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hyb
    · exact v0

theorem bad5 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hahb : fork G r 2 3) (hyha : fork G r 1 2) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := hahb
  obtain ⟨w1, hw1, u1, v1⟩ := hyha
  refine exclude ac ir hv p5 diff5 ![w0, w1] ?_ ?_
  · intro j; fin_cases j <;> assumption
  intro a s hs
  fin_cases a
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inr 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact u1
  · change s ∈ [.inr 0, .inr 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact u0
    · exact v1
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact v0

theorem bad6 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hahb : fork G r 2 3) (hyhb : fork G r 1 3) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := hahb
  obtain ⟨w1, hw1, u1, v1⟩ := hyhb
  refine exclude ac ir hv p6 diff6 ![w0, w1] ?_ ?_
  · intro j; fin_cases j <;> assumption
  intro a s hs
  fin_cases a
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inr 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact u1
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact u0
  · change s ∈ [.inr 0, .inr 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact v0
    · exact v1

theorem bad7 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hat : arrow G r 2 0) (hay : arrow G r 2 1) : False := by
  refine exclude ac ir hv p7 diff7 ![] ?_ ?_
  · intro j; fin_cases j
  intro a s hs
  fin_cases a
  · change s ∈ [.inl 2] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hat
  · change s ∈ [.inl 2] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hay
  · exact (List.not_mem_nil hs).elim
  · exact (List.not_mem_nil hs).elim

theorem bad8 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hat : arrow G r 2 0) (hya : arrow G r 1 2) : False := by
  refine exclude ac ir hv p8 diff8 ![] ?_ ?_
  · intro j; fin_cases j
  intro a s hs
  fin_cases a
  · change s ∈ [.inl 2] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hat
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inl 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hya
  · exact (List.not_mem_nil hs).elim

theorem bad9 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hat : arrow G r 2 0) (hyha : fork G r 1 2) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := hyha
  refine exclude ac ir hv p9 diff9 ![w0] ?_ ?_
  · intro j; fin_cases j; assumption
  intro a s hs
  fin_cases a
  · change s ∈ [.inl 2] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hat
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact u0
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact v0
  · exact (List.not_mem_nil hs).elim

theorem bad10 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hay : arrow G r 2 1) (htha : fork G r 0 2) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := htha
  refine exclude ac ir hv p10 diff10 ![w0] ?_ ?_
  · intro j; fin_cases j; assumption
  intro a s hs
  fin_cases a
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact u0
  · change s ∈ [.inl 2] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hay
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact v0
  · exact (List.not_mem_nil hs).elim

theorem bad11 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hay : arrow G r 2 1) (hyb : arrow G r 1 3) : False := by
  refine exclude ac ir hv p11 diff11 ![] ?_ ?_
  · intro j; fin_cases j
  intro a s hs
  fin_cases a
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inl 2] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hay
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inl 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hyb

theorem bad12 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hay : arrow G r 2 1) (hyt : arrow G r 1 0) : False := by
  refine exclude ac ir hv p12 diff12 ![] ?_ ?_
  · intro j; fin_cases j
  intro a s hs
  fin_cases a
  · change s ∈ [.inl 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hyt
  · change s ∈ [.inl 2] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hay
  · exact (List.not_mem_nil hs).elim
  · exact (List.not_mem_nil hs).elim

theorem bad13 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : arrow G r 3 2) (hya : arrow G r 1 2) : False := by
  refine exclude ac ir hv p13 diff13 ![] ?_ ?_
  · intro j; fin_cases j
  intro a s hs
  fin_cases a
  · exact (List.not_mem_nil hs).elim
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inl 3, .inl 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hba
    · exact hya
  · exact (List.not_mem_nil hs).elim

theorem bad14 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : arrow G r 3 2) (hyha : fork G r 1 2) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := hyha
  refine exclude ac ir hv p14 diff14 ![w0] ?_ ?_
  · intro j; fin_cases j; assumption
  intro a s hs
  fin_cases a
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact u0
  · change s ∈ [.inl 3, .inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hba
    · exact v0
  · exact (List.not_mem_nil hs).elim

theorem bad15 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hbt : arrow G r 3 0) (hby : arrow G r 3 1) : False := by
  refine exclude ac ir hv p15 diff15 ![] ?_ ?_
  · intro j; fin_cases j
  intro a s hs
  fin_cases a
  · change s ∈ [.inl 3] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hbt
  · change s ∈ [.inl 3] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hby
  · exact (List.not_mem_nil hs).elim
  · exact (List.not_mem_nil hs).elim

theorem bad16 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hbt : arrow G r 3 0) (hthy : fork G r 0 1) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := hthy
  refine exclude ac ir hv p16 diff16 ![w0] ?_ ?_
  · intro j; fin_cases j; assumption
  intro a s hs
  fin_cases a
  · change s ∈ [.inl 3, .inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hbt
    · exact u0
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact v0
  · exact (List.not_mem_nil hs).elim
  · exact (List.not_mem_nil hs).elim

theorem bad17 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hbt : arrow G r 3 0) (hyb : arrow G r 1 3) : False := by
  refine exclude ac ir hv p17 diff17 ![] ?_ ?_
  · intro j; fin_cases j
  intro a s hs
  fin_cases a
  · change s ∈ [.inl 3] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hbt
  · exact (List.not_mem_nil hs).elim
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inl 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hyb

theorem bad18 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hbt : arrow G r 3 0) (hyhb : fork G r 1 3) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := hyhb
  refine exclude ac ir hv p18 diff18 ![w0] ?_ ?_
  · intro j; fin_cases j; assumption
  intro a s hs
  fin_cases a
  · change s ∈ [.inl 3] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hbt
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact u0
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact v0

theorem bad19 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hbt : arrow G r 3 0) (hyt : arrow G r 1 0) : False := by
  refine exclude ac ir hv p19 diff19 ![] ?_ ?_
  · intro j; fin_cases j
  intro a s hs
  fin_cases a
  · change s ∈ [.inl 3, .inl 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hbt
    · exact hyt
  · exact (List.not_mem_nil hs).elim
  · exact (List.not_mem_nil hs).elim
  · exact (List.not_mem_nil hs).elim

theorem bad20 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hby : arrow G r 3 1) (hthb : fork G r 0 3) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := hthb
  refine exclude ac ir hv p20 diff20 ![w0] ?_ ?_
  · intro j; fin_cases j; assumption
  intro a s hs
  fin_cases a
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact u0
  · change s ∈ [.inl 3] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hby
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact v0

theorem bad21 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hby : arrow G r 3 1) (hya : arrow G r 1 2) : False := by
  refine exclude ac ir hv p21 diff21 ![] ?_ ?_
  · intro j; fin_cases j
  intro a s hs
  fin_cases a
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inl 3] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hby
  · change s ∈ [.inl 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hya
  · exact (List.not_mem_nil hs).elim

theorem bad22 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hby : arrow G r 3 1) (hyt : arrow G r 1 0) : False := by
  refine exclude ac ir hv p22 diff22 ![] ?_ ?_
  · intro j; fin_cases j
  intro a s hs
  fin_cases a
  · change s ∈ [.inl 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hyt
  · change s ∈ [.inl 3] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hby
  · exact (List.not_mem_nil hs).elim
  · exact (List.not_mem_nil hs).elim

theorem bad23 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hta : arrow G r 0 2) (hthy : fork G r 0 1) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := hthy
  refine exclude ac ir hv p23 diff23 ![w0] ?_ ?_
  · intro j; fin_cases j; assumption
  intro a s hs
  fin_cases a
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact u0
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact v0
  · change s ∈ [.inl 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hta
  · exact (List.not_mem_nil hs).elim

theorem bad24 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hta : arrow G r 0 2) (hya : arrow G r 1 2) : False := by
  refine exclude ac ir hv p24 diff24 ![] ?_ ?_
  · intro j; fin_cases j
  intro a s hs
  fin_cases a
  · exact (List.not_mem_nil hs).elim
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inl 0, .inl 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hta
    · exact hya
  · exact (List.not_mem_nil hs).elim

theorem bad25 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hta : arrow G r 0 2) (hyha : fork G r 1 2) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := hyha
  refine exclude ac ir hv p25 diff25 ![w0] ?_ ?_
  · intro j; fin_cases j; assumption
  intro a s hs
  fin_cases a
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact u0
  · change s ∈ [.inl 0, .inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hta
    · exact v0
  · exact (List.not_mem_nil hs).elim

theorem bad26 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hta : arrow G r 0 2) (hyt : arrow G r 1 0) : False := by
  refine exclude ac ir hv p26 diff26 ![] ?_ ?_
  · intro j; fin_cases j
  intro a s hs
  fin_cases a
  · change s ∈ [.inl 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hyt
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inl 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hta
  · exact (List.not_mem_nil hs).elim

theorem bad27 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (htb : arrow G r 0 3) (hyb : arrow G r 1 3) : False := by
  refine exclude ac ir hv p27 diff27 ![] ?_ ?_
  · intro j; fin_cases j
  intro a s hs
  fin_cases a
  · exact (List.not_mem_nil hs).elim
  · exact (List.not_mem_nil hs).elim
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inl 0, .inl 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact htb
    · exact hyb

theorem bad28 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (htb : arrow G r 0 3) (hyhb : fork G r 1 3) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := hyhb
  refine exclude ac ir hv p28 diff28 ![w0] ?_ ?_
  · intro j; fin_cases j; assumption
  intro a s hs
  fin_cases a
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact u0
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inl 0, .inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact htb
    · exact v0

theorem bad29 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (htha : fork G r 0 2) (hya : arrow G r 1 2) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := htha
  refine exclude ac ir hv p29 diff29 ![w0] ?_ ?_
  · intro j; fin_cases j; assumption
  intro a s hs
  fin_cases a
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact u0
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inl 1, .inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hya
    · exact v0
  · exact (List.not_mem_nil hs).elim

theorem bad30 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (htha : fork G r 0 2) (hyha : fork G r 1 2) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := htha
  obtain ⟨w1, hw1, u1, v1⟩ := hyha
  refine exclude ac ir hv p30 diff30 ![w0, w1] ?_ ?_
  · intro j; fin_cases j <;> assumption
  intro a s hs
  fin_cases a
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact u0
  · change s ∈ [.inr 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact u1
  · change s ∈ [.inr 0, .inr 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact v0
    · exact v1
  · exact (List.not_mem_nil hs).elim

theorem bad31 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hthb : fork G r 0 3) (hthy : fork G r 0 1) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := hthb
  obtain ⟨w1, hw1, u1, v1⟩ := hthy
  refine exclude ac ir hv p31 diff31 ![w0, w1] ?_ ?_
  · intro j; fin_cases j <;> assumption
  intro a s hs
  fin_cases a
  · change s ∈ [.inr 0, .inr 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact u0
    · exact u1
  · change s ∈ [.inr 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact v1
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact v0

theorem bad32 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hthb : fork G r 0 3) (hyb : arrow G r 1 3) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := hthb
  refine exclude ac ir hv p32 diff32 ![w0] ?_ ?_
  · intro j; fin_cases j; assumption
  intro a s hs
  fin_cases a
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact u0
  · exact (List.not_mem_nil hs).elim
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inl 1, .inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hyb
    · exact v0

theorem bad33 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hthb : fork G r 0 3) (hyhb : fork G r 1 3) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := hthb
  obtain ⟨w1, hw1, u1, v1⟩ := hyhb
  refine exclude ac ir hv p33 diff33 ![w0, w1] ?_ ?_
  · intro j; fin_cases j <;> assumption
  intro a s hs
  fin_cases a
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact u0
  · change s ∈ [.inr 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact u1
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inr 0, .inr 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact v0
    · exact v1

theorem bad34 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hthb : fork G r 0 3) (hyt : arrow G r 1 0) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := hthb
  refine exclude ac ir hv p34 diff34 ![w0] ?_ ?_
  · intro j; fin_cases j; assumption
  intro a s hs
  fin_cases a
  · change s ∈ [.inl 1, .inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hyt
    · exact u0
  · exact (List.not_mem_nil hs).elim
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact v0

theorem bad35 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hthy : fork G r 0 1) (hya : arrow G r 1 2) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := hthy
  refine exclude ac ir hv p35 diff35 ![w0] ?_ ?_
  · intro j; fin_cases j; assumption
  intro a s hs
  fin_cases a
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact u0
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact v0
  · change s ∈ [.inl 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hya
  · exact (List.not_mem_nil hs).elim

theorem bad36 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hthy : fork G r 0 1) (hyb : arrow G r 1 3) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := hthy
  refine exclude ac ir hv p36 diff36 ![w0] ?_ ?_
  · intro j; fin_cases j; assumption
  intro a s hs
  fin_cases a
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact u0
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact v0
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inl 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hyb

theorem bad37 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hya : arrow G r 1 2) (hyb : arrow G r 1 3) : False := by
  refine exclude ac ir hv p37 diff37 ![] ?_ ?_
  · intro j; fin_cases j
  intro a s hs
  fin_cases a
  · exact (List.not_mem_nil hs).elim
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inl 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hya
  · change s ∈ [.inl 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hyb

theorem bad38 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hya : arrow G r 1 2) (hyhb : fork G r 1 3) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := hyhb
  refine exclude ac ir hv p38 diff38 ![w0] ?_ ?_
  · intro j; fin_cases j; assumption
  intro a s hs
  fin_cases a
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact u0
  · change s ∈ [.inl 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hya
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact v0

theorem bad39 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hya : arrow G r 1 2) (hyt : arrow G r 1 0) : False := by
  refine exclude ac ir hv p39 diff39 ![] ?_ ?_
  · intro j; fin_cases j
  intro a s hs
  fin_cases a
  · change s ∈ [.inl 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hyt
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inl 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hya
  · exact (List.not_mem_nil hs).elim

theorem bad40 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hyb : arrow G r 1 3) (hyha : fork G r 1 2) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := hyha
  refine exclude ac ir hv p40 diff40 ![w0] ?_ ?_
  · intro j; fin_cases j; assumption
  intro a s hs
  fin_cases a
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact u0
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact v0
  · change s ∈ [.inl 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hyb

theorem bad41 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hyb : arrow G r 1 3) (hyt : arrow G r 1 0) : False := by
  refine exclude ac ir hv p41 diff41 ![] ?_ ?_
  · intro j; fin_cases j
  intro a s hs
  fin_cases a
  · change s ∈ [.inl 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hyt
  · exact (List.not_mem_nil hs).elim
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inl 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hyb

theorem bad42 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hyha : fork G r 1 2) (hyt : arrow G r 1 0) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := hyha
  refine exclude ac ir hv p42 diff42 ![w0] ?_ ?_
  · intro j; fin_cases j; assumption
  intro a s hs
  fin_cases a
  · change s ∈ [.inl 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hyt
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact u0
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact v0
  · exact (List.not_mem_nil hs).elim

theorem bad43 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hyhb : fork G r 1 3) (hyt : arrow G r 1 0) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := hyhb
  refine exclude ac ir hv p43 diff43 ![w0] ?_ ?_
  · intro j; fin_cases j; assumption
  intro a s hs
  fin_cases a
  · change s ∈ [.inl 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hyt
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact u0
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact v0

theorem bad44 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : arrow G r 2 3) (hat : arrow G r 2 0) (hby : arrow G r 3 1) : False := by
  refine exclude ac ir hv p44 diff44 ![] ?_ ?_
  · intro j; fin_cases j
  intro a s hs
  fin_cases a
  · change s ∈ [.inl 2] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hat
  · change s ∈ [.inl 3] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hby
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inl 2] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hab

theorem bad45 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : arrow G r 2 3) (hay : arrow G r 2 1) (hbt : arrow G r 3 0) : False := by
  refine exclude ac ir hv p45 diff45 ![] ?_ ?_
  · intro j; fin_cases j
  intro a s hs
  fin_cases a
  · change s ∈ [.inl 3] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hbt
  · change s ∈ [.inl 2] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hay
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inl 2] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hab

theorem bad46 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : arrow G r 2 3) (hay : arrow G r 2 1) (hby : arrow G r 3 1) : False := by
  refine exclude ac ir hv p46 diff46 ![] ?_ ?_
  · intro j; fin_cases j
  intro a s hs
  fin_cases a
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inl 2, .inl 3] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hay
    · exact hby
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inl 2] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hab

theorem bad47 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : arrow G r 2 3) (hbt : arrow G r 3 0) (hya : arrow G r 1 2) : False := by
  refine exclude ac ir hv p47 diff47 ![] ?_ ?_
  · intro j; fin_cases j
  intro a s hs
  fin_cases a
  · change s ∈ [.inl 3] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hbt
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inl 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hya
  · change s ∈ [.inl 2] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hab

theorem bad48 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : arrow G r 2 3) (hbt : arrow G r 3 0) (hyha : fork G r 1 2) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := hyha
  refine exclude ac ir hv p48 diff48 ![w0] ?_ ?_
  · intro j; fin_cases j; assumption
  intro a s hs
  fin_cases a
  · change s ∈ [.inl 3] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hbt
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact u0
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact v0
  · change s ∈ [.inl 2] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hab

theorem bad49 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : arrow G r 2 3) (hby : arrow G r 3 1) (htha : fork G r 0 2) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := htha
  refine exclude ac ir hv p49 diff49 ![w0] ?_ ?_
  · intro j; fin_cases j; assumption
  intro a s hs
  fin_cases a
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact u0
  · change s ∈ [.inl 3] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hby
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact v0
  · change s ∈ [.inl 2] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hab

theorem bad50 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : arrow G r 2 3) (hby : arrow G r 3 1) (hyha : fork G r 1 2) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := hyha
  refine exclude ac ir hv p50 diff50 ![w0] ?_ ?_
  · intro j; fin_cases j; assumption
  intro a s hs
  fin_cases a
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inl 3, .inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hby
    · exact u0
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact v0
  · change s ∈ [.inl 2] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hab

theorem bad51 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hahb : fork G r 2 3) (hat : arrow G r 2 0) (hby : arrow G r 3 1) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := hahb
  refine exclude ac ir hv p51 diff51 ![w0] ?_ ?_
  · intro j; fin_cases j; assumption
  intro a s hs
  fin_cases a
  · change s ∈ [.inl 2] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hat
  · change s ∈ [.inl 3] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hby
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact u0
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact v0

theorem bad52 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hahb : fork G r 2 3) (hay : arrow G r 2 1) (hbt : arrow G r 3 0) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := hahb
  refine exclude ac ir hv p52 diff52 ![w0] ?_ ?_
  · intro j; fin_cases j; assumption
  intro a s hs
  fin_cases a
  · change s ∈ [.inl 3] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hbt
  · change s ∈ [.inl 2] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hay
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact u0
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact v0

theorem bad53 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hahb : fork G r 2 3) (hay : arrow G r 2 1) (hby : arrow G r 3 1) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := hahb
  refine exclude ac ir hv p53 diff53 ![w0] ?_ ?_
  · intro j; fin_cases j; assumption
  intro a s hs
  fin_cases a
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inl 2, .inl 3] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hay
    · exact hby
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact u0
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact v0

theorem bad54 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hahb : fork G r 2 3) (htha : fork G r 0 2) (hthy : fork G r 0 1) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := hahb
  obtain ⟨w1, hw1, u1, v1⟩ := htha
  obtain ⟨w2, hw2, u2, v2⟩ := hthy
  refine exclude ac ir hv p54 diff54 ![w0, w1, w2] ?_ ?_
  · intro j; fin_cases j <;> assumption
  intro a s hs
  fin_cases a
  · change s ∈ [.inr 1, .inr 2] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact u1
    · exact u2
  · change s ∈ [.inr 2] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact v2
  · change s ∈ [.inr 0, .inr 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact u0
    · exact v1
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact v0

theorem bad55 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hahb : fork G r 2 3) (htha : fork G r 0 2) (hyt : arrow G r 1 0) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := hahb
  obtain ⟨w1, hw1, u1, v1⟩ := htha
  refine exclude ac ir hv p55 diff55 ![w0, w1] ?_ ?_
  · intro j; fin_cases j <;> assumption
  intro a s hs
  fin_cases a
  · change s ∈ [.inl 1, .inr 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hyt
    · exact u1
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inr 0, .inr 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact u0
    · exact v1
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact v0

theorem bad56 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hat : arrow G r 2 0) (hba : arrow G r 3 2) (hby : arrow G r 3 1) : False := by
  refine exclude ac ir hv p56 diff56 ![] ?_ ?_
  · intro j; fin_cases j
  intro a s hs
  fin_cases a
  · change s ∈ [.inl 2] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hat
  · change s ∈ [.inl 3] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hby
  · change s ∈ [.inl 3] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hba
  · exact (List.not_mem_nil hs).elim

theorem bad57 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hat : arrow G r 2 0) (hba : arrow G r 3 2) (hyb : arrow G r 1 3) : False := by
  refine exclude ac ir hv p57 diff57 ![] ?_ ?_
  · intro j; fin_cases j
  intro a s hs
  fin_cases a
  · change s ∈ [.inl 2] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hat
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inl 3] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hba
  · change s ∈ [.inl 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hyb

theorem bad58 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hat : arrow G r 2 0) (hba : arrow G r 3 2) (hyhb : fork G r 1 3) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := hyhb
  refine exclude ac ir hv p58 diff58 ![w0] ?_ ?_
  · intro j; fin_cases j; assumption
  intro a s hs
  fin_cases a
  · change s ∈ [.inl 2] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hat
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact u0
  · change s ∈ [.inl 3] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hba
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact v0

theorem bad59 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hay : arrow G r 2 1) (hba : arrow G r 3 2) (hbt : arrow G r 3 0) : False := by
  refine exclude ac ir hv p59 diff59 ![] ?_ ?_
  · intro j; fin_cases j
  intro a s hs
  fin_cases a
  · change s ∈ [.inl 3] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hbt
  · change s ∈ [.inl 2] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hay
  · change s ∈ [.inl 3] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hba
  · exact (List.not_mem_nil hs).elim

theorem bad60 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hay : arrow G r 2 1) (hba : arrow G r 3 2) (hby : arrow G r 3 1) : False := by
  refine exclude ac ir hv p60 diff60 ![] ?_ ?_
  · intro j; fin_cases j
  intro a s hs
  fin_cases a
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inl 2, .inl 3] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hay
    · exact hby
  · change s ∈ [.inl 3] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hba
  · exact (List.not_mem_nil hs).elim

theorem bad61 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hay : arrow G r 2 1) (hba : arrow G r 3 2) (hthb : fork G r 0 3) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := hthb
  refine exclude ac ir hv p61 diff61 ![w0] ?_ ?_
  · intro j; fin_cases j; assumption
  intro a s hs
  fin_cases a
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact u0
  · change s ∈ [.inl 2] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hay
  · change s ∈ [.inl 3] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hba
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact v0

theorem bad62 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hay : arrow G r 2 1) (hba : arrow G r 3 2) (hyhb : fork G r 1 3) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := hyhb
  refine exclude ac ir hv p62 diff62 ![w0] ?_ ?_
  · intro j; fin_cases j; assumption
  intro a s hs
  fin_cases a
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inl 2, .inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hay
    · exact u0
  · change s ∈ [.inl 3] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hba
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact v0

theorem bad63 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : arrow G r 3 2) (htb : arrow G r 0 3) (hthy : fork G r 0 1) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := hthy
  refine exclude ac ir hv p63 diff63 ![w0] ?_ ?_
  · intro j; fin_cases j; assumption
  intro a s hs
  fin_cases a
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact u0
  · change s ∈ [.inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact v0
  · change s ∈ [.inl 3] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hba
  · change s ∈ [.inl 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact htb

theorem bad64 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : arrow G r 3 2) (htb : arrow G r 0 3) (hyt : arrow G r 1 0) : False := by
  refine exclude ac ir hv p64 diff64 ![] ?_ ?_
  · intro j; fin_cases j
  intro a s hs
  fin_cases a
  · change s ∈ [.inl 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hyt
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inl 3] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact hba
  · change s ∈ [.inl 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact htb

theorem bad65 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : arrow G r 3 2) (htha : fork G r 0 2) (hthy : fork G r 0 1) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := htha
  obtain ⟨w1, hw1, u1, v1⟩ := hthy
  refine exclude ac ir hv p65 diff65 ![w0, w1] ?_ ?_
  · intro j; fin_cases j <;> assumption
  intro a s hs
  fin_cases a
  · change s ∈ [.inr 0, .inr 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact u0
    · exact u1
  · change s ∈ [.inr 1] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst s; exact v1
  · change s ∈ [.inl 3, .inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hba
    · exact v0
  · exact (List.not_mem_nil hs).elim

theorem bad66 (ac : Acyclic G) (ir : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : arrow G r 3 2) (htha : fork G r 0 2) (hyt : arrow G r 1 0) : False := by
  obtain ⟨w0, hw0, u0, v0⟩ := htha
  refine exclude ac ir hv p66 diff66 ![w0] ?_ ?_
  · intro j; fin_cases j; assumption
  intro a s hs
  fin_cases a
  · change s ∈ [.inl 1, .inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hyt
    · exact u0
  · exact (List.not_mem_nil hs).elim
  · change s ∈ [.inl 3, .inr 0] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hba
    · exact v0
  · exact (List.not_mem_nil hs).elim

theorem bad67 (ac : Acyclic G)
    (hab : arrow G r 2 3) (hba : arrow G r 3 2) : False := by
  obtain ⟨ρ, rank⟩ := ac
  exact (lt_irrefl _) ((arrow_lt rank hab).trans (arrow_lt rank hba))

-- Each block lists absent arrows and forks. For each required atom
-- we give a colouring, checked against those absences by certify.
def b0 : Block :=
  ⟨![![false, true, false, false], ![true, false, true, true], ![false, true, false, false], ![false, true, false, false]],
   ![![false, true, false, false], ![true, false, true, true], ![false, true, false, false], ![false, true, false, false]]⟩

theorem good0 (ir : Function.Injective r)
    (hay : ¬arrow G r 2 1) (hby : ¬arrow G r 3 1) (hthy : ¬fork G r 0 1) (hty : ¬arrow G r 0 1) (hya : ¬arrow G r 1 2) (hyb : ¬arrow G r 1 3) (hyha : ¬fork G r 1 2) (hyhb : ¬fork G r 1 3) (hyt : ¬arrow G r 1 0) : C.Holds G r := by
  have hb : b0.free G r := by
    constructor
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hty) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ => hyt) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hya) (fun _ => hyb))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hay) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hby) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hthy) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ h => hthy (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hyha) (fun _ => hyhb))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ h => hyha (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ h => hyhb (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
  exact (Or.inl ⟨(certify ir hb (m := ⟨[], [0]⟩) (X := [1]) (Y := [0]) (S := [])
      ![2, 1, 2, 2] (by decide +kernel)),
    ⟨(certify ir hb (m := ⟨[], []⟩) (X := [1]) (Y := [0]) (S := [2, 3])
      ![2, 1, 2, 2] (by decide +kernel)),
    (Or.inl (certify ir hb (m := ⟨[], []⟩) (X := [1]) (Y := [2]) (S := [3, 0])
      ![2, 1, 2, 2] (by decide +kernel)))⟩⟩)


def b1 : Block :=
  ⟨![![false, true, false, true], ![true, false, true, false], ![true, true, false, true], ![true, false, false, false]],
   ![![false, true, false, true], ![true, false, true, false], ![false, true, false, true], ![true, false, true, false]]⟩

theorem good1 (ir : Function.Injective r)
    (hab : ¬arrow G r 2 3) (hahb : ¬fork G r 2 3) (hat : ¬arrow G r 2 0) (hay : ¬arrow G r 2 1) (hbt : ¬arrow G r 3 0) (htb : ¬arrow G r 0 3) (hthb : ¬fork G r 0 3) (hthy : ¬fork G r 0 1) (hty : ¬arrow G r 0 1) (hya : ¬arrow G r 1 2) (hyha : ¬fork G r 1 2) (hyt : ¬arrow G r 1 0) : C.Holds G r := by
  have hb : b1.free G r := by
    constructor
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hty) (fun h => False.elim (Bool.noConfusion h)) (fun _ => htb))
        (allRoles (fun _ => hyt) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hya) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ => hat) (fun _ => hay) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hab))
        (allRoles (fun _ => hbt) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hthy) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hthb))
        (allRoles (fun _ h => hthy (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hyha) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ h => hyha (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hahb))
        (allRoles (fun _ h => hthb (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ h => hahb (revFork h)) (fun h => False.elim (Bool.noConfusion h)))
  exact (Or.inl ⟨(certify ir hb (m := ⟨[], [0]⟩) (X := [1]) (Y := [0]) (S := [])
      ![2, 1, 0, 1] (by decide +kernel)),
    ⟨(certify ir hb (m := ⟨[], []⟩) (X := [1]) (Y := [0]) (S := [2, 3])
      ![2, 1, 2, 1] (by decide +kernel)),
    (Or.inl (certify ir hb (m := ⟨[], []⟩) (X := [1]) (Y := [2]) (S := [3, 0])
      ![2, 1, 2, 1] (by decide +kernel)))⟩⟩)


def b2 : Block :=
  ⟨![![false, true, true, false], ![true, false, false, true], ![true, false, false, true], ![false, true, true, false]],
   ![![false, true, true, false], ![true, false, false, true], ![true, false, false, true], ![false, true, true, false]]⟩

theorem good2 (ir : Function.Injective r)
    (hab : ¬arrow G r 2 3) (hahb : ¬fork G r 2 3) (hat : ¬arrow G r 2 0) (hba : ¬arrow G r 3 2) (hby : ¬arrow G r 3 1) (hta : ¬arrow G r 0 2) (htha : ¬fork G r 0 2) (hthy : ¬fork G r 0 1) (hty : ¬arrow G r 0 1) (hyb : ¬arrow G r 1 3) (hyhb : ¬fork G r 1 3) (hyt : ¬arrow G r 1 0) : C.Holds G r := by
  have hb : b2.free G r := by
    constructor
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hty) (fun _ => hta) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ => hyt) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hyb))
        (allRoles (fun _ => hat) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hab))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hby) (fun _ => hba) (fun h => False.elim (Bool.noConfusion h)))
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hthy) (fun _ => htha) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ h => hthy (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hyhb))
        (allRoles (fun _ h => htha (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hahb))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ h => hyhb (revFork h)) (fun _ h => hahb (revFork h)) (fun h => False.elim (Bool.noConfusion h)))
  exact (Or.inl ⟨(certify ir hb (m := ⟨[], [0]⟩) (X := [1]) (Y := [0]) (S := [])
      ![2, 1, 1, 2] (by decide +kernel)),
    ⟨(certify ir hb (m := ⟨[], []⟩) (X := [1]) (Y := [0]) (S := [2, 3])
      ![2, 1, 1, 2] (by decide +kernel)),
    (Or.inr (Or.inl (certify ir hb (m := ⟨[], []⟩) (X := [1]) (Y := [3]) (S := [2, 0])
      ![2, 1, 1, 2] (by decide +kernel))))⟩⟩)


def b3 : Block :=
  ⟨![![false, true, false, true], ![true, false, true, false], ![false, true, false, true], ![true, false, true, false]],
   ![![false, true, false, true], ![true, false, true, false], ![false, true, false, true], ![true, false, true, false]]⟩

theorem good3 (ir : Function.Injective r)
    (hab : ¬arrow G r 2 3) (hahb : ¬fork G r 2 3) (hay : ¬arrow G r 2 1) (hba : ¬arrow G r 3 2) (hbt : ¬arrow G r 3 0) (htb : ¬arrow G r 0 3) (hthb : ¬fork G r 0 3) (hthy : ¬fork G r 0 1) (hty : ¬arrow G r 0 1) (hya : ¬arrow G r 1 2) (hyha : ¬fork G r 1 2) (hyt : ¬arrow G r 1 0) : C.Holds G r := by
  have hb : b3.free G r := by
    constructor
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hty) (fun h => False.elim (Bool.noConfusion h)) (fun _ => htb))
        (allRoles (fun _ => hyt) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hya) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hay) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hab))
        (allRoles (fun _ => hbt) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hba) (fun h => False.elim (Bool.noConfusion h)))
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hthy) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hthb))
        (allRoles (fun _ h => hthy (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hyha) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ h => hyha (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hahb))
        (allRoles (fun _ h => hthb (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ h => hahb (revFork h)) (fun h => False.elim (Bool.noConfusion h)))
  exact (Or.inl ⟨(certify ir hb (m := ⟨[], [0]⟩) (X := [1]) (Y := [0]) (S := [])
      ![2, 1, 2, 1] (by decide +kernel)),
    ⟨(certify ir hb (m := ⟨[], []⟩) (X := [1]) (Y := [0]) (S := [2, 3])
      ![2, 1, 2, 1] (by decide +kernel)),
    (Or.inl (certify ir hb (m := ⟨[], []⟩) (X := [1]) (Y := [2]) (S := [3, 0])
      ![2, 1, 2, 1] (by decide +kernel)))⟩⟩)


def b4 : Block :=
  ⟨![![false, true, false, false], ![true, false, true, true], ![true, true, false, true], ![true, false, false, false]],
   ![![false, true, false, true], ![true, false, true, true], ![false, true, false, false], ![true, true, false, false]]⟩

theorem good4 (ir : Function.Injective r)
    (hab : ¬arrow G r 2 3) (hat : ¬arrow G r 2 0) (hay : ¬arrow G r 2 1) (hbt : ¬arrow G r 3 0) (hthb : ¬fork G r 0 3) (hthy : ¬fork G r 0 1) (hty : ¬arrow G r 0 1) (hya : ¬arrow G r 1 2) (hyb : ¬arrow G r 1 3) (hyha : ¬fork G r 1 2) (hyhb : ¬fork G r 1 3) (hyt : ¬arrow G r 1 0) : C.Holds G r := by
  have hb : b4.free G r := by
    constructor
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hty) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ => hyt) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hya) (fun _ => hyb))
        (allRoles (fun _ => hat) (fun _ => hay) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hab))
        (allRoles (fun _ => hbt) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hthy) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hthb))
        (allRoles (fun _ h => hthy (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hyha) (fun _ => hyhb))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ h => hyha (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ h => hthb (revFork h)) (fun _ h => hyhb (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
  exact (Or.inl ⟨(certify ir hb (m := ⟨[], [0]⟩) (X := [1]) (Y := [0]) (S := [])
      ![2, 1, 0, 1] (by decide +kernel)),
    ⟨(certify ir hb (m := ⟨[], []⟩) (X := [1]) (Y := [0]) (S := [2, 3])
      ![2, 1, 2, 2] (by decide +kernel)),
    (Or.inl (certify ir hb (m := ⟨[], []⟩) (X := [1]) (Y := [2]) (S := [3, 0])
      ![2, 1, 2, 2] (by decide +kernel)))⟩⟩)


def b5 : Block :=
  ⟨![![false, true, true, false], ![true, false, false, true], ![true, false, false, false], ![true, true, true, false]],
   ![![false, true, true, false], ![true, false, false, true], ![true, false, false, true], ![false, true, true, false]]⟩

theorem good5 (ir : Function.Injective r)
    (hahb : ¬fork G r 2 3) (hat : ¬arrow G r 2 0) (hba : ¬arrow G r 3 2) (hbt : ¬arrow G r 3 0) (hby : ¬arrow G r 3 1) (hta : ¬arrow G r 0 2) (htha : ¬fork G r 0 2) (hthy : ¬fork G r 0 1) (hty : ¬arrow G r 0 1) (hyb : ¬arrow G r 1 3) (hyhb : ¬fork G r 1 3) (hyt : ¬arrow G r 1 0) : C.Holds G r := by
  have hb : b5.free G r := by
    constructor
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hty) (fun _ => hta) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ => hyt) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hyb))
        (allRoles (fun _ => hat) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ => hbt) (fun _ => hby) (fun _ => hba) (fun h => False.elim (Bool.noConfusion h)))
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hthy) (fun _ => htha) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ h => hthy (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hyhb))
        (allRoles (fun _ h => htha (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hahb))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ h => hyhb (revFork h)) (fun _ h => hahb (revFork h)) (fun h => False.elim (Bool.noConfusion h)))
  exact (Or.inl ⟨(certify ir hb (m := ⟨[], [0]⟩) (X := [1]) (Y := [0]) (S := [])
      ![2, 1, 1, 0] (by decide +kernel)),
    ⟨(certify ir hb (m := ⟨[], []⟩) (X := [1]) (Y := [0]) (S := [2, 3])
      ![2, 1, 1, 2] (by decide +kernel)),
    (Or.inr (Or.inl (certify ir hb (m := ⟨[], []⟩) (X := [1]) (Y := [3]) (S := [2, 0])
      ![2, 1, 1, 2] (by decide +kernel))))⟩⟩)


def b6 : Block :=
  ⟨![![false, true, true, false], ![false, false, true, true], ![false, true, false, false], ![true, true, true, false]],
   ![![false, false, false, true], ![false, false, true, true], ![false, true, false, true], ![true, true, true, false]]⟩

theorem good6 (ir : Function.Injective r)
    (hahb : ¬fork G r 2 3) (hay : ¬arrow G r 2 1) (hba : ¬arrow G r 3 2) (hbt : ¬arrow G r 3 0) (hby : ¬arrow G r 3 1) (hta : ¬arrow G r 0 2) (hthb : ¬fork G r 0 3) (hty : ¬arrow G r 0 1) (hya : ¬arrow G r 1 2) (hyb : ¬arrow G r 1 3) (hyha : ¬fork G r 1 2) (hyhb : ¬fork G r 1 3) : C.Holds G r := by
  have hb : b6.free G r := by
    constructor
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hty) (fun _ => hta) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hya) (fun _ => hyb))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hay) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ => hbt) (fun _ => hby) (fun _ => hba) (fun h => False.elim (Bool.noConfusion h)))
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hthb))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hyha) (fun _ => hyhb))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ h => hyha (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hahb))
        (allRoles (fun _ h => hthb (revFork h)) (fun _ h => hyhb (revFork h)) (fun _ h => hahb (revFork h)) (fun h => False.elim (Bool.noConfusion h)))
  exact (Or.inr (Or.inl ⟨(certify ir hb (m := ⟨[0], []⟩) (X := [0]) (Y := [1]) (S := [])
      ![1, 2, 0, 0] (by decide +kernel)),
    ⟨(certify ir hb (m := ⟨[], []⟩) (X := [1]) (Y := [3]) (S := [2, 0])
      ![1, 1, 1, 2] (by decide +kernel)),
    (Or.inr (certify ir hb (m := ⟨[], []⟩) (X := [1]) (Y := [2]) (S := [])
      ![0, 1, 2, 0] (by decide +kernel)))⟩⟩))


def b7 : Block :=
  ⟨![![false, true, false, false], ![true, false, true, true], ![true, true, false, false], ![true, false, false, false]],
   ![![false, true, true, true], ![true, false, true, true], ![true, true, false, false], ![true, true, false, false]]⟩

theorem good7 (ir : Function.Injective r)
    (hat : ¬arrow G r 2 0) (hay : ¬arrow G r 2 1) (hbt : ¬arrow G r 3 0) (htha : ¬fork G r 0 2) (hthb : ¬fork G r 0 3) (hthy : ¬fork G r 0 1) (hty : ¬arrow G r 0 1) (hya : ¬arrow G r 1 2) (hyb : ¬arrow G r 1 3) (hyha : ¬fork G r 1 2) (hyhb : ¬fork G r 1 3) (hyt : ¬arrow G r 1 0) : C.Holds G r := by
  have hb : b7.free G r := by
    constructor
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hty) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ => hyt) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hya) (fun _ => hyb))
        (allRoles (fun _ => hat) (fun _ => hay) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ => hbt) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hthy) (fun _ => htha) (fun _ => hthb))
        (allRoles (fun _ h => hthy (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hyha) (fun _ => hyhb))
        (allRoles (fun _ h => htha (revFork h)) (fun _ h => hyha (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ h => hthb (revFork h)) (fun _ h => hyhb (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
  exact (Or.inl ⟨(certify ir hb (m := ⟨[], [0]⟩) (X := [1]) (Y := [0]) (S := [])
      ![2, 1, 1, 1] (by decide +kernel)),
    ⟨(certify ir hb (m := ⟨[], []⟩) (X := [1]) (Y := [0]) (S := [2, 3])
      ![2, 1, 2, 2] (by decide +kernel)),
    (Or.inl (certify ir hb (m := ⟨[], []⟩) (X := [1]) (Y := [2]) (S := [3, 0])
      ![1, 1, 2, 2] (by decide +kernel)))⟩⟩)


def b8 : Block :=
  ⟨![![false, true, false, false], ![true, false, true, true], ![true, false, false, false], ![true, true, true, false]],
   ![![false, true, true, false], ![true, false, true, true], ![true, true, false, false], ![false, true, false, false]]⟩

theorem good8 (ir : Function.Injective r)
    (hat : ¬arrow G r 2 0) (hba : ¬arrow G r 3 2) (hbt : ¬arrow G r 3 0) (hby : ¬arrow G r 3 1) (htha : ¬fork G r 0 2) (hthy : ¬fork G r 0 1) (hty : ¬arrow G r 0 1) (hya : ¬arrow G r 1 2) (hyb : ¬arrow G r 1 3) (hyha : ¬fork G r 1 2) (hyhb : ¬fork G r 1 3) (hyt : ¬arrow G r 1 0) : C.Holds G r := by
  have hb : b8.free G r := by
    constructor
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hty) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ => hyt) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hya) (fun _ => hyb))
        (allRoles (fun _ => hat) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ => hbt) (fun _ => hby) (fun _ => hba) (fun h => False.elim (Bool.noConfusion h)))
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hthy) (fun _ => htha) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ h => hthy (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hyha) (fun _ => hyhb))
        (allRoles (fun _ h => htha (revFork h)) (fun _ h => hyha (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ h => hyhb (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
  exact (Or.inl ⟨(certify ir hb (m := ⟨[], [0]⟩) (X := [1]) (Y := [0]) (S := [])
      ![2, 1, 1, 0] (by decide +kernel)),
    ⟨(certify ir hb (m := ⟨[], []⟩) (X := [1]) (Y := [0]) (S := [2, 3])
      ![2, 1, 2, 2] (by decide +kernel)),
    (Or.inr (Or.inl (certify ir hb (m := ⟨[], []⟩) (X := [1]) (Y := [3]) (S := [2, 0])
      ![2, 1, 2, 2] (by decide +kernel))))⟩⟩)


def b9 : Block :=
  ⟨![![false, true, false, false], ![true, false, true, true], ![true, false, false, false], ![true, true, false, false]],
   ![![false, true, true, true], ![true, false, true, true], ![true, true, false, false], ![true, true, false, false]]⟩

theorem good9 (ir : Function.Injective r)
    (hat : ¬arrow G r 2 0) (hbt : ¬arrow G r 3 0) (hby : ¬arrow G r 3 1) (htha : ¬fork G r 0 2) (hthb : ¬fork G r 0 3) (hthy : ¬fork G r 0 1) (hty : ¬arrow G r 0 1) (hya : ¬arrow G r 1 2) (hyb : ¬arrow G r 1 3) (hyha : ¬fork G r 1 2) (hyhb : ¬fork G r 1 3) (hyt : ¬arrow G r 1 0) : C.Holds G r := by
  have hb : b9.free G r := by
    constructor
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hty) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ => hyt) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hya) (fun _ => hyb))
        (allRoles (fun _ => hat) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ => hbt) (fun _ => hby) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hthy) (fun _ => htha) (fun _ => hthb))
        (allRoles (fun _ h => hthy (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hyha) (fun _ => hyhb))
        (allRoles (fun _ h => htha (revFork h)) (fun _ h => hyha (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ h => hthb (revFork h)) (fun _ h => hyhb (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
  exact (Or.inl ⟨(certify ir hb (m := ⟨[], [0]⟩) (X := [1]) (Y := [0]) (S := [])
      ![2, 1, 1, 1] (by decide +kernel)),
    ⟨(certify ir hb (m := ⟨[], []⟩) (X := [1]) (Y := [0]) (S := [2, 3])
      ![2, 1, 2, 2] (by decide +kernel)),
    (Or.inr (Or.inl (certify ir hb (m := ⟨[], []⟩) (X := [1]) (Y := [3]) (S := [2, 0])
      ![1, 1, 2, 2] (by decide +kernel))))⟩⟩)


def b10 : Block :=
  ⟨![![false, true, true, false], ![false, false, true, true], ![false, true, false, false], ![true, true, true, false]],
   ![![false, false, true, true], ![false, false, true, true], ![true, true, false, false], ![true, true, false, false]]⟩

theorem good10 (ir : Function.Injective r)
    (hay : ¬arrow G r 2 1) (hba : ¬arrow G r 3 2) (hbt : ¬arrow G r 3 0) (hby : ¬arrow G r 3 1) (hta : ¬arrow G r 0 2) (htha : ¬fork G r 0 2) (hthb : ¬fork G r 0 3) (hty : ¬arrow G r 0 1) (hya : ¬arrow G r 1 2) (hyb : ¬arrow G r 1 3) (hyha : ¬fork G r 1 2) (hyhb : ¬fork G r 1 3) : C.Holds G r := by
  have hb : b10.free G r := by
    constructor
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hty) (fun _ => hta) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hya) (fun _ => hyb))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hay) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ => hbt) (fun _ => hby) (fun _ => hba) (fun h => False.elim (Bool.noConfusion h)))
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => htha) (fun _ => hthb))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hyha) (fun _ => hyhb))
        (allRoles (fun _ h => htha (revFork h)) (fun _ h => hyha (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ h => hthb (revFork h)) (fun _ h => hyhb (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
  exact (Or.inr (Or.inl ⟨(certify ir hb (m := ⟨[0], []⟩) (X := [0]) (Y := [1]) (S := [])
      ![1, 2, 0, 0] (by decide +kernel)),
    ⟨(certify ir hb (m := ⟨[], []⟩) (X := [1]) (Y := [3]) (S := [2, 0])
      ![1, 1, 2, 2] (by decide +kernel)),
    (Or.inr (certify ir hb (m := ⟨[], []⟩) (X := [1]) (Y := [2]) (S := [])
      ![0, 1, 2, 0] (by decide +kernel)))⟩⟩))


def b11 : Block :=
  ⟨![![false, true, true, true], ![false, false, true, true], ![false, true, false, false], ![true, true, false, false]],
   ![![false, false, true, true], ![false, false, true, true], ![true, true, false, false], ![true, true, false, false]]⟩

theorem good11 (ir : Function.Injective r)
    (hay : ¬arrow G r 2 1) (hbt : ¬arrow G r 3 0) (hby : ¬arrow G r 3 1) (hta : ¬arrow G r 0 2) (htb : ¬arrow G r 0 3) (htha : ¬fork G r 0 2) (hthb : ¬fork G r 0 3) (hty : ¬arrow G r 0 1) (hya : ¬arrow G r 1 2) (hyb : ¬arrow G r 1 3) (hyha : ¬fork G r 1 2) (hyhb : ¬fork G r 1 3) : C.Holds G r := by
  have hb : b11.free G r := by
    constructor
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hty) (fun _ => hta) (fun _ => htb))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hya) (fun _ => hyb))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hay) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ => hbt) (fun _ => hby) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => htha) (fun _ => hthb))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hyha) (fun _ => hyhb))
        (allRoles (fun _ h => htha (revFork h)) (fun _ h => hyha (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ h => hthb (revFork h)) (fun _ h => hyhb (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
  exact (Or.inr (Or.inl ⟨(certify ir hb (m := ⟨[0], []⟩) (X := [0]) (Y := [1]) (S := [])
      ![1, 2, 0, 0] (by decide +kernel)),
    ⟨(certify ir hb (m := ⟨[], []⟩) (X := [1]) (Y := [3]) (S := [2, 0])
      ![1, 1, 2, 2] (by decide +kernel)),
    (Or.inr (certify ir hb (m := ⟨[], []⟩) (X := [1]) (Y := [2]) (S := [])
      ![0, 1, 2, 2] (by decide +kernel)))⟩⟩))


def b12 : Block :=
  ⟨![![false, true, true, true], ![true, false, true, true], ![true, false, false, true], ![true, false, true, false]],
   ![![false, false, true, true], ![false, false, false, false], ![true, false, false, true], ![true, false, true, false]]⟩

theorem good12 (ir : Function.Injective r)
    (hab : ¬arrow G r 2 3) (hahb : ¬fork G r 2 3) (hat : ¬arrow G r 2 0) (hba : ¬arrow G r 3 2) (hbt : ¬arrow G r 3 0) (hta : ¬arrow G r 0 2) (htb : ¬arrow G r 0 3) (htha : ¬fork G r 0 2) (hthb : ¬fork G r 0 3) (hty : ¬arrow G r 0 1) (hya : ¬arrow G r 1 2) (hyb : ¬arrow G r 1 3) (hyt : ¬arrow G r 1 0) : C.Holds G r := by
  have hb : b12.free G r := by
    constructor
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hty) (fun _ => hta) (fun _ => htb))
        (allRoles (fun _ => hyt) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hya) (fun _ => hyb))
        (allRoles (fun _ => hat) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hab))
        (allRoles (fun _ => hbt) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hba) (fun h => False.elim (Bool.noConfusion h)))
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => htha) (fun _ => hthb))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ h => htha (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hahb))
        (allRoles (fun _ h => hthb (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ h => hahb (revFork h)) (fun h => False.elim (Bool.noConfusion h)))
  exact (Or.inr (Or.inr (Or.inl ⟨(certify ir hb (m := ⟨[0], []⟩) (X := [0]) (Y := [1]) (S := [])
      ![1, 2, 2, 2] (by decide +kernel)),
    ⟨(certify ir hb (m := ⟨[], []⟩) (X := [0]) (Y := [3]) (S := [2])
      ![1, 0, 1, 2] (by decide +kernel)),
    ⟨(certify ir hb (m := ⟨[], []⟩) (X := [3]) (Y := [0]) (S := [])
      ![2, 0, 0, 1] (by decide +kernel)),
    (Or.inr ⟨(certify ir hb (m := ⟨[], []⟩) (X := [2]) (Y := [0]) (S := [])
      ![2, 0, 1, 0] (by decide +kernel)),
    (certify ir hb (m := ⟨[], []⟩) (X := [2]) (Y := [3]) (S := [])
      ![0, 0, 1, 2] (by decide +kernel))⟩)⟩⟩⟩)))


def b13 : Block :=
  ⟨![![false, true, true, false], ![true, false, true, true], ![true, false, false, true], ![true, false, true, false]],
   ![![false, false, true, true], ![false, false, false, true], ![true, false, false, true], ![true, true, true, false]]⟩

theorem good13 (ir : Function.Injective r)
    (hab : ¬arrow G r 2 3) (hahb : ¬fork G r 2 3) (hat : ¬arrow G r 2 0) (hba : ¬arrow G r 3 2) (hbt : ¬arrow G r 3 0) (hta : ¬arrow G r 0 2) (htha : ¬fork G r 0 2) (hthb : ¬fork G r 0 3) (hty : ¬arrow G r 0 1) (hya : ¬arrow G r 1 2) (hyb : ¬arrow G r 1 3) (hyhb : ¬fork G r 1 3) (hyt : ¬arrow G r 1 0) : C.Holds G r := by
  have hb : b13.free G r := by
    constructor
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hty) (fun _ => hta) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ => hyt) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hya) (fun _ => hyb))
        (allRoles (fun _ => hat) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hab))
        (allRoles (fun _ => hbt) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hba) (fun h => False.elim (Bool.noConfusion h)))
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => htha) (fun _ => hthb))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hyhb))
        (allRoles (fun _ h => htha (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hahb))
        (allRoles (fun _ h => hthb (revFork h)) (fun _ h => hyhb (revFork h)) (fun _ h => hahb (revFork h)) (fun h => False.elim (Bool.noConfusion h)))
  exact (Or.inr (Or.inr (Or.inr ⟨(certify ir hb (m := ⟨[0, 3], []⟩) (X := [0]) (Y := [1]) (S := [])
      ![1, 2, 2, 2] (by decide +kernel)),
    ⟨(certify ir hb (m := ⟨[], [0]⟩) (X := [0]) (Y := [3]) (S := [])
      ![1, 0, 0, 2] (by decide +kernel)),
    ⟨(certify ir hb (m := ⟨[0], [3]⟩) (X := [3]) (Y := [1]) (S := [])
      ![1, 2, 2, 1] (by decide +kernel)),
    ⟨(certify ir hb (m := ⟨[], [3]⟩) (X := [3]) (Y := [1]) (S := [0, 2])
      ![2, 2, 2, 1] (by decide +kernel)),
    ⟨(certify ir hb (m := ⟨[3], []⟩) (X := [3]) (Y := [2, 0]) (S := [])
      ![2, 0, 2, 1] (by decide +kernel)),
    (Or.inl (certify ir hb (m := ⟨[], []⟩) (X := [2]) (Y := [0]) (S := [])
      ![2, 0, 1, 0] (by decide +kernel)))⟩⟩⟩⟩⟩)))


def b14 : Block :=
  ⟨![![false, true, false, false], ![true, false, true, true], ![true, false, false, true], ![false, true, true, false]],
   ![![false, true, true, false], ![true, false, true, true], ![true, true, false, true], ![false, true, true, false]]⟩

theorem good14 (ir : Function.Injective r)
    (hab : ¬arrow G r 2 3) (hahb : ¬fork G r 2 3) (hat : ¬arrow G r 2 0) (hba : ¬arrow G r 3 2) (hby : ¬arrow G r 3 1) (htha : ¬fork G r 0 2) (hthy : ¬fork G r 0 1) (hty : ¬arrow G r 0 1) (hya : ¬arrow G r 1 2) (hyb : ¬arrow G r 1 3) (hyha : ¬fork G r 1 2) (hyhb : ¬fork G r 1 3) (hyt : ¬arrow G r 1 0) : C.Holds G r := by
  have hb : b14.free G r := by
    constructor
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hty) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ => hyt) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hya) (fun _ => hyb))
        (allRoles (fun _ => hat) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hab))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hby) (fun _ => hba) (fun h => False.elim (Bool.noConfusion h)))
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hthy) (fun _ => htha) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ h => hthy (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hyha) (fun _ => hyhb))
        (allRoles (fun _ h => htha (revFork h)) (fun _ h => hyha (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hahb))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ h => hyhb (revFork h)) (fun _ h => hahb (revFork h)) (fun h => False.elim (Bool.noConfusion h)))
  exact (Or.inl ⟨(certify ir hb (m := ⟨[], [0]⟩) (X := [1]) (Y := [0]) (S := [])
      ![2, 1, 1, 2] (by decide +kernel)),
    ⟨(certify ir hb (m := ⟨[], []⟩) (X := [1]) (Y := [0]) (S := [2, 3])
      ![2, 1, 2, 2] (by decide +kernel)),
    (Or.inr (Or.inl (certify ir hb (m := ⟨[], []⟩) (X := [1]) (Y := [3]) (S := [2, 0])
      ![2, 1, 1, 2] (by decide +kernel))))⟩⟩)


def b15 : Block :=
  ⟨![![false, true, true, true], ![true, false, true, true], ![false, true, false, true], ![true, false, true, false]],
   ![![false, false, false, true], ![false, false, true, false], ![false, true, false, true], ![true, false, true, false]]⟩

theorem good15 (ir : Function.Injective r)
    (hab : ¬arrow G r 2 3) (hahb : ¬fork G r 2 3) (hay : ¬arrow G r 2 1) (hba : ¬arrow G r 3 2) (hbt : ¬arrow G r 3 0) (hta : ¬arrow G r 0 2) (htb : ¬arrow G r 0 3) (hthb : ¬fork G r 0 3) (hty : ¬arrow G r 0 1) (hya : ¬arrow G r 1 2) (hyb : ¬arrow G r 1 3) (hyha : ¬fork G r 1 2) (hyt : ¬arrow G r 1 0) : C.Holds G r := by
  have hb : b15.free G r := by
    constructor
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hty) (fun _ => hta) (fun _ => htb))
        (allRoles (fun _ => hyt) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hya) (fun _ => hyb))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hay) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hab))
        (allRoles (fun _ => hbt) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hba) (fun h => False.elim (Bool.noConfusion h)))
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hthb))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hyha) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ h => hyha (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hahb))
        (allRoles (fun _ h => hthb (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ h => hahb (revFork h)) (fun h => False.elim (Bool.noConfusion h)))
  exact (Or.inr (Or.inr (Or.inl ⟨(certify ir hb (m := ⟨[0], []⟩) (X := [0]) (Y := [1]) (S := [])
      ![1, 2, 0, 2] (by decide +kernel)),
    ⟨(certify ir hb (m := ⟨[], []⟩) (X := [0]) (Y := [3]) (S := [2])
      ![1, 0, 1, 2] (by decide +kernel)),
    ⟨(certify ir hb (m := ⟨[], []⟩) (X := [3]) (Y := [0]) (S := [])
      ![2, 0, 2, 1] (by decide +kernel)),
    (Or.inl (certify ir hb (m := ⟨[], []⟩) (X := [1]) (Y := [2]) (S := [3])
      ![0, 1, 2, 1] (by decide +kernel)))⟩⟩⟩)))


def b16 : Block :=
  ⟨![![false, true, true, false], ![true, false, true, true], ![false, true, false, true], ![true, false, true, false]],
   ![![false, false, false, true], ![false, false, true, true], ![false, true, false, true], ![true, true, true, false]]⟩

theorem good16 (ir : Function.Injective r)
    (hab : ¬arrow G r 2 3) (hahb : ¬fork G r 2 3) (hay : ¬arrow G r 2 1) (hba : ¬arrow G r 3 2) (hbt : ¬arrow G r 3 0) (hta : ¬arrow G r 0 2) (hthb : ¬fork G r 0 3) (hty : ¬arrow G r 0 1) (hya : ¬arrow G r 1 2) (hyb : ¬arrow G r 1 3) (hyha : ¬fork G r 1 2) (hyhb : ¬fork G r 1 3) (hyt : ¬arrow G r 1 0) : C.Holds G r := by
  have hb : b16.free G r := by
    constructor
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hty) (fun _ => hta) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ => hyt) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hya) (fun _ => hyb))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hay) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hab))
        (allRoles (fun _ => hbt) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hba) (fun h => False.elim (Bool.noConfusion h)))
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hthb))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hyha) (fun _ => hyhb))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ h => hyha (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hahb))
        (allRoles (fun _ h => hthb (revFork h)) (fun _ h => hyhb (revFork h)) (fun _ h => hahb (revFork h)) (fun h => False.elim (Bool.noConfusion h)))
  exact (Or.inr (Or.inr (Or.inr ⟨(certify ir hb (m := ⟨[0, 3], []⟩) (X := [0]) (Y := [1]) (S := [])
      ![1, 2, 0, 2] (by decide +kernel)),
    ⟨(certify ir hb (m := ⟨[], [0]⟩) (X := [0]) (Y := [3]) (S := [])
      ![1, 0, 1, 2] (by decide +kernel)),
    ⟨(certify ir hb (m := ⟨[0], [3]⟩) (X := [3]) (Y := [1]) (S := [])
      ![1, 2, 0, 1] (by decide +kernel)),
    ⟨(certify ir hb (m := ⟨[], [3]⟩) (X := [3]) (Y := [1]) (S := [0, 2])
      ![2, 2, 2, 1] (by decide +kernel)),
    ⟨(certify ir hb (m := ⟨[3], []⟩) (X := [3]) (Y := [2, 0]) (S := [])
      ![2, 0, 2, 1] (by decide +kernel)),
    (Or.inr (certify ir hb (m := ⟨[3], []⟩) (X := [2]) (Y := [1]) (S := [])
      ![0, 2, 1, 2] (by decide +kernel)))⟩⟩⟩⟩⟩)))


def b17 : Block :=
  ⟨![![false, true, false, false], ![true, false, true, true], ![false, true, false, true], ![true, false, true, false]],
   ![![false, true, false, true], ![true, false, true, true], ![false, true, false, true], ![true, true, true, false]]⟩

theorem good17 (ir : Function.Injective r)
    (hab : ¬arrow G r 2 3) (hahb : ¬fork G r 2 3) (hay : ¬arrow G r 2 1) (hba : ¬arrow G r 3 2) (hbt : ¬arrow G r 3 0) (hthb : ¬fork G r 0 3) (hthy : ¬fork G r 0 1) (hty : ¬arrow G r 0 1) (hya : ¬arrow G r 1 2) (hyb : ¬arrow G r 1 3) (hyha : ¬fork G r 1 2) (hyhb : ¬fork G r 1 3) (hyt : ¬arrow G r 1 0) : C.Holds G r := by
  have hb : b17.free G r := by
    constructor
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hty) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ => hyt) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hya) (fun _ => hyb))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hay) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hab))
        (allRoles (fun _ => hbt) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hba) (fun h => False.elim (Bool.noConfusion h)))
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hthy) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hthb))
        (allRoles (fun _ h => hthy (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hyha) (fun _ => hyhb))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ h => hyha (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hahb))
        (allRoles (fun _ h => hthb (revFork h)) (fun _ h => hyhb (revFork h)) (fun _ h => hahb (revFork h)) (fun h => False.elim (Bool.noConfusion h)))
  exact (Or.inl ⟨(certify ir hb (m := ⟨[], [0]⟩) (X := [1]) (Y := [0]) (S := [])
      ![2, 1, 2, 1] (by decide +kernel)),
    ⟨(certify ir hb (m := ⟨[], []⟩) (X := [1]) (Y := [0]) (S := [2, 3])
      ![2, 1, 2, 2] (by decide +kernel)),
    (Or.inl (certify ir hb (m := ⟨[], []⟩) (X := [1]) (Y := [2]) (S := [3, 0])
      ![2, 1, 2, 1] (by decide +kernel)))⟩⟩)


def b18 : Block :=
  ⟨![![false, true, true, false], ![true, false, true, true], ![true, false, false, false], ![true, true, true, false]],
   ![![false, false, true, true], ![false, false, false, true], ![true, false, false, true], ![true, true, true, false]]⟩

theorem good18 (ir : Function.Injective r)
    (hahb : ¬fork G r 2 3) (hat : ¬arrow G r 2 0) (hba : ¬arrow G r 3 2) (hbt : ¬arrow G r 3 0) (hby : ¬arrow G r 3 1) (hta : ¬arrow G r 0 2) (htha : ¬fork G r 0 2) (hthb : ¬fork G r 0 3) (hty : ¬arrow G r 0 1) (hya : ¬arrow G r 1 2) (hyb : ¬arrow G r 1 3) (hyhb : ¬fork G r 1 3) (hyt : ¬arrow G r 1 0) : C.Holds G r := by
  have hb : b18.free G r := by
    constructor
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hty) (fun _ => hta) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ => hyt) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hya) (fun _ => hyb))
        (allRoles (fun _ => hat) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ => hbt) (fun _ => hby) (fun _ => hba) (fun h => False.elim (Bool.noConfusion h)))
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => htha) (fun _ => hthb))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hyhb))
        (allRoles (fun _ h => htha (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hahb))
        (allRoles (fun _ h => hthb (revFork h)) (fun _ h => hyhb (revFork h)) (fun _ h => hahb (revFork h)) (fun h => False.elim (Bool.noConfusion h)))
  exact (Or.inr (Or.inl ⟨(certify ir hb (m := ⟨[0], []⟩) (X := [0]) (Y := [1]) (S := [])
      ![1, 2, 2, 0] (by decide +kernel)),
    ⟨(certify ir hb (m := ⟨[], []⟩) (X := [1]) (Y := [3]) (S := [2, 0])
      ![1, 1, 1, 2] (by decide +kernel)),
    (Or.inl (certify ir hb (m := ⟨[], []⟩) (X := [2]) (Y := [0]) (S := [])
      ![2, 0, 1, 0] (by decide +kernel)))⟩⟩))


def b19 : Block :=
  ⟨![![false, true, true, false], ![true, false, true, true], ![true, true, false, false], ![true, false, true, false]],
   ![![false, false, true, true], ![false, false, true, true], ![true, true, false, false], ![true, true, false, false]]⟩

theorem good19 (ir : Function.Injective r)
    (hat : ¬arrow G r 2 0) (hay : ¬arrow G r 2 1) (hba : ¬arrow G r 3 2) (hbt : ¬arrow G r 3 0) (hta : ¬arrow G r 0 2) (htha : ¬fork G r 0 2) (hthb : ¬fork G r 0 3) (hty : ¬arrow G r 0 1) (hya : ¬arrow G r 1 2) (hyb : ¬arrow G r 1 3) (hyha : ¬fork G r 1 2) (hyhb : ¬fork G r 1 3) (hyt : ¬arrow G r 1 0) : C.Holds G r := by
  have hb : b19.free G r := by
    constructor
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hty) (fun _ => hta) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ => hyt) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hya) (fun _ => hyb))
        (allRoles (fun _ => hat) (fun _ => hay) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ => hbt) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hba) (fun h => False.elim (Bool.noConfusion h)))
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => htha) (fun _ => hthb))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hyha) (fun _ => hyhb))
        (allRoles (fun _ h => htha (revFork h)) (fun _ h => hyha (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ h => hthb (revFork h)) (fun _ h => hyhb (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
  exact (Or.inr (Or.inr (Or.inr ⟨(certify ir hb (m := ⟨[0, 3], []⟩) (X := [0]) (Y := [1]) (S := [])
      ![1, 2, 0, 2] (by decide +kernel)),
    ⟨(certify ir hb (m := ⟨[], [0]⟩) (X := [0]) (Y := [3]) (S := [])
      ![1, 0, 2, 2] (by decide +kernel)),
    ⟨(certify ir hb (m := ⟨[0], [3]⟩) (X := [3]) (Y := [1]) (S := [])
      ![1, 2, 1, 1] (by decide +kernel)),
    ⟨(certify ir hb (m := ⟨[], [3]⟩) (X := [3]) (Y := [1]) (S := [0, 2])
      ![2, 2, 1, 1] (by decide +kernel)),
    ⟨(certify ir hb (m := ⟨[3], []⟩) (X := [3]) (Y := [2, 0]) (S := [])
      ![2, 0, 2, 1] (by decide +kernel)),
    (Or.inl (certify ir hb (m := ⟨[], []⟩) (X := [2]) (Y := [0]) (S := [])
      ![2, 0, 1, 0] (by decide +kernel)))⟩⟩⟩⟩⟩)))


def b20 : Block :=
  ⟨![![false, true, true, true], ![true, false, true, true], ![true, true, false, false], ![true, false, false, false]],
   ![![false, false, true, true], ![false, false, true, true], ![true, true, false, false], ![true, true, false, false]]⟩

theorem good20 (ir : Function.Injective r)
    (hat : ¬arrow G r 2 0) (hay : ¬arrow G r 2 1) (hbt : ¬arrow G r 3 0) (hta : ¬arrow G r 0 2) (htb : ¬arrow G r 0 3) (htha : ¬fork G r 0 2) (hthb : ¬fork G r 0 3) (hty : ¬arrow G r 0 1) (hya : ¬arrow G r 1 2) (hyb : ¬arrow G r 1 3) (hyha : ¬fork G r 1 2) (hyhb : ¬fork G r 1 3) (hyt : ¬arrow G r 1 0) : C.Holds G r := by
  have hb : b20.free G r := by
    constructor
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hty) (fun _ => hta) (fun _ => htb))
        (allRoles (fun _ => hyt) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hya) (fun _ => hyb))
        (allRoles (fun _ => hat) (fun _ => hay) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ => hbt) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => htha) (fun _ => hthb))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hyha) (fun _ => hyhb))
        (allRoles (fun _ h => htha (revFork h)) (fun _ h => hyha (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ h => hthb (revFork h)) (fun _ h => hyhb (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
  exact (Or.inr (Or.inr (Or.inl ⟨(certify ir hb (m := ⟨[0], []⟩) (X := [0]) (Y := [1]) (S := [])
      ![1, 2, 2, 2] (by decide +kernel)),
    ⟨(certify ir hb (m := ⟨[], []⟩) (X := [0]) (Y := [3]) (S := [2])
      ![1, 0, 2, 2] (by decide +kernel)),
    ⟨(certify ir hb (m := ⟨[], []⟩) (X := [3]) (Y := [0]) (S := [])
      ![2, 0, 1, 1] (by decide +kernel)),
    (Or.inl (certify ir hb (m := ⟨[], []⟩) (X := [1]) (Y := [2]) (S := [3])
      ![0, 1, 2, 2] (by decide +kernel)))⟩⟩⟩)))


def b21 : Block :=
  ⟨![![false, true, true, false], ![true, false, true, true], ![true, false, false, false], ![true, true, true, false]],
   ![![false, false, true, true], ![false, false, true, true], ![true, true, false, false], ![true, true, false, false]]⟩

theorem good21 (ir : Function.Injective r)
    (hat : ¬arrow G r 2 0) (hba : ¬arrow G r 3 2) (hbt : ¬arrow G r 3 0) (hby : ¬arrow G r 3 1) (hta : ¬arrow G r 0 2) (htha : ¬fork G r 0 2) (hthb : ¬fork G r 0 3) (hty : ¬arrow G r 0 1) (hya : ¬arrow G r 1 2) (hyb : ¬arrow G r 1 3) (hyha : ¬fork G r 1 2) (hyhb : ¬fork G r 1 3) (hyt : ¬arrow G r 1 0) : C.Holds G r := by
  have hb : b21.free G r := by
    constructor
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hty) (fun _ => hta) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ => hyt) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hya) (fun _ => hyb))
        (allRoles (fun _ => hat) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ => hbt) (fun _ => hby) (fun _ => hba) (fun h => False.elim (Bool.noConfusion h)))
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => htha) (fun _ => hthb))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hyha) (fun _ => hyhb))
        (allRoles (fun _ h => htha (revFork h)) (fun _ h => hyha (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ h => hthb (revFork h)) (fun _ h => hyhb (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
  exact (Or.inr (Or.inl ⟨(certify ir hb (m := ⟨[0], []⟩) (X := [0]) (Y := [1]) (S := [])
      ![1, 2, 2, 0] (by decide +kernel)),
    ⟨(certify ir hb (m := ⟨[], []⟩) (X := [1]) (Y := [3]) (S := [2, 0])
      ![1, 1, 2, 2] (by decide +kernel)),
    (Or.inl (certify ir hb (m := ⟨[], []⟩) (X := [2]) (Y := [0]) (S := [])
      ![2, 0, 1, 0] (by decide +kernel)))⟩⟩))


def b22 : Block :=
  ⟨![![false, true, true, true], ![true, false, true, true], ![true, false, false, false], ![true, true, false, false]],
   ![![false, false, true, true], ![false, false, true, true], ![true, true, false, false], ![true, true, false, false]]⟩

theorem good22 (ir : Function.Injective r)
    (hat : ¬arrow G r 2 0) (hbt : ¬arrow G r 3 0) (hby : ¬arrow G r 3 1) (hta : ¬arrow G r 0 2) (htb : ¬arrow G r 0 3) (htha : ¬fork G r 0 2) (hthb : ¬fork G r 0 3) (hty : ¬arrow G r 0 1) (hya : ¬arrow G r 1 2) (hyb : ¬arrow G r 1 3) (hyha : ¬fork G r 1 2) (hyhb : ¬fork G r 1 3) (hyt : ¬arrow G r 1 0) : C.Holds G r := by
  have hb : b22.free G r := by
    constructor
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hty) (fun _ => hta) (fun _ => htb))
        (allRoles (fun _ => hyt) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hya) (fun _ => hyb))
        (allRoles (fun _ => hat) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ => hbt) (fun _ => hby) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => htha) (fun _ => hthb))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hyha) (fun _ => hyhb))
        (allRoles (fun _ h => htha (revFork h)) (fun _ h => hyha (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ h => hthb (revFork h)) (fun _ h => hyhb (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
  exact (Or.inr (Or.inl ⟨(certify ir hb (m := ⟨[0], []⟩) (X := [0]) (Y := [1]) (S := [])
      ![1, 2, 2, 2] (by decide +kernel)),
    ⟨(certify ir hb (m := ⟨[], []⟩) (X := [1]) (Y := [3]) (S := [2, 0])
      ![1, 1, 2, 2] (by decide +kernel)),
    (Or.inl (certify ir hb (m := ⟨[], []⟩) (X := [2]) (Y := [0]) (S := [])
      ![2, 0, 1, 1] (by decide +kernel)))⟩⟩))


def b23 : Block :=
  ⟨![![false, true, true, true], ![true, false, true, true], ![true, true, false, true], ![true, false, false, false]],
   ![![false, false, true, true], ![false, false, true, false], ![true, true, false, true], ![true, false, true, false]]⟩

theorem good23 (ir : Function.Injective r)
    (hab : ¬arrow G r 2 3) (hahb : ¬fork G r 2 3) (hat : ¬arrow G r 2 0) (hay : ¬arrow G r 2 1) (hbt : ¬arrow G r 3 0) (hta : ¬arrow G r 0 2) (htb : ¬arrow G r 0 3) (htha : ¬fork G r 0 2) (hthb : ¬fork G r 0 3) (hty : ¬arrow G r 0 1) (hya : ¬arrow G r 1 2) (hyb : ¬arrow G r 1 3) (hyha : ¬fork G r 1 2) (hyt : ¬arrow G r 1 0) : C.Holds G r := by
  have hb : b23.free G r := by
    constructor
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hty) (fun _ => hta) (fun _ => htb))
        (allRoles (fun _ => hyt) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hya) (fun _ => hyb))
        (allRoles (fun _ => hat) (fun _ => hay) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hab))
        (allRoles (fun _ => hbt) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => htha) (fun _ => hthb))
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hyha) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ h => htha (revFork h)) (fun _ h => hyha (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hahb))
        (allRoles (fun _ h => hthb (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ h => hahb (revFork h)) (fun h => False.elim (Bool.noConfusion h)))
  exact (Or.inr (Or.inr (Or.inl ⟨(certify ir hb (m := ⟨[0], []⟩) (X := [0]) (Y := [1]) (S := [])
      ![1, 2, 0, 2] (by decide +kernel)),
    ⟨(certify ir hb (m := ⟨[], []⟩) (X := [0]) (Y := [3]) (S := [2])
      ![1, 0, 2, 2] (by decide +kernel)),
    ⟨(certify ir hb (m := ⟨[], []⟩) (X := [3]) (Y := [0]) (S := [])
      ![2, 0, 0, 1] (by decide +kernel)),
    (Or.inl (certify ir hb (m := ⟨[], []⟩) (X := [1]) (Y := [2]) (S := [3])
      ![0, 1, 2, 1] (by decide +kernel)))⟩⟩⟩)))


def b24 : Block :=
  ⟨![![false, true, false, true], ![true, false, true, true], ![true, false, false, true], ![true, false, true, false]],
   ![![false, true, true, true], ![true, false, true, false], ![true, true, false, true], ![true, false, true, false]]⟩

theorem good24 (ir : Function.Injective r)
    (hab : ¬arrow G r 2 3) (hahb : ¬fork G r 2 3) (hat : ¬arrow G r 2 0) (hba : ¬arrow G r 3 2) (hbt : ¬arrow G r 3 0) (htb : ¬arrow G r 0 3) (htha : ¬fork G r 0 2) (hthb : ¬fork G r 0 3) (hthy : ¬fork G r 0 1) (hty : ¬arrow G r 0 1) (hya : ¬arrow G r 1 2) (hyb : ¬arrow G r 1 3) (hyha : ¬fork G r 1 2) (hyt : ¬arrow G r 1 0) : C.Holds G r := by
  have hb : b24.free G r := by
    constructor
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hty) (fun h => False.elim (Bool.noConfusion h)) (fun _ => htb))
        (allRoles (fun _ => hyt) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hya) (fun _ => hyb))
        (allRoles (fun _ => hat) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hab))
        (allRoles (fun _ => hbt) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hba) (fun h => False.elim (Bool.noConfusion h)))
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hthy) (fun _ => htha) (fun _ => hthb))
        (allRoles (fun _ h => hthy (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hyha) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ h => htha (revFork h)) (fun _ h => hyha (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hahb))
        (allRoles (fun _ h => hthb (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ h => hahb (revFork h)) (fun h => False.elim (Bool.noConfusion h)))
  exact (Or.inl ⟨(certify ir hb (m := ⟨[], [0]⟩) (X := [1]) (Y := [0]) (S := [])
      ![2, 1, 1, 1] (by decide +kernel)),
    ⟨(certify ir hb (m := ⟨[], []⟩) (X := [1]) (Y := [0]) (S := [2, 3])
      ![2, 1, 2, 1] (by decide +kernel)),
    (Or.inr (Or.inr (certify ir hb (m := ⟨[], []⟩) (X := [2]) (Y := [3]) (S := [0])
      ![1, 0, 1, 2] (by decide +kernel))))⟩⟩)


def b25 : Block :=
  ⟨![![false, true, false, false], ![true, false, true, true], ![true, false, false, true], ![true, false, true, false]],
   ![![false, true, true, true], ![true, false, true, true], ![true, true, false, true], ![true, true, true, false]]⟩

theorem good25 (ir : Function.Injective r)
    (hab : ¬arrow G r 2 3) (hahb : ¬fork G r 2 3) (hat : ¬arrow G r 2 0) (hba : ¬arrow G r 3 2) (hbt : ¬arrow G r 3 0) (htha : ¬fork G r 0 2) (hthb : ¬fork G r 0 3) (hthy : ¬fork G r 0 1) (hty : ¬arrow G r 0 1) (hya : ¬arrow G r 1 2) (hyb : ¬arrow G r 1 3) (hyha : ¬fork G r 1 2) (hyhb : ¬fork G r 1 3) (hyt : ¬arrow G r 1 0) : C.Holds G r := by
  have hb : b25.free G r := by
    constructor
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hty) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)))
        (allRoles (fun _ => hyt) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hya) (fun _ => hyb))
        (allRoles (fun _ => hat) (fun h => False.elim (Bool.noConfusion h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hab))
        (allRoles (fun _ => hbt) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hba) (fun h => False.elim (Bool.noConfusion h)))
    · exact allRoles
        (allRoles (fun h => False.elim (Bool.noConfusion h)) (fun _ => hthy) (fun _ => htha) (fun _ => hthb))
        (allRoles (fun _ h => hthy (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hyha) (fun _ => hyhb))
        (allRoles (fun _ h => htha (revFork h)) (fun _ h => hyha (revFork h)) (fun h => False.elim (Bool.noConfusion h)) (fun _ => hahb))
        (allRoles (fun _ h => hthb (revFork h)) (fun _ h => hyhb (revFork h)) (fun _ h => hahb (revFork h)) (fun h => False.elim (Bool.noConfusion h)))
  exact (Or.inl ⟨(certify ir hb (m := ⟨[], [0]⟩) (X := [1]) (Y := [0]) (S := [])
      ![2, 1, 1, 1] (by decide +kernel)),
    ⟨(certify ir hb (m := ⟨[], []⟩) (X := [1]) (Y := [0]) (S := [2, 3])
      ![2, 1, 2, 2] (by decide +kernel)),
    (Or.inr (Or.inr (certify ir hb (m := ⟨[], []⟩) (X := [2]) (Y := [3]) (S := [0])
      ![1, 0, 1, 2] (by decide +kernel))))⟩⟩)


-- Resolution of the obstruction, acyclicity and separation clauses.
-- For example pta represents an arrow from T to A and ptha a fork
-- between T and A. Z stands for the entire criterion.
theorem combine (pty pta ptb pyt pya pyb pat pay pab pbt pby pba pthy ptha pthb pyha pyhb pahb Z : Prop)
    (c0 : pty → False)
    (c1 : pab → pyb → False)
    (c2 : pab → pyhb → False)
    (c3 : pahb → pya → False)
    (c4 : pahb → pyb → False)
    (c5 : pahb → pyha → False)
    (c6 : pahb → pyhb → False)
    (c7 : pat → pay → False)
    (c8 : pat → pya → False)
    (c9 : pat → pyha → False)
    (c10 : pay → ptha → False)
    (c11 : pay → pyb → False)
    (c12 : pay → pyt → False)
    (c13 : pba → pya → False)
    (c14 : pba → pyha → False)
    (c15 : pbt → pby → False)
    (c16 : pbt → pthy → False)
    (c17 : pbt → pyb → False)
    (c18 : pbt → pyhb → False)
    (c19 : pbt → pyt → False)
    (c20 : pby → pthb → False)
    (c21 : pby → pya → False)
    (c22 : pby → pyt → False)
    (c23 : pta → pthy → False)
    (c24 : pta → pya → False)
    (c25 : pta → pyha → False)
    (c26 : pta → pyt → False)
    (c27 : ptb → pyb → False)
    (c28 : ptb → pyhb → False)
    (c29 : ptha → pya → False)
    (c30 : ptha → pyha → False)
    (c31 : pthb → pthy → False)
    (c32 : pthb → pyb → False)
    (c33 : pthb → pyhb → False)
    (c34 : pthb → pyt → False)
    (c35 : pthy → pya → False)
    (c36 : pthy → pyb → False)
    (c37 : pya → pyb → False)
    (c38 : pya → pyhb → False)
    (c39 : pya → pyt → False)
    (c40 : pyb → pyha → False)
    (c41 : pyb → pyt → False)
    (c42 : pyha → pyt → False)
    (c43 : pyhb → pyt → False)
    (c44 : pab → pat → pby → False)
    (c45 : pab → pay → pbt → False)
    (c46 : pab → pay → pby → False)
    (c47 : pab → pbt → pya → False)
    (c48 : pab → pbt → pyha → False)
    (c49 : pab → pby → ptha → False)
    (c50 : pab → pby → pyha → False)
    (c51 : pahb → pat → pby → False)
    (c52 : pahb → pay → pbt → False)
    (c53 : pahb → pay → pby → False)
    (c54 : pahb → ptha → pthy → False)
    (c55 : pahb → ptha → pyt → False)
    (c56 : pat → pba → pby → False)
    (c57 : pat → pba → pyb → False)
    (c58 : pat → pba → pyhb → False)
    (c59 : pay → pba → pbt → False)
    (c60 : pay → pba → pby → False)
    (c61 : pay → pba → pthb → False)
    (c62 : pay → pba → pyhb → False)
    (c63 : pba → ptb → pthy → False)
    (c64 : pba → ptb → pyt → False)
    (c65 : pba → ptha → pthy → False)
    (c66 : pba → ptha → pyt → False)
    (c67 : pab → pba → False)
    (c87 : ¬pay → ¬pby → ¬pthy → ¬pty → ¬pya → ¬pyb → ¬pyha → ¬pyhb → ¬pyt → Z)
    (c88 : ¬pab → ¬pahb → ¬pat → ¬pay → ¬pbt → ¬ptb → ¬pthb → ¬pthy → ¬pty → ¬pya → ¬pyha → ¬pyt → Z)
    (c89 : ¬pab → ¬pahb → ¬pat → ¬pba → ¬pby → ¬pta → ¬ptha → ¬pthy → ¬pty → ¬pyb → ¬pyhb → ¬pyt → Z)
    (c90 : ¬pab → ¬pahb → ¬pay → ¬pba → ¬pbt → ¬ptb → ¬pthb → ¬pthy → ¬pty → ¬pya → ¬pyha → ¬pyt → Z)
    (c91 : ¬pab → ¬pat → ¬pay → ¬pbt → ¬pthb → ¬pthy → ¬pty → ¬pya → ¬pyb → ¬pyha → ¬pyhb → ¬pyt → Z)
    (c92 : ¬pahb → ¬pat → ¬pba → ¬pbt → ¬pby → ¬pta → ¬ptha → ¬pthy → ¬pty → ¬pyb → ¬pyhb → ¬pyt → Z)
    (c93 : ¬pahb → ¬pay → ¬pba → ¬pbt → ¬pby → ¬pta → ¬pthb → ¬pty → ¬pya → ¬pyb → ¬pyha → ¬pyhb → Z)
    (c94 : ¬pat → ¬pay → ¬pbt → ¬ptha → ¬pthb → ¬pthy → ¬pty → ¬pya → ¬pyb → ¬pyha → ¬pyhb → ¬pyt → Z)
    (c95 : ¬pat → ¬pba → ¬pbt → ¬pby → ¬ptha → ¬pthy → ¬pty → ¬pya → ¬pyb → ¬pyha → ¬pyhb → ¬pyt → Z)
    (c96 : ¬pat → ¬pbt → ¬pby → ¬ptha → ¬pthb → ¬pthy → ¬pty → ¬pya → ¬pyb → ¬pyha → ¬pyhb → ¬pyt → Z)
    (c97 : ¬pay → ¬pba → ¬pbt → ¬pby → ¬pta → ¬ptha → ¬pthb → ¬pty → ¬pya → ¬pyb → ¬pyha → ¬pyhb → Z)
    (c98 : ¬pay → ¬pbt → ¬pby → ¬pta → ¬ptb → ¬ptha → ¬pthb → ¬pty → ¬pya → ¬pyb → ¬pyha → ¬pyhb → Z)
    (c99 : ¬pab → ¬pahb → ¬pat → ¬pba → ¬pbt → ¬pta → ¬ptb → ¬ptha → ¬pthb → ¬pty → ¬pya → ¬pyb → ¬pyt → Z)
    (c100 : ¬pab → ¬pahb → ¬pat → ¬pba → ¬pbt → ¬pta → ¬ptha → ¬pthb → ¬pty → ¬pya → ¬pyb → ¬pyhb → ¬pyt → Z)
    (c101 : ¬pab → ¬pahb → ¬pat → ¬pba → ¬pby → ¬ptha → ¬pthy → ¬pty → ¬pya → ¬pyb → ¬pyha → ¬pyhb → ¬pyt → Z)
    (c102 : ¬pab → ¬pahb → ¬pay → ¬pba → ¬pbt → ¬pta → ¬ptb → ¬pthb → ¬pty → ¬pya → ¬pyb → ¬pyha → ¬pyt → Z)
    (c103 : ¬pab → ¬pahb → ¬pay → ¬pba → ¬pbt → ¬pta → ¬pthb → ¬pty → ¬pya → ¬pyb → ¬pyha → ¬pyhb → ¬pyt → Z)
    (c104 : ¬pab → ¬pahb → ¬pay → ¬pba → ¬pbt → ¬pthb → ¬pthy → ¬pty → ¬pya → ¬pyb → ¬pyha → ¬pyhb → ¬pyt → Z)
    (c105 : ¬pahb → ¬pat → ¬pba → ¬pbt → ¬pby → ¬pta → ¬ptha → ¬pthb → ¬pty → ¬pya → ¬pyb → ¬pyhb → ¬pyt → Z)
    (c106 : ¬pat → ¬pay → ¬pba → ¬pbt → ¬pta → ¬ptha → ¬pthb → ¬pty → ¬pya → ¬pyb → ¬pyha → ¬pyhb → ¬pyt → Z)
    (c107 : ¬pat → ¬pay → ¬pbt → ¬pta → ¬ptb → ¬ptha → ¬pthb → ¬pty → ¬pya → ¬pyb → ¬pyha → ¬pyhb → ¬pyt → Z)
    (c108 : ¬pat → ¬pba → ¬pbt → ¬pby → ¬pta → ¬ptha → ¬pthb → ¬pty → ¬pya → ¬pyb → ¬pyha → ¬pyhb → ¬pyt → Z)
    (c109 : ¬pat → ¬pbt → ¬pby → ¬pta → ¬ptb → ¬ptha → ¬pthb → ¬pty → ¬pya → ¬pyb → ¬pyha → ¬pyhb → ¬pyt → Z)
    (c110 : ¬pab → ¬pahb → ¬pat → ¬pay → ¬pbt → ¬pta → ¬ptb → ¬ptha → ¬pthb → ¬pty → ¬pya → ¬pyb → ¬pyha → ¬pyt → Z)
    (c111 : ¬pab → ¬pahb → ¬pat → ¬pba → ¬pbt → ¬ptb → ¬ptha → ¬pthb → ¬pthy → ¬pty → ¬pya → ¬pyb → ¬pyha → ¬pyt → Z)
    (c112 : ¬pab → ¬pahb → ¬pat → ¬pba → ¬pbt → ¬ptha → ¬pthb → ¬pthy → ¬pty → ¬pya → ¬pyb → ¬pyha → ¬pyhb → ¬pyt → Z)
    : Z := by
  by_contra no
  have c113 (hpay : ¬pay) (hpby : ¬pby) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pty)
      (fun hpty => c0 hpty)
      (fun hpty => no (c87 hpay hpby hpthy hpty hpya hpyb hpyha hpyhb hpyt))
  have c114 (hpab : ¬pab) (hpahb : ¬pahb) (hpat : ¬pat) (hpay : ¬pay) (hpbt : ¬pbt) (hptb : ¬ptb) (hpthb : ¬pthb) (hpthy : ¬pthy) (hpya : ¬pya) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pty)
      (fun hpty => c0 hpty)
      (fun hpty => no (c88 hpab hpahb hpat hpay hpbt hptb hpthb hpthy hpty hpya hpyha hpyt))
  have c115 (hpab : ¬pab) (hpahb : ¬pahb) (hpat : ¬pat) (hpay : ¬pay) (hpbt : ¬pbt) (hpthb : ¬pthb) (hpthy : ¬pthy) (hpya : ¬pya) (hpyha : ¬pyha) (hpyhb : pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := ptb)
      (fun hptb => c28 hptb hpyhb)
      (fun hptb => c114 hpab hpahb hpat hpay hpbt hptb hpthb hpthy hpya hpyha hpyt)
  have c116 (hpab : ¬pab) (hpahb : ¬pahb) (hpat : ¬pat) (hpay : ¬pay) (hpbt : ¬pbt) (hpthy : ¬pthy) (hpya : ¬pya) (hpyha : ¬pyha) (hpyhb : pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pthb)
      (fun hpthb => c33 hpthb hpyhb)
      (fun hpthb => c115 hpab hpahb hpat hpay hpbt hpthb hpthy hpya hpyha hpyhb hpyt)
  have c117 (hpab : ¬pab) (hpahb : ¬pahb) (hpat : ¬pat) (hpay : ¬pay) (hpthy : ¬pthy) (hpya : ¬pya) (hpyha : ¬pyha) (hpyhb : pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pbt)
      (fun hpbt => c18 hpbt hpyhb)
      (fun hpbt => c116 hpab hpahb hpat hpay hpbt hpthy hpya hpyha hpyhb hpyt)
  have c118 (hpab : ¬pab) (hpat : ¬pat) (hpay : ¬pay) (hpthy : ¬pthy) (hpya : ¬pya) (hpyha : ¬pyha) (hpyhb : pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pahb)
      (fun hpahb => c6 hpahb hpyhb)
      (fun hpahb => c117 hpab hpahb hpat hpay hpthy hpya hpyha hpyhb hpyt)
  have c119 (hpat : ¬pat) (hpay : ¬pay) (hpthy : ¬pthy) (hpya : ¬pya) (hpyha : ¬pyha) (hpyhb : pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pab)
      (fun hpab => c2 hpab hpyhb)
      (fun hpab => c118 hpab hpat hpay hpthy hpya hpyha hpyhb hpyt)
  have c120 (hpat : ¬pat) (hpay : ¬pay) (hpby : ¬pby) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pyhb)
      (fun hpyhb => c119 hpat hpay hpthy hpya hpyha hpyhb hpyt)
      (fun hpyhb => c113 hpay hpby hpthy hpya hpyb hpyha hpyhb hpyt)
  have c121 (hpat : ¬pat) (hpay : ¬pay) (hpbt : ¬pbt) (hptha : ¬ptha) (hpthb : ¬pthb) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pty)
      (fun hpty => c0 hpty)
      (fun hpty => no (c94 hpat hpay hpbt hptha hpthb hpthy hpty hpya hpyb hpyha hpyhb hpyt))
  have c122 (hpat : ¬pat) (hpay : ¬pay) (hpbt : ¬pbt) (hpby : pby) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pthb)
      (fun hpthb => c20 hpby hpthb)
      (fun hpthb => c121 hpat hpay hpbt hptha hpthb hpthy hpya hpyb hpyha hpyhb hpyt)
  have c123 (hpat : ¬pat) (hpay : ¬pay) (hpby : pby) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pbt)
      (fun hpbt => c15 hpbt hpby)
      (fun hpbt => c122 hpat hpay hpbt hpby hptha hpthy hpya hpyb hpyha hpyhb hpyt)
  have c124 (hpat : ¬pat) (hpay : ¬pay) (hpby : pby) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pyhb)
      (fun hpyhb => c119 hpat hpay hpthy hpya hpyha hpyhb hpyt)
      (fun hpyhb => c123 hpat hpay hpby hptha hpthy hpya hpyb hpyha hpyhb hpyt)
  have c125 (hpat : ¬pat) (hpay : ¬pay) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pby)
      (fun hpby => c124 hpat hpay hpby hptha hpthy hpya hpyb hpyha hpyt)
      (fun hpby => c120 hpat hpay hpby hpthy hpya hpyb hpyha hpyt)
  have c126 (hpab : ¬pab) (hpahb : ¬pahb) (hpay : ¬pay) (hpba : ¬pba) (hpbt : ¬pbt) (hptb : ¬ptb) (hpthb : ¬pthb) (hpthy : ¬pthy) (hpya : ¬pya) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pty)
      (fun hpty => c0 hpty)
      (fun hpty => no (c90 hpab hpahb hpay hpba hpbt hptb hpthb hpthy hpty hpya hpyha hpyt))
  have c127 (hpab : ¬pab) (hpahb : ¬pahb) (hpay : ¬pay) (hpba : ¬pba) (hpbt : ¬pbt) (hpthb : ¬pthb) (hpthy : ¬pthy) (hpya : ¬pya) (hpyha : ¬pyha) (hpyhb : pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := ptb)
      (fun hptb => c28 hptb hpyhb)
      (fun hptb => c126 hpab hpahb hpay hpba hpbt hptb hpthb hpthy hpya hpyha hpyt)
  have c128 (hpab : ¬pab) (hpahb : ¬pahb) (hpay : ¬pay) (hpba : ¬pba) (hpbt : ¬pbt) (hpthy : ¬pthy) (hpya : ¬pya) (hpyha : ¬pyha) (hpyhb : pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pthb)
      (fun hpthb => c33 hpthb hpyhb)
      (fun hpthb => c127 hpab hpahb hpay hpba hpbt hpthb hpthy hpya hpyha hpyhb hpyt)
  have c129 (hpab : ¬pab) (hpahb : ¬pahb) (hpay : ¬pay) (hpba : ¬pba) (hpthy : ¬pthy) (hpya : ¬pya) (hpyha : ¬pyha) (hpyhb : pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pbt)
      (fun hpbt => c18 hpbt hpyhb)
      (fun hpbt => c128 hpab hpahb hpay hpba hpbt hpthy hpya hpyha hpyhb hpyt)
  have c130 (hpab : ¬pab) (hpay : ¬pay) (hpba : ¬pba) (hpthy : ¬pthy) (hpya : ¬pya) (hpyha : ¬pyha) (hpyhb : pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pahb)
      (fun hpahb => c6 hpahb hpyhb)
      (fun hpahb => c129 hpab hpahb hpay hpba hpthy hpya hpyha hpyhb hpyt)
  have c131 (hpab : ¬pab) (hpat : pat) (hpay : ¬pay) (hpthy : ¬pthy) (hpya : ¬pya) (hpyha : ¬pyha) (hpyhb : pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pba)
      (fun hpba => c58 hpat hpba hpyhb)
      (fun hpba => c130 hpab hpay hpba hpthy hpya hpyha hpyhb hpyt)
  have c132 (hpat : pat) (hpay : ¬pay) (hpthy : ¬pthy) (hpya : ¬pya) (hpyha : ¬pyha) (hpyhb : pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pab)
      (fun hpab => c2 hpab hpyhb)
      (fun hpab => c131 hpab hpat hpay hpthy hpya hpyha hpyhb hpyt)
  have c133 (hpat : pat) (hpay : ¬pay) (hpby : ¬pby) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pyhb)
      (fun hpyhb => c132 hpat hpay hpthy hpya hpyha hpyhb hpyt)
      (fun hpyhb => c113 hpay hpby hpthy hpya hpyb hpyha hpyhb hpyt)
  have c134 (hpab : ¬pab) (hpahb : ¬pahb) (hpay : ¬pay) (hpba : ¬pba) (hpbt : ¬pbt) (hpthb : ¬pthb) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pty)
      (fun hpty => c0 hpty)
      (fun hpty => no (c104 hpab hpahb hpay hpba hpbt hpthb hpthy hpty hpya hpyb hpyha hpyhb hpyt))
  have c135 (hpab : ¬pab) (hpahb : ¬pahb) (hpay : ¬pay) (hpba : ¬pba) (hpbt : ¬pbt) (hpby : pby) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pthb)
      (fun hpthb => c20 hpby hpthb)
      (fun hpthb => c134 hpab hpahb hpay hpba hpbt hpthb hpthy hpya hpyb hpyha hpyhb hpyt)
  have c136 (hpab : ¬pab) (hpahb : ¬pahb) (hpay : ¬pay) (hpba : ¬pba) (hpby : pby) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pbt)
      (fun hpbt => c15 hpbt hpby)
      (fun hpbt => c135 hpab hpahb hpay hpba hpbt hpby hpthy hpya hpyb hpyha hpyhb hpyt)
  have c137 (hpab : ¬pab) (hpat : pat) (hpay : ¬pay) (hpba : ¬pba) (hpby : pby) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pahb)
      (fun hpahb => c51 hpahb hpat hpby)
      (fun hpahb => c136 hpab hpahb hpay hpba hpby hpthy hpya hpyb hpyha hpyhb hpyt)
  have c138 (hpab : ¬pab) (hpat : pat) (hpay : ¬pay) (hpby : pby) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pba)
      (fun hpba => c56 hpat hpba hpby)
      (fun hpba => c137 hpab hpat hpay hpba hpby hpthy hpya hpyb hpyha hpyhb hpyt)
  have c139 (hpat : pat) (hpay : ¬pay) (hpby : pby) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pab)
      (fun hpab => c44 hpab hpat hpby)
      (fun hpab => c138 hpab hpat hpay hpby hpthy hpya hpyb hpyha hpyhb hpyt)
  have c140 (hpat : pat) (hpay : ¬pay) (hpby : pby) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pyhb)
      (fun hpyhb => c132 hpat hpay hpthy hpya hpyha hpyhb hpyt)
      (fun hpyhb => c139 hpat hpay hpby hpthy hpya hpyb hpyha hpyhb hpyt)
  have c141 (hpat : pat) (hpay : ¬pay) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pby)
      (fun hpby => c140 hpat hpay hpby hpthy hpya hpyb hpyha hpyt)
      (fun hpby => c133 hpat hpay hpby hpthy hpya hpyb hpyha hpyt)
  have c142 (hpay : ¬pay) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pat)
      (fun hpat => c141 hpat hpay hpthy hpya hpyb hpyha hpyt)
      (fun hpat => c125 hpat hpay hptha hpthy hpya hpyb hpyha hpyt)
  have c143 (hpab : ¬pab) (hpat : ¬pat) (hpay : ¬pay) (hpbt : ¬pbt) (hpthb : ¬pthb) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pty)
      (fun hpty => c0 hpty)
      (fun hpty => no (c91 hpab hpat hpay hpbt hpthb hpthy hpty hpya hpyb hpyha hpyhb hpyt))
  have c144 (hpab : ¬pab) (hpat : ¬pat) (hpay : ¬pay) (hpbt : ¬pbt) (hpby : pby) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pthb)
      (fun hpthb => c20 hpby hpthb)
      (fun hpthb => c143 hpab hpat hpay hpbt hpthb hpthy hpya hpyb hpyha hpyhb hpyt)
  have c145 (hpab : ¬pab) (hpat : ¬pat) (hpay : ¬pay) (hpby : pby) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pbt)
      (fun hpbt => c15 hpbt hpby)
      (fun hpbt => c144 hpab hpat hpay hpbt hpby hpthy hpya hpyb hpyha hpyhb hpyt)
  have c146 (hpat : ¬pat) (hpay : ¬pay) (hpby : pby) (hptha : ptha) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pab)
      (fun hpab => c49 hpab hpby hptha)
      (fun hpab => c145 hpab hpat hpay hpby hpthy hpya hpyb hpyha hpyhb hpyt)
  have c147 (hpat : ¬pat) (hpay : ¬pay) (hpby : pby) (hptha : ptha) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pyhb)
      (fun hpyhb => c119 hpat hpay hpthy hpya hpyha hpyhb hpyt)
      (fun hpyhb => c146 hpat hpay hpby hptha hpthy hpya hpyb hpyha hpyhb hpyt)
  have c148 (hpat : ¬pat) (hpay : ¬pay) (hptha : ptha) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pby)
      (fun hpby => c147 hpat hpay hpby hptha hpthy hpya hpyb hpyha hpyt)
      (fun hpby => c120 hpat hpay hpby hpthy hpya hpyb hpyha hpyt)
  have c149 (hpay : ¬pay) (hptha : ptha) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pat)
      (fun hpat => c141 hpat hpay hpthy hpya hpyb hpyha hpyt)
      (fun hpat => c148 hpat hpay hptha hpthy hpya hpyb hpyha hpyt)
  have c150 (hpay : ¬pay) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := ptha)
      (fun hptha => c149 hpay hptha hpthy hpya hpyb hpyha hpyt)
      (fun hptha => c142 hpay hptha hpthy hpya hpyb hpyha hpyt)
  have c151 (hpab : ¬pab) (hpahb : ¬pahb) (hpat : ¬pat) (hpay : ¬pay) (hpbt : ¬pbt) (hpthb : ¬pthb) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := ptb)
      (fun hptb => c27 hptb hpyb)
      (fun hptb => c114 hpab hpahb hpat hpay hpbt hptb hpthb hpthy hpya hpyha hpyt)
  have c152 (hpab : ¬pab) (hpahb : ¬pahb) (hpat : ¬pat) (hpay : ¬pay) (hpbt : ¬pbt) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pthb)
      (fun hpthb => c32 hpthb hpyb)
      (fun hpthb => c151 hpab hpahb hpat hpay hpbt hpthb hpthy hpya hpyb hpyha hpyt)
  have c153 (hpab : ¬pab) (hpahb : ¬pahb) (hpat : ¬pat) (hpay : ¬pay) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pbt)
      (fun hpbt => c17 hpbt hpyb)
      (fun hpbt => c152 hpab hpahb hpat hpay hpbt hpthy hpya hpyb hpyha hpyt)
  have c154 (hpab : ¬pab) (hpat : ¬pat) (hpay : ¬pay) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pahb)
      (fun hpahb => c4 hpahb hpyb)
      (fun hpahb => c153 hpab hpahb hpat hpay hpthy hpya hpyb hpyha hpyt)
  have c155 (hpat : ¬pat) (hpay : ¬pay) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pab)
      (fun hpab => c1 hpab hpyb)
      (fun hpab => c154 hpab hpat hpay hpthy hpya hpyb hpyha hpyt)
  have c156 (hpab : ¬pab) (hpahb : ¬pahb) (hpay : ¬pay) (hpba : ¬pba) (hpbt : ¬pbt) (hpthb : ¬pthb) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := ptb)
      (fun hptb => c27 hptb hpyb)
      (fun hptb => c126 hpab hpahb hpay hpba hpbt hptb hpthb hpthy hpya hpyha hpyt)
  have c157 (hpab : ¬pab) (hpahb : ¬pahb) (hpay : ¬pay) (hpba : ¬pba) (hpbt : ¬pbt) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pthb)
      (fun hpthb => c32 hpthb hpyb)
      (fun hpthb => c156 hpab hpahb hpay hpba hpbt hpthb hpthy hpya hpyb hpyha hpyt)
  have c158 (hpab : ¬pab) (hpahb : ¬pahb) (hpay : ¬pay) (hpba : ¬pba) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pbt)
      (fun hpbt => c17 hpbt hpyb)
      (fun hpbt => c157 hpab hpahb hpay hpba hpbt hpthy hpya hpyb hpyha hpyt)
  have c159 (hpab : ¬pab) (hpay : ¬pay) (hpba : ¬pba) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pahb)
      (fun hpahb => c4 hpahb hpyb)
      (fun hpahb => c158 hpab hpahb hpay hpba hpthy hpya hpyb hpyha hpyt)
  have c160 (hpab : ¬pab) (hpat : pat) (hpay : ¬pay) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pba)
      (fun hpba => c57 hpat hpba hpyb)
      (fun hpba => c159 hpab hpay hpba hpthy hpya hpyb hpyha hpyt)
  have c161 (hpat : pat) (hpay : ¬pay) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pab)
      (fun hpab => c1 hpab hpyb)
      (fun hpab => c160 hpab hpat hpay hpthy hpya hpyb hpyha hpyt)
  have c162 (hpay : ¬pay) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pat)
      (fun hpat => c161 hpat hpay hpthy hpya hpyb hpyha hpyt)
      (fun hpat => c155 hpat hpay hpthy hpya hpyb hpyha hpyt)
  have c163 (hpay : ¬pay) (hpthy : ¬pthy) (hpya : ¬pya) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pyb)
      (fun hpyb => c162 hpay hpthy hpya hpyb hpyha hpyt)
      (fun hpyb => c150 hpay hpthy hpya hpyb hpyha hpyt)
  have c164 (hpab : ¬pab) (hpahb : ¬pahb) (hpat : ¬pat) (hpba : ¬pba) (hpby : ¬pby) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pty)
      (fun hpty => c0 hpty)
      (fun hpty => no (c101 hpab hpahb hpat hpba hpby hptha hpthy hpty hpya hpyb hpyha hpyhb hpyt))
  have c165 (hpat : ¬pat) (hpba : ¬pba) (hpbt : ¬pbt) (hpby : ¬pby) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pty)
      (fun hpty => c0 hpty)
      (fun hpty => no (c95 hpat hpba hpbt hpby hptha hpthy hpty hpya hpyb hpyha hpyhb hpyt))
  have c166 (hpahb : pahb) (hpat : ¬pat) (hpay : pay) (hpba : ¬pba) (hpby : ¬pby) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pbt)
      (fun hpbt => c52 hpahb hpay hpbt)
      (fun hpbt => c165 hpat hpba hpbt hpby hptha hpthy hpya hpyb hpyha hpyhb hpyt)
  have c167 (hpab : ¬pab) (hpat : ¬pat) (hpay : pay) (hpba : ¬pba) (hpby : ¬pby) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pahb)
      (fun hpahb => c166 hpahb hpat hpay hpba hpby hptha hpthy hpya hpyb hpyha hpyhb hpyt)
      (fun hpahb => c164 hpab hpahb hpat hpba hpby hptha hpthy hpya hpyb hpyha hpyhb hpyt)
  have c168 (hpat : ¬pat) (hpbt : ¬pbt) (hpby : ¬pby) (hptha : ¬ptha) (hpthb : ¬pthb) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pty)
      (fun hpty => c0 hpty)
      (fun hpty => no (c96 hpat hpbt hpby hptha hpthb hpthy hpty hpya hpyb hpyha hpyhb hpyt))
  have c169 (hpat : ¬pat) (hpay : pay) (hpba : pba) (hpbt : ¬pbt) (hpby : ¬pby) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pthb)
      (fun hpthb => c61 hpay hpba hpthb)
      (fun hpthb => c168 hpat hpbt hpby hptha hpthb hpthy hpya hpyb hpyha hpyhb hpyt)
  have c170 (hpat : ¬pat) (hpay : pay) (hpba : pba) (hpby : ¬pby) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pbt)
      (fun hpbt => c59 hpay hpba hpbt)
      (fun hpbt => c169 hpat hpay hpba hpbt hpby hptha hpthy hpya hpyb hpyha hpyhb hpyt)
  have c171 (hpab : ¬pab) (hpat : ¬pat) (hpay : pay) (hpby : ¬pby) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pba)
      (fun hpba => c170 hpat hpay hpba hpby hptha hpthy hpya hpyb hpyha hpyhb hpyt)
      (fun hpba => c167 hpab hpat hpay hpba hpby hptha hpthy hpya hpyb hpyha hpyhb hpyt)
  have c172 (hpab : pab) (hpat : ¬pat) (hpay : pay) (hpba : ¬pba) (hpby : ¬pby) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pbt)
      (fun hpbt => c45 hpab hpay hpbt)
      (fun hpbt => c165 hpat hpba hpbt hpby hptha hpthy hpya hpyb hpyha hpyhb hpyt)
  have c173 (hpab : pab) (hpat : ¬pat) (hpay : pay) (hpby : ¬pby) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pba)
      (fun hpba => c67 hpab hpba)
      (fun hpba => c172 hpab hpat hpay hpba hpby hptha hpthy hpya hpyb hpyha hpyhb hpyt)
  have c174 (hpat : ¬pat) (hpay : pay) (hpby : ¬pby) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pab)
      (fun hpab => c173 hpab hpat hpay hpby hptha hpthy hpya hpyb hpyha hpyhb hpyt)
      (fun hpab => c171 hpab hpat hpay hpby hptha hpthy hpya hpyb hpyha hpyhb hpyt)
  have c175 (hpab : ¬pab) (hpahb : ¬pahb) (hpat : ¬pat) (hpba : ¬pba) (hpbt : ¬pbt) (hptb : ¬ptb) (hptha : ¬ptha) (hpthb : ¬pthb) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pty)
      (fun hpty => c0 hpty)
      (fun hpty => no (c111 hpab hpahb hpat hpba hpbt hptb hptha hpthb hpthy hpty hpya hpyb hpyha hpyt))
  have c176 (hpab : ¬pab) (hpahb : ¬pahb) (hpat : ¬pat) (hpba : ¬pba) (hpbt : ¬pbt) (hptha : ¬ptha) (hpthb : ¬pthb) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := ptb)
      (fun hptb => c28 hptb hpyhb)
      (fun hptb => c175 hpab hpahb hpat hpba hpbt hptb hptha hpthb hpthy hpya hpyb hpyha hpyt)
  have c177 (hpab : ¬pab) (hpahb : ¬pahb) (hpat : ¬pat) (hpba : ¬pba) (hpbt : ¬pbt) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pthb)
      (fun hpthb => c33 hpthb hpyhb)
      (fun hpthb => c176 hpab hpahb hpat hpba hpbt hptha hpthb hpthy hpya hpyb hpyha hpyhb hpyt)
  have c178 (hpab : ¬pab) (hpahb : ¬pahb) (hpat : ¬pat) (hpba : ¬pba) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pbt)
      (fun hpbt => c18 hpbt hpyhb)
      (fun hpbt => c177 hpab hpahb hpat hpba hpbt hptha hpthy hpya hpyb hpyha hpyhb hpyt)
  have c179 (hpab : ¬pab) (hpat : ¬pat) (hpba : ¬pba) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pahb)
      (fun hpahb => c6 hpahb hpyhb)
      (fun hpahb => c178 hpab hpahb hpat hpba hptha hpthy hpya hpyb hpyha hpyhb hpyt)
  have c180 (hpab : ¬pab) (hpat : ¬pat) (hpay : pay) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pba)
      (fun hpba => c62 hpay hpba hpyhb)
      (fun hpba => c179 hpab hpat hpba hptha hpthy hpya hpyb hpyha hpyhb hpyt)
  have c181 (hpat : ¬pat) (hpay : pay) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pab)
      (fun hpab => c2 hpab hpyhb)
      (fun hpab => c180 hpab hpat hpay hptha hpthy hpya hpyb hpyha hpyhb hpyt)
  have c182 (hpat : ¬pat) (hpay : pay) (hpby : ¬pby) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pyhb)
      (fun hpyhb => c181 hpat hpay hptha hpthy hpya hpyb hpyha hpyhb hpyt)
      (fun hpyhb => c174 hpat hpay hpby hptha hpthy hpya hpyb hpyha hpyhb hpyt)
  have c183 (hpab : ¬pab) (hpahb : ¬pahb) (hpat : ¬pat) (hpba : ¬pba) (hpbt : ¬pbt) (hptha : ¬ptha) (hpthb : ¬pthb) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pty)
      (fun hpty => c0 hpty)
      (fun hpty => no (c112 hpab hpahb hpat hpba hpbt hptha hpthb hpthy hpty hpya hpyb hpyha hpyhb hpyt))
  have c184 (hpab : ¬pab) (hpahb : ¬pahb) (hpat : ¬pat) (hpba : ¬pba) (hpbt : ¬pbt) (hpby : pby) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pthb)
      (fun hpthb => c20 hpby hpthb)
      (fun hpthb => c183 hpab hpahb hpat hpba hpbt hptha hpthb hpthy hpya hpyb hpyha hpyhb hpyt)
  have c185 (hpab : ¬pab) (hpahb : ¬pahb) (hpat : ¬pat) (hpba : ¬pba) (hpby : pby) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pbt)
      (fun hpbt => c15 hpbt hpby)
      (fun hpbt => c184 hpab hpahb hpat hpba hpbt hpby hptha hpthy hpya hpyb hpyha hpyhb hpyt)
  have c186 (hpab : ¬pab) (hpat : ¬pat) (hpay : pay) (hpba : ¬pba) (hpby : pby) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pahb)
      (fun hpahb => c53 hpahb hpay hpby)
      (fun hpahb => c185 hpab hpahb hpat hpba hpby hptha hpthy hpya hpyb hpyha hpyhb hpyt)
  have c187 (hpab : ¬pab) (hpat : ¬pat) (hpay : pay) (hpby : pby) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pba)
      (fun hpba => c60 hpay hpba hpby)
      (fun hpba => c186 hpab hpat hpay hpba hpby hptha hpthy hpya hpyb hpyha hpyhb hpyt)
  have c188 (hpat : ¬pat) (hpay : pay) (hpby : pby) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pab)
      (fun hpab => c46 hpab hpay hpby)
      (fun hpab => c187 hpab hpat hpay hpby hptha hpthy hpya hpyb hpyha hpyhb hpyt)
  have c189 (hpat : ¬pat) (hpay : pay) (hpby : pby) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pyhb)
      (fun hpyhb => c181 hpat hpay hptha hpthy hpya hpyb hpyha hpyhb hpyt)
      (fun hpyhb => c188 hpat hpay hpby hptha hpthy hpya hpyb hpyha hpyhb hpyt)
  have c190 (hpat : ¬pat) (hpay : pay) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pby)
      (fun hpby => c189 hpat hpay hpby hptha hpthy hpya hpyb hpyha hpyt)
      (fun hpby => c182 hpat hpay hpby hptha hpthy hpya hpyb hpyha hpyt)
  have c191 (hpay : pay) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pat)
      (fun hpat => c7 hpat hpay)
      (fun hpat => c190 hpat hpay hptha hpthy hpya hpyb hpyha hpyt)
  have c192 (hpay : pay) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := ptha)
      (fun hptha => c10 hpay hptha)
      (fun hptha => c191 hpay hptha hpthy hpya hpyb hpyha hpyt)
  have c193 (hpay : pay) (hpthy : ¬pthy) (hpya : ¬pya) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pyb)
      (fun hpyb => c11 hpay hpyb)
      (fun hpyb => c192 hpay hpthy hpya hpyb hpyha hpyt)
  have c194 (hpthy : ¬pthy) (hpya : ¬pya) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pay)
      (fun hpay => c193 hpay hpthy hpya hpyha hpyt)
      (fun hpay => c163 hpay hpthy hpya hpyha hpyt)
  have c195 (hpat : ¬pat) (hpay : ¬pay) (hpba : ¬pba) (hpbt : ¬pbt) (hpta : ¬pta) (hptha : ¬ptha) (hpthb : ¬pthb) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pty)
      (fun hpty => c0 hpty)
      (fun hpty => no (c106 hpat hpay hpba hpbt hpta hptha hpthb hpty hpya hpyb hpyha hpyhb hpyt))
  have c196 (hpat : ¬pat) (hpay : ¬pay) (hpba : ¬pba) (hpbt : ¬pbt) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pthb)
      (fun hpthb => c31 hpthb hpthy)
      (fun hpthb => c195 hpat hpay hpba hpbt hpta hptha hpthb hpya hpyb hpyha hpyhb hpyt)
  have c197 (hpat : ¬pat) (hpay : ¬pay) (hpba : ¬pba) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pbt)
      (fun hpbt => c16 hpbt hpthy)
      (fun hpbt => c196 hpat hpay hpba hpbt hpta hptha hpthy hpya hpyb hpyha hpyhb hpyt)
  have c198 (hpat : ¬pat) (hpay : ¬pay) (hpbt : ¬pbt) (hpta : ¬pta) (hptb : ¬ptb) (hptha : ¬ptha) (hpthb : ¬pthb) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pty)
      (fun hpty => c0 hpty)
      (fun hpty => no (c107 hpat hpay hpbt hpta hptb hptha hpthb hpty hpya hpyb hpyha hpyhb hpyt))
  have c199 (hpat : ¬pat) (hpay : ¬pay) (hpba : pba) (hpbt : ¬pbt) (hpta : ¬pta) (hptha : ¬ptha) (hpthb : ¬pthb) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := ptb)
      (fun hptb => c63 hpba hptb hpthy)
      (fun hptb => c198 hpat hpay hpbt hpta hptb hptha hpthb hpya hpyb hpyha hpyhb hpyt)
  have c200 (hpat : ¬pat) (hpay : ¬pay) (hpba : pba) (hpbt : ¬pbt) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pthb)
      (fun hpthb => c31 hpthb hpthy)
      (fun hpthb => c199 hpat hpay hpba hpbt hpta hptha hpthb hpthy hpya hpyb hpyha hpyhb hpyt)
  have c201 (hpat : ¬pat) (hpay : ¬pay) (hpba : pba) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pbt)
      (fun hpbt => c16 hpbt hpthy)
      (fun hpbt => c200 hpat hpay hpba hpbt hpta hptha hpthy hpya hpyb hpyha hpyhb hpyt)
  have c202 (hpat : ¬pat) (hpay : ¬pay) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pba)
      (fun hpba => c201 hpat hpay hpba hpta hptha hpthy hpya hpyb hpyha hpyhb hpyt)
      (fun hpba => c197 hpat hpay hpba hpta hptha hpthy hpya hpyb hpyha hpyhb hpyt)
  have c203 (hpab : ¬pab) (hpahb : ¬pahb) (hpat : ¬pat) (hpay : ¬pay) (hpbt : ¬pbt) (hpta : ¬pta) (hptb : ¬ptb) (hptha : ¬ptha) (hpthb : ¬pthb) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pty)
      (fun hpty => c0 hpty)
      (fun hpty => no (c110 hpab hpahb hpat hpay hpbt hpta hptb hptha hpthb hpty hpya hpyb hpyha hpyt))
  have c204 (hpab : ¬pab) (hpahb : ¬pahb) (hpat : ¬pat) (hpay : ¬pay) (hpbt : ¬pbt) (hpta : ¬pta) (hptha : ¬ptha) (hpthb : ¬pthb) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := ptb)
      (fun hptb => c28 hptb hpyhb)
      (fun hptb => c203 hpab hpahb hpat hpay hpbt hpta hptb hptha hpthb hpya hpyb hpyha hpyt)
  have c205 (hpab : ¬pab) (hpahb : ¬pahb) (hpat : ¬pat) (hpay : ¬pay) (hpbt : ¬pbt) (hpta : ¬pta) (hptha : ¬ptha) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pthb)
      (fun hpthb => c33 hpthb hpyhb)
      (fun hpthb => c204 hpab hpahb hpat hpay hpbt hpta hptha hpthb hpya hpyb hpyha hpyhb hpyt)
  have c206 (hpab : ¬pab) (hpahb : ¬pahb) (hpat : ¬pat) (hpay : ¬pay) (hpta : ¬pta) (hptha : ¬ptha) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pbt)
      (fun hpbt => c18 hpbt hpyhb)
      (fun hpbt => c205 hpab hpahb hpat hpay hpbt hpta hptha hpya hpyb hpyha hpyhb hpyt)
  have c207 (hpab : ¬pab) (hpat : ¬pat) (hpay : ¬pay) (hpta : ¬pta) (hptha : ¬ptha) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pahb)
      (fun hpahb => c6 hpahb hpyhb)
      (fun hpahb => c206 hpab hpahb hpat hpay hpta hptha hpya hpyb hpyha hpyhb hpyt)
  have c208 (hpat : ¬pat) (hpay : ¬pay) (hpta : ¬pta) (hptha : ¬ptha) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pab)
      (fun hpab => c2 hpab hpyhb)
      (fun hpab => c207 hpab hpat hpay hpta hptha hpya hpyb hpyha hpyhb hpyt)
  have c209 (hpat : ¬pat) (hpay : ¬pay) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pyhb)
      (fun hpyhb => c208 hpat hpay hpta hptha hpya hpyb hpyha hpyhb hpyt)
      (fun hpyhb => c202 hpat hpay hpta hptha hpthy hpya hpyb hpyha hpyhb hpyt)
  have c210 (hpay : ¬pay) (hpba : ¬pba) (hpbt : ¬pbt) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpthb : ¬pthb) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) : False :=
    Classical.byCases (p := pty)
      (fun hpty => c0 hpty)
      (fun hpty => no (c97 hpay hpba hpbt hpby hpta hptha hpthb hpty hpya hpyb hpyha hpyhb))
  have c211 (hpay : ¬pay) (hpba : ¬pba) (hpbt : ¬pbt) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) : False :=
    Classical.byCases (p := pthb)
      (fun hpthb => c31 hpthb hpthy)
      (fun hpthb => c210 hpay hpba hpbt hpby hpta hptha hpthb hpya hpyb hpyha hpyhb)
  have c212 (hpay : ¬pay) (hpba : ¬pba) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) : False :=
    Classical.byCases (p := pbt)
      (fun hpbt => c16 hpbt hpthy)
      (fun hpbt => c211 hpay hpba hpbt hpby hpta hptha hpthy hpya hpyb hpyha hpyhb)
  have c213 (hpay : ¬pay) (hpbt : ¬pbt) (hpby : ¬pby) (hpta : ¬pta) (hptb : ¬ptb) (hptha : ¬ptha) (hpthb : ¬pthb) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) : False :=
    Classical.byCases (p := pty)
      (fun hpty => c0 hpty)
      (fun hpty => no (c98 hpay hpbt hpby hpta hptb hptha hpthb hpty hpya hpyb hpyha hpyhb))
  have c214 (hpay : ¬pay) (hpba : pba) (hpbt : ¬pbt) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpthb : ¬pthb) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) : False :=
    Classical.byCases (p := ptb)
      (fun hptb => c63 hpba hptb hpthy)
      (fun hptb => c213 hpay hpbt hpby hpta hptb hptha hpthb hpya hpyb hpyha hpyhb)
  have c215 (hpay : ¬pay) (hpba : pba) (hpbt : ¬pbt) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) : False :=
    Classical.byCases (p := pthb)
      (fun hpthb => c31 hpthb hpthy)
      (fun hpthb => c214 hpay hpba hpbt hpby hpta hptha hpthb hpthy hpya hpyb hpyha hpyhb)
  have c216 (hpay : ¬pay) (hpba : pba) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) : False :=
    Classical.byCases (p := pbt)
      (fun hpbt => c16 hpbt hpthy)
      (fun hpbt => c215 hpay hpba hpbt hpby hpta hptha hpthy hpya hpyb hpyha hpyhb)
  have c217 (hpay : ¬pay) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) : False :=
    Classical.byCases (p := pba)
      (fun hpba => c216 hpay hpba hpby hpta hptha hpthy hpya hpyb hpyha hpyhb)
      (fun hpba => c212 hpay hpba hpby hpta hptha hpthy hpya hpyb hpyha hpyhb)
  have c218 (hpab : ¬pab) (hpahb : ¬pahb) (hpay : ¬pay) (hpba : ¬pba) (hpbt : ¬pbt) (hpta : ¬pta) (hptb : ¬ptb) (hpthb : ¬pthb) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pty)
      (fun hpty => c0 hpty)
      (fun hpty => no (c102 hpab hpahb hpay hpba hpbt hpta hptb hpthb hpty hpya hpyb hpyha hpyt))
  have c219 (hpab : ¬pab) (hpahb : ¬pahb) (hpay : ¬pay) (hpba : ¬pba) (hpbt : ¬pbt) (hpta : ¬pta) (hpthb : ¬pthb) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := ptb)
      (fun hptb => c28 hptb hpyhb)
      (fun hptb => c218 hpab hpahb hpay hpba hpbt hpta hptb hpthb hpya hpyb hpyha hpyt)
  have c220 (hpab : ¬pab) (hpahb : ¬pahb) (hpay : ¬pay) (hpba : ¬pba) (hpbt : ¬pbt) (hpta : ¬pta) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pthb)
      (fun hpthb => c33 hpthb hpyhb)
      (fun hpthb => c219 hpab hpahb hpay hpba hpbt hpta hpthb hpya hpyb hpyha hpyhb hpyt)
  have c221 (hpab : ¬pab) (hpahb : ¬pahb) (hpay : ¬pay) (hpba : ¬pba) (hpta : ¬pta) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pbt)
      (fun hpbt => c18 hpbt hpyhb)
      (fun hpbt => c220 hpab hpahb hpay hpba hpbt hpta hpya hpyb hpyha hpyhb hpyt)
  have c222 (hpab : ¬pab) (hpay : ¬pay) (hpba : ¬pba) (hpta : ¬pta) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pahb)
      (fun hpahb => c6 hpahb hpyhb)
      (fun hpahb => c221 hpab hpahb hpay hpba hpta hpya hpyb hpyha hpyhb hpyt)
  have c223 (hpab : ¬pab) (hpat : pat) (hpay : ¬pay) (hpta : ¬pta) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pba)
      (fun hpba => c58 hpat hpba hpyhb)
      (fun hpba => c222 hpab hpay hpba hpta hpya hpyb hpyha hpyhb hpyt)
  have c224 (hpat : pat) (hpay : ¬pay) (hpta : ¬pta) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pab)
      (fun hpab => c2 hpab hpyhb)
      (fun hpab => c223 hpab hpat hpay hpta hpya hpyb hpyha hpyhb hpyt)
  have c225 (hpat : pat) (hpay : ¬pay) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pyhb)
      (fun hpyhb => c224 hpat hpay hpta hpya hpyb hpyha hpyhb hpyt)
      (fun hpyhb => c217 hpay hpby hpta hptha hpthy hpya hpyb hpyha hpyhb)
  have c226 (hpab : ¬pab) (hpahb : ¬pahb) (hpay : ¬pay) (hpba : ¬pba) (hpbt : ¬pbt) (hpta : ¬pta) (hpthb : ¬pthb) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pty)
      (fun hpty => c0 hpty)
      (fun hpty => no (c103 hpab hpahb hpay hpba hpbt hpta hpthb hpty hpya hpyb hpyha hpyhb hpyt))
  have c227 (hpab : ¬pab) (hpahb : ¬pahb) (hpay : ¬pay) (hpba : ¬pba) (hpbt : ¬pbt) (hpby : pby) (hpta : ¬pta) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pthb)
      (fun hpthb => c20 hpby hpthb)
      (fun hpthb => c226 hpab hpahb hpay hpba hpbt hpta hpthb hpya hpyb hpyha hpyhb hpyt)
  have c228 (hpab : ¬pab) (hpahb : ¬pahb) (hpay : ¬pay) (hpba : ¬pba) (hpby : pby) (hpta : ¬pta) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pbt)
      (fun hpbt => c15 hpbt hpby)
      (fun hpbt => c227 hpab hpahb hpay hpba hpbt hpby hpta hpya hpyb hpyha hpyhb hpyt)
  have c229 (hpab : ¬pab) (hpat : pat) (hpay : ¬pay) (hpba : ¬pba) (hpby : pby) (hpta : ¬pta) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pahb)
      (fun hpahb => c51 hpahb hpat hpby)
      (fun hpahb => c228 hpab hpahb hpay hpba hpby hpta hpya hpyb hpyha hpyhb hpyt)
  have c230 (hpab : ¬pab) (hpat : pat) (hpay : ¬pay) (hpby : pby) (hpta : ¬pta) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pba)
      (fun hpba => c56 hpat hpba hpby)
      (fun hpba => c229 hpab hpat hpay hpba hpby hpta hpya hpyb hpyha hpyhb hpyt)
  have c231 (hpat : pat) (hpay : ¬pay) (hpby : pby) (hpta : ¬pta) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pab)
      (fun hpab => c44 hpab hpat hpby)
      (fun hpab => c230 hpab hpat hpay hpby hpta hpya hpyb hpyha hpyhb hpyt)
  have c232 (hpat : pat) (hpay : ¬pay) (hpby : pby) (hpta : ¬pta) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pyhb)
      (fun hpyhb => c224 hpat hpay hpta hpya hpyb hpyha hpyhb hpyt)
      (fun hpyhb => c231 hpat hpay hpby hpta hpya hpyb hpyha hpyhb hpyt)
  have c233 (hpat : pat) (hpay : ¬pay) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pby)
      (fun hpby => c232 hpat hpay hpby hpta hpya hpyb hpyha hpyt)
      (fun hpby => c225 hpat hpay hpby hpta hptha hpthy hpya hpyb hpyha hpyt)
  have c234 (hpay : ¬pay) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pat)
      (fun hpat => c233 hpat hpay hpta hptha hpthy hpya hpyb hpyha hpyt)
      (fun hpat => c209 hpat hpay hpta hptha hpthy hpya hpyb hpyha hpyt)
  have c235 (hpahb : ¬pahb) (hpay : ¬pay) (hpba : ¬pba) (hpbt : ¬pbt) (hpby : ¬pby) (hpta : ¬pta) (hpthb : ¬pthb) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) : False :=
    Classical.byCases (p := pty)
      (fun hpty => c0 hpty)
      (fun hpty => no (c93 hpahb hpay hpba hpbt hpby hpta hpthb hpty hpya hpyb hpyha hpyhb))
  have c236 (hpahb : ¬pahb) (hpay : ¬pay) (hpba : ¬pba) (hpbt : ¬pbt) (hpby : ¬pby) (hpta : ¬pta) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) : False :=
    Classical.byCases (p := pthb)
      (fun hpthb => c31 hpthb hpthy)
      (fun hpthb => c235 hpahb hpay hpba hpbt hpby hpta hpthb hpya hpyb hpyha hpyhb)
  have c237 (hpahb : ¬pahb) (hpay : ¬pay) (hpba : ¬pba) (hpby : ¬pby) (hpta : ¬pta) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) : False :=
    Classical.byCases (p := pbt)
      (fun hpbt => c16 hpbt hpthy)
      (fun hpbt => c236 hpahb hpay hpba hpbt hpby hpta hpthy hpya hpyb hpyha hpyhb)
  have c238 (hpay : ¬pay) (hpba : ¬pba) (hpby : ¬pby) (hpta : ¬pta) (hptha : ptha) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) : False :=
    Classical.byCases (p := pahb)
      (fun hpahb => c54 hpahb hptha hpthy)
      (fun hpahb => c237 hpahb hpay hpba hpby hpta hpthy hpya hpyb hpyha hpyhb)
  have c239 (hpay : ¬pay) (hpby : ¬pby) (hpta : ¬pta) (hptha : ptha) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) : False :=
    Classical.byCases (p := pba)
      (fun hpba => c65 hpba hptha hpthy)
      (fun hpba => c238 hpay hpba hpby hpta hptha hpthy hpya hpyb hpyha hpyhb)
  have c240 (hpab : ¬pab) (hpay : ¬pay) (hpta : ¬pta) (hptha : ptha) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pba)
      (fun hpba => c65 hpba hptha hpthy)
      (fun hpba => c222 hpab hpay hpba hpta hpya hpyb hpyha hpyhb hpyt)
  have c241 (hpay : ¬pay) (hpta : ¬pta) (hptha : ptha) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pab)
      (fun hpab => c2 hpab hpyhb)
      (fun hpab => c240 hpab hpay hpta hptha hpthy hpya hpyb hpyha hpyhb hpyt)
  have c242 (hpay : ¬pay) (hpby : ¬pby) (hpta : ¬pta) (hptha : ptha) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pyhb)
      (fun hpyhb => c241 hpay hpta hptha hpthy hpya hpyb hpyha hpyhb hpyt)
      (fun hpyhb => c239 hpay hpby hpta hptha hpthy hpya hpyb hpyha hpyhb)
  have c243 (hpab : ¬pab) (hpahb : ¬pahb) (hpay : ¬pay) (hpba : ¬pba) (hpbt : ¬pbt) (hpta : ¬pta) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pthb)
      (fun hpthb => c31 hpthb hpthy)
      (fun hpthb => c226 hpab hpahb hpay hpba hpbt hpta hpthb hpya hpyb hpyha hpyhb hpyt)
  have c244 (hpab : ¬pab) (hpahb : ¬pahb) (hpay : ¬pay) (hpba : ¬pba) (hpta : ¬pta) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pbt)
      (fun hpbt => c16 hpbt hpthy)
      (fun hpbt => c243 hpab hpahb hpay hpba hpbt hpta hpthy hpya hpyb hpyha hpyhb hpyt)
  have c245 (hpab : ¬pab) (hpay : ¬pay) (hpba : ¬pba) (hpta : ¬pta) (hptha : ptha) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pahb)
      (fun hpahb => c54 hpahb hptha hpthy)
      (fun hpahb => c244 hpab hpahb hpay hpba hpta hpthy hpya hpyb hpyha hpyhb hpyt)
  have c246 (hpab : ¬pab) (hpay : ¬pay) (hpta : ¬pta) (hptha : ptha) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pba)
      (fun hpba => c65 hpba hptha hpthy)
      (fun hpba => c245 hpab hpay hpba hpta hptha hpthy hpya hpyb hpyha hpyhb hpyt)
  have c247 (hpay : ¬pay) (hpby : pby) (hpta : ¬pta) (hptha : ptha) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pab)
      (fun hpab => c49 hpab hpby hptha)
      (fun hpab => c246 hpab hpay hpta hptha hpthy hpya hpyb hpyha hpyhb hpyt)
  have c248 (hpay : ¬pay) (hpby : pby) (hpta : ¬pta) (hptha : ptha) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pyhb)
      (fun hpyhb => c241 hpay hpta hptha hpthy hpya hpyb hpyha hpyhb hpyt)
      (fun hpyhb => c247 hpay hpby hpta hptha hpthy hpya hpyb hpyha hpyhb hpyt)
  have c249 (hpay : ¬pay) (hpta : ¬pta) (hptha : ptha) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pby)
      (fun hpby => c248 hpay hpby hpta hptha hpthy hpya hpyb hpyha hpyt)
      (fun hpby => c242 hpay hpby hpta hptha hpthy hpya hpyb hpyha hpyt)
  have c250 (hpay : ¬pay) (hpta : ¬pta) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := ptha)
      (fun hptha => c249 hpay hpta hptha hpthy hpya hpyb hpyha hpyt)
      (fun hptha => c234 hpay hpta hptha hpthy hpya hpyb hpyha hpyt)
  have c251 (hpay : ¬pay) (hpta : ¬pta) (hpthy : pthy) (hpya : ¬pya) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pyb)
      (fun hpyb => c36 hpthy hpyb)
      (fun hpyb => c250 hpay hpta hpthy hpya hpyb hpyha hpyt)
  have c252 (hpat : ¬pat) (hpba : ¬pba) (hpbt : ¬pbt) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpthb : ¬pthb) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pty)
      (fun hpty => c0 hpty)
      (fun hpty => no (c108 hpat hpba hpbt hpby hpta hptha hpthb hpty hpya hpyb hpyha hpyhb hpyt))
  have c253 (hpat : ¬pat) (hpba : ¬pba) (hpbt : ¬pbt) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pthb)
      (fun hpthb => c31 hpthb hpthy)
      (fun hpthb => c252 hpat hpba hpbt hpby hpta hptha hpthb hpya hpyb hpyha hpyhb hpyt)
  have c254 (hpat : ¬pat) (hpba : ¬pba) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pbt)
      (fun hpbt => c16 hpbt hpthy)
      (fun hpbt => c253 hpat hpba hpbt hpby hpta hptha hpthy hpya hpyb hpyha hpyhb hpyt)
  have c255 (hpat : ¬pat) (hpbt : ¬pbt) (hpby : ¬pby) (hpta : ¬pta) (hptb : ¬ptb) (hptha : ¬ptha) (hpthb : ¬pthb) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pty)
      (fun hpty => c0 hpty)
      (fun hpty => no (c109 hpat hpbt hpby hpta hptb hptha hpthb hpty hpya hpyb hpyha hpyhb hpyt))
  have c256 (hpat : ¬pat) (hpba : pba) (hpbt : ¬pbt) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpthb : ¬pthb) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := ptb)
      (fun hptb => c63 hpba hptb hpthy)
      (fun hptb => c255 hpat hpbt hpby hpta hptb hptha hpthb hpya hpyb hpyha hpyhb hpyt)
  have c257 (hpat : ¬pat) (hpba : pba) (hpbt : ¬pbt) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pthb)
      (fun hpthb => c31 hpthb hpthy)
      (fun hpthb => c256 hpat hpba hpbt hpby hpta hptha hpthb hpthy hpya hpyb hpyha hpyhb hpyt)
  have c258 (hpat : ¬pat) (hpba : pba) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pbt)
      (fun hpbt => c16 hpbt hpthy)
      (fun hpbt => c257 hpat hpba hpbt hpby hpta hptha hpthy hpya hpyb hpyha hpyhb hpyt)
  have c259 (hpat : ¬pat) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pba)
      (fun hpba => c258 hpat hpba hpby hpta hptha hpthy hpya hpyb hpyha hpyhb hpyt)
      (fun hpba => c254 hpat hpba hpby hpta hptha hpthy hpya hpyb hpyha hpyhb hpyt)
  have c260 (hpab : ¬pab) (hpahb : ¬pahb) (hpat : ¬pat) (hpba : ¬pba) (hpbt : ¬pbt) (hpta : ¬pta) (hptb : ¬ptb) (hptha : ¬ptha) (hpthb : ¬pthb) (hpya : ¬pya) (hpyb : ¬pyb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pty)
      (fun hpty => c0 hpty)
      (fun hpty => no (c99 hpab hpahb hpat hpba hpbt hpta hptb hptha hpthb hpty hpya hpyb hpyt))
  have c261 (hpab : ¬pab) (hpahb : ¬pahb) (hpat : ¬pat) (hpba : ¬pba) (hpbt : ¬pbt) (hpta : ¬pta) (hptha : ¬ptha) (hpthb : ¬pthb) (hpya : ¬pya) (hpyb : ¬pyb) (hpyhb : pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := ptb)
      (fun hptb => c28 hptb hpyhb)
      (fun hptb => c260 hpab hpahb hpat hpba hpbt hpta hptb hptha hpthb hpya hpyb hpyt)
  have c262 (hpab : ¬pab) (hpahb : ¬pahb) (hpat : ¬pat) (hpba : ¬pba) (hpbt : ¬pbt) (hpta : ¬pta) (hptha : ¬ptha) (hpya : ¬pya) (hpyb : ¬pyb) (hpyhb : pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pthb)
      (fun hpthb => c33 hpthb hpyhb)
      (fun hpthb => c261 hpab hpahb hpat hpba hpbt hpta hptha hpthb hpya hpyb hpyhb hpyt)
  have c263 (hpab : ¬pab) (hpahb : ¬pahb) (hpat : ¬pat) (hpba : ¬pba) (hpta : ¬pta) (hptha : ¬ptha) (hpya : ¬pya) (hpyb : ¬pyb) (hpyhb : pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pbt)
      (fun hpbt => c18 hpbt hpyhb)
      (fun hpbt => c262 hpab hpahb hpat hpba hpbt hpta hptha hpya hpyb hpyhb hpyt)
  have c264 (hpab : ¬pab) (hpat : ¬pat) (hpba : ¬pba) (hpta : ¬pta) (hptha : ¬ptha) (hpya : ¬pya) (hpyb : ¬pyb) (hpyhb : pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pahb)
      (fun hpahb => c6 hpahb hpyhb)
      (fun hpahb => c263 hpab hpahb hpat hpba hpta hptha hpya hpyb hpyhb hpyt)
  have c265 (hpab : ¬pab) (hpat : ¬pat) (hpay : pay) (hpta : ¬pta) (hptha : ¬ptha) (hpya : ¬pya) (hpyb : ¬pyb) (hpyhb : pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pba)
      (fun hpba => c62 hpay hpba hpyhb)
      (fun hpba => c264 hpab hpat hpba hpta hptha hpya hpyb hpyhb hpyt)
  have c266 (hpat : ¬pat) (hpay : pay) (hpta : ¬pta) (hptha : ¬ptha) (hpya : ¬pya) (hpyb : ¬pyb) (hpyhb : pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pab)
      (fun hpab => c2 hpab hpyhb)
      (fun hpab => c265 hpab hpat hpay hpta hptha hpya hpyb hpyhb hpyt)
  have c267 (hpat : ¬pat) (hpay : pay) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pyhb)
      (fun hpyhb => c266 hpat hpay hpta hptha hpya hpyb hpyhb hpyt)
      (fun hpyhb => c259 hpat hpby hpta hptha hpthy hpya hpyb hpyha hpyhb hpyt)
  have c268 (hpab : ¬pab) (hpahb : ¬pahb) (hpat : ¬pat) (hpba : ¬pba) (hpbt : ¬pbt) (hpta : ¬pta) (hptha : ¬ptha) (hpthb : ¬pthb) (hpya : ¬pya) (hpyb : ¬pyb) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pty)
      (fun hpty => c0 hpty)
      (fun hpty => no (c100 hpab hpahb hpat hpba hpbt hpta hptha hpthb hpty hpya hpyb hpyhb hpyt))
  have c269 (hpab : ¬pab) (hpahb : ¬pahb) (hpat : ¬pat) (hpba : ¬pba) (hpbt : ¬pbt) (hpby : pby) (hpta : ¬pta) (hptha : ¬ptha) (hpya : ¬pya) (hpyb : ¬pyb) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pthb)
      (fun hpthb => c20 hpby hpthb)
      (fun hpthb => c268 hpab hpahb hpat hpba hpbt hpta hptha hpthb hpya hpyb hpyhb hpyt)
  have c270 (hpab : ¬pab) (hpahb : ¬pahb) (hpat : ¬pat) (hpba : ¬pba) (hpby : pby) (hpta : ¬pta) (hptha : ¬ptha) (hpya : ¬pya) (hpyb : ¬pyb) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pbt)
      (fun hpbt => c15 hpbt hpby)
      (fun hpbt => c269 hpab hpahb hpat hpba hpbt hpby hpta hptha hpya hpyb hpyhb hpyt)
  have c271 (hpab : ¬pab) (hpat : ¬pat) (hpay : pay) (hpba : ¬pba) (hpby : pby) (hpta : ¬pta) (hptha : ¬ptha) (hpya : ¬pya) (hpyb : ¬pyb) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pahb)
      (fun hpahb => c53 hpahb hpay hpby)
      (fun hpahb => c270 hpab hpahb hpat hpba hpby hpta hptha hpya hpyb hpyhb hpyt)
  have c272 (hpab : ¬pab) (hpat : ¬pat) (hpay : pay) (hpby : pby) (hpta : ¬pta) (hptha : ¬ptha) (hpya : ¬pya) (hpyb : ¬pyb) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pba)
      (fun hpba => c60 hpay hpba hpby)
      (fun hpba => c271 hpab hpat hpay hpba hpby hpta hptha hpya hpyb hpyhb hpyt)
  have c273 (hpat : ¬pat) (hpay : pay) (hpby : pby) (hpta : ¬pta) (hptha : ¬ptha) (hpya : ¬pya) (hpyb : ¬pyb) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pab)
      (fun hpab => c46 hpab hpay hpby)
      (fun hpab => c272 hpab hpat hpay hpby hpta hptha hpya hpyb hpyhb hpyt)
  have c274 (hpat : ¬pat) (hpay : pay) (hpby : pby) (hpta : ¬pta) (hptha : ¬ptha) (hpya : ¬pya) (hpyb : ¬pyb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pyhb)
      (fun hpyhb => c266 hpat hpay hpta hptha hpya hpyb hpyhb hpyt)
      (fun hpyhb => c273 hpat hpay hpby hpta hptha hpya hpyb hpyhb hpyt)
  have c275 (hpat : ¬pat) (hpay : pay) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pby)
      (fun hpby => c274 hpat hpay hpby hpta hptha hpya hpyb hpyt)
      (fun hpby => c267 hpat hpay hpby hpta hptha hpthy hpya hpyb hpyha hpyt)
  have c276 (hpay : pay) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pat)
      (fun hpat => c7 hpat hpay)
      (fun hpat => c275 hpat hpay hpta hptha hpthy hpya hpyb hpyha hpyt)
  have c277 (hpay : pay) (hpta : ¬pta) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := ptha)
      (fun hptha => c10 hpay hptha)
      (fun hptha => c276 hpay hpta hptha hpthy hpya hpyb hpyha hpyt)
  have c278 (hpay : pay) (hpta : ¬pta) (hpthy : pthy) (hpya : ¬pya) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pyb)
      (fun hpyb => c36 hpthy hpyb)
      (fun hpyb => c277 hpay hpta hpthy hpya hpyb hpyha hpyt)
  have c279 (hpta : ¬pta) (hpthy : pthy) (hpya : ¬pya) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pay)
      (fun hpay => c278 hpay hpta hpthy hpya hpyha hpyt)
      (fun hpay => c251 hpay hpta hpthy hpya hpyha hpyt)
  have c280 (hpthy : pthy) (hpya : ¬pya) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pta)
      (fun hpta => c23 hpta hpthy)
      (fun hpta => c279 hpta hpthy hpya hpyha hpyt)
  have c281 (hpya : ¬pya) (hpyha : ¬pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pthy)
      (fun hpthy => c280 hpthy hpya hpyha hpyt)
      (fun hpthy => c194 hpthy hpya hpyha hpyt)
  have c282 (hpay : ¬pay) (hpba : ¬pba) (hpbt : ¬pbt) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : pyt) : False :=
    Classical.byCases (p := pthb)
      (fun hpthb => c34 hpthb hpyt)
      (fun hpthb => c210 hpay hpba hpbt hpby hpta hptha hpthb hpya hpyb hpyha hpyhb)
  have c283 (hpay : ¬pay) (hpba : ¬pba) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : pyt) : False :=
    Classical.byCases (p := pbt)
      (fun hpbt => c19 hpbt hpyt)
      (fun hpbt => c282 hpay hpba hpbt hpby hpta hptha hpya hpyb hpyha hpyhb hpyt)
  have c284 (hpay : ¬pay) (hpba : pba) (hpbt : ¬pbt) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpthb : ¬pthb) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : pyt) : False :=
    Classical.byCases (p := ptb)
      (fun hptb => c64 hpba hptb hpyt)
      (fun hptb => c213 hpay hpbt hpby hpta hptb hptha hpthb hpya hpyb hpyha hpyhb)
  have c285 (hpay : ¬pay) (hpba : pba) (hpbt : ¬pbt) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : pyt) : False :=
    Classical.byCases (p := pthb)
      (fun hpthb => c34 hpthb hpyt)
      (fun hpthb => c284 hpay hpba hpbt hpby hpta hptha hpthb hpya hpyb hpyha hpyhb hpyt)
  have c286 (hpay : ¬pay) (hpba : pba) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : pyt) : False :=
    Classical.byCases (p := pbt)
      (fun hpbt => c19 hpbt hpyt)
      (fun hpbt => c285 hpay hpba hpbt hpby hpta hptha hpya hpyb hpyha hpyhb hpyt)
  have c287 (hpay : ¬pay) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : pyt) : False :=
    Classical.byCases (p := pba)
      (fun hpba => c286 hpay hpba hpby hpta hptha hpya hpyb hpyha hpyhb hpyt)
      (fun hpba => c283 hpay hpba hpby hpta hptha hpya hpyb hpyha hpyhb hpyt)
  have c288 (hpay : ¬pay) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyt : pyt) : False :=
    Classical.byCases (p := pyhb)
      (fun hpyhb => c43 hpyhb hpyt)
      (fun hpyhb => c287 hpay hpby hpta hptha hpya hpyb hpyha hpyhb hpyt)
  have c289 (hpay : ¬pay) (hpta : ¬pta) (hptha : ¬ptha) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyt : pyt) : False :=
    Classical.byCases (p := pby)
      (fun hpby => c22 hpby hpyt)
      (fun hpby => c288 hpay hpby hpta hptha hpya hpyb hpyha hpyt)
  have c290 (hpahb : ¬pahb) (hpay : ¬pay) (hpba : ¬pba) (hpbt : ¬pbt) (hpby : ¬pby) (hpta : ¬pta) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : pyt) : False :=
    Classical.byCases (p := pthb)
      (fun hpthb => c34 hpthb hpyt)
      (fun hpthb => c235 hpahb hpay hpba hpbt hpby hpta hpthb hpya hpyb hpyha hpyhb)
  have c291 (hpahb : ¬pahb) (hpay : ¬pay) (hpba : ¬pba) (hpby : ¬pby) (hpta : ¬pta) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : pyt) : False :=
    Classical.byCases (p := pbt)
      (fun hpbt => c19 hpbt hpyt)
      (fun hpbt => c290 hpahb hpay hpba hpbt hpby hpta hpya hpyb hpyha hpyhb hpyt)
  have c292 (hpay : ¬pay) (hpba : ¬pba) (hpby : ¬pby) (hpta : ¬pta) (hptha : ptha) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : pyt) : False :=
    Classical.byCases (p := pahb)
      (fun hpahb => c55 hpahb hptha hpyt)
      (fun hpahb => c291 hpahb hpay hpba hpby hpta hpya hpyb hpyha hpyhb hpyt)
  have c293 (hpay : ¬pay) (hpby : ¬pby) (hpta : ¬pta) (hptha : ptha) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyhb : ¬pyhb) (hpyt : pyt) : False :=
    Classical.byCases (p := pba)
      (fun hpba => c66 hpba hptha hpyt)
      (fun hpba => c292 hpay hpba hpby hpta hptha hpya hpyb hpyha hpyhb hpyt)
  have c294 (hpay : ¬pay) (hpby : ¬pby) (hpta : ¬pta) (hptha : ptha) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyt : pyt) : False :=
    Classical.byCases (p := pyhb)
      (fun hpyhb => c43 hpyhb hpyt)
      (fun hpyhb => c293 hpay hpby hpta hptha hpya hpyb hpyha hpyhb hpyt)
  have c295 (hpay : ¬pay) (hpta : ¬pta) (hptha : ptha) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyt : pyt) : False :=
    Classical.byCases (p := pby)
      (fun hpby => c22 hpby hpyt)
      (fun hpby => c294 hpay hpby hpta hptha hpya hpyb hpyha hpyt)
  have c296 (hpay : ¬pay) (hpta : ¬pta) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : ¬pyha) (hpyt : pyt) : False :=
    Classical.byCases (p := ptha)
      (fun hptha => c295 hpay hpta hptha hpya hpyb hpyha hpyt)
      (fun hptha => c289 hpay hpta hptha hpya hpyb hpyha hpyt)
  have c297 (hpay : ¬pay) (hpta : ¬pta) (hpya : ¬pya) (hpyha : ¬pyha) (hpyt : pyt) : False :=
    Classical.byCases (p := pyb)
      (fun hpyb => c41 hpyb hpyt)
      (fun hpyb => c296 hpay hpta hpya hpyb hpyha hpyt)
  have c298 (hpta : ¬pta) (hpya : ¬pya) (hpyha : ¬pyha) (hpyt : pyt) : False :=
    Classical.byCases (p := pay)
      (fun hpay => c12 hpay hpyt)
      (fun hpay => c297 hpay hpta hpya hpyha hpyt)
  have c299 (hpya : ¬pya) (hpyha : ¬pyha) (hpyt : pyt) : False :=
    Classical.byCases (p := pta)
      (fun hpta => c26 hpta hpyt)
      (fun hpta => c298 hpta hpya hpyha hpyt)
  have c300 (hpya : ¬pya) (hpyha : ¬pyha) : False :=
    Classical.byCases (p := pyt)
      (fun hpyt => c299 hpya hpyha hpyt)
      (fun hpyt => c281 hpya hpyha hpyt)
  have c301 (hpab : ¬pab) (hpahb : ¬pahb) (hpat : ¬pat) (hpba : ¬pba) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : ¬pthy) (hpyb : ¬pyb) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pty)
      (fun hpty => c0 hpty)
      (fun hpty => no (c89 hpab hpahb hpat hpba hpby hpta hptha hpthy hpty hpyb hpyhb hpyt))
  have c302 (hpab : ¬pab) (hpat : ¬pat) (hpba : ¬pba) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : pya) (hpyb : ¬pyb) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pahb)
      (fun hpahb => c3 hpahb hpya)
      (fun hpahb => c301 hpab hpahb hpat hpba hpby hpta hptha hpthy hpyb hpyhb hpyt)
  have c303 (hpab : ¬pab) (hpat : ¬pat) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : pya) (hpyb : ¬pyb) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pba)
      (fun hpba => c13 hpba hpya)
      (fun hpba => c302 hpab hpat hpba hpby hpta hptha hpthy hpya hpyb hpyhb hpyt)
  have c304 (hpahb : ¬pahb) (hpat : ¬pat) (hpba : ¬pba) (hpbt : ¬pbt) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : ¬pthy) (hpyb : ¬pyb) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pty)
      (fun hpty => c0 hpty)
      (fun hpty => no (c92 hpahb hpat hpba hpbt hpby hpta hptha hpthy hpty hpyb hpyhb hpyt))
  have c305 (hpab : pab) (hpahb : ¬pahb) (hpat : ¬pat) (hpba : ¬pba) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : pya) (hpyb : ¬pyb) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pbt)
      (fun hpbt => c47 hpab hpbt hpya)
      (fun hpbt => c304 hpahb hpat hpba hpbt hpby hpta hptha hpthy hpyb hpyhb hpyt)
  have c306 (hpab : pab) (hpat : ¬pat) (hpba : ¬pba) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : pya) (hpyb : ¬pyb) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pahb)
      (fun hpahb => c3 hpahb hpya)
      (fun hpahb => c305 hpab hpahb hpat hpba hpby hpta hptha hpthy hpya hpyb hpyhb hpyt)
  have c307 (hpab : pab) (hpat : ¬pat) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : pya) (hpyb : ¬pyb) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pba)
      (fun hpba => c67 hpab hpba)
      (fun hpba => c306 hpab hpat hpba hpby hpta hptha hpthy hpya hpyb hpyhb hpyt)
  have c308 (hpat : ¬pat) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : pya) (hpyb : ¬pyb) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pab)
      (fun hpab => c307 hpab hpat hpby hpta hptha hpthy hpya hpyb hpyhb hpyt)
      (fun hpab => c303 hpab hpat hpby hpta hptha hpthy hpya hpyb hpyhb hpyt)
  have c309 (hpat : ¬pat) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : pya) (hpyb : ¬pyb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pyhb)
      (fun hpyhb => c38 hpya hpyhb)
      (fun hpyhb => c308 hpat hpby hpta hptha hpthy hpya hpyb hpyhb hpyt)
  have c310 (hpat : ¬pat) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : pya) (hpyb : ¬pyb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pby)
      (fun hpby => c21 hpby hpya)
      (fun hpby => c309 hpat hpby hpta hptha hpthy hpya hpyb hpyt)
  have c311 (hpta : ¬pta) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : pya) (hpyb : ¬pyb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pat)
      (fun hpat => c8 hpat hpya)
      (fun hpat => c310 hpat hpta hptha hpthy hpya hpyb hpyt)
  have c312 (hpta : ¬pta) (hpthy : ¬pthy) (hpya : pya) (hpyb : ¬pyb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := ptha)
      (fun hptha => c29 hptha hpya)
      (fun hptha => c311 hpta hptha hpthy hpya hpyb hpyt)
  have c313 (hpta : ¬pta) (hpthy : ¬pthy) (hpya : pya) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pyb)
      (fun hpyb => c37 hpya hpyb)
      (fun hpyb => c312 hpta hpthy hpya hpyb hpyt)
  have c314 (hpthy : ¬pthy) (hpya : pya) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pta)
      (fun hpta => c24 hpta hpya)
      (fun hpta => c313 hpta hpthy hpya hpyt)
  have c315 (hpya : pya) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pthy)
      (fun hpthy => c35 hpthy hpya)
      (fun hpthy => c314 hpthy hpya hpyt)
  have c316 (hpya : pya) : False :=
    Classical.byCases (p := pyt)
      (fun hpyt => c39 hpya hpyt)
      (fun hpyt => c315 hpya hpyt)
  have c317 (hpyha : ¬pyha) : False :=
    Classical.byCases (p := pya)
      (fun hpya => c316 hpya)
      (fun hpya => c300 hpya hpyha)
  have c318 (hpab : ¬pab) (hpat : ¬pat) (hpba : ¬pba) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : ¬pthy) (hpyb : ¬pyb) (hpyha : pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pahb)
      (fun hpahb => c5 hpahb hpyha)
      (fun hpahb => c301 hpab hpahb hpat hpba hpby hpta hptha hpthy hpyb hpyhb hpyt)
  have c319 (hpab : ¬pab) (hpat : ¬pat) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : ¬pthy) (hpyb : ¬pyb) (hpyha : pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pba)
      (fun hpba => c14 hpba hpyha)
      (fun hpba => c318 hpab hpat hpba hpby hpta hptha hpthy hpyb hpyha hpyhb hpyt)
  have c320 (hpab : pab) (hpahb : ¬pahb) (hpat : ¬pat) (hpba : ¬pba) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : ¬pthy) (hpyb : ¬pyb) (hpyha : pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pbt)
      (fun hpbt => c48 hpab hpbt hpyha)
      (fun hpbt => c304 hpahb hpat hpba hpbt hpby hpta hptha hpthy hpyb hpyhb hpyt)
  have c321 (hpab : pab) (hpat : ¬pat) (hpba : ¬pba) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : ¬pthy) (hpyb : ¬pyb) (hpyha : pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pahb)
      (fun hpahb => c5 hpahb hpyha)
      (fun hpahb => c320 hpab hpahb hpat hpba hpby hpta hptha hpthy hpyb hpyha hpyhb hpyt)
  have c322 (hpab : pab) (hpat : ¬pat) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : ¬pthy) (hpyb : ¬pyb) (hpyha : pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pba)
      (fun hpba => c14 hpba hpyha)
      (fun hpba => c321 hpab hpat hpba hpby hpta hptha hpthy hpyb hpyha hpyhb hpyt)
  have c323 (hpat : ¬pat) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : ¬pthy) (hpyb : ¬pyb) (hpyha : pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pab)
      (fun hpab => c322 hpab hpat hpby hpta hptha hpthy hpyb hpyha hpyhb hpyt)
      (fun hpab => c319 hpab hpat hpby hpta hptha hpthy hpyb hpyha hpyhb hpyt)
  have c324 (hpab : ¬pab) (hpat : ¬pat) (hpta : ¬pta) (hptha : ¬ptha) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : pyha) (hpyhb : pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pba)
      (fun hpba => c14 hpba hpyha)
      (fun hpba => c264 hpab hpat hpba hpta hptha hpya hpyb hpyhb hpyt)
  have c325 (hpat : ¬pat) (hpta : ¬pta) (hptha : ¬ptha) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : pyha) (hpyhb : pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pab)
      (fun hpab => c2 hpab hpyhb)
      (fun hpab => c324 hpab hpat hpta hptha hpya hpyb hpyha hpyhb hpyt)
  have c326 (hpat : ¬pat) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pyhb)
      (fun hpyhb => c325 hpat hpta hptha hpya hpyb hpyha hpyhb hpyt)
      (fun hpyhb => c323 hpat hpby hpta hptha hpthy hpyb hpyha hpyhb hpyt)
  have c327 (hpab : ¬pab) (hpat : ¬pat) (hpba : ¬pba) (hpby : pby) (hpta : ¬pta) (hptha : ¬ptha) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pahb)
      (fun hpahb => c5 hpahb hpyha)
      (fun hpahb => c270 hpab hpahb hpat hpba hpby hpta hptha hpya hpyb hpyhb hpyt)
  have c328 (hpab : ¬pab) (hpat : ¬pat) (hpby : pby) (hpta : ¬pta) (hptha : ¬ptha) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pba)
      (fun hpba => c14 hpba hpyha)
      (fun hpba => c327 hpab hpat hpba hpby hpta hptha hpya hpyb hpyha hpyhb hpyt)
  have c329 (hpat : ¬pat) (hpby : pby) (hpta : ¬pta) (hptha : ¬ptha) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pab)
      (fun hpab => c50 hpab hpby hpyha)
      (fun hpab => c328 hpab hpat hpby hpta hptha hpya hpyb hpyha hpyhb hpyt)
  have c330 (hpat : ¬pat) (hpby : pby) (hpta : ¬pta) (hptha : ¬ptha) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pyhb)
      (fun hpyhb => c325 hpat hpta hptha hpya hpyb hpyha hpyhb hpyt)
      (fun hpyhb => c329 hpat hpby hpta hptha hpya hpyb hpyha hpyhb hpyt)
  have c331 (hpat : ¬pat) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pby)
      (fun hpby => c330 hpat hpby hpta hptha hpya hpyb hpyha hpyt)
      (fun hpby => c326 hpat hpby hpta hptha hpthy hpya hpyb hpyha hpyt)
  have c332 (hpta : ¬pta) (hptha : ¬ptha) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pat)
      (fun hpat => c9 hpat hpyha)
      (fun hpat => c331 hpat hpta hptha hpthy hpya hpyb hpyha hpyt)
  have c333 (hpta : ¬pta) (hpthy : ¬pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := ptha)
      (fun hptha => c30 hptha hpyha)
      (fun hptha => c332 hpta hptha hpthy hpya hpyb hpyha hpyt)
  have c334 (hpta : ¬pta) (hpthy : ¬pthy) (hpya : ¬pya) (hpyha : pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pyb)
      (fun hpyb => c40 hpyb hpyha)
      (fun hpyb => c333 hpta hpthy hpya hpyb hpyha hpyt)
  have c335 (hpthy : ¬pthy) (hpya : ¬pya) (hpyha : pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pta)
      (fun hpta => c25 hpta hpyha)
      (fun hpta => c334 hpta hpthy hpya hpyha hpyt)
  have c336 (hpahb : ¬pahb) (hpat : ¬pat) (hpba : ¬pba) (hpbt : ¬pbt) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpthb : ¬pthb) (hpya : ¬pya) (hpyb : ¬pyb) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pty)
      (fun hpty => c0 hpty)
      (fun hpty => no (c105 hpahb hpat hpba hpbt hpby hpta hptha hpthb hpty hpya hpyb hpyhb hpyt))
  have c337 (hpahb : ¬pahb) (hpat : ¬pat) (hpba : ¬pba) (hpbt : ¬pbt) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pthb)
      (fun hpthb => c31 hpthb hpthy)
      (fun hpthb => c336 hpahb hpat hpba hpbt hpby hpta hptha hpthb hpya hpyb hpyhb hpyt)
  have c338 (hpahb : ¬pahb) (hpat : ¬pat) (hpba : ¬pba) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pbt)
      (fun hpbt => c16 hpbt hpthy)
      (fun hpbt => c337 hpahb hpat hpba hpbt hpby hpta hptha hpthy hpya hpyb hpyhb hpyt)
  have c339 (hpat : ¬pat) (hpba : ¬pba) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pahb)
      (fun hpahb => c5 hpahb hpyha)
      (fun hpahb => c338 hpahb hpat hpba hpby hpta hptha hpthy hpya hpyb hpyhb hpyt)
  have c340 (hpat : ¬pat) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : pyha) (hpyhb : ¬pyhb) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pba)
      (fun hpba => c14 hpba hpyha)
      (fun hpba => c339 hpat hpba hpby hpta hptha hpthy hpya hpyb hpyha hpyhb hpyt)
  have c341 (hpat : ¬pat) (hpby : ¬pby) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pyhb)
      (fun hpyhb => c325 hpat hpta hptha hpya hpyb hpyha hpyhb hpyt)
      (fun hpyhb => c340 hpat hpby hpta hptha hpthy hpya hpyb hpyha hpyhb hpyt)
  have c342 (hpat : ¬pat) (hpta : ¬pta) (hptha : ¬ptha) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pby)
      (fun hpby => c330 hpat hpby hpta hptha hpya hpyb hpyha hpyt)
      (fun hpby => c341 hpat hpby hpta hptha hpthy hpya hpyb hpyha hpyt)
  have c343 (hpta : ¬pta) (hptha : ¬ptha) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pat)
      (fun hpat => c9 hpat hpyha)
      (fun hpat => c342 hpat hpta hptha hpthy hpya hpyb hpyha hpyt)
  have c344 (hpta : ¬pta) (hpthy : pthy) (hpya : ¬pya) (hpyb : ¬pyb) (hpyha : pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := ptha)
      (fun hptha => c30 hptha hpyha)
      (fun hptha => c343 hpta hptha hpthy hpya hpyb hpyha hpyt)
  have c345 (hpta : ¬pta) (hpthy : pthy) (hpya : ¬pya) (hpyha : pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pyb)
      (fun hpyb => c40 hpyb hpyha)
      (fun hpyb => c344 hpta hpthy hpya hpyb hpyha hpyt)
  have c346 (hpthy : pthy) (hpya : ¬pya) (hpyha : pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pta)
      (fun hpta => c25 hpta hpyha)
      (fun hpta => c345 hpta hpthy hpya hpyha hpyt)
  have c347 (hpya : ¬pya) (hpyha : pyha) (hpyt : ¬pyt) : False :=
    Classical.byCases (p := pthy)
      (fun hpthy => c346 hpthy hpya hpyha hpyt)
      (fun hpthy => c335 hpthy hpya hpyha hpyt)
  have c348 (hpya : ¬pya) (hpyha : pyha) : False :=
    Classical.byCases (p := pyt)
      (fun hpyt => c42 hpyha hpyt)
      (fun hpyt => c347 hpya hpyha hpyt)
  have c349 (hpyha : pyha) : False :=
    Classical.byCases (p := pya)
      (fun hpya => c316 hpya)
      (fun hpya => c348 hpya hpyha)
  have c350  : False :=
    Classical.byCases (p := pyha)
      (fun hpyha => c349 hpyha)
      (fun hpyha => c317 hpyha)
  exact c350

theorem necessary : Formula.Necessary F C := by
  intro n G ac r ir hv
  exact combine
    (arrow G r 0 1)
    (arrow G r 0 2)
    (arrow G r 0 3)
    (arrow G r 1 0)
    (arrow G r 1 2)
    (arrow G r 1 3)
    (arrow G r 2 0)
    (arrow G r 2 1)
    (arrow G r 2 3)
    (arrow G r 3 0)
    (arrow G r 3 1)
    (arrow G r 3 2)
    (fork G r 0 1)
    (fork G r 0 2)
    (fork G r 0 3)
    (fork G r 1 2)
    (fork G r 1 3)
    (fork G r 2 3)
    (C.Holds G r)
    (bad0 ac ir hv)
    (bad1 ac ir hv)
    (bad2 ac ir hv)
    (bad3 ac ir hv)
    (bad4 ac ir hv)
    (bad5 ac ir hv)
    (bad6 ac ir hv)
    (bad7 ac ir hv)
    (bad8 ac ir hv)
    (bad9 ac ir hv)
    (bad10 ac ir hv)
    (bad11 ac ir hv)
    (bad12 ac ir hv)
    (bad13 ac ir hv)
    (bad14 ac ir hv)
    (bad15 ac ir hv)
    (bad16 ac ir hv)
    (bad17 ac ir hv)
    (bad18 ac ir hv)
    (bad19 ac ir hv)
    (bad20 ac ir hv)
    (bad21 ac ir hv)
    (bad22 ac ir hv)
    (bad23 ac ir hv)
    (bad24 ac ir hv)
    (bad25 ac ir hv)
    (bad26 ac ir hv)
    (bad27 ac ir hv)
    (bad28 ac ir hv)
    (bad29 ac ir hv)
    (bad30 ac ir hv)
    (bad31 ac ir hv)
    (bad32 ac ir hv)
    (bad33 ac ir hv)
    (bad34 ac ir hv)
    (bad35 ac ir hv)
    (bad36 ac ir hv)
    (bad37 ac ir hv)
    (bad38 ac ir hv)
    (bad39 ac ir hv)
    (bad40 ac ir hv)
    (bad41 ac ir hv)
    (bad42 ac ir hv)
    (bad43 ac ir hv)
    (bad44 ac ir hv)
    (bad45 ac ir hv)
    (bad46 ac ir hv)
    (bad47 ac ir hv)
    (bad48 ac ir hv)
    (bad49 ac ir hv)
    (bad50 ac ir hv)
    (bad51 ac ir hv)
    (bad52 ac ir hv)
    (bad53 ac ir hv)
    (bad54 ac ir hv)
    (bad55 ac ir hv)
    (bad56 ac ir hv)
    (bad57 ac ir hv)
    (bad58 ac ir hv)
    (bad59 ac ir hv)
    (bad60 ac ir hv)
    (bad61 ac ir hv)
    (bad62 ac ir hv)
    (bad63 ac ir hv)
    (bad64 ac ir hv)
    (bad65 ac ir hv)
    (bad66 ac ir hv)
    (bad67 (r := r) ac)
    (good0 (G := G) ir)
    (good1 (G := G) ir)
    (good2 (G := G) ir)
    (good3 (G := G) ir)
    (good4 (G := G) ir)
    (good5 (G := G) ir)
    (good6 (G := G) ir)
    (good7 (G := G) ir)
    (good8 (G := G) ir)
    (good9 (G := G) ir)
    (good10 (G := G) ir)
    (good11 (G := G) ir)
    (good12 (G := G) ir)
    (good13 (G := G) ir)
    (good14 (G := G) ir)
    (good15 (G := G) ir)
    (good16 (G := G) ir)
    (good17 (G := G) ir)
    (good18 (G := G) ir)
    (good19 (G := G) ir)
    (good20 (G := G) ir)
    (good21 (G := G) ir)
    (good22 (G := G) ir)
    (good23 (G := G) ir)
    (good24 (G := G) ir)
    (good25 (G := G) ir)

end

end IdTheory.Discovered.Shape22

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape22.F IdTheory.Discovered.Shape22.C :=
  IdTheory.Discovered.Shape22.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape22.F IdTheory.Discovered.Shape22.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape22.necessary

#print axioms IdTheory.Discovered.Shape22.necessary
