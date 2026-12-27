import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape58

open IdTheory Finset

/-- The shape: (sum_{a} P(a) ((sum_{b} P(b | a) P(t | a, b, y) P(y | a))) / ((sum_{b, y} P(b | a) P(t | a, b, y) P(y | a)))). -/
def F : Formula (Fin 4) := (.sum {2} (.mul (.prob 2 ∅) (.div (.sum {3} (.mul (.prob 3 {2}) (.mul (.prob 0 {1, 2, 3}) (.prob 1 {2})))) (.sum {1, 3} (.mul (.prob 3 {2}) (.mul (.prob 0 {1, 2, 3}) (.prob 1 {2})))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ (({T} ⊥ {B} | {A, Y} in G) ∧ ((¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G[under T])) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G))))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [1] [2, 3])) (.and (.dsep ⟨[], []⟩ [0] [3] [2, 1]) (.or (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [0] [1] [2])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [0])))))

section
set_option maxHeartbeats 800000

-- Continuity from the right at zero, for the mixture parameter.
def Near (f : ℝ → ℝ) := ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
  ∀ u, 0 < u → u < δ → |f u - f 0| < ε

namespace Near
variable {f g : ℝ → ℝ}

theorem const (a : ℝ) : Near (fun _ => a) := by
  intro ε h
  exact ⟨1,zero_lt_one,fun u _ _ => by simpa using h⟩

theorem param : Near (fun u => u) := by
  intro ε h
  exact ⟨ε,h,fun u hu hd => by simpa [abs_of_pos hu] using hd⟩

theorem add (hf : Near f) (hg : Near g) : Near (fun u => f u + g u) := by
  intro ε h
  obtain ⟨a,ha,hf'⟩ := hf _ (half_pos h)
  obtain ⟨b,hb,hg'⟩ := hg _ (half_pos h)
  refine ⟨_,lt_min ha hb,fun u hu hd => ?_⟩
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans_lt (by
    have h1 := hf' u hu (lt_min_iff.mp hd).1
    have h2 := hg' u hu (lt_min_iff.mp hd).2
    linarith)

theorem scale (hf : Near f) (c : ℝ) (hc : 0 < c) (ε : ℝ) (h : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u, 0 < u → u < δ → |f u - f 0| * c < ε := by
  obtain ⟨a,ha,hf'⟩ := hf _ (div_pos h hc)
  exact ⟨a,ha,fun u hu hd => (lt_div_iff₀ hc).mp (hf' u hu hd)⟩

theorem mul (hf : Near f) (hg : Near g) : Near (fun u => f u * g u) := by
  intro ε h
  obtain ⟨a,ha,hf'⟩ := hf.scale (|g 0| + 1) (by linarith [abs_nonneg (g 0)]) _ (half_pos h)
  obtain ⟨b,hb,hg'⟩ := hg.scale (|f 0| + 1) (by linarith [abs_nonneg (f 0)]) _ (half_pos h)
  obtain ⟨d,hd,bd⟩ := hg _ zero_lt_one
  refine ⟨_,lt_min (lt_min ha hb) hd,fun u hu hδ => ?_⟩
  obtain ⟨hab,hdu⟩ := lt_min_iff.mp hδ
  obtain ⟨hau,hbu⟩ := lt_min_iff.mp hab
  have bg : |g u| ≤ |g 0| + 1 := by
    linarith [abs_sub_abs_le_abs_sub (g u) (g 0), bd u hu hdu]
  rw [show f u * g u - f 0 * g 0 =
    (f u - f 0) * g u + (g u - g 0) * f 0 by ring]
  apply (abs_add_le _ _).trans_lt
  rw [abs_mul, abs_mul]
  have h1 := (mul_le_mul_of_nonneg_left bg (abs_nonneg _)).trans_lt (hf' u hu hau)
  have h2 := hg' u hu hbu
  linarith [abs_nonneg (g u - g 0)]

theorem inv (hf : Near f) (hn : f 0 ≠ 0) : Near (fun u => (f u)⁻¹) := by
  intro ε h
  have p := abs_pos.mpr hn
  obtain ⟨a,ha,bound⟩ := hf _ (half_pos p)
  obtain ⟨b,hb,err⟩ := hf _ (mul_pos h (mul_pos (half_pos p) p))
  refine ⟨_,lt_min ha hb,fun u hu hd => ?_⟩
  have lo : |f 0| / 2 < |f u| := by
    have t := bound u hu (lt_min_iff.mp hd).1
    rw [abs_sub_comm] at t
    linarith [abs_sub_abs_le_abs_sub (f 0) (f u)]
  have pu := lt_trans (half_pos p) lo
  rw [inv_sub_inv (abs_pos.mp pu) hn, abs_div, abs_mul, abs_sub_comm,
      div_lt_iff₀ (mul_pos pu p)]
  exact (err u hu (lt_min_iff.mp hd).2).trans
    (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right lo p) h)

theorem div (hf : Near f) (hg : Near g) (hn : g 0 ≠ 0) : Near (fun u => f u / g u) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hn)

theorem sum {ι : Type} {s : Finset ι} {v : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, Near (v i)) : Near (fun u => ∑ i ∈ s, v i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h _ (mem_insert_of_mem hj)))

theorem prod {ι : Type} {s : Finset ι} {v : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, Near (v i)) : Near (fun u => ∏ i ∈ s, v i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih (fun j hj => h _ (mem_insert_of_mem hj)))

theorem agree (hf : Near f) (hg : Near g)
    (e : ∀ u ∈ Set.Ioo (0 : ℝ) 1, f u = g u) : f 0 = g 0 := by
  by_contra hn
  have p := half_pos (abs_pos.mpr (sub_ne_zero.mpr hn))
  obtain ⟨a,ha,hf'⟩ := hf _ p
  obtain ⟨b,hb,hg'⟩ := hg _ p
  have s := lt_min (lt_min ha hb) (zero_lt_one : (0 : ℝ) < 1)
  obtain ⟨u,hu,hs⟩ := exists_between s
  obtain ⟨hab,h1⟩ := lt_min_iff.mp hs
  have h2 := hf' u hu (lt_min_iff.mp hab).1
  rw [abs_sub_comm, e u ⟨hu,h1⟩] at h2
  have h3 := hg' u hu (lt_min_iff.mp hab).2
  have t := abs_add_le (f 0 - g u) (g u - g 0)
  rw [sub_add_sub_cancel] at t
  linarith

end Near
end

section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

/-- Roles 0, 1, 2, 3 stand for T, Y, A, B, respectively. -/
abbrev R := Fin 4
theorem four (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
theorem three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega
theorem two (i : Fin 2) : i = 0 ∨ i = 1 := by omega

abbrev X := R → Bool
abbrev Noise (k : ℕ) := Fin k → Bool
abbrev Wire (k : ℕ) := R ⊕ Fin k
abbrev Net (k : ℕ) := R → List (Wire k)
variable {k : ℕ}

/-- The chance of true is (1 + number of true inputs) / 6, capped at 5/6. -/
def table (p : List (Wire k)) (z : Wire k → Bool) (b : Bool) : ℚ :=
  let w := min 4 (p.filter z).length
  if b then ((w : ℚ) + 1) / 6 else (5 - (w : ℚ)) / 6

theorem table_pos (p : List (Wire k)) (z : Wire k → Bool) (b : Bool) : 0 < table p z b := by
  have : ((min 4 (p.filter z).length : ℕ) : ℚ) ≤ 4 := by exact_mod_cast min_le_left _ _
  unfold table
  cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> linarith

theorem table_norm (p : List (Wire k)) (z : Wire k → Bool) : ∑ b, table p z b = 1 := by
  simp [table]
  ring

/-- Binary law on the four roles. The right summand of Wire indexes independent
fair bits. When d is true, the treatment table is replaced by a point mass at true. -/
def tiny (p : Net k) (d : Bool) (x : X) : ℚ :=
  ∑ h : Noise k, (∏ _ : Fin k, (1 / 2 : ℚ)) *
    ∏ i : R, if d = true ∧ i = 0 then (if x i then 1 else 0)
             else table (p i) (Sum.elim x h) (x i)

def failsTest (p : Net k) : Prop :=
  F.eval (tiny p false) (fun _ => true) ≠ marg (tiny p true) {1} (fun _ => true)

instance (p : Net k) : Decidable (failsTest p) := by unfold failsTest; infer_instance
end

section
noncomputable section
set_option maxHeartbeats 1000000
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n} {m : Fin n → ℕ}
abbrev State {n : ℕ} (m : Fin n → ℕ) := ∀ i, Fin (m i)
abbrev Read {n : ℕ} (r : R → Fin n) (m : Fin n → ℕ) := ∀ j, Fin (m (r j)) ≃ Bool

def view (e : Read r m) (z : State m) : X := fun i => e i (z (r i))

def project (e : Read r m) (f : State m → ℝ) (x : X) : ℝ :=
  ∑ z ∈ univ.filter (fun z => view e z = x), f z

theorem marg_project (e : Read r m) (f : State m → ℝ) (s : Finset R) (z : State m) :
    marg (project e f) s (view e z) = marg f (s.image r) z := by
  unfold marg project
  refine Eq.trans ?_ (sum_fiberwise _ (view e) f)
  rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  split_ifs with hx
  · congr 1
    ext w
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun h => ⟨?_, h⟩, And.right⟩
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (e j).injective ((congrFun h j).trans (hx j hj))
  · symm
    apply sum_eq_zero
    intro w hw
    obtain ⟨hw', rfl⟩ := mem_filter.mp hw
    simp only [mem_filter] at hw'
    exact (hx (fun j hj => congrArg (e j) ((hw').2 _ (mem_image_of_mem r hj)))).elim

theorem view_update (hr : Function.Injective r) (e : Read r m)
    (z : State m) (j : R) (v : Fin (m (r j))) :
    view e (Function.update z (r j) v) = Function.update (view e z) j (e j v) := by
  funext l
  by_cases h : l = j
  · subst l; simp [view]
  simp [view, Function.update_of_ne h, Function.update_of_ne (hr.ne h)]

theorem off_view (hr : Function.Injective r) (e : Read r m)
    (z : State m) (s : Finset R) (f : X → ℝ) :
    ∑ w ∈ off (s.image r) z, f (view e w) = ∑ x ∈ off s (view e z), f x := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert j s hj ih =>
    rw [image_insert, sum_off_insert (by simpa [hr.eq_iff] using hj), sum_off_insert hj]
    rw [← ih (fun x => ∑ v, f (Function.update x j v))]
    refine sum_congr rfl fun w _ => ?_
    exact Fintype.sum_equiv (e j) _ _ fun v => by simp [view_update hr]

/-- Evaluation commutes with projecting a law onto the bound binary roles. -/
theorem eval_view (hr : Function.Injective r) (e : Read r m) (f : State m → ℝ)
    (z : State m) (A : Formula R) :
    (A.map r).eval f z = A.eval (project e f) (view e z) := by
  induction A generalizing z with
  | prob j s =>
    simp only [Formula.map, Formula.eval_prob, cond, marg_project, image_union, image_singleton]
  | mul a b ha hb => simp only [Formula.map, Formula.eval_mul, ha, hb]
  | div a b ha hb => simp only [Formula.map, Formula.eval_div, ha, hb]
  | sum s a ha =>
    simp only [Formula.map, Formula.eval_sum, ha]
    exact off_view hr e z s _

theorem eval_cts (f : ℝ → X → ℝ) (hf : ∀ x, Near (fun u => f u x))
    (hp : ∀ x, 0 < f 0 x) (a : Formula R) (x : X) :
    Near (fun u => a.eval (f u) x) ∧ 0 < a.eval (f 0) x := by
  have cm (s : Finset R) (y : X) : Near (fun u => marg (f u) s y) :=
    Near.sum (fun i _ => hf i)
  have pm (s : Finset R) (y : X) : 0 < marg (f 0) s y :=
    marg_pos (fun i => (hp i).le) (f := f 0) s (hp y)
  induction a generalizing x with
  | prob v s =>
    exact ⟨(cm ({v} ∪ s) x).div (cm s x) (pm s x).ne', div_pos (pm _ x) (pm _ x)⟩
  | mul a b ha hb =>
    exact ⟨(ha x).1.mul (hb x).1, mul_pos (ha x).2 (hb x).2⟩
  | div a b ha hb =>
    exact ⟨(ha x).1.div (hb x).1 (hb x).2.ne', div_pos (ha x).2 (hb x).2⟩
  | sum s a ha =>
    rw [Formula.eval_sum]
    constructor
    · simp only [Formula.eval_sum]
      exact Near.sum fun y _ => (ha y).1
    · exact sum_pos (fun y _ => (ha y).2) ⟨x, by simp⟩

/-- Conditional tables which can have zero entries. We mix each table with
a uniform distribution, keeping the same parents. -/
structure Kernel (G : Graph (Fin n)) (m : Fin n → ℕ) where
  c : ∀ i, State m → Fin (m i) → ℝ
  loc : ∀ i x y, (∀ j ∈ G i, x j = y j) → c i x = c i y
  nn : ∀ i x v, 0 ≤ c i x v
  norm : ∀ i x, ∑ v, c i x v = 1

namespace Kernel
variable (K : Kernel G m)
def blend (u : ℝ) (i : Fin n) (x : State m) (v : Fin (m i)) :=
  (1 - u) * K.c i x v + u / (m i : ℝ)

def smooth (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) : Model G (fun i => Fin (m i)) where
  cpt := K.blend u
  local_ i x y h := by funext v; rw [blend, blend, K.loc i x y h]
  pos i x v := by
    have hm : 0 < (m i : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt v.isLt
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu.2.le) (K.nn _ _ _))
      (div_pos hu.1 hm)
  norm i x := by
    have hm : 0 < (m i : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (x i).isLt
    simp only [blend, sum_add_distrib, ← mul_sum, K.norm, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hm.ne']
    ring

def law (t : Fin n) (x : State m) (d : Bool) (u : ℝ) (z : State m) :=
  ∏ i, if d = true ∧ i = t then (if z i = x i then 1 else 0)
       else K.blend u i z (z i)

theorem law_do (t : Fin n) (x : State m) (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    K.law t x true u = (K.smooth u hu).doJoint {t} x := by
  funext z
  unfold law Model.doJoint
  rw [← prod_sdiff (singleton_subset_iff.mpr (mem_univ t))]
  simp only [prod_singleton, true_and, ite_true, forall_eq, mem_singleton]
  have eq : (∏ i ∈ univ \ {t}, if i = t then (if z i = x i then (1 : ℝ) else 0)
             else K.blend u i z (z i)) = ∏ i ∈ univ \ {t}, K.blend u i z (z i) := by
    refine prod_congr rfl fun i hi => ite_eq_right ?_
    simpa using (mem_sdiff.mp hi).2
  rw [eq]
  by_cases h : z t = x t <;> simp [h, smooth]

theorem law_cts (t : Fin n) (x : State m) (d : Bool) (e : Read r m) (y : X) :
    Near fun u => project e (K.law t x d u) y := by
  unfold project law
  apply Near.sum
  intro z _
  apply Near.prod
  intro i _
  by_cases h : d = true ∧ i = t
  · simp only [ite_eq_left h]
    exact Near.const _
  simp only [ite_eq_right h, blend, sub_eq_add_neg, div_eq_mul_inv]
  have neg : Near (fun u => -u) := by simpa using (Near.const (-1)).mul Near.param
  exact (((Near.const _).add neg).mul (Near.const _)).add (Near.param.mul (Near.const _))

/-- When the projected observational law has full support, validity extends to
the limiting tables. Every denominator of the projected formula stays positive at zero. -/
theorem transfer (hr : Function.Injective r) (e : Read r m)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) (x : State m)
    (hp : ∀ y, 0 < project e (K.law (r 0) x false 0) y) :
    F.eval (project e (K.law (r 0) x false 0)) (view e x) =
      marg (project e (K.law (r 0) x true 0)) {1} (view e x) := by
  have hc := (eval_cts _ (K.law_cts (r 0) x false e) hp F (view e x)).1
  have hd : Near (fun u => marg (project e (K.law (r 0) x true u)) {1} (view e x)) :=
    Near.sum fun i _ => K.law_cts _ _ _ e i
  apply hc.agree hd
  intro u hu
  rw [← eval_view hr, marg_project, image_singleton, K.law_do _ _ _ hu]
  have eq : K.law (r 0) x false u = (K.smooth u hu).joint := by
    funext z; simp [law, smooth, Model.joint]
  rw [eq]
  exact hv m (K.smooth u hu) x
end Kernel
end
end

section
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
variable {n k : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

def seen (r : R → Fin n) := univ.image r

theorem visible (r : R → Fin n) (j : R) : r j ∈ seen r := mem_image_of_mem r (mem_univ j)

/-- A nonempty directed path whose internal vertices are outside the four roles. -/
inductive Feed (G : Graph (Fin n)) (r : R → Fin n) (s : Fin n) : Fin n → Prop
  | one {i} : s ∈ G i → Feed G r s i
  | next {j i} : Feed G r s j → j ∉ seen r → j ∈ G i → Feed G r s i

theorem Feed.last {s i : Fin n} (h : Feed G r s i) :
    ∃ j ∈ G i, s = j ∨ (j ∉ seen r ∧ Feed G r s j) := by
  cases h with
  | one h => exact ⟨_,h,.inl rfl⟩
  | next h a b => exact ⟨_,b,.inr ⟨a,h⟩⟩

/-- Directed edges of the projection. -/
abbrev D (G : Graph (Fin n)) (r : R → Fin n) (a b : R) := Feed G r (r a) (r b)

/-- A hidden common source feeding two roles. -/
def H (G : Graph (Fin n)) (r : R → Fin n) (a b : R) :=
  ∃ u ∉ seen r, Feed G r u (r a) ∧ Feed G r u (r b)

/-- The nodes supplying the independent bits. Several bits may start at
the same hidden node. At each hidden node, a separate register for every source
allows paths to overlap without interfering. -/
structure Bus (G : Graph (Fin n)) (r : R → Fin n) (k : ℕ) where
  inj : Function.Injective r
  root : Fin k → Fin n
  hidden : ∀ l, root l ∉ seen r

namespace Bus
variable (b : Bus G r k)

def src (w : Wire k) := Sum.elim r b.root w

abbrev Reg (k : ℕ) := Wire k → Bool

def size (_b : Bus G r k) (i : Fin n) : ℕ :=
  if i ∈ seen r then Fintype.card Bool else Fintype.card (Reg k)

def extBit (i : Fin n) (hi : i ∈ seen r) : Fin (b.size i) ≃ Bool :=
  (Fintype.equivFinOfCardEq (by simp [size, hi])).symm

def memBit (i : Fin n) (hi : i ∉ seen r) : Fin (b.size i) ≃ Reg k :=
  (Fintype.equivFinOfCardEq (by simp [size, hi])).symm

def reader : Read r b.size := fun j => b.extBit _ (visible r j)

def index (r : R → Fin n) (i : Fin n) (hi : i ∈ seen r) : R := (mem_image.mp hi).choose
theorem index_r (hr : Function.Injective r) (j : R) (h : r j ∈ seen r) :
    index r (r j) h = j := hr (mem_image.mp h).choose_spec.2

def outBit (x : State b.size) (i : Fin n) (w : Wire k) : Bool :=
  if hi : i ∈ seen r then b.extBit i hi (x i) else b.memBit i hi (x i) w

open Classical in

/-- To read a source, choose a parent on a path from it, if one exists. -/
def input (x : State b.size) (i : Fin n) (w : Wire k) : Bool :=
  if h : Feed G r (b.src w) i then b.outBit x h.last.choose w else false

theorem input_loc (i : Fin n) (x y : State b.size) (he : ∀ j ∈ G i, x j = y j) :
    b.input x i = b.input y i := by
  funext w
  unfold input
  split
  next h => simp only [outBit, he _ h.last.choose_spec.1]
  rfl

open Classical in

/-- Intended contents of a hidden node given all source values z. -/
def packet (z : Reg k) (i : Fin n) (w : Wire k) : Bool :=
  if b.src w = i ∨ Feed G r (b.src w) i then z w else false

def encode (z : Reg k) : State b.size := fun i =>
  if hi : i ∈ seen r then (b.extBit i hi).symm (z (.inl (index r i hi)))
  else (b.memBit i hi).symm (b.packet z i)

theorem enc_vis (z : Reg k) (j : R) :
    b.reader j (b.encode z (r j)) = z (.inl j) := by
  simp [reader, encode, visible, index_r b.inj]

theorem enc_hid (z : Reg k) (i : Fin n) (hi : i ∉ seen r) :
    b.memBit i hi (b.encode z i) = b.packet z i := by
  simp [encode, hi]

theorem recovered (z : Reg k) (w : Wire k) :
    b.outBit (b.encode z) (b.src w) w = z w := by
  cases w with
  | inl j =>
    change b.outBit (b.encode z) (r j) (.inl j) = _
    rw [outBit, dite_eq_left (visible r j)]
    exact b.enc_vis z j
  | inr l =>
    change b.outBit (b.encode z) (b.root l) (.inr l) = _
    rw [outBit, dite_eq_right (b.hidden l), b.enc_hid _ _ (b.hidden l)]
    simp [packet, src]

theorem copied (z : Reg k) (i : Fin n) (w : Wire k) (h : Feed G r (b.src w) i) :
    b.input (b.encode z) i w = z w := by
  unfold input
  rw [dite_eq_left h]
  rcases h.last.choose_spec.2 with eq | ⟨hi,hf⟩
  · rw [← eq, b.recovered]
  · rw [outBit, dite_eq_right hi, b.enc_hid z _ hi, packet, ite_eq_left (.inr hf)]

theorem transmitted (z : Reg k) (i : Fin n) (w : Wire k) (h : b.src w ≠ i) :
    b.packet z i w = b.input (b.encode z) i w := by
  by_cases hf : Feed G r (b.src w) i
  · rw [b.copied _ _ _ hf, packet, ite_eq_left (.inr hf)]
  simp [packet, h, hf, input]

/-- Sample a fresh fair bit at its source. Everywhere else copy the input. -/
def bitLaw (i : Fin n) (x : State b.size) (w : Wire k) (v : Bool) : ℝ :=
  if b.src w = i then 1/2 else if v = b.input x i w then 1 else 0

def cpt (p : Net k) (i : Fin n) (x : State b.size) (v : Fin (b.size i)) : ℝ :=
  if hi : i ∈ seen r then
    (table (p (index r i hi)) (b.input x i) (b.extBit i hi v) : ℝ)
  else ∏ w, b.bitLaw i x w (b.memBit i hi v w)

def build (p : Net k) : Kernel G b.size where
  c := b.cpt p
  loc i x y he := by
    funext v
    simp only [cpt, bitLaw, b.input_loc i x y he]
  nn i x v := by
    unfold cpt
    split
    · exact (Rat.cast_pos.mpr (table_pos _ _ _)).le
    · apply prod_nonneg; intro w _
      unfold bitLaw
      split_ifs <;> norm_num
  norm i x := by
    by_cases hi : i ∈ seen r
    · simp only [cpt, dite_eq_left hi]
      rw [← Rat.cast_sum, Equiv.sum_comp (b.extBit i hi), table_norm, Rat.cast_one]
    · simp only [cpt, dite_eq_right hi]
      rw [Equiv.sum_comp (b.memBit i hi) (fun z => ∏ w, b.bitLaw i x w (z w)),
        ← Fintype.prod_sum (b.bitLaw i x)]
      refine prod_eq_one fun w _ => ?_
      unfold bitLaw
      by_cases h : b.src w = i
      · norm_num [h]
      simp [h]


def base := b.encode (fun _ => true)

def mass (p : Net k) (d : Bool) (x : State b.size) (i : Fin n) : ℝ :=
  if d = true ∧ i = r 0 then (if x i = b.base i then 1 else 0)
  else b.cpt p i x (x i)

theorem law_mass (p : Net k) (d : Bool) (x : State b.size) :
    (b.build p).law (r 0) b.base d 0 x = ∏ i, b.mass p d x i := by
  simp only [Kernel.law, Kernel.blend, zero_div, add_zero, sub_zero, one_mul, build, mass]

theorem mass_hidden (p : Net k) (d : Bool) (x : State b.size)
    (i : Fin n) (hi : i ∉ seen r) :
    b.mass p d x i = ∏ w, b.bitLaw i x w (b.memBit i hi (x i) w) := by
  have ne : i ≠ r 0 := by rintro rfl; exact hi (visible _ _)
  simp [mass, ne, cpt, hi]

/-- Induction in causal order shows that every nonzero summand is an encoding. -/
theorem support (ac : Acyclic G) (p : Net k) (d : Bool) (x : State b.size)
    (hx : (b.build p).law (r 0) b.base d 0 x ≠ 0) :
    x = b.encode (fun w => b.outBit x (b.src w) w) := by
  let z := fun w => b.outBit x (b.src w) w
  rw [b.law_mass, prod_ne_zero_iff] at hx
  obtain ⟨rank,hrank⟩ := ac
  change x = b.encode z
  funext i
  induction i using (measure rank).wf.induction with
  | h i ih =>
    by_cases hi : i ∈ seen r
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      apply (b.reader j).injective
      rw [b.enc_vis]
      change _ = b.outBit x (r j) (.inl j)
      rw [outBit, dite_eq_left hi]
      rfl
    · have h := hx i (mem_univ _)
      rw [b.mass_hidden _ _ _ _ hi, prod_ne_zero_iff] at h
      apply (b.memBit i hi).injective
      rw [b.enc_hid _ _ hi]
      funext w
      by_cases hs : b.src w = i
      · rw [packet, ite_eq_left (.inl hs)]
        change _ = b.outBit x (b.src w) w
        rw [hs, outBit, dite_eq_right hi]
      · have hn := h w (mem_univ _)
        rw [bitLaw, ite_eq_right hs] at hn
        rw [b.transmitted _ _ _ hs, ← b.input_loc i x (b.encode z)
          (fun j hj => ih j (hrank i j hj))]
        by_contra hh
        exact hn (ite_eq_right hh)

/-- The product of all hidden tables on an encoding pays one factor of 1/2
per fresh bit. All other registers are deterministic. -/
theorem cost (p : Net k) (d : Bool) (z : Reg k) :
    ∏ i ∈ univ \ seen r, b.mass p d (b.encode z) i = ∏ _ : Fin k, (1 / 2 : ℝ) := by
  have aux (i : Fin n) (hi : i ∈ univ \ seen r) :
      b.mass p d (b.encode z) i = ∏ w : Wire k, if b.src w = i then (1/2 : ℝ) else 1 := by
    have hid := (mem_sdiff.mp hi).2
    rw [b.mass_hidden _ _ _ _ hid, b.enc_hid _ _ hid]
    refine prod_congr rfl fun w _ => ?_
    by_cases hs : b.src w = i
    · simp [bitLaw, hs]
    simp [bitLaw, hs, b.transmitted z i w hs]
  rw [prod_congr rfl aux, Finset.prod_comm, Fintype.prod_sum_type]
  have a (j : R) : r j ∉ univ \ seen r := fun h => (mem_sdiff.mp h).2 (visible r j)
  have c (l : Fin k) : b.root l ∈ univ \ seen r := mem_sdiff.mpr ⟨mem_univ _, b.hidden _⟩
  simp [src, prod_ite_eq, a, c]

def Fits (p : Net k) : Prop := ∀ j, ∀ w ∈ p j, Feed G r (b.src w) (r j)

theorem mass_vis (p : Net k) (hp : b.Fits p) (d : Bool) (z : Reg k) (j : R) :
    b.mass p d (b.encode z) (r j) =
    ((if d = true ∧ j = 0 then (if z (.inl j) then 1 else 0)
      else table (p j) z (z (.inl j)) : ℚ) : ℝ) := by
  have eq : b.encode z (r j) = b.base (r j) ↔ z (.inl j) = true := by
    rw [← (b.reader j).injective.eq_iff, base, b.enc_vis, b.enc_vis]
  have h := List.filter_congr (l := p j) (fun w hw => b.copied z (r j) w (hp j w hw))
  simp only [mass, b.inj.eq_iff, eq, cpt, dite_eq_left (visible r j), index_r b.inj]
  have hv : b.extBit (r j) (visible r j) (b.encode z (r j)) = z (.inl j) := b.enc_vis _ _
  simp only [hv, table, h, apply_ite Rat.cast, Rat.cast_zero, Rat.cast_one]

/-- Exactly one contributing state per assignment of the fresh bits suffices
for each fixed role assignment, both before and after intervention. -/
theorem marginal (ac : Acyclic G) (p : Net k) (hp : b.Fits p) (d : Bool) :
    project b.reader ((b.build p).law (r 0) b.base d 0) = fun y => (tiny p d y : ℝ) := by
  funext y
  let f := fun h : Noise k => b.encode (Sum.elim y h)
  have vf (h : Noise k) : view b.reader (f h) = y := funext fun j => b.enc_vis _ j
  have hf : Function.Injective f := by
    intro h h' hh
    funext l
    have he := congrArg (fun x => b.outBit x (b.src (.inr l)) (.inr l)) hh
    simpa only [f, b.recovered, Sum.elim_inr] using he
  unfold project
  have sub : univ.image f ⊆ univ.filter (fun z => view b.reader z = y) := by
    intro z hz
    obtain ⟨h,_,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_univ _, vf _⟩
  rw [← sum_subset sub, sum_image hf.injOn, tiny, Rat.cast_sum]
  · refine sum_congr rfl fun h _ => ?_
    rw [b.law_mass, ← prod_sdiff (subset_univ (seen r)), b.cost, seen, prod_image b.inj.injOn,
      Rat.cast_mul, Rat.cast_prod, Rat.cast_prod]
    simp only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    congr 1
    exact prod_congr rfl fun j _ => b.mass_vis p hp d (Sum.elim y h) j
  · intro x hx hno
    by_contra hn
    have ex := b.support ac p d x hn
    have ey := (mem_filter.mp hx).2
    apply hno
    refine mem_image.mpr ⟨fun l => b.outBit x (b.src (.inr l)) (.inr l), mem_univ _, ?_⟩
    refine Eq.trans ?_ ex.symm
    apply congrArg b.encode
    funext w
    cases w with
    | inl j =>
      change y j = b.outBit x (r j) (.inl j)
      rw [outBit, dite_eq_left (visible r j)]
      exact congrFun ey.symm j
    | inr l => rfl

/-- A failed binary test rules out its input paths in every graph with validity. -/
theorem impossible (ac : Acyclic G) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (p : Net k) (hp : b.Fits p) (bad : failsTest p) : False := by
  have pos : ∀ y, 0 < project b.reader ((b.build p).law (r 0) b.base false 0) y := by
    rw [b.marginal ac p hp]
    intro y
    apply Rat.cast_pos.mpr
    apply sum_pos _ univ_nonempty
    intro h _
    apply mul_pos
    · exact prod_pos (fun _ _ => by norm_num)
    · refine prod_pos fun i _ => ?_
      simpa using table_pos (p i) (Sum.elim y h) (y i)
  have he := (b.build p).transfer b.inj b.reader hv b.base pos
  have vb : view b.reader b.base = fun _ => true := funext fun j => b.enc_vis _ j
  rw [b.marginal ac p hp, b.marginal ac p hp, vb, Formula.eval_cast, marg_cast] at he
  exact bad (Rat.cast_injective (α := ℝ) he)
end Bus
end
end

section
set_option maxHeartbeats 4000000

/-- Countermodels are named by the paths they require. For example 02 means
T feeds A and 0h2 means T and A have a hidden common source. The kernel checks
only rational arithmetic for these examples. -/
def net10 : Net 0 := ![[.inl 1], [], [], []]
theorem net10_bad : failsTest net10 := by decide +kernel

def net0h1 : Net 1 := ![[.inr 0], [.inr 0], [], []]
theorem net0h1_bad : failsTest net0h1 := by decide +kernel

def net02_12 : Net 0 := ![[], [], [.inl 0, .inl 1], []]
theorem net02_12_bad : failsTest net02_12 := by decide +kernel

def net02_1h2 : Net 1 := ![[], [.inr 0], [.inl 0, .inr 0], []]
theorem net02_1h2_bad : failsTest net02_1h2 := by decide +kernel

def net0h2_12 : Net 1 := ![[.inr 0], [], [.inr 0, .inl 1], []]
theorem net0h2_12_bad : failsTest net0h2_12 := by decide +kernel

def net0h2_1h2 : Net 2 := ![[.inr 0], [.inr 1], [.inr 0, .inr 1], []]
theorem net0h2_1h2_bad : failsTest net0h2_1h2 := by decide +kernel

def net02_2h3_13 : Net 1 := ![[], [], [.inl 0, .inr 0], [.inr 0, .inl 1]]
theorem net02_2h3_13_bad : failsTest net02_2h3_13 := by decide +kernel

def net02_2h3_1h3 : Net 2 := ![[], [.inr 1], [.inl 0, .inr 0], [.inr 0, .inr 1]]
theorem net02_2h3_1h3_bad : failsTest net02_2h3_1h3 := by decide +kernel

def net0h2_2h3_13 : Net 2 := ![[.inr 0], [], [.inr 0, .inr 1], [.inr 1, .inl 1]]
theorem net0h2_2h3_13_bad : failsTest net0h2_2h3_13 := by decide +kernel

def net0h2_2h3_1h3 : Net 3 := ![[.inr 0], [.inr 2], [.inr 0, .inr 1], [.inr 1, .inr 2]]
theorem net0h2_2h3_1h3_bad : failsTest net0h2_2h3_1h3 := by decide +kernel

def net02_21 : Net 0 := ![[], [.inl 2], [.inl 0], []]
theorem net02_21_bad : failsTest net02_21 := by decide +kernel

def net02_23_31 : Net 0 := ![[], [.inl 3], [.inl 0], [.inl 2]]
theorem net02_23_31_bad : failsTest net02_23_31 := by decide +kernel

def net03_13 : Net 0 := ![[], [], [], [.inl 0, .inl 1]]
theorem net03_13_bad : failsTest net03_13 := by decide +kernel

def net03_1h3 : Net 1 := ![[], [.inr 0], [], [.inl 0, .inr 0]]
theorem net03_1h3_bad : failsTest net03_1h3 := by decide +kernel

def net0h3_13 : Net 1 := ![[.inr 0], [], [], [.inr 0, .inl 1]]
theorem net0h3_13_bad : failsTest net0h3_13 := by decide +kernel

def net0h3_1h3 : Net 2 := ![[.inr 0], [.inr 1], [], [.inr 0, .inr 1]]
theorem net0h3_1h3_bad : failsTest net0h3_1h3 := by decide +kernel

def net03_3h2_12 : Net 1 := ![[], [], [.inr 0, .inl 1], [.inl 0, .inr 0]]
theorem net03_3h2_12_bad : failsTest net03_3h2_12 := by decide +kernel

def net03_3h2_1h2 : Net 2 := ![[], [.inr 1], [.inr 0, .inr 1], [.inl 0, .inr 0]]
theorem net03_3h2_1h2_bad : failsTest net03_3h2_1h2 := by decide +kernel

def net0h3_3h2_12 : Net 2 := ![[.inr 0], [], [.inr 1, .inl 1], [.inr 0, .inr 1]]
theorem net0h3_3h2_12_bad : failsTest net0h3_3h2_12 := by decide +kernel

def net0h3_3h2_1h2 : Net 3 := ![[.inr 0], [.inr 2], [.inr 1, .inr 2], [.inr 0, .inr 1]]
theorem net0h3_3h2_1h2_bad : failsTest net0h3_3h2_1h2 := by decide +kernel

def net03_31 : Net 0 := ![[], [.inl 3], [], [.inl 0]]
theorem net03_31_bad : failsTest net03_31 := by decide +kernel

def net03_32_21 : Net 0 := ![[], [.inl 2], [.inl 3], [.inl 0]]
theorem net03_32_21_bad : failsTest net03_32_21 := by decide +kernel

def net01_03 : Net 0 := ![[], [.inl 0], [], [.inl 0]]
theorem net01_03_bad : failsTest net01_03 := by decide +kernel

def net01_30 : Net 0 := ![[.inl 3], [.inl 0], [], []]
theorem net01_30_bad : failsTest net01_30 := by decide +kernel

def net01_0h3 : Net 1 := ![[.inr 0], [.inl 0], [], [.inr 0]]
theorem net01_0h3_bad : failsTest net01_0h3 := by decide +kernel

def net01_31 : Net 0 := ![[], [.inl 0, .inl 3], [], []]
theorem net01_31_bad : failsTest net01_31 := by decide +kernel

def net01_3h1 : Net 1 := ![[], [.inl 0, .inr 0], [], [.inr 0]]
theorem net01_3h1_bad : failsTest net01_3h1 := by decide +kernel

def net01_12 : Net 0 := ![[], [.inl 0], [.inl 1], []]
theorem net01_12_bad : failsTest net01_12 := by decide +kernel

def net01_13_32 : Net 0 := ![[], [.inl 0], [.inl 3], [.inl 1]]
theorem net01_13_32_bad : failsTest net01_13_32 := by decide +kernel

def net01_02_32 : Net 0 := ![[], [.inl 0], [.inl 0, .inl 3], []]
theorem net01_02_32_bad : failsTest net01_02_32 := by decide +kernel

def net01_02_3h2 : Net 1 := ![[], [.inl 0], [.inl 0, .inr 0], [.inr 0]]
theorem net01_02_3h2_bad : failsTest net01_02_3h2 := by decide +kernel

def net01_0h2_32 : Net 1 := ![[.inr 0], [.inl 0], [.inr 0, .inl 3], []]
theorem net01_0h2_32_bad : failsTest net01_0h2_32 := by decide +kernel

def net01_0h2_3h2 : Net 2 := ![[.inr 0], [.inl 0], [.inr 0, .inr 1], [.inr 1]]
theorem net01_0h2_3h2_bad : failsTest net01_0h2_3h2 := by decide +kernel

def net01_1h2_32 : Net 1 := ![[], [.inl 0, .inr 0], [.inr 0, .inl 3], []]
theorem net01_1h2_32_bad : failsTest net01_1h2_32 := by decide +kernel

def net01_1h2_3h2 : Net 2 := ![[], [.inl 0, .inr 0], [.inr 0, .inr 1], [.inr 1]]
theorem net01_1h2_3h2_bad : failsTest net01_1h2_3h2 := by decide +kernel
end

section
set_option maxHeartbeats 1000000
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

/-- Hypotheses of necessity for a fixed DAG and binding. -/
structure Good (G : Graph (Fin n)) (r : R → Fin n) : Prop where
  ac : Acyclic G
  inj : Function.Injective r
  val : Formula.ValidAll G (F.map r) (r 0) (r 1)

namespace Good
variable (g : Good G r)
include g

theorem no10 (h0 : D G r 1 0) : False := by
  let b : Bus G r 0 := ⟨g.inj, Fin.elim0, fun l => Fin.elim0 l⟩
  refine b.impossible g.ac g.val _ ?_ net10_bad
  intro i w hw
  rcases four i with rfl | rfl | rfl | rfl <;> simp [net10] at hw
  subst w
  exact h0

theorem no0h1 (h0 : H G r 0 1) : False := by
  obtain ⟨u0, hu0, x0, y0⟩ := h0
  let b : Bus G r 1 := ⟨g.inj, ![u0], by
    intro l
    have h : l = 0 := by omega
    subst l
    exact hu0⟩
  refine b.impossible g.ac g.val _ ?_ net0h1_bad
  intro i w hw
  rcases four i with rfl | rfl | rfl | rfl <;> simp [net0h1] at hw <;>
    rcases hw with rfl <;> simp [Bus.src, b] <;> assumption

theorem no02_12 (h0 : D G r 0 2) (h1 : D G r 1 2) : False := by
  let b : Bus G r 0 := ⟨g.inj, Fin.elim0, fun l => Fin.elim0 l⟩
  refine b.impossible g.ac g.val _ ?_ net02_12_bad
  intro i w hw
  rcases four i with rfl | rfl | rfl | rfl <;> simp [net02_12] at hw
  rcases hw with rfl | rfl <;> simp [Bus.src] <;> assumption

theorem no02_1h2 (h0 : D G r 0 2) (h1 : H G r 1 2) : False := by
  obtain ⟨u0, hu0, x0, y0⟩ := h1
  let b : Bus G r 1 := ⟨g.inj, ![u0], by
    intro l
    have h : l = 0 := by omega
    subst l
    exact hu0⟩
  refine b.impossible g.ac g.val _ ?_ net02_1h2_bad
  intro i w hw
  rcases four i with rfl | rfl | rfl | rfl <;> simp [net02_1h2] at hw <;>
    rcases hw with rfl | rfl <;> simp [Bus.src, b] <;> assumption

theorem no0h2_12 (h0 : H G r 0 2) (h1 : D G r 1 2) : False := by
  obtain ⟨u0, hu0, x0, y0⟩ := h0
  let b : Bus G r 1 := ⟨g.inj, ![u0], by
    intro l
    have h : l = 0 := by omega
    subst l
    exact hu0⟩
  refine b.impossible g.ac g.val _ ?_ net0h2_12_bad
  intro i w hw
  rcases four i with rfl | rfl | rfl | rfl <;> simp [net0h2_12] at hw <;>
    rcases hw with rfl | rfl <;> simp [Bus.src, b] <;> assumption

theorem no0h2_1h2 (h0 : H G r 0 2) (h1 : H G r 1 2) : False := by
  obtain ⟨u0, hu0, x0, y0⟩ := h0
  obtain ⟨u1, hu1, x1, y1⟩ := h1
  let b : Bus G r 2 := ⟨g.inj, ![u0, u1], by
    intro l
    rcases two l with rfl | rfl <;> simp <;> assumption⟩
  refine b.impossible g.ac g.val _ ?_ net0h2_1h2_bad
  intro i w hw
  rcases four i with rfl | rfl | rfl | rfl <;> simp [net0h2_1h2] at hw <;>
    rcases hw with rfl | rfl <;> simp [Bus.src, b] <;> assumption

theorem no02_2h3_13 (h0 : D G r 0 2) (h1 : H G r 2 3) (h2 : D G r 1 3) : False := by
  obtain ⟨u0, hu0, x0, y0⟩ := h1
  let b : Bus G r 1 := ⟨g.inj, ![u0], by
    intro l
    have h : l = 0 := by omega
    subst l
    exact hu0⟩
  refine b.impossible g.ac g.val _ ?_ net02_2h3_13_bad
  intro i w hw
  rcases four i with rfl | rfl | rfl | rfl <;> simp [net02_2h3_13] at hw <;>
    rcases hw with rfl | rfl <;> simp [Bus.src, b] <;> assumption

theorem no02_2h3_1h3 (h0 : D G r 0 2) (h1 : H G r 2 3) (h2 : H G r 1 3) : False := by
  obtain ⟨u0, hu0, x0, y0⟩ := h1
  obtain ⟨u1, hu1, x1, y1⟩ := h2
  let b : Bus G r 2 := ⟨g.inj, ![u0, u1], by
    intro l
    rcases two l with rfl | rfl <;> simp <;> assumption⟩
  refine b.impossible g.ac g.val _ ?_ net02_2h3_1h3_bad
  intro i w hw
  rcases four i with rfl | rfl | rfl | rfl <;> simp [net02_2h3_1h3] at hw <;>
    rcases hw with rfl | rfl <;> simp [Bus.src, b] <;> assumption

theorem no0h2_2h3_13 (h0 : H G r 0 2) (h1 : H G r 2 3) (h2 : D G r 1 3) : False := by
  obtain ⟨u0, hu0, x0, y0⟩ := h0
  obtain ⟨u1, hu1, x1, y1⟩ := h1
  let b : Bus G r 2 := ⟨g.inj, ![u0, u1], by
    intro l
    rcases two l with rfl | rfl <;> simp <;> assumption⟩
  refine b.impossible g.ac g.val _ ?_ net0h2_2h3_13_bad
  intro i w hw
  rcases four i with rfl | rfl | rfl | rfl <;> simp [net0h2_2h3_13] at hw <;>
    rcases hw with rfl | rfl <;> simp [Bus.src, b] <;> assumption

theorem no0h2_2h3_1h3 (h0 : H G r 0 2) (h1 : H G r 2 3) (h2 : H G r 1 3) : False := by
  obtain ⟨u0, hu0, x0, y0⟩ := h0
  obtain ⟨u1, hu1, x1, y1⟩ := h1
  obtain ⟨u2, hu2, x2, y2⟩ := h2
  let b : Bus G r 3 := ⟨g.inj, ![u0, u1, u2], by
    intro l
    rcases three l with rfl | rfl | rfl <;> simp <;> assumption⟩
  refine b.impossible g.ac g.val _ ?_ net0h2_2h3_1h3_bad
  intro i w hw
  rcases four i with rfl | rfl | rfl | rfl <;> simp [net0h2_2h3_1h3] at hw <;>
    rcases hw with rfl | rfl <;> simp [Bus.src, b] <;> assumption

theorem no02_21 (h0 : D G r 0 2) (h1 : D G r 2 1) : False := by
  let b : Bus G r 0 := ⟨g.inj, Fin.elim0, fun l => Fin.elim0 l⟩
  refine b.impossible g.ac g.val _ ?_ net02_21_bad
  intro i w hw
  rcases four i with rfl | rfl | rfl | rfl <;> simp [net02_21] at hw <;>
    rcases hw with rfl <;> simp [Bus.src] <;> assumption

theorem no02_23_31 (h0 : D G r 0 2) (h1 : D G r 2 3) (h2 : D G r 3 1) : False := by
  let b : Bus G r 0 := ⟨g.inj, Fin.elim0, fun l => Fin.elim0 l⟩
  refine b.impossible g.ac g.val _ ?_ net02_23_31_bad
  intro i w hw
  rcases four i with rfl | rfl | rfl | rfl <;> simp [net02_23_31] at hw <;>
    rcases hw with rfl <;> simp [Bus.src] <;> assumption

theorem no03_13 (h0 : D G r 0 3) (h1 : D G r 1 3) : False := by
  let b : Bus G r 0 := ⟨g.inj, Fin.elim0, fun l => Fin.elim0 l⟩
  refine b.impossible g.ac g.val _ ?_ net03_13_bad
  intro i w hw
  rcases four i with rfl | rfl | rfl | rfl <;> simp [net03_13] at hw
  rcases hw with rfl | rfl <;> simp [Bus.src] <;> assumption

theorem no03_1h3 (h0 : D G r 0 3) (h1 : H G r 1 3) : False := by
  obtain ⟨u0, hu0, x0, y0⟩ := h1
  let b : Bus G r 1 := ⟨g.inj, ![u0], by
    intro l
    have h : l = 0 := by omega
    subst l
    exact hu0⟩
  refine b.impossible g.ac g.val _ ?_ net03_1h3_bad
  intro i w hw
  rcases four i with rfl | rfl | rfl | rfl <;> simp [net03_1h3] at hw <;>
    rcases hw with rfl | rfl <;> simp [Bus.src, b] <;> assumption

theorem no0h3_13 (h0 : H G r 0 3) (h1 : D G r 1 3) : False := by
  obtain ⟨u0, hu0, x0, y0⟩ := h0
  let b : Bus G r 1 := ⟨g.inj, ![u0], by
    intro l
    have h : l = 0 := by omega
    subst l
    exact hu0⟩
  refine b.impossible g.ac g.val _ ?_ net0h3_13_bad
  intro i w hw
  rcases four i with rfl | rfl | rfl | rfl <;> simp [net0h3_13] at hw <;>
    rcases hw with rfl | rfl <;> simp [Bus.src, b] <;> assumption

theorem no0h3_1h3 (h0 : H G r 0 3) (h1 : H G r 1 3) : False := by
  obtain ⟨u0, hu0, x0, y0⟩ := h0
  obtain ⟨u1, hu1, x1, y1⟩ := h1
  let b : Bus G r 2 := ⟨g.inj, ![u0, u1], by
    intro l
    rcases two l with rfl | rfl <;> simp <;> assumption⟩
  refine b.impossible g.ac g.val _ ?_ net0h3_1h3_bad
  intro i w hw
  rcases four i with rfl | rfl | rfl | rfl <;> simp [net0h3_1h3] at hw <;>
    rcases hw with rfl | rfl <;> simp [Bus.src, b] <;> assumption

theorem no03_3h2_12 (h0 : D G r 0 3) (h1 : H G r 3 2) (h2 : D G r 1 2) : False := by
  obtain ⟨u0, hu0, x0, y0⟩ := h1
  let b : Bus G r 1 := ⟨g.inj, ![u0], by
    intro l
    have h : l = 0 := by omega
    subst l
    exact hu0⟩
  refine b.impossible g.ac g.val _ ?_ net03_3h2_12_bad
  intro i w hw
  rcases four i with rfl | rfl | rfl | rfl <;> simp [net03_3h2_12] at hw <;>
    rcases hw with rfl | rfl <;> simp [Bus.src, b] <;> assumption

theorem no03_3h2_1h2 (h0 : D G r 0 3) (h1 : H G r 3 2) (h2 : H G r 1 2) : False := by
  obtain ⟨u0, hu0, x0, y0⟩ := h1
  obtain ⟨u1, hu1, x1, y1⟩ := h2
  let b : Bus G r 2 := ⟨g.inj, ![u0, u1], by
    intro l
    rcases two l with rfl | rfl <;> simp <;> assumption⟩
  refine b.impossible g.ac g.val _ ?_ net03_3h2_1h2_bad
  intro i w hw
  rcases four i with rfl | rfl | rfl | rfl <;> simp [net03_3h2_1h2] at hw <;>
    rcases hw with rfl | rfl <;> simp [Bus.src, b] <;> assumption

theorem no0h3_3h2_12 (h0 : H G r 0 3) (h1 : H G r 3 2) (h2 : D G r 1 2) : False := by
  obtain ⟨u0, hu0, x0, y0⟩ := h0
  obtain ⟨u1, hu1, x1, y1⟩ := h1
  let b : Bus G r 2 := ⟨g.inj, ![u0, u1], by
    intro l
    rcases two l with rfl | rfl <;> simp <;> assumption⟩
  refine b.impossible g.ac g.val _ ?_ net0h3_3h2_12_bad
  intro i w hw
  rcases four i with rfl | rfl | rfl | rfl <;> simp [net0h3_3h2_12] at hw <;>
    rcases hw with rfl | rfl <;> simp [Bus.src, b] <;> assumption

theorem no0h3_3h2_1h2 (h0 : H G r 0 3) (h1 : H G r 3 2) (h2 : H G r 1 2) : False := by
  obtain ⟨u0, hu0, x0, y0⟩ := h0
  obtain ⟨u1, hu1, x1, y1⟩ := h1
  obtain ⟨u2, hu2, x2, y2⟩ := h2
  let b : Bus G r 3 := ⟨g.inj, ![u0, u1, u2], by
    intro l
    rcases three l with rfl | rfl | rfl <;> simp <;> assumption⟩
  refine b.impossible g.ac g.val _ ?_ net0h3_3h2_1h2_bad
  intro i w hw
  rcases four i with rfl | rfl | rfl | rfl <;> simp [net0h3_3h2_1h2] at hw <;>
    rcases hw with rfl | rfl <;> simp [Bus.src, b] <;> assumption

theorem no03_31 (h0 : D G r 0 3) (h1 : D G r 3 1) : False := by
  let b : Bus G r 0 := ⟨g.inj, Fin.elim0, fun l => Fin.elim0 l⟩
  refine b.impossible g.ac g.val _ ?_ net03_31_bad
  intro i w hw
  rcases four i with rfl | rfl | rfl | rfl <;> simp [net03_31] at hw <;>
    rcases hw with rfl <;> simp [Bus.src] <;> assumption

theorem no03_32_21 (h0 : D G r 0 3) (h1 : D G r 3 2) (h2 : D G r 2 1) : False := by
  let b : Bus G r 0 := ⟨g.inj, Fin.elim0, fun l => Fin.elim0 l⟩
  refine b.impossible g.ac g.val _ ?_ net03_32_21_bad
  intro i w hw
  rcases four i with rfl | rfl | rfl | rfl <;> simp [net03_32_21] at hw <;>
    rcases hw with rfl <;> simp [Bus.src] <;> assumption

theorem no01_03 (h0 : D G r 0 1) (h1 : D G r 0 3) : False := by
  let b : Bus G r 0 := ⟨g.inj, Fin.elim0, fun l => Fin.elim0 l⟩
  refine b.impossible g.ac g.val _ ?_ net01_03_bad
  intro i w hw
  rcases four i with rfl | rfl | rfl | rfl <;> simp [net01_03] at hw <;>
    rcases hw with rfl <;> simp [Bus.src] <;> assumption

theorem no01_30 (h0 : D G r 0 1) (h1 : D G r 3 0) : False := by
  let b : Bus G r 0 := ⟨g.inj, Fin.elim0, fun l => Fin.elim0 l⟩
  refine b.impossible g.ac g.val _ ?_ net01_30_bad
  intro i w hw
  rcases four i with rfl | rfl | rfl | rfl <;> simp [net01_30] at hw <;>
    rcases hw with rfl <;> simp [Bus.src] <;> assumption

theorem no01_0h3 (h0 : D G r 0 1) (h1 : H G r 0 3) : False := by
  obtain ⟨u0, hu0, x0, y0⟩ := h1
  let b : Bus G r 1 := ⟨g.inj, ![u0], by
    intro l
    have h : l = 0 := by omega
    subst l
    exact hu0⟩
  refine b.impossible g.ac g.val _ ?_ net01_0h3_bad
  intro i w hw
  rcases four i with rfl | rfl | rfl | rfl <;> simp [net01_0h3] at hw <;>
    rcases hw with rfl <;> simp [Bus.src, b] <;> assumption

theorem no01_31 (h0 : D G r 0 1) (h1 : D G r 3 1) : False := by
  let b : Bus G r 0 := ⟨g.inj, Fin.elim0, fun l => Fin.elim0 l⟩
  refine b.impossible g.ac g.val _ ?_ net01_31_bad
  intro i w hw
  rcases four i with rfl | rfl | rfl | rfl <;> simp [net01_31] at hw
  rcases hw with rfl | rfl <;> simp [Bus.src] <;> assumption

theorem no01_3h1 (h0 : D G r 0 1) (h1 : H G r 3 1) : False := by
  obtain ⟨u0, hu0, x0, y0⟩ := h1
  let b : Bus G r 1 := ⟨g.inj, ![u0], by
    intro l
    have h : l = 0 := by omega
    subst l
    exact hu0⟩
  refine b.impossible g.ac g.val _ ?_ net01_3h1_bad
  intro i w hw
  rcases four i with rfl | rfl | rfl | rfl <;> simp [net01_3h1] at hw <;>
    rcases hw with rfl | rfl <;> simp [Bus.src, b] <;> assumption

theorem no01_12 (h0 : D G r 0 1) (h1 : D G r 1 2) : False := by
  let b : Bus G r 0 := ⟨g.inj, Fin.elim0, fun l => Fin.elim0 l⟩
  refine b.impossible g.ac g.val _ ?_ net01_12_bad
  intro i w hw
  rcases four i with rfl | rfl | rfl | rfl <;> simp [net01_12] at hw <;>
    rcases hw with rfl <;> simp [Bus.src] <;> assumption

theorem no01_13_32 (h0 : D G r 0 1) (h1 : D G r 1 3) (h2 : D G r 3 2) : False := by
  let b : Bus G r 0 := ⟨g.inj, Fin.elim0, fun l => Fin.elim0 l⟩
  refine b.impossible g.ac g.val _ ?_ net01_13_32_bad
  intro i w hw
  rcases four i with rfl | rfl | rfl | rfl <;> simp [net01_13_32] at hw <;>
    rcases hw with rfl <;> simp [Bus.src] <;> assumption

theorem no01_02_32 (h0 : D G r 0 1) (h1 : D G r 0 2) (h2 : D G r 3 2) : False := by
  let b : Bus G r 0 := ⟨g.inj, Fin.elim0, fun l => Fin.elim0 l⟩
  refine b.impossible g.ac g.val _ ?_ net01_02_32_bad
  intro i w hw
  rcases four i with rfl | rfl | rfl | rfl <;> simp [net01_02_32] at hw <;>
    rcases hw with rfl | rfl <;> simp [Bus.src] <;> assumption

theorem no01_02_3h2 (h0 : D G r 0 1) (h1 : D G r 0 2) (h2 : H G r 3 2) : False := by
  obtain ⟨u0, hu0, x0, y0⟩ := h2
  let b : Bus G r 1 := ⟨g.inj, ![u0], by
    intro l
    have h : l = 0 := by omega
    subst l
    exact hu0⟩
  refine b.impossible g.ac g.val _ ?_ net01_02_3h2_bad
  intro i w hw
  rcases four i with rfl | rfl | rfl | rfl <;> simp [net01_02_3h2] at hw <;>
    rcases hw with rfl | rfl <;> simp [Bus.src, b] <;> assumption

theorem no01_0h2_32 (h0 : D G r 0 1) (h1 : H G r 0 2) (h2 : D G r 3 2) : False := by
  obtain ⟨u0, hu0, x0, y0⟩ := h1
  let b : Bus G r 1 := ⟨g.inj, ![u0], by
    intro l
    have h : l = 0 := by omega
    subst l
    exact hu0⟩
  refine b.impossible g.ac g.val _ ?_ net01_0h2_32_bad
  intro i w hw
  rcases four i with rfl | rfl | rfl | rfl <;> simp [net01_0h2_32] at hw <;>
    rcases hw with rfl | rfl <;> simp [Bus.src, b] <;> assumption

theorem no01_0h2_3h2 (h0 : D G r 0 1) (h1 : H G r 0 2) (h2 : H G r 3 2) : False := by
  obtain ⟨u0, hu0, x0, y0⟩ := h1
  obtain ⟨u1, hu1, x1, y1⟩ := h2
  let b : Bus G r 2 := ⟨g.inj, ![u0, u1], by
    intro l
    rcases two l with rfl | rfl <;> simp <;> assumption⟩
  refine b.impossible g.ac g.val _ ?_ net01_0h2_3h2_bad
  intro i w hw
  rcases four i with rfl | rfl | rfl | rfl <;> simp [net01_0h2_3h2] at hw <;>
    rcases hw with rfl | rfl <;> simp [Bus.src, b] <;> assumption

theorem no01_1h2_32 (h0 : D G r 0 1) (h1 : H G r 1 2) (h2 : D G r 3 2) : False := by
  obtain ⟨u0, hu0, x0, y0⟩ := h1
  let b : Bus G r 1 := ⟨g.inj, ![u0], by
    intro l
    have h : l = 0 := by omega
    subst l
    exact hu0⟩
  refine b.impossible g.ac g.val _ ?_ net01_1h2_32_bad
  intro i w hw
  rcases four i with rfl | rfl | rfl | rfl <;> simp [net01_1h2_32] at hw <;>
    rcases hw with rfl | rfl <;> simp [Bus.src, b] <;> assumption

theorem no01_1h2_3h2 (h0 : D G r 0 1) (h1 : H G r 1 2) (h2 : H G r 3 2) : False := by
  obtain ⟨u0, hu0, x0, y0⟩ := h1
  obtain ⟨u1, hu1, x1, y1⟩ := h2
  let b : Bus G r 2 := ⟨g.inj, ![u0, u1], by
    intro l
    rcases two l with rfl | rfl <;> simp <;> assumption⟩
  refine b.impossible g.ac g.val _ ?_ net01_1h2_3h2_bad
  intro i w hw
  rcases four i with rfl | rfl | rfl | rfl <;> simp [net01_1h2_3h2] at hw <;>
    rcases hw with rfl | rfl <;> simp [Bus.src, b] <;> assumption

end Good
end

section
set_option maxHeartbeats 1000000

section
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}
  {i j t : Fin n} {u v : R}

theorem Feed.pre (h : Feed G r j t) (hid : j ∉ seen r) (hij : i ∈ G j) :
    Feed G r i t := by
  induction h with
  | one e => exact .next (.one hij) hid e
  | next _ a b ih => exact .next ih a b

theorem Feed.less (h : Feed G r i j) (rank : Fin n → ℕ)
    (hr : ∀ x, ∀ y ∈ G x, rank y < rank x) : rank i < rank j := by
  induction h with
  | one e => exact hr _ _ e
  | next _ _ e ih => exact lt_trans ih (hr _ _ e)

theorem Feed.cut (h : Feed (under G {t}) r i j) :
    i ≠ t ∧ Feed G r i j := by
  induction h with
  | one e =>
    obtain ⟨a,b⟩ := mem_sdiff.mp e
    exact ⟨by simpa using b, .one a⟩
  | next _ a b ih => exact ⟨ih.1, .next ih.2 a (mem_sdiff.mp b).1⟩

theorem H.rev (h : H G r u v) : H G r v u := by
  obtain ⟨x,hx,a,b⟩ := h
  exact ⟨x,hx,b,a⟩

theorem H.cut (h : H (under G {t}) r u v) : H G r u v := by
  obtain ⟨x,hx,a,b⟩ := h
  exact ⟨x,hx,a.cut.2,b.cut.2⟩

/-- Mark a role by itself and a hidden node by each role it feeds. -/
def Mark (G : Graph (Fin n)) (r : R → Fin n) (i : Fin n) (u : R) :=
  r u = i ∨ (i ∉ seen r ∧ Feed G r i (r u))

theorem Mark.up (h : Mark G r j u) (e : i ∈ G j) : Feed G r i (r u) := by
  rcases h with rfl | ⟨hj,h⟩
  · exact .one e
  exact h.pre hj e

theorem Mark.unique (hr : Function.Injective r) (h : Mark G r (r v) u) : u = v :=
  h.elim (fun h => hr h) (fun h' => (h'.1 (visible _ _)).elim)

def Region (G : Graph (Fin n)) (r : R → Fin n) (A : R → Prop) (i : Fin n) :=
  ∃ a, A a ∧ Mark G r i a

/-- A parent-closed set of roles covers the ancestral set by its marked nodes. -/
theorem region_anc {A : R → Prop} (cl : ∀ a b, D G r a b → A b → A a)
    {S : Finset (Fin n)} (ini : ∀ j ∈ S, Region G r A j) :
    ∀ j ∈ ancestors G S, Region G r A j := by
  unfold ancestors
  generalize Fintype.card (Fin n) = k
  induction k with
  | zero => exact ini
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro x hx
    rcases mem_union.mp hx with prev | top
    · exact ih x prev
    simp only [mem_filter] at top
    obtain ⟨y,hy,e⟩ := top.2
    obtain ⟨a,ha,h⟩ := ih y hy
    by_cases vis : x ∈ seen r
    · obtain ⟨b,_,rfl⟩ := mem_image.mp vis
      exact ⟨b,cl b a (h.up e) ha,.inl rfl⟩
    exact ⟨a,ha,.inr ⟨vis,h.up e⟩⟩

theorem no_ancestor (hr : Function.Injective r) (A : R → Prop)
    (hu : ¬ A u) (hv : A v) (cl : ∀ a b, D G r a b → A b → A a) :
    r u ∉ ancestors G {r v} := by
  intro h
  obtain ⟨a,ha,hm⟩ := region_anc cl (S := {r v})
    (by intro j hj; rw [mem_singleton] at hj; exact ⟨v,hv,.inl hj.symm⟩) _ h
  exact hu ((hm.unique hr) ▸ ha)

theorem sep_dir {x y : Fin n} {Z : Finset (Fin n)} (paint : Fin n → Prop)
    (diff : paint x ≠ paint y)
    (eq : ∀ i j, i ∉ Z → j ∉ Z →
      moralAdj G (ancestors G ({x} ∪ {y} ∪ Z)) i j → paint i = paint j) :
    DSepDir G {x} {y} Z := by
  let A := ancestors G ({x} ∪ {y} ∪ Z)
  have reach (k : ℕ) : ∀ i ∈ (addNeighbours G A Z)^[k] ({x} \ Z),
      i ∉ Z ∧ paint x = paint i := by
    induction k with
    | zero =>
      intro i hi
      have ⟨a,b⟩ := mem_sdiff.mp hi
      exact ⟨b, congrArg paint (mem_singleton.mp a).symm⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro i hi
      rcases mem_union.mp hi with old | step
      · exact ih i old
      simp only [mem_filter] at step
      obtain ⟨ni,j,hj,he⟩ := step.2
      exact ⟨ni, (ih j hj).2.trans (eq j i (ih j hj).1 ni he)⟩
  apply disjoint_left.mpr
  intro i hi hy
  have hy' := mem_singleton.mp (mem_sdiff.mp hy).1
  exact diff ((reach _ i hi).2.trans (congrArg paint hy'))

/-- Lift a two-coloring of the roles in A to the ancestral moral graph.
Shared hidden sources require equal colors. Directed edges require equal colors
when their tail is outside the conditioning set. Thus even a step across two
parents of a conditioned child preserves color. -/
theorem split_graph (hr : Function.Injective r) (A c : R → Prop)
    {Z : Finset R} (hu : A u) (hv : A v) (hz : ∀ j ∈ Z, A j)
    (hd : c u ≠ c v)
    (cl : ∀ a b, D G r a b → A b → A a)
    (de : ∀ a b, D G r a b → A b → a ∉ Z → c a = c b)
    (bi : ∀ a b, H G r a b → A a → A b → c a = c b) :
    DSep G {r u} {r v} (Z.image r) := by
  let P := fun i => ∃ j, A j ∧ Mark G r i j ∧ c j
  have col {x a} (ha : A a) (h : Mark G r x a) : P x = c a := by
    apply propext
    refine ⟨?_, fun hc => ⟨a,ha,h,hc⟩⟩
    rintro ⟨b,hb,hm,hc⟩
    have e : c b = c a := by
      rcases h with rfl | ⟨nn,hf⟩
      · rw [hm.unique hr]
      rcases hm with rfl | ⟨_,hf'⟩
      · exact (nn (visible _ _)).elim
      exact bi b a ⟨x,nn,hf',hf⟩ hb ha
    exact e ▸ hc
  let S : Finset (Fin n) := {r u} ∪ {r v} ∪ Z.image r
  have ini : ∀ j ∈ S, Region G r A j := by
    intro j hj
    rcases mem_union.mp hj with a | b
    · rcases mem_union.mp a with a | a
      · exact ⟨u,hu,.inl (mem_singleton.mp a).symm⟩
      · exact ⟨v,hv,.inl (mem_singleton.mp a).symm⟩
    obtain ⟨l,hl,rfl⟩ := mem_image.mp b
    exact ⟨l,hz _ hl,.inl rfl⟩
  have edge {x y} (hy : y ∈ ancestors G S) (nx : x ∉ Z.image r) (e : x ∈ G y) :
      P x = P y := by
    obtain ⟨a,ha,hm⟩ := region_anc cl ini y hy
    rw [col ha hm]
    by_cases vis : x ∈ seen r
    · obtain ⟨l,_,rfl⟩ := mem_image.mp vis
      rw [col (cl l a (hm.up e) ha) (.inl rfl)]
      exact de l a (hm.up e) ha (fun h => nx (mem_image_of_mem r h))
    exact col ha (.inr ⟨vis, hm.up e⟩)
  have eq : ∀ i j, i ∉ Z.image r → j ∉ Z.image r → moralAdj G (ancestors G S) i j →
      P i = P j := by
    rintro i j ni nj ⟨hi,hj,e | e | ⟨k,hk,e,f⟩⟩
    · exact (edge hi nj e).symm
    · exact edge hj ni e
    exact (edge hk ni e).trans (edge hk nj f).symm
  have neq : P (r u) ≠ P (r v) := by
    rw [col hu (.inl rfl), col hv (.inl rfl)]
    exact hd
  refine ⟨sep_dir P neq eq, sep_dir P (Ne.symm neq) ?_⟩
  rw [union_comm ({r v} : Finset (Fin n)) {r u}]
  exact eq

end
end

section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
section
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

theorem split_cut (hr : Function.Injective r) (A c : R → Prop)
    {Z : Finset R} {u v : R} (hu : A u) (hv : A v) (hz : ∀ j ∈ Z, A j)
    (hd : c u ≠ c v)
    (cl : ∀ a b, D G r a b → a ≠ 0 → A b → A a)
    (de : ∀ a b, D G r a b → a ≠ 0 → A b → a ∉ Z → c a = c b)
    (bi : ∀ a b, H G r a b → A a → A b → c a = c b) :
    DSep (under G {r 0}) {r u} {r v} (Z.image r) :=
  split_graph hr A c hu hv hz hd
    (fun a b h => cl a b h.cut.2 (fun e => h.cut.1 (congrArg r e)))
    (fun a b h => de a b h.cut.2 (fun e => h.cut.1 (congrArg r e)))
    (fun a b h => bi a b h.cut)

namespace Good
variable (g : Good G r)
include g

theorem not_anc (h : ¬ D G r 0 1) : r 0 ∉ ancestors G {r 1} := by
  let A : R → Prop := ![False, True, D G r 2 1 ∨ D G r 2 3 ∧ D G r 3 1,
    D G r 3 1 ∨ D G r 3 2 ∧ D G r 2 1]
  refine no_ancestor g.inj A (by simp [A]) (by simp [A]) ?_
  intro a b
  rcases four a with rfl | rfl | rfl | rfl <;>
      rcases four b with rfl | rfl | rfl | rfl <;> simp [A]
  · exact h
  · exact fun e => ⟨g.no02_21 e, g.no02_23_31 e⟩
  · exact fun e => ⟨g.no03_31 e, g.no03_32_21 e⟩
  all_goals grind only

omit g in
theorem bi_order (A c : R → Prop)
    (f : ∀ a b, a < b → H G r a b → A a → A b → c a = c b) :
    ∀ a b, H G r a b → A a → A b → c a = c b := by
  intro a b h ha hb
  rcases lt_trichotomy a b with e | e | e
  · exact f _ _ e h ha hb
  · rw [e]
  exact (f _ _ e h.rev hb ha).symm

/-- With no projected T to Y edge, color T and the colliders reachable from T
through A and B. The forbidden collider paths keep Y on the other side. -/
theorem sep_absent (h : ¬ D G r 0 1) :
    DSep G {r 0} {r 1} (image r {2,3}) := by
  let p := D G r 0 2 ∨ H G r 0 2
  let q := D G r 0 3 ∨ H G r 0 3
  let c : R → Prop := ![True,False,p ∨ q ∧ H G r 2 3,q ∨ p ∧ H G r 2 3]
  have a : (D G r 1 2 ∨ H G r 1 2) → ¬ c 2 := by
    rintro (e|e) ((i|i) | ⟨(i|i),j⟩)
    · exact g.no02_12 i e
    · exact g.no0h2_12 i e
    · exact g.no03_3h2_12 i j.rev e
    · exact g.no0h3_3h2_12 i j.rev e
    · exact g.no02_1h2 i e
    · exact g.no0h2_1h2 i e
    · exact g.no03_3h2_1h2 i j.rev e
    · exact g.no0h3_3h2_1h2 i j.rev e
  have b : (D G r 1 3 ∨ H G r 1 3) → ¬ c 3 := by
    rintro (e|e) ((i|i) | ⟨(i|i),j⟩)
    · exact g.no03_13 i e
    · exact g.no0h3_13 i e
    · exact g.no02_2h3_13 i j e
    · exact g.no0h2_2h3_13 i j e
    · exact g.no03_1h3 i e
    · exact g.no0h3_1h3 i e
    · exact g.no02_2h3_1h3 i j e
    · exact g.no0h2_2h3_1h3 i j e
  refine split_graph g.inj (fun _ => True) c trivial trivial (fun _ _ => trivial)
    (by simp [c]) (fun _ _ _ _ => trivial) ?_ (bi_order _ _ ?_)
  · intro i j
    rcases four i with rfl | rfl | rfl | rfl <;>
      rcases four j with rfl | rfl | rfl | rfl <;> simp [c, -not_or]
    · exact h
    · exact fun e => .inl (.inl e)
    · exact fun e => .inl (.inl e)
    · exact g.no10
    · exact fun e => a (.inl e)
    · exact fun e => b (.inl e)
  · intro i j
    rcases four i with rfl | rfl | rfl | rfl <;>
      rcases four j with rfl | rfl | rfl | rfl <;> simp [c, -not_or]
    · exact g.no0h1
    · exact fun e => .inl (.inr e)
    · exact fun e => .inl (.inr e)
    · exact fun e => a (.inr e)
    · exact fun e => b (.inr e)
    · grind only

/-- With a projected T to Y edge, separate B from T by A and Y. A receives
the color of B exactly when B feeds A or they share a hidden source. -/
theorem sep_b (h : D G r 0 1) :
    DSep G {r 0} {r 3} (image r {2,1}) := by
  let c : R → Prop := ![False,False,D G r 3 2 ∨ H G r 3 2,True]
  refine split_graph g.inj (fun _ => True) c trivial trivial (fun _ _ => trivial)
    (by simp [c]) (fun _ _ _ _ => trivial) ?_ (bi_order _ _ ?_)
  · intro i j
    rcases four i with rfl | rfl | rfl | rfl <;>
      rcases four j with rfl | rfl | rfl | rfl <;> simp [c]
    · exact fun e => ⟨g.no01_02_32 h e, g.no01_02_3h2 h e⟩
    · exact g.no01_03 h
    · exact g.no01_30 h
    · exact g.no01_31 h
    · exact fun e => .inl e
  · intro i j
    rcases four i with rfl | rfl | rfl | rfl <;>
      rcases four j with rfl | rfl | rfl | rfl <;> simp [c]
    · exact fun e => ⟨g.no01_0h2_32 h e, g.no01_0h2_3h2 h e⟩
    · exact g.no01_0h3 h
    · exact fun e => ⟨g.no01_1h2_32 h e, g.no01_1h2_3h2 h e⟩
    · exact fun e => g.no01_3h1 h e.rev
    · exact fun e => .inr e.rev

theorem not_ancA (h : D G r 0 1) (ha : ¬ D G r 0 2) :
    r 0 ∉ ancestors G {r 2} := by
  let A : R → Prop := ![False,False,True,D G r 3 2]
  refine no_ancestor g.inj A (by simp [A]) (by simp [A]) ?_
  intro i j
  rcases four i with rfl | rfl | rfl | rfl <;>
      rcases four j with rfl | rfl | rfl | rfl <;> simp [A]
  · exact ha
  · exact fun e => (g.no01_03 h e).elim
  · exact g.no01_12 h
  · exact g.no01_13_32 h

theorem sep_adjust (h : D G r 0 1) :
    DSep (under G {r 0}) {r 0} {r 1} (image r {2}) := by
  let A : R → Prop := ![True,True,True,D G r 3 2]
  let c : R → Prop := ![True,False,H G r 0 2,H G r 0 2]
  refine split_cut g.inj A c (by simp [A]) (by simp [A]) (by simp [A])
    (by simp [c]) ?_ ?_ (bi_order _ _ ?_)
  · intro i j
    rcases four i with rfl | rfl | rfl | rfl <;>
      rcases four j with rfl | rfl | rfl | rfl <;> simp [A]
    · exact fun e => (g.no01_30 h e).elim
    · exact fun e => (g.no01_31 h e).elim
  · intro i j
    rcases four i with rfl | rfl | rfl | rfl <;>
      rcases four j with rfl | rfl | rfl | rfl <;> simp [A,c]
    · exact g.no10
    · exact fun e f => g.no0h2_12 f e
    · exact fun e f => (g.no01_13_32 h e f).elim
    · exact fun e => (g.no01_30 h e).elim
    · exact fun e => (g.no01_31 h e).elim
  · intro i j
    rcases four i with rfl | rfl | rfl | rfl <;>
      rcases four j with rfl | rfl | rfl | rfl <;> simp [A,c]
    · exact g.no0h1
    · exact fun e => (g.no01_0h3 h e).elim
    · exact fun e f => g.no0h2_1h2 f e
    · exact fun e => (g.no01_3h1 h e.rev).elim

theorem no20 (ha : D G r 0 2) (e : D G r 2 0) : False := by
  obtain ⟨rank, hr⟩ := g.ac
  exact (lt_asymm (ha.less rank hr) (e.less rank hr))

theorem sep_cut (h : D G r 0 1) (ha : D G r 0 2) :
    DSep (under G {r 0}) {r 0} {r 1} (image r ∅) := by
  let A : R → Prop := ![True,True,False,False]
  let c : R → Prop := ![True,False,False,False]
  refine split_cut g.inj A c (by simp [A]) (by simp [A]) (by simp)
    (by simp [c]) ?_ ?_ (bi_order _ _ ?_)
  · intro i j
    rcases four i with rfl | rfl | rfl | rfl <;>
      rcases four j with rfl | rfl | rfl | rfl <;> simp [A]
    · exact g.no20 ha
    · exact g.no02_21 ha
    · exact g.no01_30 h
    · exact g.no01_31 h
  · intro i j
    rcases four i with rfl | rfl | rfl | rfl <;>
      rcases four j with rfl | rfl | rfl | rfl <;> simp [A,c]
    · exact g.no10
    · exact g.no20 ha
    · exact g.no01_30 h
  · intro i j
    rcases four i with rfl | rfl | rfl | rfl <;>
      rcases four j with rfl | rfl | rfl | rfl <;> simp [A,c]
    · exact g.no0h1

theorem sep_A (h : D G r 0 1) (ha : D G r 0 2) :
    DSep G {r 2} {r 1} (image r {0}) := by
  let A : R → Prop := ![True,True,True,False]
  let c : R → Prop := ![True,False,True,False]
  refine split_graph g.inj A c (by simp [A]) (by simp [A]) (by simp [A])
    (by simp [c]) ?_ ?_ (bi_order _ _ ?_)
  · intro i j
    rcases four i with rfl | rfl | rfl | rfl <;>
      rcases four j with rfl | rfl | rfl | rfl <;> simp [A]
    · exact g.no01_30 h
    · exact g.no01_31 h
    · exact g.no01_02_32 h ha
  · intro i j
    rcases four i with rfl | rfl | rfl | rfl <;>
      rcases four j with rfl | rfl | rfl | rfl <;> simp [A,c]
    · exact g.no10
    · exact g.no01_12 h
    · exact g.no02_21 ha
    · exact g.no01_30 h
    · exact g.no01_02_32 h ha
  · intro i j
    rcases four i with rfl | rfl | rfl | rfl <;>
      rcases four j with rfl | rfl | rfl | rfl <;> simp [A,c]
    · exact g.no0h1
    · exact g.no02_1h2 ha

end Good
end

/-- A valid formula must satisfy the first branch when T does not feed Y.
Otherwise, whether T feeds A determines which adjustment branch applies. -/
theorem necessary : Formula.Necessary F C := by
  intro n G ac r hr hv
  have g : Good G r := ⟨ac, hr, hv⟩
  simp [C, Crit.Holds, Mut.graph]
  by_cases h : D G r 0 1
  · refine Or.inr ⟨by simpa using g.sep_b h, ?_⟩
    by_cases ha : D G r 0 2
    · exact Or.inr ⟨by simpa using g.sep_cut h ha, by simpa using g.sep_A h ha⟩
    exact Or.inl ⟨g.not_ancA h ha, by simpa using g.sep_adjust h⟩
  exact Or.inl ⟨g.not_anc h, by simpa using g.sep_absent h⟩
end

end IdTheory.Discovered.Shape58

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape58.F IdTheory.Discovered.Shape58.C :=
  IdTheory.Discovered.Shape58.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape58.F IdTheory.Discovered.Shape58.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape58.necessary

#print axioms IdTheory.Discovered.Shape58.necessary
