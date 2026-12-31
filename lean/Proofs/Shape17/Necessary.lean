import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape17

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b | t) (sum_{t} P(t) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 ∅) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((({T} ⊥ {Y} | {A, B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({T} ⊥ {A, B} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [2, 3] []) (.dsep ⟨[0], []⟩ [0] [1] [2, 3])))
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

theorem oneCase : ∀ i : Fin 1, i = 0 := by decide
theorem twoCases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
theorem threeCases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
theorem fourCases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

/- We work with binary role values in the order T, Y, A, B. A table gives the
mass of each assignment. The second table omits the treatment factor.
It suffices to compare the two expressions at T = Y = 0. -/
abbrev R := Fin 4
abbrev B := Fin 2
abbrev X := R → B
def row (t y a b : B) : X := ![t,y,a,b]

section Table
variable {K : Type} [Field K]

def tab (p : X → K) (t a b : B) := ∑ y, p (row t y a b)
def pt (p : X → K) (t : B) := ∑ b, ∑ a, tab p t a b
def front (p : X → K) := ∑ b, ∑ a, tab p 0 a b / pt p 0 *
    ∑ t, pt p t * (p (row t 0 a b) / tab p t a b)
def target (q : X → K) := ∑ b, ∑ a, q (row 0 0 a b)

end Table

variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}
section Reading
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

abbrev Read (V : Fin n → Type) (r : R → Fin n) := ∀ i, V (r i) ≃ B

def see (e : Read V r) (x : ∀ i, V i) : X := fun a => e a (x (r a))
def project (e : Read V r) (f : (∀ i, V i) → ℝ) (u : X) :=
  ∑ x ∈ univ.filter (fun x => see e x = u), f x

omit [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem see_row (e : Read V r) (x : ∀ i, V i) :
    see e x = row (see e x 0) (see e x 1) (see e x 2) (see e x 3) := by
  funext i
  rcases fourCases i with rfl|rfl|rfl|rfl <;> rfl

omit [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem see_up (hr : Function.Injective r) (e : Read V r) (x : ∀ i, V i)
    (i j : R) (b : B) :
    see e (Function.update x (r i) ((e i).symm b)) j =
      if j = i then b else see e x j := by
  by_cases h : j = i
  · subst j; simp [see]
  · simp [see, Function.update_of_ne (hr.ne h), h]

theorem marg4 (e : Read V r) (f : (∀ i, V i) → ℝ) (x : ∀ i, V i) :
    marg f {r 1, r 2, r 3, r 0} x = project e f (see e x) := by
  unfold marg project
  congr 1
  ext z; simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h
    funext i
    exact congrArg (e i) (h _ (by rcases fourCases i with rfl|rfl|rfl|rfl <;> simp))
  · intro h i hi
    have hh (a : R) := (e a).injective (congrFun h a)
    simp only [Finset.mem_insert, mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> apply hh

theorem msum (e : Read V r) (f : (∀ i, V i) → ℝ) (x : ∀ i, V i)
    (i : R) (S : Finset (Fin n)) (h : r i ∉ S) :
    marg f S x =
      ∑ b, marg f (insert (r i) S) (Function.update x (r i) ((e i).symm b)) := by
  rw [← sum_marg_insert f h x]
  exact (Equiv.sum_comp (e i).symm _).symm

theorem marg3 (hr : Function.Injective r) (e : Read V r) (f : (∀ i, V i) → ℝ)
    (x : ∀ i, V i) :
    marg f {r 2, r 3, r 0} x =
      tab (project e f) (see e x 0) (see e x 2) (see e x 3) := by
  rw [msum e f x 1 _ (by simp [hr.eq_iff])]
  refine sum_congr rfl fun y _ => ?_
  rw [marg4 e, see_row]
  simp [see_up hr]

theorem marg1 (hr : Function.Injective r) (e : Read V r) (f : (∀ i, V i) → ℝ)
    (x : ∀ i, V i) :
    marg f {r 0} x = pt (project e f) (see e x 0) := by
  rw [msum e f x 3 _ (by simp [hr.eq_iff])]
  refine sum_congr rfl fun b _ => ?_
  rw [msum e f _ 2 _ (by simp [hr.eq_iff])]
  refine sum_congr rfl fun a _ => ?_
  rw [marg3 hr e]
  simp [see_up hr]

def cut (r : R → Fin n) (k : ∀ i, (∀ j, V j) → V i → ℝ) (x : ∀ j, V j) :=
  ∏ i ∈ univ \ {r 0}, k i x (x i)

theorem do_read (hr : Function.Injective r) (e : Read V r) (M : Model G V)
    (x : ∀ i, V i) (ht : see e x 0 = 0) (hy : see e x 1 = 0) :
    M.effect (r 0) (r 1) x = target (project e (cut r M.cpt)) := by
  have hd : M.effect (r 0) (r 1) x = marg (cut r M.cpt) {r 1, r 0} x := by
    simp [Model.effect, marg, Model.doJoint, cut, sum_filter, ite_and]
  rw [hd, msum e _ x 3 _ (by simp [hr.eq_iff])]
  refine sum_congr rfl fun b _ => ?_
  rw [msum e _ _ 2 _ (by simp [hr.eq_iff])]
  refine sum_congr rfl fun a _ => ?_
  rw [show ({r 2,r 3,r 1,r 0} : Finset (Fin n)) = {r 1,r 2,r 3,r 0} by
    ext; simp; tauto, marg4 e, see_row]
  simp [see_up hr, ht, hy]

theorem off_one (i : Fin n) (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off {i} x, f z = ∑ v, f (Function.update x i v) := by
  rw [show ({i} : Finset (Fin n)) = insert i ∅ by rfl, sum_off_insert (notMem_empty _), off_empty, sum_singleton]

/- Use the chain rule before taking any limit. This leaves only the treatment
and treatment-mediator margins as denominators. -/
theorem read_F (hr : Function.Injective r) (e : Read V r) (M : Model G V)
    (hg : Acyclic G) (x : ∀ i, V i) (ht : see e x 0 = 0) (hy : see e x 1 = 0) :
    (F.map r).eval M.joint x = front (project e M.joint) := by
  have one (z : ∀ i, V i) : marg M.joint ∅ z = 1 := by
    rw [marg_empty, ← M.doJoint_empty z]
    exact M.sum_doJoint hg _ _
  have hp (z : ∀ i, V i) : marg M.joint {r 3, r 0} z ≠ 0 := by
    rw [← M.doJoint_empty z]
    exact (M.marg_doJoint_pos _ _ _).ne'
  simp only [F, Formula.map, image_insert, image_singleton, image_empty,
    Formula.eval_sum, Formula.eval_mul, Formula.eval_prob, ← off.eq_def]
  rw [sum_off_insert (by simp [hr.eq_iff]), off_one]
  rw [← Equiv.sum_comp (e 3).symm]
  refine sum_congr rfl fun b _ => ?_
  rw [← Equiv.sum_comp (e 2).symm]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_assoc, mul_comm (cond _ {r 2} _ _),
    show ({r 0, r 3} : Finset (Fin n)) = insert (r 3) {r 0} by ext; simp; tauto,
    cond_mul_cond _ _ _ _ _ (hp _), marg3 hr e, marg1 hr e]
  rw [off_one]
  simp only [see_up hr, ht, ite_true, ite_false, show (0:R) ≠ 2 by decide, show (0:R) ≠ 3 by decide, show (3:R) ≠ 2 by decide]
  congr 1
  rw [← Equiv.sum_comp (e 0).symm]
  refine sum_congr rfl fun t _ => ?_
  simp only [cond, one, div_one, union_empty, marg1 hr e,
    show ({r 0, r 2, r 3} : Finset (Fin n)) = {r 2, r 3, r 0} by ext; simp; tauto,
    ← insert_eq, marg3 hr e, marg4 e]
  rw [see_row e (Function.update _ (r 0) _)]
  simp [see_up hr, hy]
  rfl

end Reading


/-- A bound on the variation of a real function near zero from the right. -/
def Stable (f : ℝ → ℝ) : Prop :=
  ∃ δ M : ℝ, 0 < δ ∧ 0 ≤ M ∧ ∀ t, 0 < t → t < δ → |f t - f 0| ≤ M * t

namespace Stable
variable {f g : ℝ → ℝ}

theorem const {a : ℝ} : Stable (fun _ => a) :=
  ⟨1,0,zero_lt_one,le_rfl,by intros; simp⟩

theorem add (hf : Stable f) (hg : Stable g) : Stable (fun t => f t + g t) := by
  obtain ⟨d,M,hd,hm,hf⟩ := hf
  obtain ⟨e,N,he,hn,hg⟩ := hg
  refine ⟨min d e,M+N,lt_min hd he,add_nonneg hm hn,?_⟩
  intro t ht ht'
  obtain ⟨h1,h2⟩ := lt_min_iff.mp ht'
  rw [add_sub_add_comm, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf _ ht h1) (hg _ ht h2))

theorem mul (hf : Stable f) (hg : Stable g) : Stable (fun t => f t * g t) := by
  obtain ⟨d,M,hd,hm,hf⟩ := hf
  obtain ⟨e,N,he,hn,hg⟩ := hg
  refine ⟨min d (min e 1), M * (|g 0| + N) + |f 0| * N, lt_min hd (lt_min he zero_lt_one),
    add_nonneg (mul_nonneg hm (add_nonneg (abs_nonneg _) hn)) (mul_nonneg (abs_nonneg _) hn),?_⟩
  intro t ht ht'
  obtain ⟨h1,h2⟩ := lt_min_iff.mp ht'
  obtain ⟨h2,h3⟩ := lt_min_iff.mp h2
  have hb : |g t| ≤ |g 0| + N := by
    linarith [abs_sub_abs_le_abs_sub (g t) (g 0), hg t ht h2, mul_le_mul_of_nonneg_left h3.le hn]
  rw [show f t * g t - f 0 * g 0 = (f t - f 0) * g t + f 0 * (g t - g 0) by ring,
    add_mul, mul_right_comm M, mul_assoc |f 0|]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul (hf _ ht h1) hb (abs_nonneg _) (mul_nonneg hm ht.le))
    (mul_le_mul_of_nonneg_left (hg _ ht h2) (abs_nonneg _))

theorem stays (hf : Stable f) (hn : f 0 ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ t, 0 < t → t < d → |f 0| / 2 < |f t| := by
  obtain ⟨d,M,hd,hm,hf⟩ := hf
  have hp := abs_pos.mpr hn
  have hm' : 0 < M+1 := by linarith
  refine ⟨min d (|f 0|/2/(M+1)),lt_min hd (div_pos (half_pos hp) hm'),?_⟩
  intro t ht ht'
  obtain ⟨h1,h2⟩ := lt_min_iff.mp ht'
  have h3 := abs_sub_abs_le_abs_sub (f 0) (f t)
  rw [abs_sub_comm] at h3
  linarith [hf t ht h1, (lt_div_iff₀ hm').mp h2]

theorem inv (hf : Stable f) (hn : f 0 ≠ 0) : Stable (fun t => (f t)⁻¹) := by
  obtain ⟨e,he,hg⟩ := hf.stays hn
  obtain ⟨d,M,hd,hm,hf⟩ := hf
  have hp := abs_pos.mpr hn
  have hq := mul_pos (half_pos hp) hp
  refine ⟨min d e,M / (|f 0|/2 * |f 0|),lt_min hd he,div_nonneg hm hq.le,?_⟩
  intro t ht ht'
  obtain ⟨h1,h2⟩ := lt_min_iff.mp ht'
  have hl := hg t ht h2
  have hp' := (half_pos hp).trans hl
  rw [inv_sub_inv (abs_pos.mp hp') hn, abs_div, abs_sub_comm, abs_mul, div_mul_eq_mul_div]
  exact (div_le_div_iff₀ (mul_pos hp' hp) hq).mpr
    (mul_le_mul (hf t ht h1) (mul_le_mul_of_nonneg_right hl.le hp.le)
      hq.le (mul_nonneg hm ht.le))

theorem div (hf : Stable f) (hg : Stable g) (hn : g 0 ≠ 0) :
    Stable (fun t => f t / g t) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hn)

theorem agree (hf : Stable f) (hg : Stable g) (h : ∀ t, 0 < t → t < 1 → f t = g t) :
    f 0 = g 0 := by
  have hs : Stable (fun t => f t - g t) := by
    simp only [show ∀ a b : ℝ, a - b = a + (-1) * b by intros; ring]
    exact hf.add (const.mul hg)
  by_contra hne
  obtain ⟨e,he,hh⟩ := hs.stays (sub_ne_zero.mpr hne)
  have h1 := lt_min he zero_lt_one
  obtain ⟨h2,h3⟩ := lt_min_iff.mp (half_lt_self h1)
  have hl := hh _ (half_pos h1) h2
  rw [h _ (half_pos h1) h3, sub_self, abs_zero] at hl
  exact (not_lt_of_ge (half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))).le) hl
end Stable

theorem cprod {ι : Type} (s : Finset ι) {f : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, Stable (f i)) : Stable (fun t => ∏ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact Stable.const
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem csum {ι : Type} (s : Finset ι) {f : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, Stable (f i)) : Stable (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Stable.const
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem lim_test {p q : ℝ → X → ℝ}
    (hp : ∀ x, Stable (fun t => p t x))
    (hq : ∀ x, Stable (fun t => q t x))
    (h1 : pt (p 0) 0 ≠ 0) (h3 : ∀ t a b, tab (p 0) t a b ≠ 0)
    (hv : ∀ t, 0 < t → t < 1 → front (p t) = target (q t)) :
    front (p 0) = target (q 0) := by
  have ht (i a b : B) : Stable (fun t => tab (p t) i a b) :=
    csum _ fun y _ => hp _
  have hpt (i : B) : Stable (fun t => pt (p t) i) :=
    csum _ fun b _ => csum _ fun a _ => ht i a b
  have l : Stable (fun t => front (p t)) := by
    exact csum _ fun b _ => csum _ fun a _ =>
      ((ht 0 a b).div (hpt 0) h1).mul (csum _ fun i _ =>
        (hpt i).mul ((hp _).div (ht i a b) (h3 i a b)))
  have u : Stable (fun t => target (q t)) :=
    csum _ fun b _ => csum _ fun a _ => hq _
  exact l.agree u hv

def Pass (p q : X → ℚ) : Prop :=
  pt p 0 ≠ 0 → (∀ t a b, tab p t a b ≠ 0) → front p = target q

/- Mix each table with a uniform law. Validity gives equality for every
positive mixing weight below one. The bounds above extend that equality
to weight zero wherever the remaining denominators are nonzero. -/
theorem extend_test (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    {card : Fin n → ℕ} [∀ i, NeZero (card i)] (e : Read (fun i => Fin (card i)) r)
    (k : ∀ i, (∀ j, Fin (card j)) → Fin (card i) → ℝ)
    (hl : ∀ i x x', (∀ j ∈ G i, x j = x' j) → k i x = k i x')
    (hn : ∀ i x, ∑ v, k i x v = 1) (hp : ∀ i x v, 0 ≤ k i x v)
    (p q : X → ℚ)
    (ep : ∀ u, project e (fun x => ∏ i, k i x (x i)) u = (p u : ℝ))
    (eq : ∀ u, project e (cut r k) u = (q u : ℝ)) : Pass p q := by
  let K : ℝ → ∀ i, (∀ j, Fin (card j)) → Fin (card i) → ℝ :=
    fun t i x v => (1-t) * k i x v + t / (card i : ℝ)
  have hc (i : Fin n) : (0:ℝ) < card i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have ct (i x v) : Stable (fun t => K t i x v) :=
    by
      have ti : Stable (fun t => t) := ⟨1,1,zero_lt_one,zero_le_one,by
        intro t ht _
        simp [abs_of_pos ht]⟩
      have st : Stable (fun t => 1-t) := by
        simp only [show ∀ a b : ℝ, a - b = a + (-1) * b by intros; ring]
        exact Stable.const.add (Stable.const.mul ti)
      exact (st.mul Stable.const).add (ti.div Stable.const (hc i).ne')
  let P := fun t => project e (fun x => ∏ i, K t i x (x i))
  let Q := fun t => project e (cut r (K t))
  have cP (u) : Stable (fun t => P t u) :=
    csum _ fun x _ => cprod _ fun i _ => ct i x (x i)
  have cQ (u) : Stable (fun t => Q t u) :=
    csum _ fun x _ => cprod _ fun i _ => ct i x (x i)
  have h0 : K 0 = k := by funext i x v; simp [K]
  have p0 : P 0 = fun u => (p u : ℝ) := by unfold P; rw [h0]; exact funext ep
  have q0 : Q 0 = fun u => (q u : ℝ) := by unfold Q; rw [h0]; exact funext eq
  have he (t : ℝ) (ht : 0 < t) (ht' : t < 1) : front (P t) = target (Q t) := by
    let M : Model G (fun i => Fin (card i)) := {
      cpt := K t
      local_ := by intro i x x' hh; funext v; simp only [K, hl i x x' hh]
      norm := by
        intro i x
        simp only [K, sum_add_distrib, ← mul_sum, hn, mul_one, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        rw [mul_div_cancel₀ _ (hc i).ne', sub_add_cancel]
      pos := fun i x v => add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr ht'.le) (hp i x v)) (div_pos ht (hc i)) }
    let x := Function.update (Function.update (fun i => (0 : Fin (card i))) (r 0)
      ((e 0).symm 0)) (r 1) ((e 1).symm 0)
    have htx : see e x 0 = 0 := by simp [x, see_up hr]
    have hyx : see e x 1 = 0 := by simp [x, see_up hr]
    exact (read_F hr e M hg x htx hyx).symm.trans ((hv card M x).trans
      (do_read hr e M x htx hyx))
  intro h1 h3
  have lim := lim_test cP cQ
  rw [p0, q0] at lim
  simp only [front, target, pt, tab, ← Rat.cast_sum, ← Rat.cast_div, ← Rat.cast_mul,
    Rat.cast_inj, ne_eq, Rat.cast_eq_zero] at lim
  exact lim h1 h3 he

variable {m : ℕ}

def Hidden (r : R → Fin n) (i : Fin n) := ∀ a, r a ≠ i

/- A nonempty directed path with internal vertices outside the four roles.
D denotes a projected directed edge. L uses two such paths from the same
hidden vertex. -/
inductive Flow (G : Graph (Fin n)) (r : R → Fin n) (s : Fin n) : Fin n → Prop
  | edge {i} : s ∈ G i → Flow G r s i
  | step {j i} : Flow G r s j → Hidden r j → j ∈ G i → Flow G r s i

def D (G : Graph (Fin n)) (r : R → Fin n) (a b : R) := Flow G r (r a) (r b)
def L (G : Graph (Fin n)) (r : R → Fin n) (a b : R) :=
  ∃ i, Hidden r i ∧ Flow G r i (r a) ∧ Flow G r i (r b)

theorem L.sym {a b : R} (h : L G r a b) : L G r b a := by
  obtain ⟨i,hi,h1,h2⟩ := h
  exact ⟨i,hi,h2,h1⟩

abbrev U (m : ℕ) := Fin m → B
abbrev K4 (m : ℕ) := R → X → U m → B → ℚ
def Legal (G : Graph (Fin n)) (r : R → Fin n) (s : Fin m → Fin n) (k : K4 m) :=
  (∀ i u w v, 0 ≤ k i u w v) ∧ (∀ i u w, ∑ v, k i u w v = 1) ∧
  (∀ i u w u' w', (∀ j, D G r j i → u j = u' j) →
    (∀ j, Flow G r (s j) (r i) → w j = w' j) → k i u w = k i u' w')

def table (k : K4 m) (S : Finset R) (u : X) : ℚ :=
  ∑ w : U m, (1/2 : ℚ)^m * ∏ i ∈ S, k i u w (u i)

/- The projected model may use m independent fair bits. Each bit has a
source vertex, and several bits can have the same source. -/
def Trials (G : Graph (Fin n)) (r : R → Fin n) : Prop :=
  ∀ {m : ℕ} (s : Fin m → Fin n), (∀ j, Hidden r (s j)) → ∀ k : K4 m,
    Legal G r s k → Pass (table k univ) (table k (univ \ {0}))

section Wiring
open scoped Classical
abbrev Wire (m : ℕ) := R ⊕ Fin m
abbrev Msg (m : ℕ) := Wire m → B

/- Each hidden vertex has room for a separate bit from every role and
every hidden source. Its table samples the bits it owns and forwards
the ones that reach it. This permits arbitrary overlaps of paths. -/
structure Net (G : Graph (Fin n)) (r : R → Fin n) (m : ℕ)
    (V : Fin n → Type) where
  hr : Function.Injective r
  src : Fin m → Fin n
  hs : ∀ j, Hidden r (src j)
  e : Read V r
  enc : ∀ i, Hidden r i → V i ≃ Msg m
  k : K4 m
  hk : Legal G r src k

variable {V : Fin n → Type} (N : Net G r m V)

namespace Net

def loc : Wire m → Fin n := Sum.elim r N.src

def signal (u : X) (w : U m) : Msg m := Sum.elim u w

def msg (u : X) (w : U m) (i : Fin n) : Msg m := fun j =>
  if N.loc j = i ∨ Flow G r (N.loc j) i then signal u w j else 0

def idx {i : Fin n} (h : ¬ Hidden r i) : R :=
  Classical.choose (show ∃ a, r a = i from by simpa [Hidden] using h)
theorem idx_eq {i : Fin n} (h : ¬ Hidden r i) : r (idx h) = i :=
  Classical.choose_spec (show ∃ a, r a = i from by simpa [Hidden] using h)

def put (u : X) (w : U m) : ∀ i, V i := fun i =>
  if h : Hidden r i then (N.enc i h).symm (N.msg u w i)
  else (idx_eq h) ▸ (N.e (idx h)).symm (u (idx h))

theorem put_hidden (u : X) (w : U m) (i) (h : Hidden r i) :
    N.enc i h (N.put u w i) = N.msg u w i := by simp [put, h]

theorem put_role (u : X) (w : U m) (a : R) :
    N.e a (N.put u w (r a)) = u a := by
  have h : ¬ Hidden r (r a) := fun h => h a rfl
  have eq := N.hr (idx_eq h)
  rw [put, dite_eq_right h]
  suffices ∀ b (he : r b = r a), b = a →
      N.e a (he ▸ (N.e b).symm (u b)) = u a from this _ (idx_eq h) eq
  rintro _ he rfl
  exact (N.e _).apply_symm_apply _

theorem see_put (u : X) (w : U m) : see N.e (N.put u w) = u :=
  funext (N.put_role u w)

theorem get_hidden (u : X) (w : U m) (j : Fin m) :
    N.enc (N.src j) (N.hs j) (N.put u w (N.src j)) (.inr j) = w j := by
  rw [put_hidden]
  simp [msg, loc, signal]

theorem put_inj (u : X) : Function.Injective (N.put u) := by
  intro w w' h
  funext j
  rw [← N.get_hidden u w j, h, N.get_hidden]

theorem transmit {u u' : X} {w w' : U m} {i : Fin n}
    (h : ∀ j ∈ G i, N.put u w j = N.put u' w' j)
    (a : Wire m) (ha : Flow G r (N.loc a) i) :
    signal u w a = signal u' w' a := by
  cases ha with
  | edge ha =>
    cases a with
    | inl a =>
      exact (N.put_role u w a).symm.trans
        ((congrArg (N.e a) (h (r a) ha)).trans (N.put_role u' w' a))
    | inr a =>
      change w a = w' a
      rw [← N.get_hidden u w a, h (N.src a) ha, N.get_hidden]
  | @step j i hf hj he =>
    have eq := congrArg (fun v => N.enc j hj v a) (h j he)
    simpa [put_hidden, msg, hf] using eq

def compatible (x : ∀ i, V i) (i : Fin n) (p : X × U m) :=
  ∀ j ∈ G i, x j = N.put p.1 p.2 j
/- To define local tables even off the support, select any world consistent
with the observed parent values, or a default if none exists. The relevant
signals agree across all consistent choices by transmit. -/
def pick (x : ∀ i, V i) (i : Fin n) : X × U m :=
  if h : ∃ p, N.compatible x i p then Classical.choose h else (fun _ => 0, fun _ => 0)
theorem picks {x : ∀ i, V i} {i : Fin n} {u : X} {w : U m}
    (h : ∀ j ∈ G i, x j = N.put u w j) :
    ∀ a : Wire m, Flow G r (N.loc a) i →
      signal (N.pick x i).1 (N.pick x i).2 a = signal u w a := by
  have hp : ∃ p, N.compatible x i p := ⟨(u,w), h⟩
  rw [pick, dite_eq_left hp]
  exact N.transmit (fun j hj => ((Classical.choose_spec hp) j hj).symm.trans (h j hj))

def send (i : Fin n) (p : X × U m) (j : Wire m) (v : B) : ℝ :=
  if N.loc j = i then 1/2 else if v = N.msg p.1 p.2 i j then 1 else 0

def kern (i : Fin n) (p : X × U m) (v : V i) : ℝ :=
  if h : Hidden r i then ∏ j, N.send i p j (N.enc i h v j)
  else (N.k (idx h) p.1 p.2 (N.e (idx h) ((idx_eq h).symm ▸ v)) : ℝ)

def cpt (i : Fin n) (x : ∀ j, V j) := N.kern i (N.pick x i)

theorem role (a : R) (p : X × U m) (v : V (r a)) :
    N.kern (r a) p v = (N.k a p.1 p.2 (N.e a v) : ℝ) := by
  have h : ¬ Hidden r (r a) := fun h => h a rfl
  have eq := N.hr (idx_eq h)
  rw [kern, dite_eq_right h]
  suffices ∀ b (he : r b = r a), b = a →
      (N.k b p.1 p.2 (N.e b (he.symm ▸ v)) : ℝ) = (N.k a p.1 p.2 (N.e a v) : ℝ)
      from this _ (idx_eq h) eq
  rintro _ he rfl
  rfl

theorem localK (i : Fin n) (x x' : ∀ j, V j)
    (h : ∀ j ∈ G i, x j = x' j) : N.cpt i x = N.cpt i x' := by
  have hh : N.compatible x i = N.compatible x' i := by
    funext p
    unfold compatible
    exact propext (forall₂_congr fun j hj => by rw [h j hj])
  simp only [cpt, pick, hh]

theorem pos (i : Fin n) (x : ∀ j, V j) (v : V i) : 0 ≤ N.cpt i x v := by
  by_cases hi : Hidden r i
  · rw [cpt,kern,dite_eq_left hi]
    apply prod_nonneg
    intro j _
    unfold send
    split_ifs <;> norm_num
  · obtain ⟨a,rfl⟩ : ∃ a, r a = i := ⟨_,idx_eq hi⟩
    rw [cpt,role]
    exact_mod_cast N.hk.1 _ _ _ _

theorem norm [∀ j, Fintype (V j)] (i : Fin n) (x : ∀ j, V j) : ∑ v, N.cpt i x v = 1 := by
  by_cases hi : Hidden r i
  · rw [← Equiv.sum_comp (N.enc i hi).symm]
    simp only [cpt, kern, dite_eq_left hi, Equiv.apply_symm_apply]
    rw [← Fintype.prod_sum (N.send i (N.pick x i))]
    apply prod_eq_one
    intro j _
    by_cases h : N.loc j = i
    · norm_num [send,h]
    · simp only [send, ite_eq_right h, sum_ite_eq', mem_univ, ite_eq_left]
  · obtain ⟨a,rfl⟩ : ∃ a, r a = i := ⟨_,idx_eq hi⟩
    rw [← Equiv.sum_comp (N.e a).symm]
    simp only [cpt, role, Equiv.apply_symm_apply, ← Rat.cast_sum, N.hk.2.1, Rat.cast_one]

theorem relay {i : Fin n} {x : ∀ j, V j} {u : X} {w : U m}
    (h : ∀ j ∈ G i, x j = N.put u w j) (a : Wire m) (ha : N.loc a ≠ i) :
    N.msg (N.pick x i).1 (N.pick x i).2 i a = N.msg u w i a := by
  by_cases hf : Flow G r (N.loc a) i
  · simpa [msg, hf] using N.picks h a hf
  · simp [msg,ha,hf]

def H (r : R → Fin n) := (univ.image r)ᶜ
theorem mem_H (i : Fin n) : i ∈ H r ↔ Hidden r i := by simp [H, Hidden]

def law (S : Finset R) (x : ∀ i, V i) :=
  (∏ i ∈ H r, N.cpt i x (x i)) * ∏ a ∈ S, N.cpt (r a) x (x (r a))

/- Induction in the DAG ranking recovers the entire assignment from the
role values and the bits at their sources. -/
theorem support (hg : Acyclic G) (S : Finset R) (x : ∀ i, V i)
    (hx : N.law S x ≠ 0) : ∃ w, N.put (see N.e x) w = x := by
  let w : U m := fun j => N.enc _ (N.hs j) (x (N.src j)) (.inr j)
  refine ⟨w, ?_⟩
  obtain ⟨rank, lower⟩ := hg
  suffices ∀ d i, rank i < d → x i = N.put (see N.e x) w i from
    funext fun i => (this _ i (Nat.lt_succ_self _)).symm
  intro d
  induction d with
  | zero => intro i hi; omega
  | succ d ih =>
    intro i hi
    by_cases h : Hidden r i
    · have hpar : ∀ j ∈ G i, x j = N.put (see N.e x) w j :=
        fun j hj => ih j (lt_of_lt_of_le (lower i j hj) (Nat.le_of_lt_succ hi))
      have hne := prod_ne_zero_iff.mp (left_ne_zero_of_mul hx) i ((mem_H i).mpr h)
      rw [cpt, kern, dite_eq_left h] at hne
      apply (N.enc i h).injective
      rw [put_hidden]
      funext a
      by_cases ha : N.loc a = i
      · rw [msg, ite_eq_left (Or.inl ha)]
        cases a with
        | inl b => exact (h b ha).elim
        | inr j =>
          change N.src j = i at ha
          subst i
          rfl
      · have hh := prod_ne_zero_iff.mp hne a (mem_univ _)
        rw [send, ite_eq_right ha, N.relay hpar a ha] at hh
        split at hh
        · assumption
        · contradiction
    · obtain ⟨a,rfl⟩ : ∃ a, r a = i := ⟨_,idx_eq h⟩
      exact (N.e a).injective (N.put_role (see N.e x) w a).symm

/- Each hidden bit contributes exactly one factor of one half. The same
calculation works for the full product and for the truncated product. -/
theorem weight (u : X) (w : U m) (S : Finset R) :
    N.law S (N.put u w) =
      (((1/2 : ℚ)^m * ∏ i ∈ S, N.k i u w (u i) : ℚ) : ℝ) := by
  have hh (i : Fin n) (hi : i ∈ H r) :
      N.cpt i (N.put u w) (N.put u w i) =
        ∏ j : Fin m, if N.src j = i then (1/2:ℝ) else 1 := by
    have h := (mem_H i).mp hi
    rw [cpt, kern, dite_eq_left h, put_hidden]
    have eq (a : Wire m) :
        N.send i (N.pick (N.put u w) i) a (N.msg u w i a) =
          if N.loc a = i then (1/2:ℝ) else 1 := by
      unfold send
      split
      · rfl
      · next ha => rw [N.relay (u := u) (w := w) (fun _ _ => rfl) a ha, ite_eq_left rfl]
    unfold Hidden at h
    simp only [eq, Fintype.prod_sum_type, loc, Sum.elim_inl, Sum.elim_inr, h,
      ite_false, prod_const_one, one_mul]
    rfl
  have he (a : R) :
      N.cpt (r a) (N.put u w) (N.put u w (r a)) = (N.k a u w (u a) : ℝ) := by
    rw [cpt, role, put_role]
    have ht := N.picks (x := N.put u w) (i := r a) (u := u) (w := w) (fun _ _ => rfl)
    rw [N.hk.2.2 a (N.pick (N.put u w) (r a)).1 (N.pick (N.put u w) (r a)).2 u w (fun j => ht (.inl j)) (fun j => ht (.inr j))]
  unfold law
  rw [prod_congr rfl hh, prod_comm]
  have hj (j : Fin m) : N.src j ∈ H r := (mem_H _).mpr (N.hs _)
  have castPower (q : ℚ) : ((q^m : ℚ) : ℝ) = (q:ℝ)^m :=
    map_pow (Rat.castHom ℝ) q m
  simp [he, prod_ite_eq, hj, Rat.cast_prod, castPower]

theorem proj [∀ i, Fintype (V i)] (hg : Acyclic G) (S : Finset R) (u : X) :
    project N.e (N.law S) u = (table N.k S u : ℝ) := by
  rw [table, Rat.cast_sum]
  symm
  apply sum_bij_ne_zero (fun w _ _ => N.put u w)
  · intro w _ _; simp [see_put]
  · intro w _ _ w' _ _; exact fun h => N.put_inj u h
  · intro x hx hne
    have he := (mem_filter.mp hx).2
    obtain ⟨w,hw⟩ := N.support hg S x hne
    rw [he] at hw
    refine ⟨w,mem_univ _,?_,hw⟩
    rw [← N.weight, hw]
    exact hne
  · intro w _ _; exact (N.weight u w S).symm

theorem observed (x : ∀ i, V i) : (∏ i, N.cpt i x (x i)) = N.law univ x := by
  rw [← prod_mul_prod_compl (univ.image r), prod_image N.hr.injOn, mul_comm]
  rfl

theorem intervened (x : ∀ i, V i) : cut r N.cpt x = N.law (univ \ {0}) x := by
  have eq : (univ \ {r 0}) = H r ∪ (univ \ {0}).image r := by
    ext i
    simp only [mem_sdiff, mem_univ, true_and, mem_singleton, mem_union, mem_H, mem_image, Hidden]
    constructor
    · intro hi
      by_cases h : ∃ a, r a = i
      · obtain ⟨a,rfl⟩ := h
        exact Or.inr ⟨a,fun ha => hi (congrArg r ha),rfl⟩
      · exact Or.inl (not_exists.mp h)
    · rintro (h|⟨a,ha,rfl⟩)
      · exact (h 0).symm
      · exact N.hr.ne ha
  have hd : Disjoint (H r) ((univ \ {0}).image r) := by
    refine disjoint_left.mpr ?_
    intro i hi h
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact (mem_H _).mp hi a rfl
  rw [cut, eq, prod_union hd, prod_image N.hr.injOn]
  rfl
end Net

theorem getTrials (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : Trials G r := by
  intro m s hs k hk
  let card := fun i => if Hidden r i then Fintype.card (Msg m) else Fintype.card B
  have nz : ∀ i, NeZero (card i) := by
    intro i
    unfold card
    split <;> exact ⟨Fintype.card_pos.ne'⟩
  let N : Net G r m (fun i => Fin (card i)) := {
    hr := hr, src := s, hs := hs, k := k, hk := hk
    e := fun i => (Fintype.equivFinOfCardEq (by simp [card, show ¬ Hidden r (r i) from
      fun h => h i rfl])).symm
    enc := fun i h => (Fintype.equivFinOfCardEq (by simp [card,h])).symm }
  apply extend_test hg hr hv N.e N.cpt N.localK N.norm N.pos
  · simp only [N.observed]
    exact N.proj hg _
  · rw [show cut r N.cpt = N.law (univ \ {0}) from funext N.intervened]
    exact N.proj hg _
end Wiring

/- Small rational tests. The noisy channel copies a bit with probability
three quarters. A collider takes the average of two such channels. -/
def fair : B → ℚ := fun _ => 1/2
def eqK (b : B) : B → ℚ := fun v => if b = v then 1 else 0
def noisy (b : B) : B → ℚ := fun v => if b = v then 3/4 else 1/4
def both (b c : B) : B → ℚ := fun v => (noisy b v + noisy c v)/2

def dist (p : B → ℚ) := (∀ b, 0 ≤ p b) ∧ ∑ b, p b = 1

theorem d_fair : dist fair := by unfold dist; rw [Fin.sum_univ_two]; decide +kernel
theorem d_eq (b : B) : dist (eqK b) := by
  unfold dist; rw [Fin.sum_univ_two]; rcases twoCases b with rfl|rfl <;> decide +kernel
theorem d_noisy (b : B) : dist (noisy b) := by
  unfold dist; rw [Fin.sum_univ_two]; rcases twoCases b with rfl|rfl <;> decide +kernel
theorem d_both (b c : B) : dist (both b c) := by
  unfold dist; rw [Fin.sum_univ_two]; rcases twoCases b with rfl|rfl <;> rcases twoCases c with rfl|rfl <;> decide +kernel

theorem legalK {s : Fin m → Fin n} {k : K4 m}
    (hk : ∀ i u w, dist (k i u w))
    (hl : ∀ i u w u' w', (∀ j, D G r j i → u j = u' j) →
      (∀ j, Flow G r (s j) (r i) → w j = w' j) → k i u w = k i u' w') :
    Legal G r s k :=
  ⟨fun i u w => (hk i u w).1, fun i u w => (hk i u w).2, hl⟩

theorem sumU0 (f : U 0 → ℚ) : ∑ w, f w = f ![] := by
  rw [Fintype.sum_unique]; congr 1

theorem sumUS {j : ℕ} (f : U (j+1) → ℚ) :
    ∑ w, f w = ∑ b : B, ∑ w : U j, f (Fin.cons b w) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ => B)), Fintype.sum_prod_type]; rfl

theorem prod3 (f : R → ℚ) :
    ∏ i ∈ univ \ {0}, f i = f 1 * f 2 * f 3 := by
  rw [show (univ \ {0} : Finset R) = {1,2,3} by decide]
  simp [mul_assoc]

theorem trial (h : Trials G r) (s : Fin m → Fin n) (hs : ∀ j, Hidden r (s j))
    (k : K4 m) (hk : Legal G r s k) :
    Pass (fun u => ∑ w, (1/2:ℚ)^m *
       (k 0 u w (u 0) * k 1 u w (u 1) * k 2 u w (u 2) * k 3 u w (u 3)))
      (fun u => ∑ w, (1/2:ℚ)^m * (k 1 u w (u 1) * k 2 u w (u 2) * k 3 u w (u 3))) := by
  simpa only [Pass, front, pt, tab, target, table, Fin.prod_univ_four, prod3] using h s hs k hk

theorem no_direct (h : Trials G r) (e : D G r 0 1) : False := by
  let k : K4 0 := ![fun _ _ => fair, fun x _ => noisy (x 0), fun _ _ => fair, fun _ _ => fair]
  have ht := trial h ![] (fun j => Fin.elim0 j) k (by
    apply legalK
    · intro i u w
      rcases fourCases i with rfl|rfl|rfl|rfl
      · exact d_fair
      · exact d_noisy _
      · exact d_fair
      · exact d_fair
    · intro i u w u' w' hd hl
      rcases fourCases i with rfl|rfl|rfl|rfl
      · rfl
      · exact congrArg noisy (hd 0 e)
      · rfl
      · rfl)
  revert ht
  simp only [Pass, front, target, pt, tab, sumU0, Fin.sum_univ_two]
  unfold k
  decide +kernel

abbrev Inp (m : ℕ) := X → U m → B
abbrev Node (m : ℕ) := X → U m → B → ℚ
variable {s : Fin m → Fin n} {i : R} {c d : Inp m}

def Access (G : Graph (Fin n)) (r : R → Fin n) (s : Fin m → Fin n) (i : R)
    (c : Inp m) :=
  ∀ u w u' w', (∀ j, D G r j i → u j = u' j) →
    (∀ j, Flow G r (s j) (r i) → w j = w' j) → c u w = c u' w'

def Allowed (G : Graph (Fin n)) (r : R → Fin n) (s : Fin m → Fin n) (i : R)
    (k : Node m) := (∀ u w, dist (k u w)) ∧
  ∀ u w u' w', (∀ j, D G r j i → u j = u' j) →
    (∀ j, Flow G r (s j) (r i) → w j = w' j) → k u w = k u' w'

theorem obs {a : R} (h : D G r a i) :
    Access G r s i (fun u _ => u a) := fun _ _ _ _ hd _ => hd _ h

theorem lat (j : Fin m) (h : Flow G r (s j) (r i)) :
    Access G r s i (fun _ w => w j) := fun _ _ _ _ _ hl => hl _ h

theorem coin : Allowed G r s i (fun _ _ => fair) :=
  ⟨fun _ _ => d_fair, fun _ _ _ _ _ _ => rfl⟩

theorem copyB (h : Access G r s i c) : Allowed G r s i (fun u w => eqK (c u w)) :=
  ⟨fun _ _ => d_eq _, fun _ _ _ _ hd hl => congrArg eqK (h _ _ _ _ hd hl)⟩

theorem noise (h : Access G r s i c) : Allowed G r s i (fun u w => noisy (c u w)) :=
  ⟨fun _ _ => d_noisy _, fun _ _ _ _ hd hl => congrArg noisy (h _ _ _ _ hd hl)⟩

theorem merge (h : Access G r s i c) (g : Access G r s i d) :
    Allowed G r s i (fun u w => both (c u w) (d u w)) :=
  ⟨fun _ _ => d_both _ _, fun _ _ _ _ hd hl =>
    congrArg₂ both (h _ _ _ _ hd hl) (g _ _ _ _ hd hl)⟩

theorem check4 (h : Trials G r) (s : Fin m → Fin n) (hs : ∀ j, Hidden r (s j))
    {t y a b : Node m}
    (ht : Allowed G r s 0 t) (hy : Allowed G r s 1 y)
    (ha : Allowed G r s 2 a) (hb : Allowed G r s 3 b) :
    Pass (fun u => ∑ w, (1/2:ℚ)^m *
       (t u w (u 0) * y u w (u 1) * a u w (u 2) * b u w (u 3)))
      (fun u => ∑ w, (1/2:ℚ)^m * (y u w (u 1) * a u w (u 2) * b u w (u 3))) := by
  apply trial h s hs ![t,y,a,b]
  apply legalK
  · intro i; rcases fourCases i with rfl|rfl|rfl|rfl; exact ht.1; exact hy.1; exact ha.1; exact hb.1
  · intro i; rcases fourCases i with rfl|rfl|rfl|rfl; exact ht.2; exact hy.2; exact ha.2; exact hb.2

def I (G : Graph (Fin n)) (r : R → Fin n) (a b : R) := D G r a b ∨ L G r a b

/- Forbidden configurations for distinct mediators a and b. In the
following two proofs each alternative for an arrowhead is realized
by a directed input or a latent bit. The arithmetic concerns only the
binary tables, independently of the number of graph vertices. -/
structure Excl (G : Graph (Fin n)) (r : R → Fin n) (a b : R) : Prop where
  atM : I G r 0 a → I G r 1 a → False
  atMN : I G r 0 a → L G r a b → I G r 1 b → False
  atT : I G r 1 0 → I G r a 0 → False
  fromY : I G r 1 0 → D G r 1 a → False
  toY : D G r 1 0 → I G r a 1 → False
  viaM : I G r a 0 → D G r a 1 → False
  viaMrev : D G r a 0 → I G r a 1 → False
  viaMN : I G r a 0 → D G r a b → D G r b 1 → False
  viaMNrev : D G r a 0 → D G r b a → I G r b 1 → False
  pathY : D G r a 0 → D G r 1 a → False
  longY : D G r a 0 → D G r b a → D G r 1 b → False
  across : D G r a 0 → L G r a b → D G r b 1 → False

theorem exclude0 (h : Trials G r) : Excl G r 2 3 := by
  constructor
  · intro e f
    rcases e with e|e
    all_goals rcases f with f|f
    · have ht := check4 h ![] (fun j => Fin.elim0 j)
        coin coin (merge (obs e) (obs f)) coin
      revert ht
      simp only [Pass, front, target, pt, tab, sumU0, Fin.sum_univ_two]
      decide +kernel
    · obtain ⟨s0,hs0,fa,fb⟩ := f
      have ht := check4 h ![s0] (by intro j; rcases oneCase j with rfl; exact hs0)
        coin (copyB (lat 0 fa)) (merge (obs e) (lat 0 fb)) coin
      revert ht
      simp only [Pass, front, target, pt, tab, sumUS, sumU0, Fin.sum_univ_two]
      decide +kernel
    · obtain ⟨s0,hs0,ea,eb⟩ := e
      have ht := check4 h ![s0] (by intro j; rcases oneCase j with rfl; exact hs0)
        (copyB (lat 0 ea)) coin (merge (lat 0 eb) (obs f)) coin
      revert ht
      simp only [Pass, front, target, pt, tab, sumUS, sumU0, Fin.sum_univ_two]
      decide +kernel
    · obtain ⟨s0,hs0,ea,eb⟩ := e
      obtain ⟨s1,hs1,fa,fb⟩ := f
      have ht := check4 h ![s0,s1] (by intro j; rcases twoCases j with rfl|rfl; exact hs0; exact hs1)
        (copyB (lat 0 ea)) (copyB (lat 1 fa)) (merge (lat 0 eb) (lat 1 fb)) coin
      revert ht
      simp only [Pass, front, target, pt, tab, sumUS, sumU0, Fin.sum_univ_two]
      decide +kernel
  · intro e f g
    rcases e with e|e
    all_goals rcases g with g|g
    · obtain ⟨s0,hs0,fa,fb⟩ := f
      have ht := check4 h ![s0] (by intro j; rcases oneCase j with rfl; exact hs0)
        coin coin (merge (obs e) (lat 0 fa)) (merge (lat 0 fb) (obs g))
      revert ht
      simp only [Pass, front, target, pt, tab, sumUS, sumU0, Fin.sum_univ_two]
      decide +kernel
    · obtain ⟨s0,hs0,fa,fb⟩ := f
      obtain ⟨s1,hs1,ga,gb⟩ := g
      have ht := check4 h ![s0,s1] (by intro j; rcases twoCases j with rfl|rfl; exact hs0; exact hs1)
        coin (copyB (lat 1 ga)) (merge (obs e) (lat 0 fa)) (merge (lat 0 fb) (lat 1 gb))
      revert ht
      simp only [Pass, front, target, pt, tab, sumUS, sumU0, Fin.sum_univ_two]
      decide +kernel
    · obtain ⟨s0,hs0,ea,eb⟩ := e
      obtain ⟨s1,hs1,fa,fb⟩ := f
      have ht := check4 h ![s0,s1] (by intro j; rcases twoCases j with rfl|rfl; exact hs0; exact hs1)
        (copyB (lat 0 ea)) coin (merge (lat 0 eb) (lat 1 fa)) (merge (lat 1 fb) (obs g))
      revert ht
      simp only [Pass, front, target, pt, tab, sumUS, sumU0, Fin.sum_univ_two]
      decide +kernel
    · obtain ⟨s0,hs0,ea,eb⟩ := e
      obtain ⟨s1,hs1,fa,fb⟩ := f
      obtain ⟨s2,hs2,ga,gb⟩ := g
      have ht := check4 h ![s0,s1,s2] (by intro j; rcases threeCases j with rfl|rfl|rfl; exact hs0; exact hs1; exact hs2)
        (copyB (lat 0 ea)) (copyB (lat 2 ga)) (merge (lat 0 eb) (lat 1 fa)) (merge (lat 1 fb) (lat 2 gb))
      revert ht
      simp only [Pass, front, target, pt, tab, sumUS, sumU0, Fin.sum_univ_two]
      decide +kernel
  · intro e f
    rcases e with e|e
    all_goals rcases f with f|f
    · have ht := check4 h ![] (fun j => Fin.elim0 j)
        (merge (obs e) (obs f)) coin coin coin
      revert ht
      simp only [Pass, front, target, pt, tab, sumU0, Fin.sum_univ_two]
      decide +kernel
    · obtain ⟨s0,hs0,fa,fb⟩ := f
      have ht := check4 h ![s0] (by intro j; rcases oneCase j with rfl; exact hs0)
        (merge (obs e) (lat 0 fb)) coin (copyB (lat 0 fa)) coin
      revert ht
      simp only [Pass, front, target, pt, tab, sumUS, sumU0, Fin.sum_univ_two]
      decide +kernel
    · obtain ⟨s0,hs0,ea,eb⟩ := e
      have ht := check4 h ![s0] (by intro j; rcases oneCase j with rfl; exact hs0)
        (merge (lat 0 eb) (obs f)) (copyB (lat 0 ea)) coin coin
      revert ht
      simp only [Pass, front, target, pt, tab, sumUS, sumU0, Fin.sum_univ_two]
      decide +kernel
    · obtain ⟨s0,hs0,ea,eb⟩ := e
      obtain ⟨s1,hs1,fa,fb⟩ := f
      have ht := check4 h ![s0,s1] (by intro j; rcases twoCases j with rfl|rfl; exact hs0; exact hs1)
        (merge (lat 0 eb) (lat 1 fb)) (copyB (lat 0 ea)) (copyB (lat 1 fa)) coin
      revert ht
      simp only [Pass, front, target, pt, tab, sumUS, sumU0, Fin.sum_univ_two]
      decide +kernel
  · intro e f
    rcases e with e|e
    · have ht := check4 h ![] (fun j => Fin.elim0 j)
        (noise (obs e)) coin (noise (obs f)) coin
      revert ht
      simp only [Pass, front, target, pt, tab, sumU0, Fin.sum_univ_two]
      decide +kernel
    · obtain ⟨s0,hs0,ea,eb⟩ := e
      have ht := check4 h ![s0] (by intro j; rcases oneCase j with rfl; exact hs0)
        (noise (lat 0 eb)) (copyB (lat 0 ea)) (noise (obs f)) coin
      revert ht
      simp only [Pass, front, target, pt, tab, sumUS, sumU0, Fin.sum_univ_two]
      decide +kernel
  · intro e f
    rcases f with f|f
    · have ht := check4 h ![] (fun j => Fin.elim0 j)
        (noise (obs e)) (noise (obs f)) coin coin
      revert ht
      simp only [Pass, front, target, pt, tab, sumU0, Fin.sum_univ_two]
      decide +kernel
    · obtain ⟨s0,hs0,fa,fb⟩ := f
      have ht := check4 h ![s0] (by intro j; rcases oneCase j with rfl; exact hs0)
        (noise (obs e)) (noise (lat 0 fb)) (copyB (lat 0 fa)) coin
      revert ht
      simp only [Pass, front, target, pt, tab, sumUS, sumU0, Fin.sum_univ_two]
      decide +kernel
  · intro e f
    rcases e with e|e
    · have ht := check4 h ![] (fun j => Fin.elim0 j)
        (noise (obs e)) (noise (obs f)) coin coin
      revert ht
      simp only [Pass, front, target, pt, tab, sumU0, Fin.sum_univ_two]
      decide +kernel
    · obtain ⟨s0,hs0,ea,eb⟩ := e
      have ht := check4 h ![s0] (by intro j; rcases oneCase j with rfl; exact hs0)
        (noise (lat 0 eb)) (noise (obs f)) (copyB (lat 0 ea)) coin
      revert ht
      simp only [Pass, front, target, pt, tab, sumUS, sumU0, Fin.sum_univ_two]
      decide +kernel
  · intro e f
    rcases f with f|f
    · have ht := check4 h ![] (fun j => Fin.elim0 j)
        (noise (obs e)) (noise (obs f)) coin coin
      revert ht
      simp only [Pass, front, target, pt, tab, sumU0, Fin.sum_univ_two]
      decide +kernel
    · obtain ⟨s0,hs0,fa,fb⟩ := f
      have ht := check4 h ![s0] (by intro j; rcases oneCase j with rfl; exact hs0)
        (noise (obs e)) (noise (lat 0 fb)) (copyB (lat 0 fa)) coin
      revert ht
      simp only [Pass, front, target, pt, tab, sumUS, sumU0, Fin.sum_univ_two]
      decide +kernel
  · intro e f g
    rcases e with e|e
    · have ht := check4 h ![] (fun j => Fin.elim0 j)
        (noise (obs e)) (noise (obs g)) coin (noise (obs f))
      revert ht
      simp only [Pass, front, target, pt, tab, sumU0, Fin.sum_univ_two]
      decide +kernel
    · obtain ⟨s0,hs0,ea,eb⟩ := e
      have ht := check4 h ![s0] (by intro j; rcases oneCase j with rfl; exact hs0)
        (noise (lat 0 eb)) (noise (obs g)) (copyB (lat 0 ea)) (noise (obs f))
      revert ht
      simp only [Pass, front, target, pt, tab, sumUS, sumU0, Fin.sum_univ_two]
      decide +kernel
  · intro e f g
    rcases g with g|g
    · have ht := check4 h ![] (fun j => Fin.elim0 j)
        (noise (obs e)) (noise (obs g)) (noise (obs f)) coin
      revert ht
      simp only [Pass, front, target, pt, tab, sumU0, Fin.sum_univ_two]
      decide +kernel
    · obtain ⟨s0,hs0,ga,gb⟩ := g
      have ht := check4 h ![s0] (by intro j; rcases oneCase j with rfl; exact hs0)
        (noise (obs e)) (noise (lat 0 gb)) (noise (obs f)) (copyB (lat 0 ga))
      revert ht
      simp only [Pass, front, target, pt, tab, sumUS, sumU0, Fin.sum_univ_two]
      decide +kernel
  · intro e f
    have ht := check4 h ![] (fun j => Fin.elim0 j)
        (noise (obs e)) coin (noise (obs f)) coin
    revert ht
    simp only [Pass, front, target, pt, tab, sumU0, Fin.sum_univ_two]
    decide +kernel
  · intro e f g
    have ht := check4 h ![] (fun j => Fin.elim0 j)
        (noise (obs e)) coin (noise (obs f)) (noise (obs g))
    revert ht
    simp only [Pass, front, target, pt, tab, sumU0, Fin.sum_univ_two]
    decide +kernel
  · intro e f g
    obtain ⟨s0,hs0,fa,fb⟩ := f
    have ht := check4 h ![s0] (by intro j; rcases oneCase j with rfl; exact hs0)
        (noise (obs e)) (noise (obs g)) (copyB (lat 0 fa)) (noise (lat 0 fb))
    revert ht
    simp only [Pass, front, target, pt, tab, sumUS, sumU0, Fin.sum_univ_two]
    decide +kernel

theorem exclude1 (h : Trials G r) : Excl G r 3 2 := by
  constructor
  · intro e f
    rcases e with e|e
    all_goals rcases f with f|f
    · have ht := check4 h ![] (fun j => Fin.elim0 j)
        coin coin coin (merge (obs e) (obs f))
      revert ht
      simp only [Pass, front, target, pt, tab, sumU0, Fin.sum_univ_two]
      decide +kernel
    · obtain ⟨s0,hs0,fa,fb⟩ := f
      have ht := check4 h ![s0] (by intro j; rcases oneCase j with rfl; exact hs0)
        coin (copyB (lat 0 fa)) coin (merge (obs e) (lat 0 fb))
      revert ht
      simp only [Pass, front, target, pt, tab, sumUS, sumU0, Fin.sum_univ_two]
      decide +kernel
    · obtain ⟨s0,hs0,ea,eb⟩ := e
      have ht := check4 h ![s0] (by intro j; rcases oneCase j with rfl; exact hs0)
        (copyB (lat 0 ea)) coin coin (merge (lat 0 eb) (obs f))
      revert ht
      simp only [Pass, front, target, pt, tab, sumUS, sumU0, Fin.sum_univ_two]
      decide +kernel
    · obtain ⟨s0,hs0,ea,eb⟩ := e
      obtain ⟨s1,hs1,fa,fb⟩ := f
      have ht := check4 h ![s0,s1] (by intro j; rcases twoCases j with rfl|rfl; exact hs0; exact hs1)
        (copyB (lat 0 ea)) (copyB (lat 1 fa)) coin (merge (lat 0 eb) (lat 1 fb))
      revert ht
      simp only [Pass, front, target, pt, tab, sumUS, sumU0, Fin.sum_univ_two]
      decide +kernel
  · intro e f g
    rcases e with e|e
    all_goals rcases g with g|g
    · obtain ⟨s0,hs0,fa,fb⟩ := f
      have ht := check4 h ![s0] (by intro j; rcases oneCase j with rfl; exact hs0)
        coin coin (merge (lat 0 fb) (obs g)) (merge (obs e) (lat 0 fa))
      revert ht
      simp only [Pass, front, target, pt, tab, sumUS, sumU0, Fin.sum_univ_two]
      decide +kernel
    · obtain ⟨s0,hs0,fa,fb⟩ := f
      obtain ⟨s1,hs1,ga,gb⟩ := g
      have ht := check4 h ![s0,s1] (by intro j; rcases twoCases j with rfl|rfl; exact hs0; exact hs1)
        coin (copyB (lat 1 ga)) (merge (lat 0 fb) (lat 1 gb)) (merge (obs e) (lat 0 fa))
      revert ht
      simp only [Pass, front, target, pt, tab, sumUS, sumU0, Fin.sum_univ_two]
      decide +kernel
    · obtain ⟨s0,hs0,ea,eb⟩ := e
      obtain ⟨s1,hs1,fa,fb⟩ := f
      have ht := check4 h ![s0,s1] (by intro j; rcases twoCases j with rfl|rfl; exact hs0; exact hs1)
        (copyB (lat 0 ea)) coin (merge (lat 1 fb) (obs g)) (merge (lat 0 eb) (lat 1 fa))
      revert ht
      simp only [Pass, front, target, pt, tab, sumUS, sumU0, Fin.sum_univ_two]
      decide +kernel
    · obtain ⟨s0,hs0,ea,eb⟩ := e
      obtain ⟨s1,hs1,fa,fb⟩ := f
      obtain ⟨s2,hs2,ga,gb⟩ := g
      have ht := check4 h ![s0,s1,s2] (by intro j; rcases threeCases j with rfl|rfl|rfl; exact hs0; exact hs1; exact hs2)
        (copyB (lat 0 ea)) (copyB (lat 2 ga)) (merge (lat 1 fb) (lat 2 gb)) (merge (lat 0 eb) (lat 1 fa))
      revert ht
      simp only [Pass, front, target, pt, tab, sumUS, sumU0, Fin.sum_univ_two]
      decide +kernel
  · intro e f
    rcases e with e|e
    all_goals rcases f with f|f
    · have ht := check4 h ![] (fun j => Fin.elim0 j)
        (merge (obs e) (obs f)) coin coin coin
      revert ht
      simp only [Pass, front, target, pt, tab, sumU0, Fin.sum_univ_two]
      decide +kernel
    · obtain ⟨s0,hs0,fa,fb⟩ := f
      have ht := check4 h ![s0] (by intro j; rcases oneCase j with rfl; exact hs0)
        (merge (obs e) (lat 0 fb)) coin coin (copyB (lat 0 fa))
      revert ht
      simp only [Pass, front, target, pt, tab, sumUS, sumU0, Fin.sum_univ_two]
      decide +kernel
    · obtain ⟨s0,hs0,ea,eb⟩ := e
      have ht := check4 h ![s0] (by intro j; rcases oneCase j with rfl; exact hs0)
        (merge (lat 0 eb) (obs f)) (copyB (lat 0 ea)) coin coin
      revert ht
      simp only [Pass, front, target, pt, tab, sumUS, sumU0, Fin.sum_univ_two]
      decide +kernel
    · obtain ⟨s0,hs0,ea,eb⟩ := e
      obtain ⟨s1,hs1,fa,fb⟩ := f
      have ht := check4 h ![s0,s1] (by intro j; rcases twoCases j with rfl|rfl; exact hs0; exact hs1)
        (merge (lat 0 eb) (lat 1 fb)) (copyB (lat 0 ea)) coin (copyB (lat 1 fa))
      revert ht
      simp only [Pass, front, target, pt, tab, sumUS, sumU0, Fin.sum_univ_two]
      decide +kernel
  · intro e f
    rcases e with e|e
    · have ht := check4 h ![] (fun j => Fin.elim0 j)
        (noise (obs e)) coin coin (noise (obs f))
      revert ht
      simp only [Pass, front, target, pt, tab, sumU0, Fin.sum_univ_two]
      decide +kernel
    · obtain ⟨s0,hs0,ea,eb⟩ := e
      have ht := check4 h ![s0] (by intro j; rcases oneCase j with rfl; exact hs0)
        (noise (lat 0 eb)) (copyB (lat 0 ea)) coin (noise (obs f))
      revert ht
      simp only [Pass, front, target, pt, tab, sumUS, sumU0, Fin.sum_univ_two]
      decide +kernel
  · intro e f
    rcases f with f|f
    · have ht := check4 h ![] (fun j => Fin.elim0 j)
        (noise (obs e)) (noise (obs f)) coin coin
      revert ht
      simp only [Pass, front, target, pt, tab, sumU0, Fin.sum_univ_two]
      decide +kernel
    · obtain ⟨s0,hs0,fa,fb⟩ := f
      have ht := check4 h ![s0] (by intro j; rcases oneCase j with rfl; exact hs0)
        (noise (obs e)) (noise (lat 0 fb)) coin (copyB (lat 0 fa))
      revert ht
      simp only [Pass, front, target, pt, tab, sumUS, sumU0, Fin.sum_univ_two]
      decide +kernel
  · intro e f
    rcases e with e|e
    · have ht := check4 h ![] (fun j => Fin.elim0 j)
        (noise (obs e)) (noise (obs f)) coin coin
      revert ht
      simp only [Pass, front, target, pt, tab, sumU0, Fin.sum_univ_two]
      decide +kernel
    · obtain ⟨s0,hs0,ea,eb⟩ := e
      have ht := check4 h ![s0] (by intro j; rcases oneCase j with rfl; exact hs0)
        (noise (lat 0 eb)) (noise (obs f)) coin (copyB (lat 0 ea))
      revert ht
      simp only [Pass, front, target, pt, tab, sumUS, sumU0, Fin.sum_univ_two]
      decide +kernel
  · intro e f
    rcases f with f|f
    · have ht := check4 h ![] (fun j => Fin.elim0 j)
        (noise (obs e)) (noise (obs f)) coin coin
      revert ht
      simp only [Pass, front, target, pt, tab, sumU0, Fin.sum_univ_two]
      decide +kernel
    · obtain ⟨s0,hs0,fa,fb⟩ := f
      have ht := check4 h ![s0] (by intro j; rcases oneCase j with rfl; exact hs0)
        (noise (obs e)) (noise (lat 0 fb)) coin (copyB (lat 0 fa))
      revert ht
      simp only [Pass, front, target, pt, tab, sumUS, sumU0, Fin.sum_univ_two]
      decide +kernel
  · intro e f g
    rcases e with e|e
    · have ht := check4 h ![] (fun j => Fin.elim0 j)
        (noise (obs e)) (noise (obs g)) (noise (obs f)) coin
      revert ht
      simp only [Pass, front, target, pt, tab, sumU0, Fin.sum_univ_two]
      decide +kernel
    · obtain ⟨s0,hs0,ea,eb⟩ := e
      have ht := check4 h ![s0] (by intro j; rcases oneCase j with rfl; exact hs0)
        (noise (lat 0 eb)) (noise (obs g)) (noise (obs f)) (copyB (lat 0 ea))
      revert ht
      simp only [Pass, front, target, pt, tab, sumUS, sumU0, Fin.sum_univ_two]
      decide +kernel
  · intro e f g
    rcases g with g|g
    · have ht := check4 h ![] (fun j => Fin.elim0 j)
        (noise (obs e)) (noise (obs g)) coin (noise (obs f))
      revert ht
      simp only [Pass, front, target, pt, tab, sumU0, Fin.sum_univ_two]
      decide +kernel
    · obtain ⟨s0,hs0,ga,gb⟩ := g
      have ht := check4 h ![s0] (by intro j; rcases oneCase j with rfl; exact hs0)
        (noise (obs e)) (noise (lat 0 gb)) (copyB (lat 0 ga)) (noise (obs f))
      revert ht
      simp only [Pass, front, target, pt, tab, sumUS, sumU0, Fin.sum_univ_two]
      decide +kernel
  · intro e f
    have ht := check4 h ![] (fun j => Fin.elim0 j)
        (noise (obs e)) coin coin (noise (obs f))
    revert ht
    simp only [Pass, front, target, pt, tab, sumU0, Fin.sum_univ_two]
    decide +kernel
  · intro e f g
    have ht := check4 h ![] (fun j => Fin.elim0 j)
        (noise (obs e)) coin (noise (obs g)) (noise (obs f))
    revert ht
    simp only [Pass, front, target, pt, tab, sumU0, Fin.sum_univ_two]
    decide +kernel
  · intro e f g
    obtain ⟨s0,hs0,fa,fb⟩ := f
    have ht := check4 h ![s0] (by intro j; rcases oneCase j with rfl; exact hs0)
        (noise (obs e)) (noise (obs g)) (noise (lat 0 fb)) (copyB (lat 0 fa))
    revert ht
    simp only [Pass, front, target, pt, tab, sumUS, sumU0, Fin.sum_univ_two]
    decide +kernel

theorem Flow.before {i j k : Fin n} (h : Flow G r j k) (hj : Hidden r j) (he : i ∈ G j) :
    Flow G r i k := by
  induction h with
  | edge e => exact .step (.edge he) hj e
  | step _ hh e ih => exact .step ih hh e

theorem Flow.sub {i j : Fin n} {G' : Graph (Fin n)}
    (h : Flow G' r i j) (hG : Graph.Sub G' G) : Flow G r i j := by
  induction h with
  | edge e => exact .edge (hG _ e)
  | step _ hh e ih => exact .step ih hh (hG _ e)

theorem Flow.first {i j : Fin n} (h : Flow G r i j) : ∃ k, i ∈ G k := by
  induction h with
  | edge e => exact ⟨_,e⟩
  | step _ _ _ ih => exact ih

theorem Flow.last {i j : Fin n} (h : Flow G r i j) : ∃ k, k ∈ G j := by
  cases h with
  | edge e => exact ⟨_,e⟩
  | step _ _ e => exact ⟨_,e⟩

/- A sufficient invariant for moral separation. The valid vertices contain
the ancestral set. Each unconditioned parent has the same label as its
child, so two unconditioned parents agree even for a conditioned child. -/
theorem sep_by_label {X Y Z : Finset (Fin n)} (valid color : Fin n → Prop)
    (hv : ∀ i ∈ X ∪ Y ∪ Z, valid i)
    (hx : ∀ i ∈ X, color i) (hy : ∀ i ∈ Y, ¬ color i)
    (hp : ∀ i j, i ∈ G j → valid j → valid i ∧ (i ∉ Z → (color i ↔ color j))) :
    DSep G X Y Z := by
  suffices main : ∀ (U W : Finset (Fin n)) (b : Prop),
      (∀ i ∈ U ∪ W ∪ Z, valid i) → (∀ i ∈ U, color i ↔ b) →
      (∀ i ∈ W, ¬ (color i ↔ b)) → DSepDir G U W Z by
    refine ⟨main X Y True hv (fun i hi => iff_true_intro (hx i hi))
      (fun i hi e => hy i hi (e.mpr trivial)), ?_⟩
    apply main Y X False
    · rw [union_comm Y X]; exact hv
    · exact fun i hi => iff_false_intro (hy i hi)
    · exact fun i hi e => e.mp (hx i hi)
  intro U W b hb hu hw
  let A := ancestors G (U ∪ W ∪ Z)
  have ha : ∀ i ∈ A, valid i := by
    suffices ∀ d : ℕ, ∀ i ∈ (addParents G)^[d] (U ∪ W ∪ Z), valid i from this _
    intro d
    induction d with
    | zero => exact hb
    | succ d ih =>
      rw [Function.iterate_succ_apply']
      intro i hi
      rcases mem_union.mp hi with h|h
      · exact ih _ h
      · simp only [mem_filter] at h
        obtain ⟨j,hj,he⟩ := h.2
        exact (hp _ _ he (ih j hj)).1
  have edge (i j) (hi : i ∉ Z) (hj : j ∉ Z) (h : moralAdj G A i j) :
      color i ↔ color j := by
    rcases h with ⟨ai,aj,h|h|⟨k,ak,ik,jk⟩⟩
    · exact ((hp _ _ h (ha _ ai)).2 hj).symm
    · exact (hp _ _ h (ha _ aj)).2 hi
    · exact ((hp _ _ ik (ha _ ak)).2 hi).trans ((hp _ _ jk (ha _ ak)).2 hj).symm
  have path : ∀ d : ℕ, ∀ i ∈ (addNeighbours G A Z)^[d] (U \ Z),
      i ∉ Z ∧ (color i ↔ b) := by
    intro d
    induction d with
    | zero =>
      intro i hi
      exact ⟨(mem_sdiff.mp hi).2, hu _ (mem_sdiff.mp hi).1⟩
    | succ d ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with h|h
      · exact ih _ h
      · simp only [mem_filter] at h
        obtain ⟨hjz,i,hi,he⟩ := h.2
        exact ⟨hjz,(edge i j (ih _ hi).1 hjz he).symm.trans (ih _ hi).2⟩
  exact disjoint_left.mpr fun i hi h => hw _ (mem_sdiff.mp h).1
    (path (Fintype.card (Fin n)) i hi).2

/- Lift a labeling of role vertices by following paths to the first role.
Shared hidden sources force agreement by hl, which makes the lifted
label well defined. -/
theorem sep_roles (hr : Function.Injective r) {X Y Z : Finset (Fin n)}
    (A P : R → Prop)
    (hx : ∀ i ∈ X, ∃ a, r a = i ∧ A a ∧ P a)
    (hy : ∀ i ∈ Y, ∃ a, r a = i ∧ A a ∧ ¬ P a)
    (hz : ∀ i ∈ Z, ∃ a, r a = i ∧ A a)
    (hd : ∀ a b, D G r a b → A b → A a ∧ (r a ∉ Z → (P a ↔ P b)))
    (hl : ∀ a b, L G r a b → A a → A b → (P a ↔ P b)) : DSep G X Y Z := by
  let hits (i : Fin n) (a : R) := A a ∧ (r a = i ∨ Hidden r i ∧ Flow G r i (r a))
  let valid (i : Fin n) := ∃ a, hits i a
  let color (i : Fin n) := ∃ a, hits i a ∧ P a
  have same {i a b} (ha : hits i a) (hb : hits i b) : P a ↔ P b := by
    rcases ha with ⟨aa,h|⟨h,fa⟩⟩ <;> rcases hb with ⟨ab,g|⟨g,fb⟩⟩
    · rw [hr (h.trans g.symm)]
    · exact (g _ h).elim
    · exact (h _ g).elim
    · exact hl a b ⟨i,h,fa,fb⟩ aa ab
  have col {i a} (ha : hits i a) : color i ↔ P a := by
    constructor
    · rintro ⟨b,hb,pb⟩
      exact (same hb ha).mp pb
    · exact fun pa => ⟨a,ha,pa⟩
  apply sep_by_label valid color
  · intro i hi
    rcases mem_union.mp hi with h|h
    · rcases mem_union.mp h with h|h
      · obtain ⟨a,ea,aa,_⟩ := hx _ h
        exact ⟨a,aa,Or.inl ea⟩
      · obtain ⟨a,ea,aa,_⟩ := hy _ h
        exact ⟨a,aa,Or.inl ea⟩
    · obtain ⟨a,ea,aa⟩ := hz _ h
      exact ⟨a,aa,Or.inl ea⟩
  · intro i hi
    obtain ⟨a,ea,aa,pa⟩ := hx _ hi
    exact ⟨a,⟨aa,Or.inl ea⟩,pa⟩
  · intro i hi
    obtain ⟨a,ea,aa,pa⟩ := hy _ hi
    exact fun h => pa ((col (a := a) (i := i) ⟨aa,Or.inl ea⟩).mp h)
  · rintro i j hij ⟨b,hb⟩
    have hf : Flow G r i (r b) := by
      rcases hb.2 with h|⟨h,f⟩
      · rw [h]; exact .edge hij
      · exact f.before h hij
    by_cases h : Hidden r i
    · have ha : hits i b := ⟨hb.1,Or.inr ⟨h,hf⟩⟩
      exact ⟨⟨b,ha⟩, fun _ => (col ha).trans (col hb).symm⟩
    · obtain ⟨a,rfl⟩ : ∃ a, r a = i := by simpa [Hidden] using h
      obtain ⟨aa,eq⟩ := hd a b hf hb.1
      have ha : hits (r a) a := ⟨aa,Or.inl rfl⟩
      exact ⟨⟨a,ha⟩, fun hz => (col ha).trans ((eq hz).trans (col hb).symm)⟩

/- With both mediators conditioned on, mark those reached from T by
an arrowhead and possibly a further bidirected edge. The collider
exclusions prevent this marking from reaching Y. -/
theorem no_cond_trail (hr : Function.Injective r)
    (hd : ¬ D G r 0 1) (hb : ¬ I G r 1 0)
    (e : Excl G r 2 3) (f : Excl G r 3 2) :
    DSep G {r 0} {r 1} {r 2, r 3} := by
  let P : R → Prop := ![True,False,I G r 0 2 ∨ (I G r 0 3 ∧ L G r 3 2),
      I G r 0 3 ∨ (I G r 0 2 ∧ L G r 2 3)]
  have a2 (h : I G r 0 2) : P 2 := Or.inl h
  have a3 (h : I G r 0 3) : P 3 := Or.inl h
  have b2 (h : I G r 1 2) : ¬ P 2 := by
    rintro (h'|⟨h',l⟩)
    · exact e.atM h' h
    · exact f.atMN h' l h
  have b3 (h : I G r 1 3) : ¬ P 3 := by
    rintro (h'|⟨h',l⟩)
    · exact f.atM h' h
    · exact e.atMN h' l h
  have eq23 (h : L G r 2 3) : P 2 ↔ P 3 := by
    constructor
    · rintro (a|⟨a,_⟩)
      · exact Or.inr ⟨a,h⟩
      · exact a3 a
    · rintro (a|⟨a,_⟩)
      · exact Or.inr ⟨a,h.sym⟩
      · exact a2 a
  refine sep_roles hr (fun _ => True) P ?_ ?_ ?_ ?_ ?_
  · intro i hi; obtain rfl := mem_singleton.mp hi; exact ⟨0,rfl,trivial,True.intro⟩
  · intro i hi; obtain rfl := mem_singleton.mp hi; exact ⟨1,rfl,trivial,fun h => h⟩
  · intro i hi
    rcases mem_insert.mp hi with hi|hi
    · exact ⟨2,hi.symm,trivial⟩
    · exact ⟨3,(mem_singleton.mp hi).symm,trivial⟩
  · intro a b h _
    refine ⟨trivial, fun hz => ?_⟩
    rcases fourCases a with rfl|rfl|rfl|rfl
    · rcases fourCases b with rfl|rfl|rfl|rfl
      · rfl
      · exact (hd h).elim
      · exact iff_of_true True.intro (a2 (Or.inl h))
      · exact iff_of_true True.intro (a3 (Or.inl h))
    · rcases fourCases b with rfl|rfl|rfl|rfl
      · exact (hb (Or.inl h)).elim
      · rfl
      · exact iff_of_false id (b2 (Or.inl h))
      · exact iff_of_false id (b3 (Or.inl h))
    · exact (hz (mem_insert_self _ _)).elim
    · exact (hz (mem_insert_of_mem (mem_singleton_self _))).elim
  · intro a b h _ _
    rcases fourCases a with rfl|rfl|rfl|rfl <;> rcases fourCases b with rfl|rfl|rfl|rfl
    · rfl
    · exact (hb (Or.inr h.sym)).elim
    · exact iff_of_true True.intro (a2 (Or.inr h))
    · exact iff_of_true True.intro (a3 (Or.inr h))
    · exact (hb (Or.inr h)).elim
    · rfl
    · exact iff_of_false id (b2 (Or.inr h))
    · exact iff_of_false id (b3 (Or.inr h))
    · exact iff_of_true (a2 (Or.inr h.sym)) True.intro
    · exact iff_of_false (b2 (Or.inr h.sym)) id
    · rfl
    · exact eq23 h
    · exact iff_of_true (a3 (Or.inr h.sym)) True.intro
    · exact iff_of_false (b3 (Or.inr h.sym)) id
    · exact (eq23 h.sym).symm
    · rfl

theorem under_D {a b : R} (h : D (under G {r 0}) r a b) :
    a ≠ 0 ∧ D G r a b := by
  obtain ⟨i,hi⟩ := Flow.first h
  exact ⟨fun e => (mem_sdiff.mp hi).2 (mem_singleton.mpr (congrArg r e)),
    Flow.sub h (fun _ _ h => (mem_sdiff.mp h).1)⟩

theorem under_L {a b : R} (h : L (under G {r 0}) r a b) : L G r a b := by
  have hs : Graph.Sub (under G {r 0}) G := fun _ _ h => (mem_sdiff.mp h).1
  obtain ⟨i,hi,ha,hb⟩ := h
  exact ⟨i,hi,ha.sub hs,hb.sub hs⟩

theorem bar_no (r : R → Fin n) (G : Graph (Fin n)) : ¬ I (bar G {r 0}) r 1 0 := by
  have h (i : Fin n) : ¬ Flow (bar G {r 0}) r i (r 0) := by
    intro f
    obtain ⟨j,hj⟩ := f.last
    simp [bar] at hj
  rintro (d|⟨i,_,_,f⟩)
  · exact h _ d
  · exact h _ f

/- When Y has an arrowhead into T, use the treatment-collider and
Y-path exclusions to separate T from the mediators after cutting
outgoing treatment edges. -/
theorem under_Z (hr : Function.Injective r) (h : I G r 1 0)
    (e : Excl G r 2 3) (f : Excl G r 3 2) :
    DSep (under G {r 0}) {r 0} {r 2, r 3} ∅ := by
  let A : R → Prop := ![True, D G r 1 0, True, True]
  let P : R → Prop := ![True, True, False, False]
  refine sep_roles hr A P ?_ ?_ ?_ ?_ ?_
  · intro i hi; exact ⟨0,(mem_singleton.mp hi).symm,True.intro,True.intro⟩
  · intro i hi
    rcases mem_insert.mp hi with hi|hi
    · exact ⟨2,hi.symm,True.intro,fun h => h⟩
    · exact ⟨3,(mem_singleton.mp hi).symm,True.intro,fun h => h⟩
  · simp
  · intro a b d ab
    obtain ⟨na,da⟩ := under_D d
    rcases fourCases a with rfl|rfl|rfl|rfl
    · exact (na rfl).elim
    · rcases fourCases b with rfl|rfl|rfl|rfl
      · exact ⟨da,fun _ => Iff.rfl⟩
      · exact ⟨ab,fun _ => Iff.rfl⟩
      · exact (e.fromY h da).elim
      · exact (f.fromY h da).elim
    · rcases fourCases b with rfl|rfl|rfl|rfl
      · exact (e.atT h (.inl da)).elim
      · exact (e.toY ab (.inl da)).elim
      · exact ⟨True.intro,fun _ => Iff.rfl⟩
      · exact ⟨True.intro,fun _ => Iff.rfl⟩
    · rcases fourCases b with rfl|rfl|rfl|rfl
      · exact (f.atT h (.inl da)).elim
      · exact (f.toY ab (.inl da)).elim
      · exact ⟨True.intro,fun _ => Iff.rfl⟩
      · exact ⟨True.intro,fun _ => Iff.rfl⟩
  · intro a b l aa ab
    have la := under_L l
    rcases fourCases a with rfl|rfl|rfl|rfl <;> rcases fourCases b with rfl|rfl|rfl|rfl <;> try rfl
    · exact (e.atT h (.inr la.sym)).elim
    · exact (f.atT h (.inr la.sym)).elim
    · exact (e.toY aa (.inr la.sym)).elim
    · exact (f.toY aa (.inr la.sym)).elim
    · exact (e.atT h (.inr la)).elim
    · exact (e.toY ab (.inr la)).elim
    · exact (f.atT h (.inr la)).elim
    · exact (f.toY ab (.inr la)).elim

theorem two_sets (hr : Function.Injective r) (T Y : R → Prop)
    (ht : T 0) (hy : Y 1)
    (ct : ∀ a b, a ≠ 0 → D G r a b → T b → T a)
    (cy : ∀ a b, a ≠ 0 → D G r a b → Y b → Y a)
    (dis : ∀ a, T a → Y a → False)
    (sep : ∀ a b, T a → Y b → L G r a b → False) :
    DSep (under G {r 0}) {r 0} {r 1} ∅ := by
  refine sep_roles hr (fun i => T i ∨ Y i) T ?_ ?_ ?_ ?_ ?_
  · intro i hi; exact ⟨0,(mem_singleton.mp hi).symm,Or.inl ht,ht⟩
  · intro i hi; exact ⟨1,(mem_singleton.mp hi).symm,Or.inr hy,fun h => dis 1 h hy⟩
  · simp
  · intro a b d ab
    obtain ⟨na,da⟩ := under_D d
    rcases ab with t|y
    · exact ⟨Or.inl (ct a b na da t),fun _ => iff_of_true (ct a b na da t) t⟩
    · have ha := cy a b na da y
      exact ⟨Or.inr ha,fun _ => iff_of_false (fun h => dis a h ha) (fun h => dis b h y)⟩
  · intro a b l aa ab
    have la := under_L l
    constructor
    · intro ta; exact ab.resolve_right (fun yb => sep a b ta yb la)
    · intro tb; exact aa.resolve_right (fun ya => sep b a tb ya la.sym)

def via (G : Graph (Fin n)) (r : R → Fin n) (a b z : R) :=
  D G r a z ∨ (D G r a b ∧ D G r b z)

theorem extend_via {a b z : R} (d : D G r a b) (h : via G r b a z) : via G r a b z := by
  rcases h with e|⟨_,e⟩
  · exact Or.inr ⟨d,e⟩
  · exact Or.inl e

theorem dis_via {a b : R} (e : Excl G r a b) (f : Excl G r b a)
    (t : via G r a b 0) (y : via G r a b 1) : False := by
  rcases t with t|⟨d,t⟩ <;> rcases y with y|⟨c,y⟩
  · exact e.viaM (.inl t) y
  · exact e.viaMN (.inl t) c y
  · exact f.viaMNrev t d (.inl y)
  · exact f.viaM (.inl t) y

theorem sep_via {a b : R} (e : Excl G r a b) (f : Excl G r b a)
    (t : via G r a b 0) (y : via G r b a 1) (l : L G r a b) : False := by
  rcases t with t|⟨_,t⟩
  · rcases y with y|⟨_,y⟩
    · exact e.across t l y
    · exact e.viaM (.inl t) y
  · exact dis_via f e (.inl t) y

/- Otherwise, track the ancestors of T and Y separately. Among the two
mediators each can feed an endpoint directly or via the other.
The excluded treks keep the two sets disjoint and unconnected by L. -/
theorem under_Y (hr : Function.Injective r) (h : ¬ I G r 1 0)
    (e : Excl G r 2 3) (f : Excl G r 3 2) :
    DSep (under G {r 0}) {r 0} {r 1} ∅ := by
  let T : R → Prop := ![True, False, via G r 2 3 0, via G r 3 2 0]
  let Y : R → Prop := ![False, True, via G r 2 3 1, via G r 3 2 1]
  refine two_sets hr T Y True.intro True.intro ?_ ?_ ?_ ?_
  · intro a b na d t
    rcases fourCases a with rfl|rfl|rfl|rfl
    · exact (na rfl).elim
    · rcases fourCases b with rfl|rfl|rfl|rfl
      · exact (h (.inl d)).elim
      · exact t
      · rcases (show via G r 2 3 0 from t) with t'|⟨c,t'⟩
        · exact (e.pathY t' d).elim
        · exact (f.longY t' c d).elim
      · rcases (show via G r 3 2 0 from t) with t'|⟨c,t'⟩
        · exact (f.pathY t' d).elim
        · exact (e.longY t' c d).elim
    · rcases fourCases b with rfl|rfl|rfl|rfl
      · exact Or.inl d
      · exact False.elim t
      · exact t
      · exact extend_via d t
    · rcases fourCases b with rfl|rfl|rfl|rfl
      · exact Or.inl d
      · exact False.elim t
      · exact extend_via d t
      · exact t
  · intro a b na d y
    rcases fourCases a with rfl|rfl|rfl|rfl
    · exact (na rfl).elim
    · exact True.intro
    · rcases fourCases b with rfl|rfl|rfl|rfl
      · exact False.elim y
      · exact Or.inl d
      · exact y
      · exact extend_via d y
    · rcases fourCases b with rfl|rfl|rfl|rfl
      · exact False.elim y
      · exact Or.inl d
      · exact extend_via d y
      · exact y
  · intro a t y
    rcases fourCases a with rfl|rfl|rfl|rfl
    · exact y
    · exact t
    · exact dis_via e f t y
    · exact dis_via f e t y
  · intro a b t y l
    rcases fourCases a with rfl|rfl|rfl|rfl
    · rcases fourCases b with rfl|rfl|rfl|rfl
      · exact y
      · exact h (.inr l.sym)
      · rcases (show via G r 2 3 1 from y) with u|⟨c,u⟩
        · exact e.viaM (.inr l.sym) u
        · exact e.viaMN (.inr l.sym) c u
      · rcases (show via G r 3 2 1 from y) with u|⟨c,u⟩
        · exact f.viaM (.inr l.sym) u
        · exact f.viaMN (.inr l.sym) c u
    · exact t
    · rcases fourCases b with rfl|rfl|rfl|rfl
      · exact y
      · rcases (show via G r 2 3 0 from t) with u|⟨c,u⟩
        · exact e.viaMrev u (.inr l)
        · exact f.viaMNrev u c (.inr l)
      · exact dis_via e f t y
      · exact sep_via e f t y l
    · rcases fourCases b with rfl|rfl|rfl|rfl
      · exact y
      · rcases (show via G r 3 2 0 from t) with u|⟨c,u⟩
        · exact f.viaMrev u (.inr l)
        · exact e.viaMNrev u c (.inr l)
      · exact sep_via f e t y l
      · exact dis_via f e t y

theorem necessary : Formula.Necessary F C := by
  intro n G hg r hr hv
  have h : Trials G r := getTrials hg hr hv
  have e := exclude0 h
  have f := exclude1 h
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, insert_empty_eq]
  by_cases hb : I G r 1 0
  · right
    have hs : Graph.Sub (bar G {r 0}) G := by
      intro i
      unfold bar
      split <;> simp
    have ha : Acyclic (bar G {r 0}) := by
      obtain ⟨p,hp⟩ := hg
      exact ⟨p,fun i j hj => hp i j (hs _ hj)⟩
    have ht : Trials (bar G {r 0}) r := getTrials ha hr (fun card => (hv card).anti hs)
    exact ⟨under_Z hr hb e f, no_cond_trail hr (no_direct ht) (bar_no r G)
      (exclude0 ht) (exclude1 ht)⟩
  · exact Or.inl ⟨no_cond_trail hr (no_direct h) hb e f, under_Y hr hb e f⟩
end

end IdTheory.Discovered.Shape17

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape17.F IdTheory.Discovered.Shape17.C :=
  IdTheory.Discovered.Shape17.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape17.F IdTheory.Discovered.Shape17.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape17.necessary

#print axioms IdTheory.Discovered.Shape17.necessary
