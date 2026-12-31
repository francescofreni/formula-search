import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape49

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b) (sum_{t} P(t | a, b) P(y | a, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.sum {0} (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2}))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A, T} | {} in G) ∨ (({Y} ⊥ {A} | {} in G) ∧ ({T} ⊥ {B} | {A} in G)))) ∨ (({Y} ⊥ {T} | {A} in G) ∧ ((¬(T ∈ An(B) in G) ∧ ({A} ⊥ {T} | {B} in G[under T])) ∨ (({A} ⊥ {B} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]))))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.or (.dsep ⟨[], []⟩ [1] [2, 0] []) (.and (.dsep ⟨[], []⟩ [1] [2] []) (.dsep ⟨[], []⟩ [0] [3] [2]))))) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [2] [0] [3])) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[], [0]⟩ [2] [0] [])))))
/-!
## Necessity for the nested sum

A wire is a directed path whose internal vertices are outside the four roles.
Write D for wires between roles and H for two wires from a common hidden
source. We use two kinds of certificates involving these relations.

* Positive instances of D and H permit transmission of bits. For each
  obstruction we specify local binary tables, then check the inequality
  of two integers by reduction. The construction works on the original
  DAG, including when paths overlap. The continuity lemma justifies
  copying bits deterministically at intermediate vertices.
* Negative instances give cuts of the ancestral moral graph. We prove
  the cut lemmas by induction over the closure operations in DSep.

The last step combines the certificates by propositional reasoning.
-/

noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

section Continuity
-- Right continuity at zero. We only need the elementary finite arithmetic rules.
def Rt (f : ℝ → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ x, 0 < x → x < d → |f x - f 0| < e

namespace Rt
theorem const (c : ℝ) : Rt (fun _ => c) := by
  intro e he
  exact ⟨1, one_pos, fun _ _ _ => by simpa⟩

theorem arg : Rt id := by
  intro e he
  exact ⟨e, he, fun x hx h => by simpa [abs_of_pos hx]⟩

variable {f g : ℝ → ℝ}
theorem add (hf : Rt f) (hg : Rt g) : Rt (fun x => f x + g x) := by
  intro e he
  obtain ⟨a, ha, fa⟩ := hf (e/2) (by linarith)
  obtain ⟨b, hb, gb⟩ := hg (e/2) (by linarith)
  refine ⟨min a b, lt_min ha hb, fun x hx h => ?_⟩
  rw [add_sub_add_comm]
  refine lt_of_le_of_lt (abs_add_le _ _) ?_
  linarith [fa x hx (lt_min_iff.mp h).1, gb x hx (lt_min_iff.mp h).2]

theorem mul (hf : Rt f) (hg : Rt g) : Rt (fun x => f x * g x) := by
  intro e he
  have p : 0 < |f 0| + 1 := by linarith [abs_nonneg (f 0)]
  have q : 0 < |g 0| + 1 := by linarith [abs_nonneg (g 0)]
  obtain ⟨a, ha, fa⟩ := hf (min 1 (e/2 / (|g 0|+1))) (lt_min one_pos (div_pos (by linarith) q))
  obtain ⟨b, hb, gb⟩ := hg (e/2 / (|f 0|+1)) (div_pos (by linarith) p)
  refine ⟨min a b, lt_min ha hb, fun x hx h => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (fa x hx (lt_min_iff.mp h).1)
  have h₃ := (lt_div_iff₀ p).mp (gb x hx (lt_min_iff.mp h).2)
  have h₄ : |f x| ≤ |f 0|+1 := by linarith [abs_sub_abs_le_abs_sub (f x) (f 0)]
  rw [show f x * g x - f 0 * g 0 = (g x - g 0) * f x + (f x - f 0) * g 0 by ring]
  refine lt_of_le_of_lt (abs_add_le _ _) ?_
  rw [abs_mul, abs_mul]
  linarith [mul_le_mul_of_nonneg_left h₄ (abs_nonneg (g x - g 0)),
    (lt_div_iff₀ q).mp h₂, abs_nonneg (f x - f 0)]

theorem inv (hf : Rt f) (p : 0 < f 0) : Rt (fun x => (f x)⁻¹) := by
  intro e he
  obtain ⟨a,ha,fa⟩ := hf (min (f 0/2) (e*(f 0/2*f 0)))
    (lt_min (by linarith) (mul_pos he (mul_pos (by linarith) p)))
  refine ⟨a,ha,fun x hx h => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (fa x hx h)
  have h₃ : f 0/2 < f x := by linarith [(abs_lt.mp h₁).1]
  have h₄ : 0 < f x := by linarith
  rw [inv_sub_inv h₄.ne' p.ne', abs_div, abs_of_pos (mul_pos h₄ p), abs_sub_comm]
  exact (div_lt_iff₀ (mul_pos h₄ p)).mpr (h₂.trans
    (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h₃ p) he))

theorem eq (hf : Rt f) (hg : Rt g) (h : ∀ x, 0 < x → x < 1 → f x = g x) :
    f 0 = g 0 := by
  by_contra ne
  have hp := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨a,ha,fa⟩ := hf (|f 0-g 0|/2) (by linarith)
  obtain ⟨b,hb,gb⟩ := hg (|f 0-g 0|/2) (by linarith)
  obtain ⟨x,hx,h'⟩ := exists_between (lt_min one_pos (lt_min ha hb))
  obtain ⟨h1,h2⟩ := lt_min_iff.mp h'
  have h₃ := fa x hx (lt_min_iff.mp h2).1
  rw [abs_sub_comm, h x hx h1] at h₃
  linarith [abs_sub_le (f 0) (g x) (g 0), gb x hx (lt_min_iff.mp h2).2]

variable {I : Type} {u : ℝ → I → ℝ}
theorem sum (s : Finset I) (h : ∀ i, Rt (fun x => u x i)) :
    Rt (fun x => ∑ i ∈ s, u x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih => simp only [sum_insert hi]; exact (h i).add ih
theorem prod (s : Finset I) (h : ∀ i, Rt (fun x => u x i)) :
    Rt (fun x => ∏ i ∈ s, u x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | @insert i s hi ih => simp only [prod_insert hi]; exact (h i).mul ih
end Rt

abbrev R := Fin 4
abbrev Bit := Bool
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
abbrev Tab {n : ℕ} (V : Fin n → Type) := ∀ i, (∀ j, V j) → V i → ℝ
def law (p : Tab V) (x : ∀ j, V j) := ∏ i, p i x (x i)
def cutLaw (p : Tab V) (t : Fin n) (x₀ x : ∀ j, V j) :=
  if x t = x₀ t then ∏ i ∈ univ.erase t, p i x (x i) else 0

theorem extend_valid (hv : Formula.Valid G V (F.map r) (r 0) (r 1))
    (p : Tab V) (loc : ∀ i x z, (∀ j ∈ G i, x j = z j) → p i x = p i z)
    (nn : ∀ i x v, 0 ≤ p i x v) (pn : ∀ i x, ∑ v, p i x v = 1)
    (mp : ∀ S : Finset (Fin n), S ⊆ univ.image r → ∀ x, 0 < marg (law p) S x)
    (x : ∀ j, V j) :
    (F.map r).eval (law p) x = marg (cutLaw p (r 0) x) {r 1} x := by
  let f : ℝ → Tab V := fun e i z v => (1 + e * (-1)) * p i z v + e * (Fintype.card (V i) : ℝ)⁻¹
  have fp (i) (z : ∀ j, V j) (v : V i) : Rt (fun e => f e i z v) :=
    ((Rt.const 1 |>.add (Rt.arg.mul (Rt.const (-1)))).mul (Rt.const _)).add
      (Rt.arg.mul (Rt.const _))
  have m (S) (z : ∀ j, V j) : Rt (fun e => marg (law (f e)) S z) := by
    unfold marg law
    apply Rt.sum
    intro y
    exact Rt.prod _ (fun i => fp i y (y i))
  have eq0 : f 0 = p := by funext i z v; simp [f]
  have c (i : R) (S) (hs : S ⊆ univ.image r) (z : ∀ j, V j) :
      Rt (fun e => cond (law (f e)) {r i} S z) := by
    simp only [cond, div_eq_mul_inv]
    exact (m _ _).mul ((m _ _).inv (by rw [eq0]; exact mp S hs z))
  have cf : Rt (fun e => (F.map r).eval (law (f e)) x) := by
    simp only [F, Formula.map, image_insert, image_empty, Formula.eval_sum,
      Formula.eval_mul, Formula.eval_prob]
    apply Rt.sum
    intro z
    apply Rt.mul (c _ _ (by simp [insert_subset_iff]) z)
    apply Rt.mul (c _ _ (by simp) z)
    apply Rt.sum
    intro w
    exact (c _ _ (by simp [insert_subset_iff]) w).mul (c _ _ (by simp [insert_subset_iff]) w)
  have cg : Rt (fun e => marg (cutLaw (f e) (r 0) x) {r 1} x) := by
    unfold marg cutLaw
    apply Rt.sum
    intro z
    by_cases h : z (r 0) = x (r 0)
    · simp only [ite_eq_left h]; exact Rt.prod _ (fun i => fp i z (z i))
    · simp only [ite_eq_right h]; exact Rt.const 0
  rw [← eq0]
  apply cf.eq cg
  intro e he h1
  have cp (i) : 0 < (Fintype.card (V i) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x i⟩)
  let M : Model G V := {
    cpt := f e
    local_ := by intro i z w h; simp only [f, loc i z w h]
    pos := by
      intro i z v
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (nn i z v))
        (mul_pos he (inv_pos.mpr (cp i)))
    norm := by
      intro i z
      simp only [f, sum_add_distrib, ← mul_sum, pn, sum_const, card_univ, nsmul_eq_mul]
      rw [mul_one, mul_inv_cancel₀ (cp i).ne']
      ring }
  have hm := hv M x
  have hd : M.doJoint {r 0} x = cutLaw (f e) (r 0) x := by
    funext z
    simp [Model.doJoint, cutLaw, sdiff_singleton_eq_erase, M]
  rw [Model.effect, hd] at hm
  exact hm

end Continuity

section Simulation
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {S : Type} [Fintype S] [DecidableEq S]

-- Group the independent draws at each vertex, including all bits generated
-- at a single common cause.
abbrev Block (g : S → Fin n) (i : Fin n) := {s // g s = i} → Bit
def groupBits (g : S → Fin n) : (S → Bit) ≃ (∀ i, Block g i) where
  toFun q _ s := q s
  invFun u s := u (g s) ⟨s,rfl⟩
  left_inv _ := rfl
  right_inv u := by
    funext i s
    rcases s with ⟨s,rfl⟩
    rfl

-- For each tuple of parent observations, select an assignment representing
-- it if possible, and overwrite just the bits generated here.
def rep (G : Graph (Fin n)) (g : S → Fin n) (v : (S → Bit) → ∀ i, V i)
    (i : Fin n) (x : ∀ j, V j) (u : Block g i) : S → Bit :=
  let a := Classical.epsilon (fun q => ∀ j ∈ G i, v q j = x j)
  fun s => if h : g s = i then u ⟨s,h⟩ else a s

def sim (G : Graph (Fin n)) (g : S → Fin n) (v : (S → Bit) → ∀ i, V i)
    (f : S → (S → Bit) → Bit → ℝ) : Tab V := fun i x z =>
  ∑ u : Block g i, if z = v (rep G g v i x u) i then
    ∏ s : {s // g s = i}, f s (rep G g v i x u) (u s) else 0

variable (g : S → Fin n) (v : (S → Bit) → ∀ i, V i) (f : S → (S → Bit) → Bit → ℝ)
omit [∀ i, Fintype (V i)] in
theorem sim_local (i) (x z : ∀ j, V j) (h : ∀ j ∈ G i, x j = z j) :
    sim G g v f i x = sim G g v f i z := by
  have e : (fun q => ∀ j ∈ G i, v q j = x j) = (fun q => ∀ j ∈ G i, v q j = z j) := by
    funext q
    exact propext (forall₂_congr fun j hj => by rw [h j hj])
  have eq : rep G g v i x = rep G g v i z := by unfold rep; rw [e]
  unfold sim; rw [eq]

omit [∀ i, Fintype (V i)] in
theorem sim_nn (h : ∀ s q b, 0 < f s q b) (i x z) : 0 ≤ sim G g v f i x z := by
  apply sum_nonneg
  intro u _
  split
  · exact prod_nonneg fun _ _ => (h _ _ _).le
  · exact le_rfl

def LocalBits (G : Graph (Fin n)) (g : S → Fin n) (v : (S → Bit) → ∀ i, V i)
    (f : S → (S → Bit) → Bit → ℝ) : Prop :=
  (∀ s q q', (∀ j ∈ G (g s), v q j = v q' j) → f s q = f s q') ∧
  (∀ i q q', (∀ j ∈ G i, v q j = v q' j) → (∀ s, g s = i → q s = q' s) →
    v q i = v q' i)

theorem sim_norm (hl : LocalBits G g v f) (hn : ∀ s q, ∑ b, f s q b = 1)
    (hprev : ∀ i q q', (∀ s, g s ≠ i → q s = q' s) → ∀ j ∈ G i, v q j = v q' j)
    (i x) : ∑ z, sim G g v f i x z = 1 := by
  unfold sim
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true]
  let a := rep G g v i x (fun _ => false)
  calc
    _ = ∑ u : Block g i, ∏ s : {s // g s = i}, f s a (u s) := by
      refine sum_congr rfl fun u _ => prod_congr rfl fun s _ => ?_
      have h : ∀ j ∈ G i, v (rep G g v i x u) j = v a j :=
        hprev _ _ _ (by intro s hs; simp [rep,a,hs])
      rw [hl.1 s (rep G g v i x u) a (by rw [s.property]; exact h)]
    _ = 1 := by rw [← Fintype.prod_sum]; simp only [hn, prod_const_one]

theorem sim_integral (hg : Acyclic G) (hl : LocalBits G g v f)
    (W : (∀ i, V i) → ℝ) :
    (∑ x, law (sim G g v f) x * W x) =
      ∑ q, (∏ s, f s q (q s)) * W (v q) := by
  obtain ⟨d,hd⟩ := hg
  let a (q : S → Bit) i x := rep G g v i x (groupBits g q i)
  have step (i) (q : S → Bit) (x : ∀ i, V i) (h : ∀ j ∈ G i, x j = v q j) :
      (∀ j ∈ G i, v (a q i x) j = v q j) ∧ v (a q i x) i = v q i := by
    let b := Classical.epsilon (fun q => ∀ j ∈ G i, v q j = x j)
    have hb : ∀ j ∈ G i, v b j = x j :=
      Classical.epsilon_spec (p := fun q => ∀ j ∈ G i, v q j = x j)
        ⟨q, fun j hj => (h j hj).symm⟩
    have aux (k : ℕ) (j) (hj : d j = k) (lt : k < d i) : v (a q i x) j = v b j := by
      induction k using Nat.strong_induction_on generalizing j with
      | ind k ih =>
        apply hl.2
        · intro m hm
          have hh : d m < k := hj ▸ hd j m hm
          exact ih _ hh _ rfl (hh.trans lt)
        · intro s hs
          have hne : g s ≠ i := by rw [hs]; intro he; rw [he] at hj; omega
          simp [a,rep,hne,b]
    have h' : ∀ j ∈ G i, v (a q i x) j = v q j :=
      fun j hj => (aux _ j rfl (hd i j hj)).trans ((hb j hj).trans (h j hj))
    exact ⟨h', hl.2 _ _ _ h' (by intro s hs; simp [a,rep,hs,groupBits])⟩
  have compat (q) (x : ∀ i, V i) :
      (∀ i, x i = v (a q i x) i) ↔ x = v q := by
    constructor
    · intro h
      funext j
      suffices ∀ k i, d i = k → x i = v q i from this _ j rfl
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        rintro i rfl
        exact (h i).trans (step i q x (fun j hj => ih _ (hd i j hj) j rfl)).2
    · rintro rfl i
      exact (step i q _ (fun _ _ => rfl)).2.symm
  unfold law sim
  simp only [Fintype.prod_sum, sum_mul]
  rw [sum_comm]
  symm
  refine Fintype.sum_equiv (groupBits g) _ _ fun q => ?_
  simp only [Fintype.prod_ite_zero]
  rw [sum_eq_single (v q)]
  · rw [ite_eq_left ((compat q (v q)).mpr rfl)]
    congr 1
    rw [← Fintype.prod_fiberwise g (fun s => f s q (q s))]
    refine prod_congr rfl fun i _ => prod_congr rfl fun s _ => ?_
    have he := hl.1 s (a q i (v q)) q (by rw [s.property]; exact (step i q _ (fun _ _ => rfl)).1)
    exact congrFun he.symm (q s)
  · intro x _ h
    rw [ite_eq_right (mt (compat q x).mp h), zero_mul]
  · simp
end Simulation

section Wires
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

def Hidden (r : R → Fin n) (i : Fin n) := ∀ k, r k ≠ i
-- A nonempty directed path with all internal vertices outside the roles.
inductive Wire (G : Graph (Fin n)) (r : R → Fin n) : Fin n → Fin n → Prop
  | edge {i j} : i ∈ G j → Wire G r i j
  | step {i j k} : i ∈ G j → Hidden r j → Wire G r j k → Wire G r i k

theorem Wire.last {i k} (h : Wire G r i k) :
    ∃ j ∈ G k, i = j ∨ Hidden r j ∧ Wire G r i j := by
  induction h with
  | edge e => exact ⟨_,e,Or.inl rfl⟩
  | @step i j k e hj _ ih =>
    obtain ⟨m,hm,rfl|⟨hh,w⟩⟩ := ih
    · exact ⟨_,hm,.inr ⟨hj,.edge e⟩⟩
    · exact ⟨_,hm,.inr ⟨hh,.step e hj w⟩⟩

theorem Wire.lt {i j} (w : Wire G r i j) {d : Fin n → ℕ}
    (hd : ∀ i, ∀ j ∈ G i, d j < d i) : d i < d j := by
  induction w with
  | edge e => exact hd _ _ e
  | step e _ _ ih => exact lt_trans (hd _ _ e) ih

def D (G : Graph (Fin n)) (r : R → Fin n) (i j : R) := Wire G r (r i) (r j)
def H (G : Graph (Fin n)) (r : R → Fin n) (i j : R) :=
  ∃ u, Hidden r u ∧ Wire G r u (r i) ∧ Wire G r u (r j)

variable {S : Type} [Fintype S] [DecidableEq S]
structure Net (G : Graph (Fin n)) (r : R → Fin n) (S : Type) where
  g : S → Fin n
  role : R → S
  atRole : ∀ s k, g s = r k ↔ s = role k

namespace Net
variable (N : Net G r S)
def Seen (i : Fin n) (s : S) := N.g s = i ∨ Hidden r i ∧ Wire G r (N.g s) i
open Classical in
noncomputable instance decSeen (i) : DecidablePred (N.Seen i) := fun _ => propDecidable _
abbrev View (i) := {s // N.Seen i s} → Bit
def sizes (i) := Fintype.card (N.View i)
abbrev Val (i) := Fin (N.sizes i)
def enc (i) : N.View i ≃ N.Val i := Fintype.equivFin _
def view (q : S → Bit) (i) : N.Val i := N.enc i (fun s => q s)
theorem same (q q' : S → Bit) (i) :
    N.view q i = N.view q' i ↔ ∀ s, N.Seen i s → q s = q' s := by
  rw [view, view, EmbeddingLike.apply_eq_iff_eq, funext_iff]
  exact Subtype.forall

theorem readBit {i s} {q q' : S → Bit} (w : Wire G r (N.g s) i)
    (e : ∀ j ∈ G i, N.view q j = N.view q' j) : q s = q' s := by
  obtain ⟨j,hj,h⟩ := w.last
  exact (N.same _ _ j).mp (e j hj) s h

theorem stable (i) (q q' : S → Bit) (e : ∀ j ∈ G i, N.view q j = N.view q' j)
    (h : ∀ s, N.g s = i → q s = q' s) : N.view q i = N.view q' i := by
  apply (N.same _ _ _).mpr
  rintro s (hs|⟨_,w⟩)
  · exact h s hs
  · exact N.readBit w e

theorem prev (hg : Acyclic G) (i) (q q' : S → Bit)
    (h : ∀ s, N.g s ≠ i → q s = q' s) (j) (hj : j ∈ G i) : N.view q j = N.view q' j := by
  obtain ⟨d,hd⟩ := hg
  apply (N.same _ _ _).mpr
  intro s hs
  apply h
  have lt : d (N.g s) ≤ d j := by
    rcases hs with h'|⟨_,w⟩
    · rw [h']
    · exact (w.lt hd).le
  intro eq
  rw [eq] at lt
  exact not_lt_of_ge lt (hd i j hj)

omit [Fintype S] [DecidableEq S] in
theorem gen (k) : N.g (N.role k) = r k := (N.atRole _ _).mpr rfl

def bit (k : R) : N.Val (r k) ≃ Bit where
  toFun z := (N.enc _).symm z ⟨N.role k, Or.inl (N.gen k)⟩
  invFun b := N.enc _ (fun _ => b)
  left_inv z := by
    apply (N.enc _).symm.injective
    rw [Equiv.symm_apply_apply]
    funext s
    have h : s = (⟨N.role k, Or.inl (N.gen k)⟩ : {s // N.Seen (r k) s}) := by
      apply Subtype.ext
      rcases s.property with hs|hs
      · exact (N.atRole _ _).mp hs
      · exact (hs.1 k rfl).elim
    rw [h]
  right_inv b := by simp

@[simp] theorem bit_view (q : S → Bit) (k) : N.bit k (N.view q (r k)) = q (N.role k) := by
  simp [bit,view]

variable (f : S → (S → Bit) → Bit → ℝ)
abbrev table := sim G N.g N.view f
-- A role samples exactly one bit.
theorem role_prob (hg : Acyclic G) (k : R) (x : ∀ i, N.Val i) (z : N.Val (r k)) :
    ∃ a : S → Bit, (∀ q, x = N.view q → ∀ j ∈ G (r k), N.view a j = N.view q j) ∧
      N.table f (r k) x z = f (N.role k) a (N.bit k z) := by
  let i := r k
  let u (b : Bit) : Block N.g i := fun _ => b
  let e : Bit ≃ Block N.g i := {
    toFun := u
    invFun := fun p => p ⟨_,N.gen k⟩
    left_inv := fun _ => rfl
    right_inv := by
      intro p
      funext s
      exact congrArg p (Subtype.ext ((N.atRole s k).mp s.property).symm) }
  let a (b) := rep G N.g N.view i x (u b)
  refine ⟨a (N.bit k z), ?_, ?_⟩
  · intro q hx j hj
    let c := Classical.epsilon (fun q => ∀ j ∈ G i, N.view q j = x j)
    have hc : ∀ j ∈ G i, N.view c j = x j :=
      Classical.epsilon_spec (p := fun q => ∀ j ∈ G i, N.view q j = x j)
        ⟨q, fun j _ => (congrFun hx j).symm⟩
    exact (N.prev hg i _ c (by intro s hs; simp [a,rep,hs,c]) j hj).trans
      ((hc j hj).trans (congrFun hx j))
  · unfold table sim
    rw [← Equiv.sum_comp e]
    have hb (b) : N.bit k (N.view (a b) (r k)) = b := by
      rw [bit_view]
      simp [a, rep, i, N.gen k, u]
    have hc (b) : z = N.view (a b) (r k) ↔ N.bit k z = b := by
      rw [← (N.bit k).injective.eq_iff, hb]
    rw [sum_eq_single (N.bit k z)]
    · erw [ite_eq_left ((hc (N.bit k z)).mpr rfl)]
      let : Unique {s // N.g s = r k} := {
        default := ⟨_,N.gen k⟩
        uniq := fun s => Subtype.ext ((N.atRole s k).mp s.property) }
      rw [Fintype.prod_unique]
      rfl
    · intro b _ h
      exact ite_eq_right (mt (hc b).mp (Ne.symm h))
    · simp
end Net
end Wires

-- Integer arithmetic used for the small numerical witnesses.
structure Fr where
  num : ℕ
  den : ℕ
  pos : 0 < den

namespace Fr
def value (x : Fr) := (x.num : ℝ) / x.den
def ratio (a b : ℕ) : Fr := if h : 0 < b then ⟨a,b,h⟩ else ⟨0,1,by decide⟩
def plus (x y : Fr) : Fr :=
  ⟨x.num*y.den + y.num*x.den, x.den*y.den, Nat.mul_pos x.pos y.pos⟩
def times (x y : Fr) : Fr := ⟨x.num*y.num,x.den*y.den,Nat.mul_pos x.pos y.pos⟩
theorem nz (x : Fr) : (x.den : ℝ) ≠ 0 := (Nat.cast_pos.mpr x.pos).ne'
@[simp] theorem val_ratio (a b) : (ratio a b).value = (a : ℝ) / b := by
  unfold ratio
  split
  · rfl
  · have : b = 0 := by omega
    simp [value,this]
@[simp] theorem val_plus (x y : Fr) : (x.plus y).value = x.value + y.value := by
  simp only [value, plus, Nat.cast_add, Nat.cast_mul]
  rw [div_add_div _ _ x.nz y.nz, mul_comm (x.den : ℝ)]
  ring
@[simp] theorem val_times (x y : Fr) : (x.times y).value = x.value * y.value := by
  simp only [value, times, Nat.cast_mul, div_mul_div_comm]
theorem cmp {x y} (h : value x = value y) : x.num*y.den = y.num*x.den := by
  exact_mod_cast (div_eq_div_iff x.nz y.nz).mp h
end Fr

abbrev Src (k : ℕ) := R ⊕ Fin k
abbrev Inputs (k : ℕ) := R → List (Src k)
section Numbers
variable {k : ℕ}
def tally {S : Type} (q : S → Bit) : List S → ℕ
  | [] => 0
  | s::l => (if q s then 1 else 0) + tally q l
-- Eight equally weighted tickets. Two plus the capped input count give true.
def wt (p : Inputs k) (q : Src k → Bit) (s : Src k) (b : Bit) : ℕ :=
  let d := 2 + min 4 (tally q (Sum.elim p (fun _ => []) s))
  if b then d else 8-d

def vsum : (j : ℕ) → ((Fin j → Bit) → ℕ) → ℕ
  | 0, f => f (fun _ => false)
  | j+1, f => vsum j (fun q => f (Fin.cons true q) + f (Fin.cons false q))
def vprod : (j : ℕ) → (Fin j → ℕ) → ℕ
  | 0, _ => 1
  | j+1, f => f 0 * vprod j (fun i => f i.succ)
theorem vsum_eq (j) (f : (Fin j → Bit) → ℕ) : vsum j f = ∑ q, f q := by
  induction j with
  | zero =>
    rw [vsum,Fintype.sum_unique]
    congr 1
    exact Subsingleton.elim _ _
  | succ j ih =>
    rw [vsum,ih,sum_add_distrib,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (j+1) => Bit)),
      Fintype.sum_prod_type,Fintype.sum_bool]
    rfl
theorem vprod_eq (j) (f : Fin j → ℕ) : vprod j f = ∏ i, f i := by
  induction j with
  | zero => simp [vprod]
  | succ j ih => rw [vprod,ih,Fin.prod_univ_succ]

def mass (p : Inputs k) (cut : Bool) (q : Src k → Bit) :=
  let w := fun s => if cut && s == Sum.inl (0 : R) then 8 else wt p q s (q s)
  vprod 4 (fun i => w (.inl i)) * vprod k (fun i => w (.inr i))
def event (p : Inputs k) (cut : Bool) (L : List R) (x : R → Bit) :=
  vsum 4 (fun z => if L.all (fun i => z i == x i) then
    vsum k (fun u => mass p cut (Sum.elim z u)) else 0)
def total (k : ℕ) := 8^(4+k)

def addBit (f : Bit → Fr) := (f true).plus (f false)
def part (p : Inputs k) (i : R) (L : List R) (x : R → Bit) :=
  Fr.ratio (event p false (i::L) x) (event p false L x)
def calcF (p : Inputs k) (x : R → Bit) :=
  addBit fun b => addBit fun a =>
    let z := Function.update (Function.update x 3 b) 2 a
    (part p 2 [0,3] z).times ((part p 3 [] z).times (addBit fun t =>
      let y := Function.update z 0 t
      (part p 0 [2,3] y).times (part p 1 [0,2] y)))

def baseX : R → Bit := fun i => i == 1
def passes (p : Inputs k) :=
  let x := calcF p baseX
  x.num * total k = event p true [0,1] baseX * x.den
instance (p : Inputs k) : Decidable (passes p) := by unfold passes; infer_instance
theorem event_eq (p : Inputs k) (c : Bool) (L : List R) (x : R → Bit) :
    event p c L x = ∑ q : Src k → Bit,
      if ∀ i ∈ L, q (.inl i) = x i then mass p c q else 0 := by
  rw [event,vsum_eq,← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow R (Fin k) Bit).symm,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  change _ = ∑ u : Fin k → Bit, if ∀ i ∈ L, z i = x i then mass p c (Sum.elim z u) else 0
  simp only [vsum_eq, List.all_eq_true, beq_iff_eq]
  split <;> simp_all

end Numbers

section Evaluation
variable {n k : ℕ} {G : Graph (Fin n)} {r : R → Fin n}
def prob (p : Inputs k) (s : Src k) (q : Src k → Bit) (b : Bit) :=
  (wt p q s b : ℝ) / 8

theorem prob_pos (p : Inputs k) (s q b) : 0 < prob p s q b := by
  apply div_pos _ (by norm_num)
  apply Nat.cast_pos.mpr
  simp only [wt]
  split <;> omega

theorem prob_norm (p : Inputs k) (s q) : ∑ b, prob p s q b = 1 := by
  rw [Fintype.sum_bool,prob,prob,← add_div,← Nat.cast_add]
  have h : wt p q s true + wt p q s false = 8 := by simp only [wt, ite_true, Bool.false_eq_true, ite_false]; omega
  rw [h]; norm_num

theorem tot_pos (k) : 0 < (total k : ℝ) := by
  exact Nat.cast_pos.mpr (pow_pos (by decide : (0 : ℕ) < 8) _)

def tr : Src k := Sum.inl 0
theorem mass_eq (p : Inputs k) (q : Src k → Bit) (c : Bool) :
    (mass p c q : ℝ) / total k =
    (∏ s, prob p s q (q s)) * (if c then (prob p tr q (q tr))⁻¹ else 1) := by
  let w := fun s => if c && s == (tr : Src k) then 8 else wt p q s (q s)
  have hm : mass p c q = ∏ s, w s := by
    rw [Fintype.prod_sum_type]
    unfold mass
    simp only [vprod_eq]
    rfl
  rw [hm, Nat.cast_prod]
  have ht : (total k : ℝ) = ∏ _ : Src k, (8 : ℝ) := by
    simp [total,Src,R]
  rw [ht, ← prod_div_distrib]
  let f := fun s => if s = (tr : Src k) then (if c then (prob p tr q (q tr))⁻¹ else 1) else 1
  have hf : ∏ s, f s = (if c then (prob p tr q (q tr))⁻¹ else 1) :=
    Fintype.prod_ite_eq' _ (fun _ => _)
  rw [← hf, ← prod_mul_distrib]
  refine prod_congr rfl fun s _ => ?_
  by_cases h : s = tr
  · subst s
    cases c
    · simp [f, w, prob]
    · simp [f,w,mul_inv_cancel₀ (prob_pos p tr q (q tr)).ne']
  · simp [f, w, h, prob]

namespace Net
variable (N : Net G r (Src k)) (p : Inputs k)
def read (x : ∀ i, N.Val i) (j : R) := N.bit j (x (r j))
def matchesAt (L : List R) (x z : ∀ i, N.Val i) : Prop :=
  ∀ j ∈ roleSet r L, z j = x j
instance decMatches (L : List R) (x z : ∀ i, N.Val i) : Decidable (N.matchesAt L x z) := by
  unfold matchesAt; infer_instance

theorem match_iff (hr : N.role = Sum.inl) (L : List R) (x : ∀ i, N.Val i) (q) :
    N.matchesAt L x (N.view q) ↔ ∀ i ∈ L, q (.inl i) = N.read x i := by
  simp only [matchesAt, roleSet, List.mem_toFinset, List.mem_map]
  constructor
  · intro h i hi
    have he := congrArg (N.bit i) (h (r i) ⟨i,hi,rfl⟩)
    rwa [bit_view,hr] at he
  · rintro h _ ⟨i,hi,rfl⟩
    apply (N.bit i).injective
    rw [bit_view,hr]
    exact h i hi

abbrev P := N.table (prob p)

theorem measure (hr : N.role = Sum.inl) (hg : Acyclic G)
    (hl : LocalBits G N.g N.view (prob p)) (c : Bool) (L : List R) (x : ∀ i, N.Val i) :
    (∑ z, law (N.P p) z * (if N.matchesAt L x z then
        (if c then (N.P p (r 0) z (z (r 0)))⁻¹ else 1) else 0)) =
      (event p c L (N.read x) : ℝ) / total k := by
  unfold P table
  rw [sim_integral _ _ _ hg hl,event_eq,Nat.cast_sum,sum_div]
  refine sum_congr rfl fun q _ => ?_
  obtain ⟨a,ha,he⟩ := N.role_prob (prob p) hg 0 (N.view q) (N.view q (r 0))
  rw [hl.1 (N.role 0) a q (by rw [N.gen]; exact ha q rfl), bit_view, hr] at he
  by_cases h : N.matchesAt L x (N.view q)
  · rw [ite_eq_left h, ite_eq_left ((N.match_iff hr L x q).mp h), mass_eq]
    unfold table at he
    rw [he]
    rfl
  · simp only [ite_eq_right h, ite_eq_right (mt (N.match_iff hr L x q).mpr h),
      Nat.cast_zero,zero_div,mul_zero]

theorem margin (hr : N.role = Sum.inl) (hg : Acyclic G)
    (hl : LocalBits G N.g N.view (prob p)) (L : List R) (x : ∀ i, N.Val i) :
    marg (law (N.P p)) (roleSet r L) x = (event p false L (N.read x) : ℝ) / total k := by
  rw [← N.measure p hr hg hl,marg,sum_filter]
  simp [matchesAt]
  refine sum_congr rfl fun z _ => ?_
  split <;> rfl

theorem intervene (hr : N.role = Sum.inl) (hg : Acyclic G)
    (hl : LocalBits G N.g N.view (prob p)) (x : ∀ i, N.Val i) :
    marg (cutLaw (N.P p) (r 0) x) {r 1} x =
      (event p true [0,1] (N.read x) : ℝ) / total k := by
  rw [← N.measure p hr hg hl,marg,sum_filter]
  refine sum_congr rfl fun z _ => ?_
  obtain ⟨a,_,he⟩ := N.role_prob (prob p) hg 0 z (z (r 0))
  have hn : N.P p (r 0) z (z (r 0)) ≠ 0 := by unfold P; rw [he]; exact (prob_pos _ _ _ _).ne'
  by_cases hy : z (r 1) = x (r 1) <;> by_cases ht : z (r 0) = x (r 0) <;>
    simp [cutLaw,matchesAt,hy,ht,law]
  rw [← ht, ← prod_erase_mul _ _ (mem_univ (r 0)),mul_assoc,mul_inv_cancel₀ hn,mul_one]

theorem positive (hr : N.role = Sum.inl) (hg : Acyclic G)
    (hl : LocalBits G N.g N.view (prob p)) (A : Finset (Fin n)) (ha : A ⊆ univ.image r)
    (x : ∀ i, N.Val i) : 0 < marg (law (N.P p)) A x := by
  let q : Src k → Bit := Sum.elim (N.read x) (fun _ => false)
  unfold marg
  rw [sum_filter]
  have h : ∀ z : (∀ i, N.Val i), (if ∀ i ∈ A, z i = x i then law (N.P p) z else 0) =
      law (N.P p) z * (if ∀ i ∈ A, z i = x i then 1 else 0) := by intro z; split <;> simp
  have hsum : (∑ z, if ∀ i ∈ A, z i = x i then law (N.P p) z else 0) = _ := sum_congr (s₁ := univ) rfl (fun z _ => h z)
  refine lt_of_lt_of_eq ?_ (hsum.symm.trans ?_)
  case refine_2 =>
    refine sum_congr rfl fun z _ => ?_
    split <;> rfl
  unfold P table
  rw [sim_integral _ _ _ hg hl]
  refine sum_pos' (fun z _ => mul_nonneg (prod_nonneg fun _ _ => (prob_pos _ _ _ _).le)
    (by split <;> norm_num)) ⟨q,mem_univ _,?_⟩
  have eq : ∀ i ∈ A, N.view q i = x i := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp (ha hi)
    apply (N.bit j).injective
    rw [bit_view,hr]
    rfl
  rw [ite_eq_left eq,mul_one]
  exact prod_pos fun _ _ => prob_pos _ _ _ _
end Net
end Evaluation

section Apply
variable {n k : ℕ} {G : Graph (Fin n)} {r : R → Fin n}
namespace Net
variable (N : Net G r (Src k)) (p : Inputs k)
theorem cond_part (hr : N.role = Sum.inl) (hg : Acyclic G)
    (hl : LocalBits G N.g N.view (prob p)) (i : R) (L : List R) (x : ∀ i, N.Val i) :
    cond (law (N.P p)) {r i} (roleSet r L) x = (part p i L (N.read x)).value := by
  rw [cond,singleton_union,← roleSet_cons,N.margin p hr hg hl,N.margin p hr hg hl,
    div_div_div_cancel_right₀ (tot_pos _).ne',part,Fr.val_ratio]

theorem sum_read (inj : Function.Injective r) (x : ∀ i, N.Val i) (i : R)
    (f : (∀ j, N.Val j) → ℝ) (g : (R → Bit) → Fr)
    (h : ∀ z, f z = (g (N.read z)).value) :
    ∑ u, f (Function.update x (r i) u) =
      (addBit fun b => g (Function.update (N.read x) i b)).value := by
  have he (b : Bit) :
      N.read (Function.update x (r i) ((N.bit i).symm b)) = Function.update (N.read x) i b := by
    funext j
    by_cases hj : j = i
    · subst j; simp [read]
    · simp [read, Function.update_of_ne hj, Function.update_of_ne (inj.ne hj)]
  rw [← Equiv.sum_comp (N.bit i).symm,Fintype.sum_bool]
  simp only [h,he,addBit,Fr.val_plus]

theorem foldsum (S : Finset (Fin n)) (J : Formula (Fin n)) (x : ∀ i, N.Val i) :
    (Formula.sum S J).eval (law (N.P p)) x = ∑ z ∈ off S x, J.eval (law (N.P p)) z := rfl

theorem eval_calc (inj : Function.Injective r) (hr : N.role = Sum.inl) (hg : Acyclic G)
    (hl : LocalBits G N.g N.view (prob p)) (x : ∀ i, N.Val i) :
    (F.map r).eval (law (N.P p)) x = (calcF p (N.read x)).value := by
  have h2 : r 2 ∉ ({r 3} : Finset _) := by simp [inj.eq_iff]
  have single (j : R) (w : ∀ i, N.Val i) (h : (∀ i, N.Val i) → ℝ) :
      ∑ z ∈ off {r j} w, h z = ∑ u, h (Function.update w (r j) u) := by
    have e := sum_off_insert (o := r j) (notMem_empty _) w h
    rw [off_empty,sum_singleton] at e
    exact e
  simp only [F,Formula.map,image_insert,image_empty,image_singleton,N.foldsum p,
    Formula.eval_mul,Formula.eval_prob,sum_off_insert h2,single]
  let c (i) L (z : ∀ j, N.Val j) := cond (law (N.P p)) {r i} L z
  let f₀ := fun w => c 0 {r 2,r 3} w * c 1 {r 0,r 2} w
  let g₀ := fun w => (part p 0 [2,3] w).times (part p 1 [0,2] w)
  have eq₀ (w) : f₀ w = (g₀ (N.read w)).value := by
    unfold f₀ g₀ c
    rw [Fr.val_times]
    exact congrArg₂ (· * ·) (by simpa using N.cond_part p hr hg hl 0 [2,3] w)
      (by simpa using N.cond_part p hr hg hl 1 [0,2] w)
  let f₂ := fun z => c 2 {r 0,r 3} z * (c 3 ∅ z * ∑ u, f₀ (Function.update z (r 0) u))
  let g₂ := fun z => (part p 2 [0,3] z).times ((part p 3 [] z).times
    (addBit fun t => g₀ (Function.update z 0 t)))
  have eq₂ (z) : f₂ z = (g₂ (N.read z)).value := by
    unfold f₂ g₂ c
    rw [Fr.val_times,Fr.val_times]
    exact congrArg₂ (· * ·) (by simpa using N.cond_part p hr hg hl 2 [0,3] z)
      (congrArg₂ (· * ·) (by simpa using N.cond_part p hr hg hl 3 [] z)
        (N.sum_read inj z 0 f₀ g₀ eq₀))
  exact N.sum_read inj x 3 (fun z => ∑ u, f₂ (Function.update z (r 2) u))
    (fun z => addBit fun a => g₂ (Function.update z 2 a))
    (fun y => N.sum_read inj y 2 f₂ g₂ eq₂)

theorem test (inj : Function.Injective r) (hr : N.role = Sum.inl) (hg : Acyclic G)
    (hl : LocalBits G N.g N.view (prob p))
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : passes p := by
  let x := N.view (Sum.elim baseX (fun _ => false))
  have h := extend_valid (hv N.sizes) (N.P p) (sim_local _ _ _)
    (sim_nn _ _ _ (prob_pos _)) (sim_norm _ _ _ hl (prob_norm _) (N.prev hg))
    (N.positive p hr hg hl) x
  have hx : N.read x = baseX := by funext j; simp [read,x,hr]
  rw [N.eval_calc p inj hr hg hl,N.intervene p hr hg hl,hx] at h
  exact_mod_cast (div_eq_div_iff (Fr.nz _) (tot_pos _).ne').mp h
end Net

theorem tally_eq {S : Type} {q q' : S → Bit} {l : List S}
    (h : ∀ s ∈ l, q s = q' s) : tally q l = tally q' l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [List.forall_mem_cons] at h
    rw [tally,tally,h.1,ih h.2]

def fits (G : Graph (Fin n)) (r : R → Fin n) (p : Inputs k) (b : Fin k → R × R) : Prop :=
  (∀ u, H G r (b u).1 (b u).2) ∧
  ∀ j, ∀ s ∈ p j, Sum.elim (fun i => D G r i j)
    (fun u => j = (b u).1 ∨ j = (b u).2) s

theorem exclude (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (p : Inputs k) (b : Fin k → R × R) (bad : ¬passes p) : ¬fits G r p b := by
  rintro ⟨hb,hp⟩
  unfold H at hb
  choose u hu h₁ h₂ using hb
  let N : Net G r (Src k) := {
    g := Sum.elim r u
    role := Sum.inl
    atRole := by
      intro s j
      cases s with
      | inl i => simp [inj.eq_iff]
      | inr i => simp [(hu i j).symm] }
  apply bad
  apply N.test p inj rfl hg _ hv
  refine ⟨?_,N.stable⟩
  intro s q q' h
  funext v
  cases s with
  | inr i => rfl
  | inl j =>
    have he : tally q (p j) = tally q' (p j) := by
      apply tally_eq
      intro a ha
      apply N.readBit (i := r j) _ h
      have hh := hp j a ha
      cases a with
      | inl i => exact hh
      | inr i =>
        change j = _ ∨ j = _ at hh
        rcases hh with rfl|rfl
        · exact h₁ i
        · exact h₂ i
    simp [prob,wt,he]

def rows {k : ℕ} (t y a b : List (Src k)) : Inputs k := fun i =>
  if i = 0 then t else if i = 1 then y else if i = 2 then a else b
end Apply

section Separation
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}
theorem anc_closed {Q : Fin n → Prop} {S : Finset (Fin n)}
    (h : ∀ i ∈ S, Q i) (p : ∀ i, Q i → ∀ j ∈ G i, Q j) :
    ∀ i ∈ ancestors G S, Q i := by
  suffices ∀ m : ℕ, ∀ i ∈ (addParents G)^[m] S, Q i from this _
  intro m
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact ih i hi
    · simp only [mem_filter] at hi
      obtain ⟨_,j,hj,hij⟩ := hi
      exact p _ (ih _ hj) _ hij

theorem side_dir {X Y Z : Finset (Fin n)} {L M : Fin n → Prop}
    (lx : ∀ i ∈ X, L i) (my : ∀ i ∈ Y, M i) (dis : ∀ i, L i → M i → False)
    (cov : ∀ i ∈ Z, L i ∨ M i)
    (lp : ∀ i, L i → ∀ j ∈ G i, j ∉ Z → L j)
    (mp : ∀ i, M i → ∀ j ∈ G i, j ∉ Z → M j) : DSepDir G X Y Z := by
  let A := ancestors G (X ∪ Y ∪ Z)
  have sides : ∀ i ∈ A, L i ∨ M i := by
    apply anc_closed
    · intro i hi
      rcases mem_union.mp hi with hi|hi
      · exact (mem_union.mp hi).imp (lx i) (my i)
      · exact cov _ hi
    · intro i hi j hj
      by_cases hz : j ∈ Z
      · exact cov _ hz
      · exact hi.imp (fun l => lp _ l _ hj hz) (fun m => mp _ m _ hj hz)
  have step (i j) (li : L i) (ni : i ∉ Z) (nj : j ∉ Z)
      (adj : moralAdj G A i j) : L j := by
    rcases adj with ⟨_,aj,e|e|⟨c,hc,e,f⟩⟩
    · exact lp _ li _ e nj
    · exact (sides j aj).resolve_right fun m => dis i li (mp j m i e ni)
    · exact lp c ((sides c hc).resolve_right fun m => dis i li (mp c m i e ni)) j f nj
  have inv (m : ℕ) : ∀ i ∈ (addNeighbours G A Z)^[m] (X \ Z), L i ∧ i ∉ Z := by
    induction m with
    | zero =>
      intro i hi
      exact (mem_sdiff.mp hi).imp (lx i) id
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with hj|hj
      · exact ih j hj
      · simp only [mem_filter] at hj
        obtain ⟨_,nj,i,hi,e⟩ := hj
        exact ⟨step i j (ih _ hi).1 (ih _ hi).2 nj e,nj⟩
  exact disjoint_left.mpr fun i hi hj =>
    dis i (inv (Fintype.card (Fin n)) i hi).1 (my i (mem_sdiff.mp hj).1)

-- Extend either class of roles to the hidden vertices with a wire into it.
def side (G : Graph (Fin n)) (r : R → Fin n) (L : List R) (i : Fin n) :=
  ∃ j ∈ L, i = r j ∨ Hidden r i ∧ Wire G r i (r j)
def blocked (G : Graph (Fin n)) (r : R → Fin n) (E L : List R) : Prop :=
  ∀ i ∈ E, ∀ j ∈ L, ¬ D G r i j
def apart (G : Graph (Fin n)) (r : R → Fin n) (L M : List R) : Prop :=
  ∀ i ∈ L, ∀ j ∈ M, ¬ H G r i j

theorem rs (L : List R) (i) : i ∈ roleSet r L ↔ ∃ j ∈ L, r j = i := by
  simp [roleSet]

theorem side_parent {L E U Z : List R}
    (h : ∀ i : R, i ∈ L ∨ i ∈ U ∨ i ∈ Z ∨ i ∈ E) (hb : blocked G r E L) :
    ∀ i, side G r L i → ∀ j ∈ under G (roleSet r U) i, j ∉ roleSet r Z → side G r L j := by
  rintro i ⟨k,hk,hk'⟩ j hj hn
  obtain ⟨e,nu⟩ := mem_sdiff.mp hj
  have w : Wire G r j (r k) := by
    rcases hk' with rfl|⟨hi,wi⟩
    · exact .edge e
    · exact .step e hi wi
  by_cases h' : Hidden r j
  · exact ⟨k,hk,.inr ⟨h',w⟩⟩
  unfold Hidden at h'
  push Not at h'
  obtain ⟨a,rfl⟩ := h'
  rcases h a with ha|ha|ha|ha
  · exact ⟨a,ha,.inl rfl⟩
  · exact (nu ((rs _ _).mpr ⟨a,ha,rfl⟩)).elim
  · exact (hn ((rs _ _).mpr ⟨a,ha,rfl⟩)).elim
  · exact (hb _ ha k hk w).elim

theorem cut_anc (inj : Function.Injective r) (a b : R) (L E : List R)
    (h : a ∉ L ∧ b ∈ L ∧ ∀ i : R, i ∈ L ∨ i ∈ [] ∨ i ∈ [] ∨ i ∈ E)
    (hb : blocked G r E L) : r a ∉ ancestors G {r b} := by
  have hp := side_parent h.2.2 hb
  simp only [roleSet_nil,under_empty,notMem_empty,not_false_eq_true,true_implies] at hp
  intro he
  have h1 : ∀ i ∈ ({r b} : Finset _), side G r L i := by
    intro i hi
    exact ⟨b,h.2.1,.inl (mem_singleton.mp hi)⟩
  obtain ⟨j,hj,hj'⟩ := anc_closed h1 hp _ he
  rcases hj' with e|hh
  · exact h.1 ((inj e).symm ▸ hj)
  · exact hh.1 a rfl

theorem cut_sep (inj : Function.Injective r) (X Y Z U L M E J : List R)
    (h : (∀ i ∈ X, i ∈ L) ∧ (∀ i ∈ Y, i ∈ M) ∧ (∀ i ∈ Z, i ∈ L ∨ i ∈ M) ∧
       (∀ i ∈ L, i ∉ M) ∧ (∀ i : R, i ∈ L ∨ i ∈ U ∨ i ∈ Z ∨ i ∈ E) ∧
       (∀ i : R, i ∈ M ∨ i ∈ U ∨ i ∈ Z ∨ i ∈ J))
    (hb : blocked G r E L ∧ blocked G r J M ∧ apart G r L M) :
    DSep (under G (roleSet r U)) (roleSet r X) (roleSet r Y) (roleSet r Z) := by
  obtain ⟨hx,hy,hz,hd,he,hj⟩ := h
  have lx : ∀ i ∈ roleSet r X, side G r L i := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := (rs _ _).mp hi
    exact ⟨a,hx _ ha,.inl rfl⟩
  have my : ∀ i ∈ roleSet r Y, side G r M i := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := (rs _ _).mp hi
    exact ⟨a,hy _ ha,.inl rfl⟩
  have cov : ∀ i ∈ roleSet r Z, side G r L i ∨ side G r M i := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := (rs _ _).mp hi
    exact (hz a ha).imp (fun l => ⟨a,l,.inl rfl⟩) (fun m => ⟨a,m,.inl rfl⟩)
  have dis : ∀ i, side G r L i → side G r M i → False := by
    rintro i ⟨a,ha,e|w⟩ ⟨b,hb',e'|w'⟩
    · exact hd a ha ((inj (e'.symm.trans e)) ▸ hb')
    · exact w'.1 a e.symm
    · exact w.1 b e'.symm
    · exact hb.2.2 a ha b hb' ⟨i,w.1,w.2,w'.2⟩
  have lp := side_parent he hb.1
  have mp := side_parent hj hb.2.1
  exact ⟨side_dir lx my dis cov lp mp,
    side_dir my lx (fun i m l => dis i l m) (fun i hi => (cov i hi).symm) mp lp⟩
end Separation

section PatternProofs
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}
theorem H.flip {a b} (h : H G r a b) : H G r b a := by
  obtain ⟨u,hu,w,v⟩ := h
  exact ⟨u,hu,v,w⟩

theorem reverseH {a b} (h : ¬ H G r a b) : ¬ H G r b a := fun e => h e.flip

theorem emptyList {α : Type} (P : α → Prop) : (∀ x ∈ ([] : List α), P x) ↔ True := by simp

theorem allRows {P : R → Prop} : (∀ i, P i) ↔ (P 0 ∧ P 1 ∧ P 2 ∧ P 3) := by
  simp only [R,Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  rfl

theorem noTwo (hg : Acyclic G) (a b : R) : ¬ (D G r a b ∧ D G r b a) := by
  obtain ⟨d,hd⟩ := hg
  rintro ⟨h,e⟩
  exact lt_asymm (Wire.lt h hd) (Wire.lt e hd)
end PatternProofs

-- Each disjunct supplies the two classes for a separation, or a closed
-- set for a nonancestry assertion. The indices follow the order in C.

section Cuts
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

def ok0 (d _h : R → R → Prop) :=
  (¬ d 0 1 ∧ ¬ d 2 1 ∧ ¬ d 3 1) ∨
  (¬ d 0 1 ∧ ¬ d 0 3 ∧ ¬ d 2 1 ∧ ¬ d 2 3) ∨
  (¬ d 0 1 ∧ ¬ d 0 2 ∧ ¬ d 3 1 ∧ ¬ d 3 2) ∨
  (¬ d 0 1 ∧ ¬ d 0 2 ∧ ¬ d 0 3)
theorem sound0 (inj : Function.Injective r) : ok0 (D G r) (H G r) →
    r 0 ∉ ancestors G {r 1} := by
  rintro (⟨dTY,dAY,dBY⟩ |
    ⟨dTY,dTB,dAY,dAB⟩ |
    ⟨dTY,dTA,dBY,dBA⟩ |
    ⟨dTY,dTA,dTB⟩)
  · apply cut_anc inj 0 1 [1] [0,2,3] (by decide)
    simp only [blocked, List.forall_mem_cons, emptyList, and_true]
    exact ⟨dTY,dAY,dBY⟩
  · apply cut_anc inj 0 1 [1,3] [0,2] (by decide)
    simp only [blocked, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dTY,dTB,dAY,dAB⟩
  · apply cut_anc inj 0 1 [1,2] [0,3] (by decide)
    simp only [blocked, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dTY,dTA,dBY,dBA⟩
  · apply cut_anc inj 0 1 [1,2,3] [0] (by decide)
    simp only [blocked, List.forall_mem_cons, emptyList, and_true]
    exact ⟨dTY,dTA,dTB⟩

def ok1 (d h : R → R → Prop) :=
  (¬ d 1 0 ∧ ¬ d 1 3 ∧ ¬ d 2 0 ∧ ¬ d 2 3 ∧ ¬ d 0 2 ∧ ¬ d 1 2 ∧ ¬ h 0 2 ∧ ¬ h 2 3) ∨
  (¬ d 1 0 ∧ ¬ d 2 0 ∧ ¬ d 0 2 ∧ ¬ d 0 3 ∧ ¬ d 1 2 ∧ ¬ d 1 3 ∧ ¬ h 0 2 ∧ ¬ h 0 3) ∨
  (¬ d 2 0 ∧ ¬ d 2 1 ∧ ¬ d 2 3 ∧ ¬ d 0 2 ∧ ¬ d 1 2 ∧ ¬ h 0 2 ∧ ¬ h 1 2 ∧ ¬ h 2 3) ∨
  (¬ d 2 0 ∧ ¬ d 2 1 ∧ ¬ d 0 2 ∧ ¬ d 0 3 ∧ ¬ d 1 2 ∧ ¬ d 1 3 ∧ ¬ h 0 2 ∧ ¬ h 0 3 ∧ ¬ h 1 2 ∧ ¬ h 1 3) ∨
  (¬ d 1 0 ∧ ¬ d 1 3 ∧ ¬ d 2 0 ∧ ¬ d 2 3 ∧ ¬ d 0 1 ∧ ¬ d 0 2 ∧ ¬ h 0 1 ∧ ¬ h 0 2 ∧ ¬ h 1 3 ∧ ¬ h 2 3) ∨
  (¬ d 1 0 ∧ ¬ d 2 0 ∧ ¬ d 0 1 ∧ ¬ d 0 2 ∧ ¬ d 0 3 ∧ ¬ h 0 1 ∧ ¬ h 0 2 ∧ ¬ h 0 3)
theorem sound1 (inj : Function.Injective r) : ok1 (D G r) (H G r) →
    DSep (under G (roleSet r [])) (roleSet r [0]) (roleSet r [2]) (roleSet r [3]) := by
  rintro (⟨dYT,dYB,dAT,dAB,dTA,dYA,hTA,hAB⟩ |
    ⟨dYT,dAT,dTA,dTB,dYA,dYB,hTA,hTB⟩ |
    ⟨dAT,dAY,dAB,dTA,dYA,hTA,hYA,hAB⟩ |
    ⟨dAT,dAY,dTA,dTB,dYA,dYB,hTA,hTB,hYA,hYB⟩ |
    ⟨dYT,dYB,dAT,dAB,dTY,dTA,hTY,hTA,hYB,hAB⟩ |
    ⟨dYT,dAT,dTY,dTA,dTB,hTY,hTA,hTB⟩)
  · apply cut_sep inj [0] [2] [3] [] [0,3] [2] [1,2] [0,1] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dYT,dYB,dAT,dAB,dTA,dYA,hTA,(reverseH hAB)⟩
  · apply cut_sep inj [0] [2] [3] [] [0] [2,3] [1,2] [0,1] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dYT,dAT,dTA,dTB,dYA,dYB,hTA,hTB⟩
  · apply cut_sep inj [0] [2] [3] [] [0,1,3] [2] [2] [0,1] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dAT,dAY,dAB,dTA,dYA,hTA,hYA,(reverseH hAB)⟩
  · apply cut_sep inj [0] [2] [3] [] [0,1] [2,3] [2] [0,1] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dAT,dAY,dTA,dTB,dYA,dYB,hTA,hTB,hYA,hYB⟩
  · apply cut_sep inj [0] [2] [3] [] [0,3] [1,2] [1,2] [0] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dYT,dYB,dAT,dAB,dTY,dTA,hTY,hTA,(reverseH hYB),(reverseH hAB)⟩
  · apply cut_sep inj [0] [2] [3] [] [0] [1,2,3] [1,2] [0] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dYT,dAT,dTY,dTA,dTB,hTY,hTA,hTB⟩

def ok2 (d h : R → R → Prop) :=
  (¬ d 0 1 ∧ ¬ d 2 1 ∧ ¬ d 3 1 ∧ ¬ d 1 0 ∧ ¬ d 1 2 ∧ ¬ d 3 0 ∧ ¬ d 3 2 ∧ ¬ h 0 1 ∧ ¬ h 1 2) ∨
  (¬ d 0 1 ∧ ¬ d 0 3 ∧ ¬ d 2 1 ∧ ¬ d 2 3 ∧ ¬ d 1 0 ∧ ¬ d 1 2 ∧ ¬ d 3 0 ∧ ¬ d 3 2 ∧ ¬ h 0 1 ∧ ¬ h 1 2 ∧ ¬ h 0 3 ∧ ¬ h 2 3) ∨
  (¬ d 0 1 ∧ ¬ d 2 1 ∧ ¬ d 3 1 ∧ ¬ d 1 0 ∧ ¬ d 1 2 ∧ ¬ d 1 3 ∧ ¬ h 0 1 ∧ ¬ h 1 2 ∧ ¬ h 1 3)
theorem sound2 (inj : Function.Injective r) : ok2 (D G r) (H G r) →
    DSep (under G (roleSet r [])) (roleSet r [1]) (roleSet r [2,0]) (roleSet r []) := by
  rintro (⟨dTY,dAY,dBY,dYT,dYA,dBT,dBA,hTY,hYA⟩ |
    ⟨dTY,dTB,dAY,dAB,dYT,dYA,dBT,dBA,hTY,hYA,hTB,hAB⟩ |
    ⟨dTY,dAY,dBY,dYT,dYA,dYB,hTY,hYA,hYB⟩)
  · apply cut_sep inj [1] [2,0] [] [] [1] [0,2] [0,2,3] [1,3] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dTY,dAY,dBY,dYT,dYA,dBT,dBA,(reverseH hTY),hYA⟩
  · apply cut_sep inj [1] [2,0] [] [] [1,3] [0,2] [0,2] [1,3] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dTY,dTB,dAY,dAB,dYT,dYA,dBT,dBA,(reverseH hTY),hYA,(reverseH hTB),(reverseH hAB)⟩
  · apply cut_sep inj [1] [2,0] [] [] [1] [0,2,3] [0,2,3] [1] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dTY,dAY,dBY,dYT,dYA,dYB,(reverseH hTY),hYA,hYB⟩

def ok3 (d h : R → R → Prop) :=
  (¬ d 0 1 ∧ ¬ d 2 1 ∧ ¬ d 3 1 ∧ ¬ d 0 2 ∧ ¬ d 1 2 ∧ ¬ d 3 2 ∧ ¬ h 1 2) ∨
  (¬ d 0 1 ∧ ¬ d 0 3 ∧ ¬ d 2 1 ∧ ¬ d 2 3 ∧ ¬ d 0 2 ∧ ¬ d 1 2 ∧ ¬ d 3 2 ∧ ¬ h 1 2 ∧ ¬ h 2 3) ∨
  (¬ d 0 1 ∧ ¬ d 2 1 ∧ ¬ d 3 1 ∧ ¬ d 0 2 ∧ ¬ d 0 3 ∧ ¬ d 1 2 ∧ ¬ d 1 3 ∧ ¬ h 1 2 ∧ ¬ h 1 3) ∨
  (¬ d 2 0 ∧ ¬ d 2 1 ∧ ¬ d 3 0 ∧ ¬ d 3 1 ∧ ¬ d 0 2 ∧ ¬ d 1 2 ∧ ¬ d 3 2 ∧ ¬ h 0 2 ∧ ¬ h 1 2) ∨
  (¬ d 2 0 ∧ ¬ d 2 1 ∧ ¬ d 2 3 ∧ ¬ d 0 2 ∧ ¬ d 1 2 ∧ ¬ d 3 2 ∧ ¬ h 0 2 ∧ ¬ h 1 2 ∧ ¬ h 2 3) ∨
  (¬ d 2 0 ∧ ¬ d 2 1 ∧ ¬ d 3 0 ∧ ¬ d 3 1 ∧ ¬ d 0 2 ∧ ¬ d 0 3 ∧ ¬ d 1 2 ∧ ¬ d 1 3 ∧ ¬ h 0 2 ∧ ¬ h 0 3 ∧ ¬ h 1 2 ∧ ¬ h 1 3) ∨
  (¬ d 0 1 ∧ ¬ d 2 1 ∧ ¬ d 3 1 ∧ ¬ d 1 0 ∧ ¬ d 1 2 ∧ ¬ d 3 0 ∧ ¬ d 3 2 ∧ ¬ h 0 1 ∧ ¬ h 1 2) ∨
  (¬ d 0 1 ∧ ¬ d 0 3 ∧ ¬ d 2 1 ∧ ¬ d 2 3 ∧ ¬ d 1 0 ∧ ¬ d 1 2 ∧ ¬ d 3 0 ∧ ¬ d 3 2 ∧ ¬ h 0 1 ∧ ¬ h 1 2 ∧ ¬ h 0 3 ∧ ¬ h 2 3) ∨
  (¬ d 0 1 ∧ ¬ d 2 1 ∧ ¬ d 3 1 ∧ ¬ d 1 0 ∧ ¬ d 1 2 ∧ ¬ d 1 3 ∧ ¬ h 0 1 ∧ ¬ h 1 2 ∧ ¬ h 1 3)
theorem sound3 (inj : Function.Injective r) : ok3 (D G r) (H G r) →
    DSep (under G (roleSet r [])) (roleSet r [1]) (roleSet r [2]) (roleSet r []) := by
  rintro (⟨dTY,dAY,dBY,dTA,dYA,dBA,hYA⟩ |
    ⟨dTY,dTB,dAY,dAB,dTA,dYA,dBA,hYA,hAB⟩ |
    ⟨dTY,dAY,dBY,dTA,dTB,dYA,dYB,hYA,hYB⟩ |
    ⟨dAT,dAY,dBT,dBY,dTA,dYA,dBA,hTA,hYA⟩ |
    ⟨dAT,dAY,dAB,dTA,dYA,dBA,hTA,hYA,hAB⟩ |
    ⟨dAT,dAY,dBT,dBY,dTA,dTB,dYA,dYB,hTA,hTB,hYA,hYB⟩ |
    ⟨dTY,dAY,dBY,dYT,dYA,dBT,dBA,hTY,hYA⟩ |
    ⟨dTY,dTB,dAY,dAB,dYT,dYA,dBT,dBA,hTY,hYA,hTB,hAB⟩ |
    ⟨dTY,dAY,dBY,dYT,dYA,dYB,hTY,hYA,hYB⟩)
  · apply cut_sep inj [1] [2] [] [] [1] [2] [0,2,3] [0,1,3] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dTY,dAY,dBY,dTA,dYA,dBA,hYA⟩
  · apply cut_sep inj [1] [2] [] [] [1,3] [2] [0,2] [0,1,3] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dTY,dTB,dAY,dAB,dTA,dYA,dBA,hYA,(reverseH hAB)⟩
  · apply cut_sep inj [1] [2] [] [] [1] [2,3] [0,2,3] [0,1] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dTY,dAY,dBY,dTA,dTB,dYA,dYB,hYA,hYB⟩
  · apply cut_sep inj [1] [2] [] [] [0,1] [2] [2,3] [0,1,3] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dAT,dAY,dBT,dBY,dTA,dYA,dBA,hTA,hYA⟩
  · apply cut_sep inj [1] [2] [] [] [0,1,3] [2] [2] [0,1,3] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dAT,dAY,dAB,dTA,dYA,dBA,hTA,hYA,(reverseH hAB)⟩
  · apply cut_sep inj [1] [2] [] [] [0,1] [2,3] [2,3] [0,1] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dAT,dAY,dBT,dBY,dTA,dTB,dYA,dYB,hTA,hTB,hYA,hYB⟩
  · apply cut_sep inj [1] [2] [] [] [1] [0,2] [0,2,3] [1,3] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dTY,dAY,dBY,dYT,dYA,dBT,dBA,(reverseH hTY),hYA⟩
  · apply cut_sep inj [1] [2] [] [] [1,3] [0,2] [0,2] [1,3] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dTY,dTB,dAY,dAB,dYT,dYA,dBT,dBA,(reverseH hTY),hYA,(reverseH hTB),(reverseH hAB)⟩
  · apply cut_sep inj [1] [2] [] [] [1] [0,2,3] [0,2,3] [1] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dTY,dAY,dBY,dYT,dYA,dYB,(reverseH hTY),hYA,hYB⟩

def ok4 (d h : R → R → Prop) :=
  (¬ d 1 0 ∧ ¬ d 1 2 ∧ ¬ d 3 0 ∧ ¬ d 3 2 ∧ ¬ d 0 3 ∧ ¬ d 1 3 ∧ ¬ h 0 3 ∧ ¬ h 2 3) ∨
  (¬ d 1 0 ∧ ¬ d 3 0 ∧ ¬ d 0 2 ∧ ¬ d 0 3 ∧ ¬ d 1 2 ∧ ¬ d 1 3 ∧ ¬ h 0 2 ∧ ¬ h 0 3) ∨
  (¬ d 3 0 ∧ ¬ d 3 1 ∧ ¬ d 3 2 ∧ ¬ d 0 3 ∧ ¬ d 1 3 ∧ ¬ h 0 3 ∧ ¬ h 1 3 ∧ ¬ h 2 3) ∨
  (¬ d 3 0 ∧ ¬ d 3 1 ∧ ¬ d 0 2 ∧ ¬ d 0 3 ∧ ¬ d 1 2 ∧ ¬ d 1 3 ∧ ¬ h 0 2 ∧ ¬ h 0 3 ∧ ¬ h 1 2 ∧ ¬ h 1 3) ∨
  (¬ d 1 0 ∧ ¬ d 1 2 ∧ ¬ d 3 0 ∧ ¬ d 3 2 ∧ ¬ d 0 1 ∧ ¬ d 0 3 ∧ ¬ h 0 1 ∧ ¬ h 0 3 ∧ ¬ h 1 2 ∧ ¬ h 2 3) ∨
  (¬ d 1 0 ∧ ¬ d 3 0 ∧ ¬ d 0 1 ∧ ¬ d 0 2 ∧ ¬ d 0 3 ∧ ¬ h 0 1 ∧ ¬ h 0 2 ∧ ¬ h 0 3)
theorem sound4 (inj : Function.Injective r) : ok4 (D G r) (H G r) →
    DSep (under G (roleSet r [])) (roleSet r [0]) (roleSet r [3]) (roleSet r [2]) := by
  rintro (⟨dYT,dYA,dBT,dBA,dTB,dYB,hTB,hAB⟩ |
    ⟨dYT,dBT,dTA,dTB,dYA,dYB,hTA,hTB⟩ |
    ⟨dBT,dBY,dBA,dTB,dYB,hTB,hYB,hAB⟩ |
    ⟨dBT,dBY,dTA,dTB,dYA,dYB,hTA,hTB,hYA,hYB⟩ |
    ⟨dYT,dYA,dBT,dBA,dTY,dTB,hTY,hTB,hYA,hAB⟩ |
    ⟨dYT,dBT,dTY,dTA,dTB,hTY,hTA,hTB⟩)
  · apply cut_sep inj [0] [3] [2] [] [0,2] [3] [1,3] [0,1] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dYT,dYA,dBT,dBA,dTB,dYB,hTB,hAB⟩
  · apply cut_sep inj [0] [3] [2] [] [0] [2,3] [1,3] [0,1] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dYT,dBT,dTA,dTB,dYA,dYB,hTA,hTB⟩
  · apply cut_sep inj [0] [3] [2] [] [0,1,2] [3] [3] [0,1] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dBT,dBY,dBA,dTB,dYB,hTB,hYB,hAB⟩
  · apply cut_sep inj [0] [3] [2] [] [0,1] [2,3] [3] [0,1] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dBT,dBY,dTA,dTB,dYA,dYB,hTA,hTB,hYA,hYB⟩
  · apply cut_sep inj [0] [3] [2] [] [0,2] [1,3] [1,3] [0] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dYT,dYA,dBT,dBA,dTY,dTB,hTY,hTB,(reverseH hYA),hAB⟩
  · apply cut_sep inj [0] [3] [2] [] [0] [1,2,3] [1,3] [0] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dYT,dBT,dTY,dTA,dTB,hTY,hTA,hTB⟩

def ok5 (d h : R → R → Prop) :=
  (¬ d 0 1 ∧ ¬ d 0 2 ∧ ¬ d 3 1 ∧ ¬ d 3 2 ∧ ¬ d 1 0 ∧ ¬ d 3 0 ∧ ¬ h 0 1 ∧ ¬ h 0 2) ∨
  (¬ d 0 1 ∧ ¬ d 0 2 ∧ ¬ d 0 3 ∧ ¬ d 1 0 ∧ ¬ d 3 0 ∧ ¬ h 0 1 ∧ ¬ h 0 2 ∧ ¬ h 0 3) ∨
  (¬ d 0 1 ∧ ¬ d 0 2 ∧ ¬ d 3 1 ∧ ¬ d 3 2 ∧ ¬ d 1 0 ∧ ¬ d 1 3 ∧ ¬ h 0 1 ∧ ¬ h 1 3 ∧ ¬ h 0 2 ∧ ¬ h 2 3) ∨
  (¬ d 0 1 ∧ ¬ d 3 1 ∧ ¬ d 1 0 ∧ ¬ d 1 2 ∧ ¬ d 3 0 ∧ ¬ d 3 2 ∧ ¬ h 0 1 ∧ ¬ h 1 2) ∨
  (¬ d 0 1 ∧ ¬ d 0 3 ∧ ¬ d 1 0 ∧ ¬ d 1 2 ∧ ¬ d 3 0 ∧ ¬ d 3 2 ∧ ¬ h 0 1 ∧ ¬ h 1 2 ∧ ¬ h 0 3 ∧ ¬ h 2 3) ∨
  (¬ d 0 1 ∧ ¬ d 3 1 ∧ ¬ d 1 0 ∧ ¬ d 1 2 ∧ ¬ d 1 3 ∧ ¬ h 0 1 ∧ ¬ h 1 2 ∧ ¬ h 1 3)
theorem sound5 (inj : Function.Injective r) : ok5 (D G r) (H G r) →
    DSep (under G (roleSet r [])) (roleSet r [1]) (roleSet r [0]) (roleSet r [2]) := by
  rintro (⟨dTY,dTA,dBY,dBA,dYT,dBT,hTY,hTA⟩ |
    ⟨dTY,dTA,dTB,dYT,dBT,hTY,hTA,hTB⟩ |
    ⟨dTY,dTA,dBY,dBA,dYT,dYB,hTY,hYB,hTA,hAB⟩ |
    ⟨dTY,dBY,dYT,dYA,dBT,dBA,hTY,hYA⟩ |
    ⟨dTY,dTB,dYT,dYA,dBT,dBA,hTY,hYA,hTB,hAB⟩ |
    ⟨dTY,dBY,dYT,dYA,dYB,hTY,hYA,hYB⟩)
  · apply cut_sep inj [1] [0] [2] [] [1,2] [0] [0,3] [1,3] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dTY,dTA,dBY,dBA,dYT,dBT,(reverseH hTY),(reverseH hTA)⟩
  · apply cut_sep inj [1] [0] [2] [] [1,2,3] [0] [0] [1,3] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dTY,dTA,dTB,dYT,dBT,(reverseH hTY),(reverseH hTA),(reverseH hTB)⟩
  · apply cut_sep inj [1] [0] [2] [] [1,2] [0,3] [0,3] [1] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dTY,dTA,dBY,dBA,dYT,dYB,(reverseH hTY),hYB,(reverseH hTA),hAB⟩
  · apply cut_sep inj [1] [0] [2] [] [1] [0,2] [0,3] [1,3] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dTY,dBY,dYT,dYA,dBT,dBA,(reverseH hTY),hYA⟩
  · apply cut_sep inj [1] [0] [2] [] [1,3] [0,2] [0] [1,3] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dTY,dTB,dYT,dYA,dBT,dBA,(reverseH hTY),hYA,(reverseH hTB),(reverseH hAB)⟩
  · apply cut_sep inj [1] [0] [2] [] [1] [0,2,3] [0,3] [1] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dTY,dBY,dYT,dYA,dYB,(reverseH hTY),hYA,hYB⟩

def ok6 (d _h : R → R → Prop) :=
  (¬ d 0 3 ∧ ¬ d 1 3 ∧ ¬ d 2 3) ∨
  (¬ d 0 2 ∧ ¬ d 0 3 ∧ ¬ d 1 2 ∧ ¬ d 1 3) ∨
  (¬ d 0 1 ∧ ¬ d 0 3 ∧ ¬ d 2 1 ∧ ¬ d 2 3) ∨
  (¬ d 0 1 ∧ ¬ d 0 2 ∧ ¬ d 0 3)
theorem sound6 (inj : Function.Injective r) : ok6 (D G r) (H G r) →
    r 0 ∉ ancestors G {r 3} := by
  rintro (⟨dTB,dYB,dAB⟩ |
    ⟨dTA,dTB,dYA,dYB⟩ |
    ⟨dTY,dTB,dAY,dAB⟩ |
    ⟨dTY,dTA,dTB⟩)
  · apply cut_anc inj 0 3 [3] [0,1,2] (by decide)
    simp only [blocked, List.forall_mem_cons, emptyList, and_true]
    exact ⟨dTB,dYB,dAB⟩
  · apply cut_anc inj 0 3 [2,3] [0,1] (by decide)
    simp only [blocked, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dTA,dTB,dYA,dYB⟩
  · apply cut_anc inj 0 3 [1,3] [0,2] (by decide)
    simp only [blocked, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dTY,dTB,dAY,dAB⟩
  · apply cut_anc inj 0 3 [1,2,3] [0] (by decide)
    simp only [blocked, List.forall_mem_cons, emptyList, and_true]
    exact ⟨dTY,dTA,dTB⟩

def ok7 (d h : R → R → Prop) :=
  (¬ d 1 2 ∧ ¬ d 1 3 ∧ ¬ d 1 0 ∧ ¬ d 2 0 ∧ ¬ h 0 2 ∧ ¬ h 0 3) ∨
  (¬ d 1 2 ∧ ¬ d 1 0 ∧ ¬ d 1 3 ∧ ¬ d 2 0 ∧ ¬ d 2 3 ∧ ¬ h 0 2 ∧ ¬ h 2 3) ∨
  (¬ d 1 0 ∧ ¬ d 2 0 ∧ ¬ h 0 1 ∧ ¬ h 0 2 ∧ ¬ h 0 3) ∨
  (¬ d 1 0 ∧ ¬ d 1 3 ∧ ¬ d 2 0 ∧ ¬ d 2 3 ∧ ¬ h 0 1 ∧ ¬ h 1 3 ∧ ¬ h 0 2 ∧ ¬ h 2 3) ∨
  (¬ d 1 2 ∧ ¬ d 1 3 ∧ ¬ d 2 0 ∧ ¬ d 2 1 ∧ ¬ h 0 2 ∧ ¬ h 1 2 ∧ ¬ h 0 3 ∧ ¬ h 1 3) ∨
  (¬ d 1 2 ∧ ¬ d 2 0 ∧ ¬ d 2 1 ∧ ¬ d 2 3 ∧ ¬ h 0 2 ∧ ¬ h 1 2 ∧ ¬ h 2 3)
theorem sound7 (inj : Function.Injective r) : ok7 (D G r) (H G r) →
    DSep (under G (roleSet r [0])) (roleSet r [2]) (roleSet r [0]) (roleSet r [3]) := by
  rintro (⟨dYA,dYB,dYT,dAT,hTA,hTB⟩ |
    ⟨dYA,dYT,dYB,dAT,dAB,hTA,hAB⟩ |
    ⟨dYT,dAT,hTY,hTA,hTB⟩ |
    ⟨dYT,dYB,dAT,dAB,hTY,hYB,hTA,hAB⟩ |
    ⟨dYA,dYB,dAT,dAY,hTA,hYA,hTB,hYB⟩ |
    ⟨dYA,dAT,dAY,dAB,hTA,hYA,hAB⟩)
  · apply cut_sep inj [2] [0] [3] [0] [2,3] [0] [1] [1,2] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dYA,dYB,dYT,dAT,(reverseH hTA),(reverseH hTB)⟩
  · apply cut_sep inj [2] [0] [3] [0] [2] [0,3] [1] [1,2] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dYA,dYT,dYB,dAT,dAB,(reverseH hTA),hAB⟩
  · apply cut_sep inj [2] [0] [3] [0] [1,2,3] [0] [] [1,2] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, true_and, and_assoc]
    exact ⟨dYT,dAT,(reverseH hTY),(reverseH hTA),(reverseH hTB)⟩
  · apply cut_sep inj [2] [0] [3] [0] [1,2] [0,3] [] [1,2] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, true_and, and_assoc]
    exact ⟨dYT,dYB,dAT,dAB,(reverseH hTY),hYB,(reverseH hTA),hAB⟩
  · apply cut_sep inj [2] [0] [3] [0] [2,3] [0,1] [1] [2] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dYA,dYB,dAT,dAY,(reverseH hTA),(reverseH hYA),(reverseH hTB),(reverseH hYB)⟩
  · apply cut_sep inj [2] [0] [3] [0] [2] [0,1,3] [1] [2] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dYA,dAT,dAY,dAB,(reverseH hTA),(reverseH hYA),hAB⟩

def ok8 (d h : R → R → Prop) :=
  (¬ d 1 0 ∧ ¬ d 1 2 ∧ ¬ d 3 0 ∧ ¬ d 3 2 ∧ ¬ d 1 3 ∧ ¬ d 2 3 ∧ ¬ h 0 3 ∧ ¬ h 2 3) ∨
  (¬ d 3 0 ∧ ¬ d 3 1 ∧ ¬ d 3 2 ∧ ¬ d 1 3 ∧ ¬ d 2 3 ∧ ¬ h 0 3 ∧ ¬ h 1 3 ∧ ¬ h 2 3) ∨
  (¬ d 1 0 ∧ ¬ d 1 2 ∧ ¬ d 3 0 ∧ ¬ d 3 2 ∧ ¬ d 2 1 ∧ ¬ d 2 3 ∧ ¬ h 0 1 ∧ ¬ h 0 3 ∧ ¬ h 1 2 ∧ ¬ h 2 3) ∨
  (¬ d 1 2 ∧ ¬ d 3 2 ∧ ¬ d 1 0 ∧ ¬ d 1 3 ∧ ¬ d 2 0 ∧ ¬ d 2 3 ∧ ¬ h 0 2 ∧ ¬ h 2 3) ∨
  (¬ d 3 1 ∧ ¬ d 3 2 ∧ ¬ d 1 0 ∧ ¬ d 1 3 ∧ ¬ d 2 0 ∧ ¬ d 2 3 ∧ ¬ h 0 1 ∧ ¬ h 1 3 ∧ ¬ h 0 2 ∧ ¬ h 2 3) ∨
  (¬ d 1 2 ∧ ¬ d 3 2 ∧ ¬ d 2 0 ∧ ¬ d 2 1 ∧ ¬ d 2 3 ∧ ¬ h 0 2 ∧ ¬ h 1 2 ∧ ¬ h 2 3)
theorem sound8 (inj : Function.Injective r) : ok8 (D G r) (H G r) →
    DSep (under G (roleSet r [])) (roleSet r [2]) (roleSet r [3]) (roleSet r [0]) := by
  rintro (⟨dYT,dYA,dBT,dBA,dYB,dAB,hTB,hAB⟩ |
    ⟨dBT,dBY,dBA,dYB,dAB,hTB,hYB,hAB⟩ |
    ⟨dYT,dYA,dBT,dBA,dAY,dAB,hTY,hTB,hYA,hAB⟩ |
    ⟨dYA,dBA,dYT,dYB,dAT,dAB,hTA,hAB⟩ |
    ⟨dBY,dBA,dYT,dYB,dAT,dAB,hTY,hYB,hTA,hAB⟩ |
    ⟨dYA,dBA,dAT,dAY,dAB,hTA,hYA,hAB⟩)
  · apply cut_sep inj [2] [3] [0] [] [0,2] [3] [1,3] [1,2] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dYT,dYA,dBT,dBA,dYB,dAB,hTB,hAB⟩
  · apply cut_sep inj [2] [3] [0] [] [0,1,2] [3] [3] [1,2] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dBT,dBY,dBA,dYB,dAB,hTB,hYB,hAB⟩
  · apply cut_sep inj [2] [3] [0] [] [0,2] [1,3] [1,3] [2] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dYT,dYA,dBT,dBA,dAY,dAB,hTY,hTB,(reverseH hYA),hAB⟩
  · apply cut_sep inj [2] [3] [0] [] [2] [0,3] [1,3] [1,2] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dYA,dBA,dYT,dYB,dAT,dAB,(reverseH hTA),hAB⟩
  · apply cut_sep inj [2] [3] [0] [] [1,2] [0,3] [3] [1,2] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dBY,dBA,dYT,dYB,dAT,dAB,(reverseH hTY),hYB,(reverseH hTA),hAB⟩
  · apply cut_sep inj [2] [3] [0] [] [2] [0,1,3] [1,3] [2] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dYA,dBA,dAT,dAY,dAB,(reverseH hTA),(reverseH hYA),hAB⟩

def ok9 (d h : R → R → Prop) :=
  (¬ d 1 2 ∧ ¬ d 3 2 ∧ ¬ d 1 0 ∧ ¬ d 2 0 ∧ ¬ d 3 0 ∧ ¬ h 0 2) ∨
  (¬ d 1 2 ∧ ¬ d 1 3 ∧ ¬ d 1 0 ∧ ¬ d 2 0 ∧ ¬ d 3 0 ∧ ¬ h 0 2 ∧ ¬ h 0 3) ∨
  (¬ d 1 2 ∧ ¬ d 3 2 ∧ ¬ d 1 0 ∧ ¬ d 1 3 ∧ ¬ d 2 0 ∧ ¬ d 2 3 ∧ ¬ h 0 2 ∧ ¬ h 2 3) ∨
  (¬ d 3 1 ∧ ¬ d 3 2 ∧ ¬ d 1 0 ∧ ¬ d 2 0 ∧ ¬ d 3 0 ∧ ¬ h 0 1 ∧ ¬ h 0 2) ∨
  (¬ d 1 0 ∧ ¬ d 2 0 ∧ ¬ d 3 0 ∧ ¬ h 0 1 ∧ ¬ h 0 2 ∧ ¬ h 0 3) ∨
  (¬ d 3 1 ∧ ¬ d 3 2 ∧ ¬ d 1 0 ∧ ¬ d 1 3 ∧ ¬ d 2 0 ∧ ¬ d 2 3 ∧ ¬ h 0 1 ∧ ¬ h 1 3 ∧ ¬ h 0 2 ∧ ¬ h 2 3) ∨
  (¬ d 1 2 ∧ ¬ d 3 2 ∧ ¬ d 2 0 ∧ ¬ d 2 1 ∧ ¬ d 3 0 ∧ ¬ d 3 1 ∧ ¬ h 0 2 ∧ ¬ h 1 2) ∨
  (¬ d 1 2 ∧ ¬ d 1 3 ∧ ¬ d 2 0 ∧ ¬ d 2 1 ∧ ¬ d 3 0 ∧ ¬ d 3 1 ∧ ¬ h 0 2 ∧ ¬ h 1 2 ∧ ¬ h 0 3 ∧ ¬ h 1 3) ∨
  (¬ d 1 2 ∧ ¬ d 3 2 ∧ ¬ d 2 0 ∧ ¬ d 2 1 ∧ ¬ d 2 3 ∧ ¬ h 0 2 ∧ ¬ h 1 2 ∧ ¬ h 2 3)
theorem sound9 (inj : Function.Injective r) : ok9 (D G r) (H G r) →
    DSep (under G (roleSet r [0])) (roleSet r [2]) (roleSet r [0]) (roleSet r []) := by
  rintro (⟨dYA,dBA,dYT,dAT,dBT,hTA⟩ |
    ⟨dYA,dYB,dYT,dAT,dBT,hTA,hTB⟩ |
    ⟨dYA,dBA,dYT,dYB,dAT,dAB,hTA,hAB⟩ |
    ⟨dBY,dBA,dYT,dAT,dBT,hTY,hTA⟩ |
    ⟨dYT,dAT,dBT,hTY,hTA,hTB⟩ |
    ⟨dBY,dBA,dYT,dYB,dAT,dAB,hTY,hYB,hTA,hAB⟩ |
    ⟨dYA,dBA,dAT,dAY,dBT,dBY,hTA,hYA⟩ |
    ⟨dYA,dYB,dAT,dAY,dBT,dBY,hTA,hYA,hTB,hYB⟩ |
    ⟨dYA,dBA,dAT,dAY,dAB,hTA,hYA,hAB⟩)
  · apply cut_sep inj [2] [0] [] [0] [2] [0] [1,3] [1,2,3] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dYA,dBA,dYT,dAT,dBT,(reverseH hTA)⟩
  · apply cut_sep inj [2] [0] [] [0] [2,3] [0] [1] [1,2,3] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dYA,dYB,dYT,dAT,dBT,(reverseH hTA),(reverseH hTB)⟩
  · apply cut_sep inj [2] [0] [] [0] [2] [0,3] [1,3] [1,2] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dYA,dBA,dYT,dYB,dAT,dAB,(reverseH hTA),hAB⟩
  · apply cut_sep inj [2] [0] [] [0] [1,2] [0] [3] [1,2,3] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dBY,dBA,dYT,dAT,dBT,(reverseH hTY),(reverseH hTA)⟩
  · apply cut_sep inj [2] [0] [] [0] [1,2,3] [0] [] [1,2,3] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, true_and, and_assoc]
    exact ⟨dYT,dAT,dBT,(reverseH hTY),(reverseH hTA),(reverseH hTB)⟩
  · apply cut_sep inj [2] [0] [] [0] [1,2] [0,3] [3] [1,2] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dBY,dBA,dYT,dYB,dAT,dAB,(reverseH hTY),hYB,(reverseH hTA),hAB⟩
  · apply cut_sep inj [2] [0] [] [0] [2] [0,1] [1,3] [2,3] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dYA,dBA,dAT,dAY,dBT,dBY,(reverseH hTA),(reverseH hYA)⟩
  · apply cut_sep inj [2] [0] [] [0] [2,3] [0,1] [1] [2,3] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dYA,dYB,dAT,dAY,dBT,dBY,(reverseH hTA),(reverseH hYA),(reverseH hTB),(reverseH hYB)⟩
  · apply cut_sep inj [2] [0] [] [0] [2] [0,1,3] [1,3] [2] (by repeat' first | apply And.intro | decide)
    simp only [blocked, apart, List.forall_mem_cons, emptyList, and_true, and_assoc]
    exact ⟨dYA,dBA,dAT,dAY,dAB,(reverseH hTA),(reverseH hYA),hAB⟩
end Cuts

-- Local countermodel certificates. In the comments X>Y denotes D X Y,
-- and X~Y denotes H X Y. Each test is at treatment false and outcome true.

section Rules
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}
-- T>Y
theorem rule0 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 0 1) := by
  rintro dTY
  apply exclude hg inj hv (rows (k := 0) [] [.inl 0] [] [])
    (fun _ => (0,0)) (by decide +kernel)
  exact ⟨(fun i => Fin.elim0 i),
    allRows.mpr ⟨(List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dTY, (List.forall_mem_nil _)⟩), (List.forall_mem_nil _), (List.forall_mem_nil _)⟩⟩

-- T>A, Y>T
theorem rule1 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 0 2 ∧ D G r 1 0) := by
  rintro ⟨dTA,dYT⟩
  apply exclude hg inj hv (rows (k := 0) [.inl 1] [] [.inl 0] [])
    (fun _ => (0,0)) (by decide +kernel)
  exact ⟨(fun i => Fin.elim0 i),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dYT, (List.forall_mem_nil _)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dTA, (List.forall_mem_nil _)⟩), (List.forall_mem_nil _)⟩⟩

-- T>A, Y>A
theorem rule2 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 0 2 ∧ D G r 1 2) := by
  rintro ⟨dTA,dYA⟩
  apply exclude hg inj hv (rows (k := 0) [] [] [.inl 0,.inl 1] [])
    (fun _ => (0,0)) (by decide +kernel)
  exact ⟨(fun i => Fin.elim0 i),
    allRows.mpr ⟨(List.forall_mem_nil _), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dTA, (List.forall_mem_cons.mpr ⟨dYA, (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_nil _)⟩⟩

-- T>A, T~Y
theorem rule3 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 0 2 ∧ H G r 0 1) := by
  rintro ⟨dTA,hTY⟩
  apply exclude hg inj hv (rows (k := 1) [.inr 0] [.inr 0] [.inl 0] [])
    (fun _ => (0,1)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTY,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dTA, (List.forall_mem_nil _)⟩), (List.forall_mem_nil _)⟩⟩

-- T>A, Y~A
theorem rule4 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 0 2 ∧ H G r 1 2) := by
  rintro ⟨dTA,hYA⟩
  apply exclude hg inj hv (rows (k := 1) [] [.inr 0] [.inl 0,.inr 0] [])
    (fun _ => (1,2)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hYA,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dTA, (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_nil _)⟩⟩

-- T>B, B>Y
theorem rule5 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 0 3 ∧ D G r 3 1) := by
  rintro ⟨dTB,dBY⟩
  apply exclude hg inj hv (rows (k := 0) [] [.inl 3] [] [.inl 0])
    (fun _ => (0,0)) (by decide +kernel)
  exact ⟨(fun i => Fin.elim0 i),
    allRows.mpr ⟨(List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dBY, (List.forall_mem_nil _)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dTB, (List.forall_mem_nil _)⟩)⟩⟩

-- Y>T, Y>A
theorem rule6 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 0 ∧ D G r 1 2) := by
  rintro ⟨dYT,dYA⟩
  apply exclude hg inj hv (rows (k := 0) [.inl 1] [] [.inl 1] [])
    (fun _ => (0,0)) (by decide +kernel)
  exact ⟨(fun i => Fin.elim0 i),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dYT, (List.forall_mem_nil _)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dYA, (List.forall_mem_nil _)⟩), (List.forall_mem_nil _)⟩⟩

-- Y>T, A>Y
theorem rule7 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 0 ∧ D G r 2 1) := by
  rintro ⟨dYT,dAY⟩
  apply exclude hg inj hv (rows (k := 0) [.inl 1] [.inl 2] [] [])
    (fun _ => (0,0)) (by decide +kernel)
  exact ⟨(fun i => Fin.elim0 i),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dYT, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dAY, (List.forall_mem_nil _)⟩), (List.forall_mem_nil _), (List.forall_mem_nil _)⟩⟩

-- Y>T, Y~A
theorem rule8 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 0 ∧ H G r 1 2) := by
  rintro ⟨dYT,hYA⟩
  apply exclude hg inj hv (rows (k := 1) [.inl 1] [.inr 0] [.inr 0] [])
    (fun _ => (1,2)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hYA,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dYT, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_nil _)⟩⟩

-- Y>A, A>T
theorem rule9 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 2 ∧ D G r 2 0) := by
  rintro ⟨dYA,dAT⟩
  apply exclude hg inj hv (rows (k := 0) [.inl 2] [] [.inl 1] [])
    (fun _ => (0,0)) (by decide +kernel)
  exact ⟨(fun i => Fin.elim0 i),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dAT, (List.forall_mem_nil _)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dYA, (List.forall_mem_nil _)⟩), (List.forall_mem_nil _)⟩⟩

-- Y>A, T~Y
theorem rule10 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 2 ∧ H G r 0 1) := by
  rintro ⟨dYA,hTY⟩
  apply exclude hg inj hv (rows (k := 1) [.inr 0] [.inr 0] [.inl 1] [])
    (fun _ => (0,1)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTY,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dYA, (List.forall_mem_nil _)⟩), (List.forall_mem_nil _)⟩⟩

-- Y>A, T~A
theorem rule11 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 2 ∧ H G r 0 2) := by
  rintro ⟨dYA,hTA⟩
  apply exclude hg inj hv (rows (k := 1) [.inr 0] [] [.inl 1,.inr 0] [])
    (fun _ => (0,2)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTA,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dYA, (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_nil _)⟩⟩

-- A>T, A>Y
theorem rule12 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 2 0 ∧ D G r 2 1) := by
  rintro ⟨dAT,dAY⟩
  apply exclude hg inj hv (rows (k := 0) [.inl 2] [.inl 2] [] [])
    (fun _ => (0,0)) (by decide +kernel)
  exact ⟨(fun i => Fin.elim0 i),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dAT, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dAY, (List.forall_mem_nil _)⟩), (List.forall_mem_nil _), (List.forall_mem_nil _)⟩⟩

-- A>T, Y~A
theorem rule13 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 2 0 ∧ H G r 1 2) := by
  rintro ⟨dAT,hYA⟩
  apply exclude hg inj hv (rows (k := 1) [.inl 2] [.inr 0] [.inr 0] [])
    (fun _ => (1,2)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hYA,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dAT, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_nil _)⟩⟩

-- A>Y, T~A
theorem rule14 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 2 1 ∧ H G r 0 2) := by
  rintro ⟨dAY,hTA⟩
  apply exclude hg inj hv (rows (k := 1) [.inr 0] [.inl 2] [.inr 0] [])
    (fun _ => (0,2)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTA,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dAY, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_nil _)⟩⟩

-- T~A, Y~A
theorem rule15 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (H G r 0 2 ∧ H G r 1 2) := by
  rintro ⟨hTA,hYA⟩
  apply exclude hg inj hv (rows (k := 2) [.inr 0] [.inr 1] [.inr 0,.inr 1] [])
    (fun i => if i = 0 then (0,2) else (1,2)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTA,hYA,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_nil _)⟩⟩

-- T>A, Y>B, A>Y
theorem rule16 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 0 2 ∧ D G r 1 3 ∧ D G r 2 1) := by
  rintro ⟨dTA,dYB,dAY⟩
  apply exclude hg inj hv (rows (k := 0) [] [.inl 2] [.inl 0] [.inl 1])
    (fun _ => (0,0)) (by decide +kernel)
  exact ⟨(fun i => Fin.elim0 i),
    allRows.mpr ⟨(List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dAY, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dTA, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dYB, (List.forall_mem_nil _)⟩)⟩⟩

-- T>A, Y>B, B>T
theorem rule17 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 0 2 ∧ D G r 1 3 ∧ D G r 3 0) := by
  rintro ⟨dTA,dYB,dBT⟩
  apply exclude hg inj hv (rows (k := 0) [.inl 3] [] [.inl 0] [.inl 1])
    (fun _ => (0,0)) (by decide +kernel)
  exact ⟨(fun i => Fin.elim0 i),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dBT, (List.forall_mem_nil _)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dTA, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dYB, (List.forall_mem_nil _)⟩)⟩⟩

-- T>A, Y>B, B>A
theorem rule18 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 0 2 ∧ D G r 1 3 ∧ D G r 3 2) := by
  rintro ⟨dTA,dYB,dBA⟩
  apply exclude hg inj hv (rows (k := 0) [] [] [.inl 0,.inl 3] [.inl 1])
    (fun _ => (0,0)) (by decide +kernel)
  exact ⟨(fun i => Fin.elim0 i),
    allRows.mpr ⟨(List.forall_mem_nil _), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dTA, (List.forall_mem_cons.mpr ⟨dBA, (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_cons.mpr ⟨dYB, (List.forall_mem_nil _)⟩)⟩⟩

-- T>A, A>Y, A>B
theorem rule19 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 0 2 ∧ D G r 2 1 ∧ D G r 2 3) := by
  rintro ⟨dTA,dAY,dAB⟩
  apply exclude hg inj hv (rows (k := 0) [] [.inl 2] [.inl 0] [.inl 2])
    (fun _ => (0,0)) (by decide +kernel)
  exact ⟨(fun i => Fin.elim0 i),
    allRows.mpr ⟨(List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dAY, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dTA, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dAB, (List.forall_mem_nil _)⟩)⟩⟩

-- T>A, A>B, B>Y
theorem rule20 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 0 2 ∧ D G r 2 3 ∧ D G r 3 1) := by
  rintro ⟨dTA,dAB,dBY⟩
  apply exclude hg inj hv (rows (k := 0) [] [.inl 3] [.inl 0] [.inl 2])
    (fun _ => (0,0)) (by decide +kernel)
  exact ⟨(fun i => Fin.elim0 i),
    allRows.mpr ⟨(List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dBY, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dTA, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dAB, (List.forall_mem_nil _)⟩)⟩⟩

-- T>A, B>T, B>Y
theorem rule21 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 0 2 ∧ D G r 3 0 ∧ D G r 3 1) := by
  rintro ⟨dTA,dBT,dBY⟩
  apply exclude hg inj hv (rows (k := 0) [.inl 3] [.inl 3] [.inl 0] [])
    (fun _ => (0,0)) (by decide +kernel)
  exact ⟨(fun i => Fin.elim0 i),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dBT, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dBY, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dTA, (List.forall_mem_nil _)⟩), (List.forall_mem_nil _)⟩⟩

-- T>A, B>T, Y~B
theorem rule22 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 0 2 ∧ D G r 3 0 ∧ H G r 1 3) := by
  rintro ⟨dTA,dBT,hYB⟩
  apply exclude hg inj hv (rows (k := 1) [.inl 3] [.inr 0] [.inl 0] [.inr 0])
    (fun _ => (1,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hYB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dBT, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dTA, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩⟩

-- T>A, B>Y, B>A
theorem rule23 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 0 2 ∧ D G r 3 1 ∧ D G r 3 2) := by
  rintro ⟨dTA,dBY,dBA⟩
  apply exclude hg inj hv (rows (k := 0) [] [.inl 3] [.inl 0,.inl 3] [])
    (fun _ => (0,0)) (by decide +kernel)
  exact ⟨(fun i => Fin.elim0 i),
    allRows.mpr ⟨(List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dBY, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dTA, (List.forall_mem_cons.mpr ⟨dBA, (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_nil _)⟩⟩

-- T>A, B>Y, T~B
theorem rule24 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 0 2 ∧ D G r 3 1 ∧ H G r 0 3) := by
  rintro ⟨dTA,dBY,hTB⟩
  apply exclude hg inj hv (rows (k := 1) [.inr 0] [.inl 3] [.inl 0] [.inr 0])
    (fun _ => (0,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dBY, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dTA, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩⟩

-- T>A, B>Y, A~B
theorem rule25 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 0 2 ∧ D G r 3 1 ∧ H G r 2 3) := by
  rintro ⟨dTA,dBY,hAB⟩
  apply exclude hg inj hv (rows (k := 1) [] [.inl 3] [.inl 0,.inr 0] [.inr 0])
    (fun _ => (2,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hAB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dBY, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dTA, (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩⟩

-- T>A, B>A, Y~B
theorem rule26 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 0 2 ∧ D G r 3 2 ∧ H G r 1 3) := by
  rintro ⟨dTA,dBA,hYB⟩
  apply exclude hg inj hv (rows (k := 1) [] [.inr 0] [.inl 0,.inl 3] [.inr 0])
    (fun _ => (1,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hYB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dTA, (List.forall_mem_cons.mpr ⟨dBA, (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩⟩

-- T>B, Y>T, A>T
theorem rule27 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 0 3 ∧ D G r 1 0 ∧ D G r 2 0) := by
  rintro ⟨dTB,dYT,dAT⟩
  apply exclude hg inj hv (rows (k := 0) [.inl 1,.inl 2] [] [] [.inl 0])
    (fun _ => (0,0)) (by decide +kernel)
  exact ⟨(fun i => Fin.elim0 i),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dYT, (List.forall_mem_cons.mpr ⟨dAT, (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_nil _), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dTB, (List.forall_mem_nil _)⟩)⟩⟩

-- T>B, Y>T, A>B
theorem rule28 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 0 3 ∧ D G r 1 0 ∧ D G r 2 3) := by
  rintro ⟨dTB,dYT,dAB⟩
  apply exclude hg inj hv (rows (k := 0) [.inl 1] [] [] [.inl 0,.inl 2])
    (fun _ => (0,0)) (by decide +kernel)
  exact ⟨(fun i => Fin.elim0 i),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dYT, (List.forall_mem_nil _)⟩), (List.forall_mem_nil _), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dTB, (List.forall_mem_cons.mpr ⟨dAB, (List.forall_mem_nil _)⟩)⟩)⟩⟩

-- T>B, Y>T, T~A
theorem rule29 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 0 3 ∧ D G r 1 0 ∧ H G r 0 2) := by
  rintro ⟨dTB,dYT,hTA⟩
  apply exclude hg inj hv (rows (k := 1) [.inl 1,.inr 0] [] [.inr 0] [.inl 0])
    (fun _ => (0,2)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTA,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dYT, (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dTB, (List.forall_mem_nil _)⟩)⟩⟩

-- T>B, Y>T, A~B
theorem rule30 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 0 3 ∧ D G r 1 0 ∧ H G r 2 3) := by
  rintro ⟨dTB,dYT,hAB⟩
  apply exclude hg inj hv (rows (k := 1) [.inl 1] [] [.inr 0] [.inl 0,.inr 0])
    (fun _ => (2,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hAB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dYT, (List.forall_mem_nil _)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dTB, (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩)⟩⟩

-- T>B, Y>A, Y>B
theorem rule31 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 0 3 ∧ D G r 1 2 ∧ D G r 1 3) := by
  rintro ⟨dTB,dYA,dYB⟩
  apply exclude hg inj hv (rows (k := 0) [] [] [.inl 1] [.inl 0,.inl 1])
    (fun _ => (0,0)) (by decide +kernel)
  exact ⟨(fun i => Fin.elim0 i),
    allRows.mpr ⟨(List.forall_mem_nil _), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dYA, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dTB, (List.forall_mem_cons.mpr ⟨dYB, (List.forall_mem_nil _)⟩)⟩)⟩⟩

-- T>B, Y>A, A>B
theorem rule32 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 0 3 ∧ D G r 1 2 ∧ D G r 2 3) := by
  rintro ⟨dTB,dYA,dAB⟩
  apply exclude hg inj hv (rows (k := 0) [] [] [.inl 1] [.inl 0,.inl 2])
    (fun _ => (0,0)) (by decide +kernel)
  exact ⟨(fun i => Fin.elim0 i),
    allRows.mpr ⟨(List.forall_mem_nil _), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dYA, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dTB, (List.forall_mem_cons.mpr ⟨dAB, (List.forall_mem_nil _)⟩)⟩)⟩⟩

-- T>B, Y>A, Y~B
theorem rule33 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 0 3 ∧ D G r 1 2 ∧ H G r 1 3) := by
  rintro ⟨dTB,dYA,hYB⟩
  apply exclude hg inj hv (rows (k := 1) [] [.inr 0] [.inl 1] [.inl 0,.inr 0])
    (fun _ => (1,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hYB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dYA, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dTB, (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩)⟩⟩

-- T>B, Y>A, A~B
theorem rule34 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 0 3 ∧ D G r 1 2 ∧ H G r 2 3) := by
  rintro ⟨dTB,dYA,hAB⟩
  apply exclude hg inj hv (rows (k := 1) [] [] [.inl 1,.inr 0] [.inl 0,.inr 0])
    (fun _ => (2,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hAB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_nil _), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dYA, (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_cons.mpr ⟨dTB, (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩)⟩⟩

-- T>B, Y>B, A>Y
theorem rule35 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 0 3 ∧ D G r 1 3 ∧ D G r 2 1) := by
  rintro ⟨dTB,dYB,dAY⟩
  apply exclude hg inj hv (rows (k := 0) [] [.inl 2] [] [.inl 0,.inl 1])
    (fun _ => (0,0)) (by decide +kernel)
  exact ⟨(fun i => Fin.elim0 i),
    allRows.mpr ⟨(List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dAY, (List.forall_mem_nil _)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dTB, (List.forall_mem_cons.mpr ⟨dYB, (List.forall_mem_nil _)⟩)⟩)⟩⟩

-- T>B, Y>B, Y~A
theorem rule36 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 0 3 ∧ D G r 1 3 ∧ H G r 1 2) := by
  rintro ⟨dTB,dYB,hYA⟩
  apply exclude hg inj hv (rows (k := 1) [] [.inr 0] [.inr 0] [.inl 0,.inl 1])
    (fun _ => (1,2)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hYA,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dTB, (List.forall_mem_cons.mpr ⟨dYB, (List.forall_mem_nil _)⟩)⟩)⟩⟩

-- T>B, A>T, T~Y
theorem rule37 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 0 3 ∧ D G r 2 0 ∧ H G r 0 1) := by
  rintro ⟨dTB,dAT,hTY⟩
  apply exclude hg inj hv (rows (k := 1) [.inl 2,.inr 0] [.inr 0] [] [.inl 0])
    (fun _ => (0,1)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTY,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dAT, (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dTB, (List.forall_mem_nil _)⟩)⟩⟩

-- T>B, A>Y, A>B
theorem rule38 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 0 3 ∧ D G r 2 1 ∧ D G r 2 3) := by
  rintro ⟨dTB,dAY,dAB⟩
  apply exclude hg inj hv (rows (k := 0) [] [.inl 2] [] [.inl 0,.inl 2])
    (fun _ => (0,0)) (by decide +kernel)
  exact ⟨(fun i => Fin.elim0 i),
    allRows.mpr ⟨(List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dAY, (List.forall_mem_nil _)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dTB, (List.forall_mem_cons.mpr ⟨dAB, (List.forall_mem_nil _)⟩)⟩)⟩⟩

-- T>B, A>Y, B>A
theorem rule39 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 0 3 ∧ D G r 2 1 ∧ D G r 3 2) := by
  rintro ⟨dTB,dAY,dBA⟩
  apply exclude hg inj hv (rows (k := 0) [] [.inl 2] [.inl 3] [.inl 0])
    (fun _ => (0,0)) (by decide +kernel)
  exact ⟨(fun i => Fin.elim0 i),
    allRows.mpr ⟨(List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dAY, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dBA, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dTB, (List.forall_mem_nil _)⟩)⟩⟩

-- T>B, A>Y, A~B
theorem rule40 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 0 3 ∧ D G r 2 1 ∧ H G r 2 3) := by
  rintro ⟨dTB,dAY,hAB⟩
  apply exclude hg inj hv (rows (k := 1) [] [.inl 2] [.inr 0] [.inl 0,.inr 0])
    (fun _ => (2,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hAB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dAY, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dTB, (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩)⟩⟩

-- T>B, A>B, T~Y
theorem rule41 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 0 3 ∧ D G r 2 3 ∧ H G r 0 1) := by
  rintro ⟨dTB,dAB,hTY⟩
  apply exclude hg inj hv (rows (k := 1) [.inr 0] [.inr 0] [] [.inl 0,.inl 2])
    (fun _ => (0,1)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTY,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dTB, (List.forall_mem_cons.mpr ⟨dAB, (List.forall_mem_nil _)⟩)⟩)⟩⟩

-- T>B, A>B, Y~A
theorem rule42 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 0 3 ∧ D G r 2 3 ∧ H G r 1 2) := by
  rintro ⟨dTB,dAB,hYA⟩
  apply exclude hg inj hv (rows (k := 1) [] [.inr 0] [.inr 0] [.inl 0,.inl 2])
    (fun _ => (1,2)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hYA,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dTB, (List.forall_mem_cons.mpr ⟨dAB, (List.forall_mem_nil _)⟩)⟩)⟩⟩

-- T>B, T~Y, T~A
theorem rule43 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 0 3 ∧ H G r 0 1 ∧ H G r 0 2) := by
  rintro ⟨dTB,hTY,hTA⟩
  apply exclude hg inj hv (rows (k := 2) [.inr 0,.inr 1] [.inr 0] [.inr 1] [.inl 0])
    (fun i => if i = 0 then (0,1) else (0,2)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTY,hTA,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dTB, (List.forall_mem_nil _)⟩)⟩⟩

-- T>B, T~Y, A~B
theorem rule44 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 0 3 ∧ H G r 0 1 ∧ H G r 2 3) := by
  rintro ⟨dTB,hTY,hAB⟩
  apply exclude hg inj hv (rows (k := 2) [.inr 0] [.inr 0] [.inr 1] [.inl 0,.inr 1])
    (fun i => if i = 0 then (0,1) else (2,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTY,hAB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dTB, (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩)⟩⟩

-- T>B, Y~A, A~B
theorem rule45 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 0 3 ∧ H G r 1 2 ∧ H G r 2 3) := by
  rintro ⟨dTB,hYA,hAB⟩
  apply exclude hg inj hv (rows (k := 2) [] [.inr 0] [.inr 0,.inr 1] [.inl 0,.inr 1])
    (fun i => if i = 0 then (1,2) else (2,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hYA,hAB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_cons.mpr ⟨dTB, (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩)⟩⟩

-- Y>T, Y>B, A>T
theorem rule46 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 0 ∧ D G r 1 3 ∧ D G r 2 0) := by
  rintro ⟨dYT,dYB,dAT⟩
  apply exclude hg inj hv (rows (k := 0) [.inl 1,.inl 2] [] [] [.inl 1])
    (fun _ => (0,0)) (by decide +kernel)
  exact ⟨(fun i => Fin.elim0 i),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dYT, (List.forall_mem_cons.mpr ⟨dAT, (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_nil _), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dYB, (List.forall_mem_nil _)⟩)⟩⟩

-- Y>T, Y>B, A>B
theorem rule47 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 0 ∧ D G r 1 3 ∧ D G r 2 3) := by
  rintro ⟨dYT,dYB,dAB⟩
  apply exclude hg inj hv (rows (k := 0) [.inl 1] [] [] [.inl 1,.inl 2])
    (fun _ => (0,0)) (by decide +kernel)
  exact ⟨(fun i => Fin.elim0 i),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dYT, (List.forall_mem_nil _)⟩), (List.forall_mem_nil _), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dYB, (List.forall_mem_cons.mpr ⟨dAB, (List.forall_mem_nil _)⟩)⟩)⟩⟩

-- Y>T, Y>B, T~A
theorem rule48 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 0 ∧ D G r 1 3 ∧ H G r 0 2) := by
  rintro ⟨dYT,dYB,hTA⟩
  apply exclude hg inj hv (rows (k := 1) [.inl 1,.inr 0] [] [.inr 0] [.inl 1])
    (fun _ => (0,2)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTA,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dYT, (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dYB, (List.forall_mem_nil _)⟩)⟩⟩

-- Y>T, Y>B, A~B
theorem rule49 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 0 ∧ D G r 1 3 ∧ H G r 2 3) := by
  rintro ⟨dYT,dYB,hAB⟩
  apply exclude hg inj hv (rows (k := 1) [.inl 1] [] [.inr 0] [.inl 1,.inr 0])
    (fun _ => (2,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hAB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dYT, (List.forall_mem_nil _)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dYB, (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩)⟩⟩

-- Y>T, A>T, B>T
theorem rule50 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 0 ∧ D G r 2 0 ∧ D G r 3 0) := by
  rintro ⟨dYT,dAT,dBT⟩
  apply exclude hg inj hv (rows (k := 0) [.inl 1,.inl 2,.inl 3] [] [] [])
    (fun _ => (0,0)) (by decide +kernel)
  exact ⟨(fun i => Fin.elim0 i),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dYT, (List.forall_mem_cons.mpr ⟨dAT, (List.forall_mem_cons.mpr ⟨dBT, (List.forall_mem_nil _)⟩)⟩)⟩), (List.forall_mem_nil _), (List.forall_mem_nil _), (List.forall_mem_nil _)⟩⟩

-- Y>T, A>T, B>Y
theorem rule51 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 0 ∧ D G r 2 0 ∧ D G r 3 1) := by
  rintro ⟨dYT,dAT,dBY⟩
  apply exclude hg inj hv (rows (k := 0) [.inl 1,.inl 2] [.inl 3] [] [])
    (fun _ => (0,0)) (by decide +kernel)
  exact ⟨(fun i => Fin.elim0 i),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dYT, (List.forall_mem_cons.mpr ⟨dAT, (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_cons.mpr ⟨dBY, (List.forall_mem_nil _)⟩), (List.forall_mem_nil _), (List.forall_mem_nil _)⟩⟩

-- Y>T, A>T, T~B
theorem rule52 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 0 ∧ D G r 2 0 ∧ H G r 0 3) := by
  rintro ⟨dYT,dAT,hTB⟩
  apply exclude hg inj hv (rows (k := 1) [.inl 1,.inl 2,.inr 0] [] [] [.inr 0])
    (fun _ => (0,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dYT, (List.forall_mem_cons.mpr ⟨dAT, (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩)⟩), (List.forall_mem_nil _), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩⟩

-- Y>T, A>T, Y~B
theorem rule53 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 0 ∧ D G r 2 0 ∧ H G r 1 3) := by
  rintro ⟨dYT,dAT,hYB⟩
  apply exclude hg inj hv (rows (k := 1) [.inl 1,.inl 2] [.inr 0] [] [.inr 0])
    (fun _ => (1,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hYB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dYT, (List.forall_mem_cons.mpr ⟨dAT, (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩⟩

-- Y>T, A>B, T~B
theorem rule54 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 0 ∧ D G r 2 3 ∧ H G r 0 3) := by
  rintro ⟨dYT,dAB,hTB⟩
  apply exclude hg inj hv (rows (k := 1) [.inl 1,.inr 0] [] [] [.inl 2,.inr 0])
    (fun _ => (0,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dYT, (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_nil _), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dAB, (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩)⟩⟩

-- Y>T, A>B, Y~B
theorem rule55 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 0 ∧ D G r 2 3 ∧ H G r 1 3) := by
  rintro ⟨dYT,dAB,hYB⟩
  apply exclude hg inj hv (rows (k := 1) [.inl 1] [.inr 0] [] [.inl 2,.inr 0])
    (fun _ => (1,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hYB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dYT, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dAB, (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩)⟩⟩

-- Y>T, B>T, T~A
theorem rule56 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 0 ∧ D G r 3 0 ∧ H G r 0 2) := by
  rintro ⟨dYT,dBT,hTA⟩
  apply exclude hg inj hv (rows (k := 1) [.inl 1,.inl 3,.inr 0] [] [.inr 0] [])
    (fun _ => (0,2)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTA,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dYT, (List.forall_mem_cons.mpr ⟨dBT, (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_nil _)⟩⟩

-- Y>T, B>Y, T~A
theorem rule57 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 0 ∧ D G r 3 1 ∧ H G r 0 2) := by
  rintro ⟨dYT,dBY,hTA⟩
  apply exclude hg inj hv (rows (k := 1) [.inl 1,.inr 0] [.inl 3] [.inr 0] [])
    (fun _ => (0,2)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTA,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dYT, (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_cons.mpr ⟨dBY, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_nil _)⟩⟩

-- Y>T, B>A, T~A
theorem rule58 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 0 ∧ D G r 3 2 ∧ H G r 0 2) := by
  rintro ⟨dYT,dBA,hTA⟩
  apply exclude hg inj hv (rows (k := 1) [.inl 1,.inr 0] [] [.inl 3,.inr 0] [])
    (fun _ => (0,2)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTA,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dYT, (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dBA, (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_nil _)⟩⟩

-- Y>T, T~A, T~B
theorem rule59 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 0 ∧ H G r 0 2 ∧ H G r 0 3) := by
  rintro ⟨dYT,hTA,hTB⟩
  apply exclude hg inj hv (rows (k := 2) [.inl 1,.inr 0,.inr 1] [] [.inr 0] [.inr 1])
    (fun i => if i = 0 then (0,2) else (0,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTA,hTB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dYT, (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩⟩

-- Y>T, T~A, Y~B
theorem rule60 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 0 ∧ H G r 0 2 ∧ H G r 1 3) := by
  rintro ⟨dYT,hTA,hYB⟩
  apply exclude hg inj hv (rows (k := 2) [.inl 1,.inr 0] [.inr 1] [.inr 0] [.inr 1])
    (fun i => if i = 0 then (0,2) else (1,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTA,hYB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dYT, (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩⟩

-- Y>T, T~A, A~B
theorem rule61 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 0 ∧ H G r 0 2 ∧ H G r 2 3) := by
  rintro ⟨dYT,hTA,hAB⟩
  apply exclude hg inj hv (rows (k := 2) [.inl 1,.inr 0] [] [.inr 0,.inr 1] [.inr 1])
    (fun i => if i = 0 then (0,2) else (2,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTA,hAB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dYT, (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩⟩

-- Y>T, T~B, A~B
theorem rule62 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 0 ∧ H G r 0 3 ∧ H G r 2 3) := by
  rintro ⟨dYT,hTB,hAB⟩
  apply exclude hg inj hv (rows (k := 2) [.inl 1,.inr 0] [] [.inr 1] [.inr 0,.inr 1])
    (fun i => if i = 0 then (0,3) else (2,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTB,hAB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dYT, (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩)⟩⟩

-- Y>T, Y~B, A~B
theorem rule63 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 0 ∧ H G r 1 3 ∧ H G r 2 3) := by
  rintro ⟨dYT,hYB,hAB⟩
  apply exclude hg inj hv (rows (k := 2) [.inl 1] [.inr 0] [.inr 1] [.inr 0,.inr 1])
    (fun i => if i = 0 then (1,3) else (2,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hYB,hAB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dYT, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩)⟩⟩

-- Y>A, Y>B, T~B
theorem rule64 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 2 ∧ D G r 1 3 ∧ H G r 0 3) := by
  rintro ⟨dYA,dYB,hTB⟩
  apply exclude hg inj hv (rows (k := 1) [.inr 0] [] [.inl 1] [.inl 1,.inr 0])
    (fun _ => (0,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dYA, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dYB, (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩)⟩⟩

-- Y>A, A>B, T~B
theorem rule65 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 2 ∧ D G r 2 3 ∧ H G r 0 3) := by
  rintro ⟨dYA,dAB,hTB⟩
  apply exclude hg inj hv (rows (k := 1) [.inr 0] [] [.inl 1] [.inl 2,.inr 0])
    (fun _ => (0,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dYA, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dAB, (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩)⟩⟩

-- Y>A, T~B, Y~B
theorem rule66 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 2 ∧ H G r 0 3 ∧ H G r 1 3) := by
  rintro ⟨dYA,hTB,hYB⟩
  apply exclude hg inj hv (rows (k := 2) [.inr 0] [.inr 1] [.inl 1] [.inr 0,.inr 1])
    (fun i => if i = 0 then (0,3) else (1,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTB,hYB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dYA, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩)⟩⟩

-- Y>A, T~B, A~B
theorem rule67 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 2 ∧ H G r 0 3 ∧ H G r 2 3) := by
  rintro ⟨dYA,hTB,hAB⟩
  apply exclude hg inj hv (rows (k := 2) [.inr 0] [] [.inl 1,.inr 1] [.inr 0,.inr 1])
    (fun i => if i = 0 then (0,3) else (2,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTB,hAB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dYA, (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩)⟩⟩

-- Y>B, A>T, B>T
theorem rule68 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 3 ∧ D G r 2 0 ∧ D G r 3 0) := by
  rintro ⟨dYB,dAT,dBT⟩
  apply exclude hg inj hv (rows (k := 0) [.inl 2,.inl 3] [] [] [.inl 1])
    (fun _ => (0,0)) (by decide +kernel)
  exact ⟨(fun i => Fin.elim0 i),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dAT, (List.forall_mem_cons.mpr ⟨dBT, (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_nil _), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dYB, (List.forall_mem_nil _)⟩)⟩⟩

-- Y>B, A>T, B>A
theorem rule69 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 3 ∧ D G r 2 0 ∧ D G r 3 2) := by
  rintro ⟨dYB,dAT,dBA⟩
  apply exclude hg inj hv (rows (k := 0) [.inl 2] [] [.inl 3] [.inl 1])
    (fun _ => (0,0)) (by decide +kernel)
  exact ⟨(fun i => Fin.elim0 i),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dAT, (List.forall_mem_nil _)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dBA, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dYB, (List.forall_mem_nil _)⟩)⟩⟩

-- Y>B, A>T, T~Y
theorem rule70 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 3 ∧ D G r 2 0 ∧ H G r 0 1) := by
  rintro ⟨dYB,dAT,hTY⟩
  apply exclude hg inj hv (rows (k := 1) [.inl 2,.inr 0] [.inr 0] [] [.inl 1])
    (fun _ => (0,1)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTY,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dAT, (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dYB, (List.forall_mem_nil _)⟩)⟩⟩

-- Y>B, A>Y, T~Y
theorem rule71 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 3 ∧ D G r 2 1 ∧ H G r 0 1) := by
  rintro ⟨dYB,dAY,hTY⟩
  apply exclude hg inj hv (rows (k := 1) [.inr 0] [.inl 2,.inr 0] [] [.inl 1])
    (fun _ => (0,1)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTY,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dAY, (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dYB, (List.forall_mem_nil _)⟩)⟩⟩

-- Y>B, A>Y, T~B
theorem rule72 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 3 ∧ D G r 2 1 ∧ H G r 0 3) := by
  rintro ⟨dYB,dAY,hTB⟩
  apply exclude hg inj hv (rows (k := 1) [.inr 0] [.inl 2] [] [.inl 1,.inr 0])
    (fun _ => (0,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dAY, (List.forall_mem_nil _)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dYB, (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩)⟩⟩

-- Y>B, A>B, T~Y
theorem rule73 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 3 ∧ D G r 2 3 ∧ H G r 0 1) := by
  rintro ⟨dYB,dAB,hTY⟩
  apply exclude hg inj hv (rows (k := 1) [.inr 0] [.inr 0] [] [.inl 1,.inl 2])
    (fun _ => (0,1)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTY,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dYB, (List.forall_mem_cons.mpr ⟨dAB, (List.forall_mem_nil _)⟩)⟩)⟩⟩

-- Y>B, B>T, T~A
theorem rule74 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 3 ∧ D G r 3 0 ∧ H G r 0 2) := by
  rintro ⟨dYB,dBT,hTA⟩
  apply exclude hg inj hv (rows (k := 1) [.inl 3,.inr 0] [] [.inr 0] [.inl 1])
    (fun _ => (0,2)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTA,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dBT, (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dYB, (List.forall_mem_nil _)⟩)⟩⟩

-- Y>B, B>A, T~A
theorem rule75 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 3 ∧ D G r 3 2 ∧ H G r 0 2) := by
  rintro ⟨dYB,dBA,hTA⟩
  apply exclude hg inj hv (rows (k := 1) [.inr 0] [] [.inl 3,.inr 0] [.inl 1])
    (fun _ => (0,2)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTA,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dBA, (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_cons.mpr ⟨dYB, (List.forall_mem_nil _)⟩)⟩⟩

-- Y>B, T~Y, T~A
theorem rule76 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 3 ∧ H G r 0 1 ∧ H G r 0 2) := by
  rintro ⟨dYB,hTY,hTA⟩
  apply exclude hg inj hv (rows (k := 2) [.inr 0,.inr 1] [.inr 0] [.inr 1] [.inl 1])
    (fun i => if i = 0 then (0,1) else (0,2)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTY,hTA,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dYB, (List.forall_mem_nil _)⟩)⟩⟩

-- Y>B, T~Y, Y~A
theorem rule77 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 3 ∧ H G r 0 1 ∧ H G r 1 2) := by
  rintro ⟨dYB,hTY,hYA⟩
  apply exclude hg inj hv (rows (k := 2) [.inr 0] [.inr 0,.inr 1] [.inr 1] [.inl 1])
    (fun i => if i = 0 then (0,1) else (1,2)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTY,hYA,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dYB, (List.forall_mem_nil _)⟩)⟩⟩

-- Y>B, T~Y, A~B
theorem rule78 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 3 ∧ H G r 0 1 ∧ H G r 2 3) := by
  rintro ⟨dYB,hTY,hAB⟩
  apply exclude hg inj hv (rows (k := 2) [.inr 0] [.inr 0] [.inr 1] [.inl 1,.inr 1])
    (fun i => if i = 0 then (0,1) else (2,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTY,hAB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dYB, (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩)⟩⟩

-- Y>B, T~B, Y~A
theorem rule79 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 3 ∧ H G r 0 3 ∧ H G r 1 2) := by
  rintro ⟨dYB,hTB,hYA⟩
  apply exclude hg inj hv (rows (k := 2) [.inr 0] [.inr 1] [.inr 1] [.inl 1,.inr 0])
    (fun i => if i = 0 then (0,3) else (1,2)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTB,hYA,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dYB, (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩)⟩⟩

-- A>T, A>B, B>Y
theorem rule80 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 2 0 ∧ D G r 2 3 ∧ D G r 3 1) := by
  rintro ⟨dAT,dAB,dBY⟩
  apply exclude hg inj hv (rows (k := 0) [.inl 2] [.inl 3] [] [.inl 2])
    (fun _ => (0,0)) (by decide +kernel)
  exact ⟨(fun i => Fin.elim0 i),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dAT, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dBY, (List.forall_mem_nil _)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dAB, (List.forall_mem_nil _)⟩)⟩⟩

-- A>T, B>T, B>Y
theorem rule81 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 2 0 ∧ D G r 3 0 ∧ D G r 3 1) := by
  rintro ⟨dAT,dBT,dBY⟩
  apply exclude hg inj hv (rows (k := 0) [.inl 2,.inl 3] [.inl 3] [] [])
    (fun _ => (0,0)) (by decide +kernel)
  exact ⟨(fun i => Fin.elim0 i),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dAT, (List.forall_mem_cons.mpr ⟨dBT, (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_cons.mpr ⟨dBY, (List.forall_mem_nil _)⟩), (List.forall_mem_nil _), (List.forall_mem_nil _)⟩⟩

-- A>T, B>T, T~Y
theorem rule82 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 2 0 ∧ D G r 3 0 ∧ H G r 0 1) := by
  rintro ⟨dAT,dBT,hTY⟩
  apply exclude hg inj hv (rows (k := 1) [.inl 2,.inl 3,.inr 0] [.inr 0] [] [])
    (fun _ => (0,1)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTY,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dAT, (List.forall_mem_cons.mpr ⟨dBT, (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_nil _), (List.forall_mem_nil _)⟩⟩

-- A>T, B>T, Y~B
theorem rule83 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 2 0 ∧ D G r 3 0 ∧ H G r 1 3) := by
  rintro ⟨dAT,dBT,hYB⟩
  apply exclude hg inj hv (rows (k := 1) [.inl 2,.inl 3] [.inr 0] [] [.inr 0])
    (fun _ => (1,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hYB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dAT, (List.forall_mem_cons.mpr ⟨dBT, (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩⟩

-- A>T, B>Y, B>A
theorem rule84 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 2 0 ∧ D G r 3 1 ∧ D G r 3 2) := by
  rintro ⟨dAT,dBY,dBA⟩
  apply exclude hg inj hv (rows (k := 0) [.inl 2] [.inl 3] [.inl 3] [])
    (fun _ => (0,0)) (by decide +kernel)
  exact ⟨(fun i => Fin.elim0 i),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dAT, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dBY, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dBA, (List.forall_mem_nil _)⟩), (List.forall_mem_nil _)⟩⟩

-- A>T, B>Y, T~B
theorem rule85 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 2 0 ∧ D G r 3 1 ∧ H G r 0 3) := by
  rintro ⟨dAT,dBY,hTB⟩
  apply exclude hg inj hv (rows (k := 1) [.inl 2,.inr 0] [.inl 3] [] [.inr 0])
    (fun _ => (0,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dAT, (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_cons.mpr ⟨dBY, (List.forall_mem_nil _)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩⟩

-- A>T, B>Y, A~B
theorem rule86 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 2 0 ∧ D G r 3 1 ∧ H G r 2 3) := by
  rintro ⟨dAT,dBY,hAB⟩
  apply exclude hg inj hv (rows (k := 1) [.inl 2] [.inl 3] [.inr 0] [.inr 0])
    (fun _ => (2,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hAB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dAT, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dBY, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩⟩

-- A>T, B>A, Y~B
theorem rule87 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 2 0 ∧ D G r 3 2 ∧ H G r 1 3) := by
  rintro ⟨dAT,dBA,hYB⟩
  apply exclude hg inj hv (rows (k := 1) [.inl 2] [.inr 0] [.inl 3] [.inr 0])
    (fun _ => (1,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hYB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dAT, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dBA, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩⟩

-- A>T, T~Y, T~B
theorem rule88 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 2 0 ∧ H G r 0 1 ∧ H G r 0 3) := by
  rintro ⟨dAT,hTY,hTB⟩
  apply exclude hg inj hv (rows (k := 2) [.inl 2,.inr 0,.inr 1] [.inr 0] [] [.inr 1])
    (fun i => if i = 0 then (0,1) else (0,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTY,hTB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dAT, (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩⟩

-- A>Y, A>B, T~B
theorem rule89 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 2 1 ∧ D G r 2 3 ∧ H G r 0 3) := by
  rintro ⟨dAY,dAB,hTB⟩
  apply exclude hg inj hv (rows (k := 1) [.inr 0] [.inl 2] [] [.inl 2,.inr 0])
    (fun _ => (0,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dAY, (List.forall_mem_nil _)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dAB, (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩)⟩⟩

-- A>Y, T~B, A~B
theorem rule90 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 2 1 ∧ H G r 0 3 ∧ H G r 2 3) := by
  rintro ⟨dAY,hTB,hAB⟩
  apply exclude hg inj hv (rows (k := 2) [.inr 0] [.inl 2] [.inr 1] [.inr 0,.inr 1])
    (fun i => if i = 0 then (0,3) else (2,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTB,hAB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dAY, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩)⟩⟩

-- A>B, B>Y, T~A
theorem rule91 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 2 3 ∧ D G r 3 1 ∧ H G r 0 2) := by
  rintro ⟨dAB,dBY,hTA⟩
  apply exclude hg inj hv (rows (k := 1) [.inr 0] [.inl 3] [.inr 0] [.inl 2])
    (fun _ => (0,2)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTA,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dBY, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dAB, (List.forall_mem_nil _)⟩)⟩⟩

-- A>B, B>Y, T~B
theorem rule92 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 2 3 ∧ D G r 3 1 ∧ H G r 0 3) := by
  rintro ⟨dAB,dBY,hTB⟩
  apply exclude hg inj hv (rows (k := 1) [.inr 0] [.inl 3] [] [.inl 2,.inr 0])
    (fun _ => (0,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dBY, (List.forall_mem_nil _)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dAB, (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩)⟩⟩

-- A>B, T~Y, T~B
theorem rule93 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 2 3 ∧ H G r 0 1 ∧ H G r 0 3) := by
  rintro ⟨dAB,hTY,hTB⟩
  apply exclude hg inj hv (rows (k := 2) [.inr 0,.inr 1] [.inr 0] [] [.inl 2,.inr 1])
    (fun i => if i = 0 then (0,1) else (0,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTY,hTB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dAB, (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩)⟩⟩

-- A>B, T~B, Y~A
theorem rule94 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 2 3 ∧ H G r 0 3 ∧ H G r 1 2) := by
  rintro ⟨dAB,hTB,hYA⟩
  apply exclude hg inj hv (rows (k := 2) [.inr 0] [.inr 1] [.inr 1] [.inl 2,.inr 0])
    (fun i => if i = 0 then (0,3) else (1,2)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTB,hYA,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dAB, (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩)⟩⟩

-- B>T, B>Y, T~A
theorem rule95 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 3 0 ∧ D G r 3 1 ∧ H G r 0 2) := by
  rintro ⟨dBT,dBY,hTA⟩
  apply exclude hg inj hv (rows (k := 1) [.inl 3,.inr 0] [.inl 3] [.inr 0] [])
    (fun _ => (0,2)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTA,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dBT, (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_cons.mpr ⟨dBY, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_nil _)⟩⟩

-- B>T, T~Y, T~A
theorem rule96 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 3 0 ∧ H G r 0 1 ∧ H G r 0 2) := by
  rintro ⟨dBT,hTY,hTA⟩
  apply exclude hg inj hv (rows (k := 2) [.inl 3,.inr 0,.inr 1] [.inr 0] [.inr 1] [])
    (fun i => if i = 0 then (0,1) else (0,2)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTY,hTA,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dBT, (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_nil _)⟩⟩

-- B>T, T~A, Y~B
theorem rule97 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 3 0 ∧ H G r 0 2 ∧ H G r 1 3) := by
  rintro ⟨dBT,hTA,hYB⟩
  apply exclude hg inj hv (rows (k := 2) [.inl 3,.inr 0] [.inr 1] [.inr 0] [.inr 1])
    (fun i => if i = 0 then (0,2) else (1,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTA,hYB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dBT, (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩⟩

-- B>Y, B>A, T~A
theorem rule98 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 3 1 ∧ D G r 3 2 ∧ H G r 0 2) := by
  rintro ⟨dBY,dBA,hTA⟩
  apply exclude hg inj hv (rows (k := 1) [.inr 0] [.inl 3] [.inl 3,.inr 0] [])
    (fun _ => (0,2)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTA,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dBY, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dBA, (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_nil _)⟩⟩

-- B>Y, T~A, T~B
theorem rule99 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 3 1 ∧ H G r 0 2 ∧ H G r 0 3) := by
  rintro ⟨dBY,hTA,hTB⟩
  apply exclude hg inj hv (rows (k := 2) [.inr 0,.inr 1] [.inl 3] [.inr 0] [.inr 1])
    (fun i => if i = 0 then (0,2) else (0,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTA,hTB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_cons.mpr ⟨dBY, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩⟩

-- B>Y, T~A, A~B
theorem rule100 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 3 1 ∧ H G r 0 2 ∧ H G r 2 3) := by
  rintro ⟨dBY,hTA,hAB⟩
  apply exclude hg inj hv (rows (k := 2) [.inr 0] [.inl 3] [.inr 0,.inr 1] [.inr 1])
    (fun i => if i = 0 then (0,2) else (2,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTA,hAB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dBY, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩⟩

-- B>Y, T~B, A~B
theorem rule101 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 3 1 ∧ H G r 0 3 ∧ H G r 2 3) := by
  rintro ⟨dBY,hTB,hAB⟩
  apply exclude hg inj hv (rows (k := 2) [.inr 0] [.inl 3] [.inr 1] [.inr 0,.inr 1])
    (fun i => if i = 0 then (0,3) else (2,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTB,hAB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dBY, (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩)⟩⟩

-- B>A, T~Y, T~A
theorem rule102 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 3 2 ∧ H G r 0 1 ∧ H G r 0 2) := by
  rintro ⟨dBA,hTY,hTA⟩
  apply exclude hg inj hv (rows (k := 2) [.inr 0,.inr 1] [.inr 0] [.inl 3,.inr 1] [])
    (fun i => if i = 0 then (0,1) else (0,2)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTY,hTA,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dBA, (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_nil _)⟩⟩

-- B>A, T~A, Y~B
theorem rule103 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 3 2 ∧ H G r 0 2 ∧ H G r 1 3) := by
  rintro ⟨dBA,hTA,hYB⟩
  apply exclude hg inj hv (rows (k := 2) [.inr 0] [.inr 1] [.inl 3,.inr 0] [.inr 1])
    (fun i => if i = 0 then (0,2) else (1,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTA,hYB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dBA, (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩⟩

-- T~Y, T~A, T~B
theorem rule104 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (H G r 0 1 ∧ H G r 0 2 ∧ H G r 0 3) := by
  rintro ⟨hTY,hTA,hTB⟩
  apply exclude hg inj hv (rows (k := 3) [.inr 0,.inr 1,.inr 2] [.inr 0] [.inr 1] [.inr 2])
    (fun i => if i = 0 then (0,1) else if i = 1 then (0,2) else (0,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTY,hTA,hTB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩⟩

-- T~Y, T~A, A~B
theorem rule105 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (H G r 0 1 ∧ H G r 0 2 ∧ H G r 2 3) := by
  rintro ⟨hTY,hTA,hAB⟩
  apply exclude hg inj hv (rows (k := 3) [.inr 0,.inr 1] [.inr 0] [.inr 1,.inr 2] [.inr 2])
    (fun i => if i = 0 then (0,1) else if i = 1 then (0,2) else (2,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTY,hTA,hAB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩⟩

-- T~Y, T~B, A~B
theorem rule106 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (H G r 0 1 ∧ H G r 0 3 ∧ H G r 2 3) := by
  rintro ⟨hTY,hTB,hAB⟩
  apply exclude hg inj hv (rows (k := 3) [.inr 0,.inr 1] [.inr 0] [.inr 2] [.inr 1,.inr 2])
    (fun i => if i = 0 then (0,1) else if i = 1 then (0,3) else (2,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTY,hTB,hAB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩)⟩⟩

-- T~B, Y~A, A~B
theorem rule107 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (H G r 0 3 ∧ H G r 1 2 ∧ H G r 2 3) := by
  rintro ⟨hTB,hYA,hAB⟩
  apply exclude hg inj hv (rows (k := 3) [.inr 0] [.inr 1] [.inr 1,.inr 2] [.inr 0,.inr 2])
    (fun i => if i = 0 then (0,3) else if i = 1 then (1,2) else (2,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTB,hYA,hAB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩)⟩⟩

-- T>B, Y>B, B>A, A~B
theorem rule111 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 0 3 ∧ D G r 1 3 ∧ D G r 3 2 ∧ H G r 2 3) := by
  rintro ⟨dTB,dYB,dBA,hAB⟩
  apply exclude hg inj hv (rows (k := 1) [] [] [.inl 3,.inr 0] [.inl 0,.inl 1,.inr 0])
    (fun _ => (2,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hAB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_nil _), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dBA, (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_cons.mpr ⟨dTB, (List.forall_mem_cons.mpr ⟨dYB, (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩)⟩)⟩⟩

-- T>B, B>A, Y~B, A~B
theorem rule115 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 0 3 ∧ D G r 3 2 ∧ H G r 1 3 ∧ H G r 2 3) := by
  rintro ⟨dTB,dBA,hYB,hAB⟩
  apply exclude hg inj hv (rows (k := 2) [] [.inr 0] [.inl 3,.inr 1] [.inl 0,.inr 0,.inr 1])
    (fun i => if i = 0 then (1,3) else (2,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hYB,hAB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dBA, (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_cons.mpr ⟨dTB, (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩)⟩)⟩⟩

-- Y>B, A>B, B>T, T~B
theorem rule116 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 3 ∧ D G r 2 3 ∧ D G r 3 0 ∧ H G r 0 3) := by
  rintro ⟨dYB,dAB,dBT,hTB⟩
  apply exclude hg inj hv (rows (k := 1) [.inl 3,.inr 0] [] [] [.inl 1,.inl 2,.inr 0])
    (fun _ => (0,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dBT, (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_nil _), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dYB, (List.forall_mem_cons.mpr ⟨dAB, (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩)⟩)⟩⟩

-- Y>B, B>T, T~B, A~B
theorem rule118 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 3 ∧ D G r 3 0 ∧ H G r 0 3 ∧ H G r 2 3) := by
  rintro ⟨dYB,dBT,hTB,hAB⟩
  apply exclude hg inj hv (rows (k := 2) [.inl 3,.inr 0] [] [.inr 1] [.inl 1,.inr 0,.inr 1])
    (fun i => if i = 0 then (0,3) else (2,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTB,hAB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dBT, (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dYB, (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩)⟩)⟩⟩

-- Y>B, B>A, T~B, A~B
theorem rule119 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 1 3 ∧ D G r 3 2 ∧ H G r 0 3 ∧ H G r 2 3) := by
  rintro ⟨dYB,dBA,hTB,hAB⟩
  apply exclude hg inj hv (rows (k := 2) [.inr 0] [] [.inl 3,.inr 1] [.inl 1,.inr 0,.inr 1])
    (fun i => if i = 0 then (0,3) else (2,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTB,hAB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dBA, (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_cons.mpr ⟨dYB, (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩)⟩)⟩⟩

-- A>B, B>T, T~B, Y~B
theorem rule120 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 2 3 ∧ D G r 3 0 ∧ H G r 0 3 ∧ H G r 1 3) := by
  rintro ⟨dAB,dBT,hTB,hYB⟩
  apply exclude hg inj hv (rows (k := 2) [.inl 3,.inr 0] [.inr 1] [] [.inl 2,.inr 0,.inr 1])
    (fun i => if i = 0 then (0,3) else (1,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTB,hYB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dBT, (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_nil _), (List.forall_mem_cons.mpr ⟨dAB, (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩)⟩)⟩⟩

-- B>T, T~B, Y~B, A~B
theorem rule122 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 3 0 ∧ H G r 0 3 ∧ H G r 1 3 ∧ H G r 2 3) := by
  rintro ⟨dBT,hTB,hYB,hAB⟩
  apply exclude hg inj hv (rows (k := 3) [.inl 3,.inr 0] [.inr 1] [.inr 2] [.inr 0,.inr 1,.inr 2])
    (fun i => if i = 0 then (0,3) else if i = 1 then (1,3) else (2,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTB,hYB,hAB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨dBT, (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩)⟩)⟩⟩

-- B>A, T~B, Y~B, A~B
theorem rule123 (hg : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : ¬ (D G r 3 2 ∧ H G r 0 3 ∧ H G r 1 3 ∧ H G r 2 3) := by
  rintro ⟨dBA,hTB,hYB,hAB⟩
  apply exclude hg inj hv (rows (k := 3) [.inr 0] [.inr 1] [.inl 3,.inr 2] [.inr 0,.inr 1,.inr 2])
    (fun i => if i = 0 then (0,3) else if i = 1 then (1,3) else (2,3)) (by decide +kernel)
  exact ⟨(by simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; exact ⟨hTB,hYB,hAB,True.intro⟩),
    allRows.mpr ⟨(List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩), (List.forall_mem_cons.mpr ⟨dBA, (List.forall_mem_cons.mpr ⟨(.inl rfl), (List.forall_mem_nil _)⟩)⟩), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_cons.mpr ⟨(.inr rfl), (List.forall_mem_nil _)⟩)⟩)⟩)⟩⟩

end Rules

-- Use the absent paths forced by each obstruction to exhibit the cuts.
-- Eight additional exclusions follow directly from acyclicity.

theorem combine (d h : R → R → Prop)
    (z0 : ¬ (d 0 1))
    (z1 : ¬ (d 0 2 ∧ d 1 0))
    (z2 : ¬ (d 0 2 ∧ d 1 2))
    (z3 : ¬ (d 0 2 ∧ h 0 1))
    (z4 : ¬ (d 0 2 ∧ h 1 2))
    (z5 : ¬ (d 0 3 ∧ d 3 1))
    (z6 : ¬ (d 1 0 ∧ d 1 2))
    (z7 : ¬ (d 1 0 ∧ d 2 1))
    (z8 : ¬ (d 1 0 ∧ h 1 2))
    (z9 : ¬ (d 1 2 ∧ d 2 0))
    (z10 : ¬ (d 1 2 ∧ h 0 1))
    (z11 : ¬ (d 1 2 ∧ h 0 2))
    (z12 : ¬ (d 2 0 ∧ d 2 1))
    (z13 : ¬ (d 2 0 ∧ h 1 2))
    (z14 : ¬ (d 2 1 ∧ h 0 2))
    (z15 : ¬ (h 0 2 ∧ h 1 2))
    (z16 : ¬ (d 0 2 ∧ d 1 3 ∧ d 2 1))
    (z17 : ¬ (d 0 2 ∧ d 1 3 ∧ d 3 0))
    (z18 : ¬ (d 0 2 ∧ d 1 3 ∧ d 3 2))
    (z19 : ¬ (d 0 2 ∧ d 2 1 ∧ d 2 3))
    (z20 : ¬ (d 0 2 ∧ d 2 3 ∧ d 3 1))
    (z21 : ¬ (d 0 2 ∧ d 3 0 ∧ d 3 1))
    (z22 : ¬ (d 0 2 ∧ d 3 0 ∧ h 1 3))
    (z23 : ¬ (d 0 2 ∧ d 3 1 ∧ d 3 2))
    (z24 : ¬ (d 0 2 ∧ d 3 1 ∧ h 0 3))
    (z25 : ¬ (d 0 2 ∧ d 3 1 ∧ h 2 3))
    (z26 : ¬ (d 0 2 ∧ d 3 2 ∧ h 1 3))
    (z27 : ¬ (d 0 3 ∧ d 1 0 ∧ d 2 0))
    (z28 : ¬ (d 0 3 ∧ d 1 0 ∧ d 2 3))
    (z29 : ¬ (d 0 3 ∧ d 1 0 ∧ h 0 2))
    (z30 : ¬ (d 0 3 ∧ d 1 0 ∧ h 2 3))
    (z31 : ¬ (d 0 3 ∧ d 1 2 ∧ d 1 3))
    (z32 : ¬ (d 0 3 ∧ d 1 2 ∧ d 2 3))
    (z33 : ¬ (d 0 3 ∧ d 1 2 ∧ h 1 3))
    (z34 : ¬ (d 0 3 ∧ d 1 2 ∧ h 2 3))
    (z35 : ¬ (d 0 3 ∧ d 1 3 ∧ d 2 1))
    (z36 : ¬ (d 0 3 ∧ d 1 3 ∧ h 1 2))
    (z37 : ¬ (d 0 3 ∧ d 2 0 ∧ h 0 1))
    (z38 : ¬ (d 0 3 ∧ d 2 1 ∧ d 2 3))
    (z39 : ¬ (d 0 3 ∧ d 2 1 ∧ d 3 2))
    (z40 : ¬ (d 0 3 ∧ d 2 1 ∧ h 2 3))
    (z41 : ¬ (d 0 3 ∧ d 2 3 ∧ h 0 1))
    (z42 : ¬ (d 0 3 ∧ d 2 3 ∧ h 1 2))
    (z43 : ¬ (d 0 3 ∧ h 0 1 ∧ h 0 2))
    (z44 : ¬ (d 0 3 ∧ h 0 1 ∧ h 2 3))
    (z45 : ¬ (d 0 3 ∧ h 1 2 ∧ h 2 3))
    (z46 : ¬ (d 1 0 ∧ d 1 3 ∧ d 2 0))
    (z47 : ¬ (d 1 0 ∧ d 1 3 ∧ d 2 3))
    (z48 : ¬ (d 1 0 ∧ d 1 3 ∧ h 0 2))
    (z49 : ¬ (d 1 0 ∧ d 1 3 ∧ h 2 3))
    (z50 : ¬ (d 1 0 ∧ d 2 0 ∧ d 3 0))
    (z51 : ¬ (d 1 0 ∧ d 2 0 ∧ d 3 1))
    (z52 : ¬ (d 1 0 ∧ d 2 0 ∧ h 0 3))
    (z53 : ¬ (d 1 0 ∧ d 2 0 ∧ h 1 3))
    (z54 : ¬ (d 1 0 ∧ d 2 3 ∧ h 0 3))
    (z55 : ¬ (d 1 0 ∧ d 2 3 ∧ h 1 3))
    (z56 : ¬ (d 1 0 ∧ d 3 0 ∧ h 0 2))
    (z57 : ¬ (d 1 0 ∧ d 3 1 ∧ h 0 2))
    (z58 : ¬ (d 1 0 ∧ d 3 2 ∧ h 0 2))
    (z59 : ¬ (d 1 0 ∧ h 0 2 ∧ h 0 3))
    (z60 : ¬ (d 1 0 ∧ h 0 2 ∧ h 1 3))
    (z61 : ¬ (d 1 0 ∧ h 0 2 ∧ h 2 3))
    (z62 : ¬ (d 1 0 ∧ h 0 3 ∧ h 2 3))
    (z63 : ¬ (d 1 0 ∧ h 1 3 ∧ h 2 3))
    (z64 : ¬ (d 1 2 ∧ d 1 3 ∧ h 0 3))
    (z65 : ¬ (d 1 2 ∧ d 2 3 ∧ h 0 3))
    (z66 : ¬ (d 1 2 ∧ h 0 3 ∧ h 1 3))
    (z67 : ¬ (d 1 2 ∧ h 0 3 ∧ h 2 3))
    (z68 : ¬ (d 1 3 ∧ d 2 0 ∧ d 3 0))
    (z69 : ¬ (d 1 3 ∧ d 2 0 ∧ d 3 2))
    (z70 : ¬ (d 1 3 ∧ d 2 0 ∧ h 0 1))
    (z71 : ¬ (d 1 3 ∧ d 2 1 ∧ h 0 1))
    (z72 : ¬ (d 1 3 ∧ d 2 1 ∧ h 0 3))
    (z73 : ¬ (d 1 3 ∧ d 2 3 ∧ h 0 1))
    (z74 : ¬ (d 1 3 ∧ d 3 0 ∧ h 0 2))
    (z75 : ¬ (d 1 3 ∧ d 3 2 ∧ h 0 2))
    (z76 : ¬ (d 1 3 ∧ h 0 1 ∧ h 0 2))
    (z77 : ¬ (d 1 3 ∧ h 0 1 ∧ h 1 2))
    (z78 : ¬ (d 1 3 ∧ h 0 1 ∧ h 2 3))
    (z79 : ¬ (d 1 3 ∧ h 0 3 ∧ h 1 2))
    (z80 : ¬ (d 2 0 ∧ d 2 3 ∧ d 3 1))
    (z81 : ¬ (d 2 0 ∧ d 3 0 ∧ d 3 1))
    (z82 : ¬ (d 2 0 ∧ d 3 0 ∧ h 0 1))
    (z83 : ¬ (d 2 0 ∧ d 3 0 ∧ h 1 3))
    (z84 : ¬ (d 2 0 ∧ d 3 1 ∧ d 3 2))
    (z85 : ¬ (d 2 0 ∧ d 3 1 ∧ h 0 3))
    (z86 : ¬ (d 2 0 ∧ d 3 1 ∧ h 2 3))
    (z87 : ¬ (d 2 0 ∧ d 3 2 ∧ h 1 3))
    (z88 : ¬ (d 2 0 ∧ h 0 1 ∧ h 0 3))
    (z89 : ¬ (d 2 1 ∧ d 2 3 ∧ h 0 3))
    (z90 : ¬ (d 2 1 ∧ h 0 3 ∧ h 2 3))
    (z91 : ¬ (d 2 3 ∧ d 3 1 ∧ h 0 2))
    (z92 : ¬ (d 2 3 ∧ d 3 1 ∧ h 0 3))
    (z93 : ¬ (d 2 3 ∧ h 0 1 ∧ h 0 3))
    (z94 : ¬ (d 2 3 ∧ h 0 3 ∧ h 1 2))
    (z95 : ¬ (d 3 0 ∧ d 3 1 ∧ h 0 2))
    (z96 : ¬ (d 3 0 ∧ h 0 1 ∧ h 0 2))
    (z97 : ¬ (d 3 0 ∧ h 0 2 ∧ h 1 3))
    (z98 : ¬ (d 3 1 ∧ d 3 2 ∧ h 0 2))
    (z99 : ¬ (d 3 1 ∧ h 0 2 ∧ h 0 3))
    (z100 : ¬ (d 3 1 ∧ h 0 2 ∧ h 2 3))
    (z101 : ¬ (d 3 1 ∧ h 0 3 ∧ h 2 3))
    (z102 : ¬ (d 3 2 ∧ h 0 1 ∧ h 0 2))
    (z103 : ¬ (d 3 2 ∧ h 0 2 ∧ h 1 3))
    (z104 : ¬ (h 0 1 ∧ h 0 2 ∧ h 0 3))
    (z105 : ¬ (h 0 1 ∧ h 0 2 ∧ h 2 3))
    (z106 : ¬ (h 0 1 ∧ h 0 3 ∧ h 2 3))
    (z107 : ¬ (h 0 3 ∧ h 1 2 ∧ h 2 3))
    (z108 : ¬ (d 0 3 ∧ d 1 3 ∧ d 2 3 ∧ d 3 0))
    (z109 : ¬ (d 0 3 ∧ d 1 3 ∧ d 2 3 ∧ d 3 2))
    (z110 : ¬ (d 0 3 ∧ d 1 3 ∧ d 3 0 ∧ h 2 3))
    (z111 : ¬ (d 0 3 ∧ d 1 3 ∧ d 3 2 ∧ h 2 3))
    (z112 : ¬ (d 0 3 ∧ d 2 3 ∧ d 3 0 ∧ h 1 3))
    (z113 : ¬ (d 0 3 ∧ d 2 3 ∧ d 3 2 ∧ h 1 3))
    (z114 : ¬ (d 0 3 ∧ d 3 0 ∧ h 1 3 ∧ h 2 3))
    (z115 : ¬ (d 0 3 ∧ d 3 2 ∧ h 1 3 ∧ h 2 3))
    (z116 : ¬ (d 1 3 ∧ d 2 3 ∧ d 3 0 ∧ h 0 3))
    (z117 : ¬ (d 1 3 ∧ d 2 3 ∧ d 3 2 ∧ h 0 3))
    (z118 : ¬ (d 1 3 ∧ d 3 0 ∧ h 0 3 ∧ h 2 3))
    (z119 : ¬ (d 1 3 ∧ d 3 2 ∧ h 0 3 ∧ h 2 3))
    (z120 : ¬ (d 2 3 ∧ d 3 0 ∧ h 0 3 ∧ h 1 3))
    (z121 : ¬ (d 2 3 ∧ d 3 2 ∧ h 0 3 ∧ h 1 3))
    (z122 : ¬ (d 3 0 ∧ h 0 3 ∧ h 1 3 ∧ h 2 3))
    (z123 : ¬ (d 3 2 ∧ h 0 3 ∧ h 1 3 ∧ h 2 3))
    : ((ok0 d h ∧ (ok1 d h ∨ ok2 d h ∨ (ok3 d h ∧ ok4 d h))) ∨ (ok5 d h ∧ ((ok6 d h ∧ ok7 d h) ∨ (ok8 d h ∧ ok9 d h)))) := by
  unfold ok0 ok1 ok2 ok3 ok4 ok5 ok6 ok7 ok8 ok9
  have nodTY : ¬ d 0 1 := fun dTY => z0 dTY
  by_cases dYT : d 1 0
  · have nodTA : ¬ d 0 2 := fun dTA => z1 ⟨dTA,dYT⟩
    have nodYA : ¬ d 1 2 := fun dYA => z6 ⟨dYT,dYA⟩
    have nodAY : ¬ d 2 1 := fun dAY => z7 ⟨dYT,dAY⟩
    have nohYA : ¬ h 1 2 := fun hYA => z8 ⟨dYT,hYA⟩
    by_cases hTA : h 0 2
    · have nodTB : ¬ d 0 3 := fun dTB => z29 ⟨dTB,dYT,hTA⟩
      have nodYB : ¬ d 1 3 := fun dYB => z48 ⟨dYT,dYB,hTA⟩
      have nodBT : ¬ d 3 0 := fun dBT => z56 ⟨dYT,dBT,hTA⟩
      have nodBY : ¬ d 3 1 := fun dBY => z57 ⟨dYT,dBY,hTA⟩
      have nodBA : ¬ d 3 2 := fun dBA => z58 ⟨dYT,dBA,hTA⟩
      have nohTB : ¬ h 0 3 := fun hTB => z59 ⟨dYT,hTA,hTB⟩
      have nohYB : ¬ h 1 3 := fun hYB => z60 ⟨dYT,hTA,hYB⟩
      have nohAB : ¬ h 2 3 := fun hAB => z61 ⟨dYT,hTA,hAB⟩
      exact (Or.inl ⟨(Or.inl ⟨nodTY,nodAY,nodBY⟩), (Or.inr (Or.inr ⟨(Or.inl ⟨nodTY,nodAY,nodBY,nodTA,nodYA,nodBA,nohYA⟩), (Or.inr (Or.inr (Or.inl ⟨nodBT,nodBY,nodBA,nodTB,nodYB,nohTB,nohYB,nohAB⟩)))⟩))⟩)
    · by_cases dAT : d 2 0
      · have nodTB : ¬ d 0 3 := fun dTB => z27 ⟨dTB,dYT,dAT⟩
        have nodYB : ¬ d 1 3 := fun dYB => z46 ⟨dYT,dYB,dAT⟩
        have nodBT : ¬ d 3 0 := fun dBT => z50 ⟨dYT,dAT,dBT⟩
        have nodBY : ¬ d 3 1 := fun dBY => z51 ⟨dYT,dAT,dBY⟩
        have nohTB : ¬ h 0 3 := fun hTB => z52 ⟨dYT,dAT,hTB⟩
        have nohYB : ¬ h 1 3 := fun hYB => z53 ⟨dYT,dAT,hYB⟩
        exact (Or.inl ⟨(Or.inl ⟨nodTY,nodAY,nodBY⟩), (Or.inr (Or.inr ⟨(Or.inr (Or.inr (Or.inl ⟨nodTY,nodAY,nodBY,nodTA,nodTB,nodYA,nodYB,nohYA,nohYB⟩))), (Or.inr (Or.inr (Or.inr (Or.inl ⟨nodBT,nodBY,nodTA,nodTB,nodYA,nodYB,hTA,nohTB,nohYA,nohYB⟩))))⟩))⟩)
      · by_cases dAB : d 2 3
        · have nodTB : ¬ d 0 3 := fun dTB => z28 ⟨dTB,dYT,dAB⟩
          have nodYB : ¬ d 1 3 := fun dYB => z47 ⟨dYT,dYB,dAB⟩
          have nohTB : ¬ h 0 3 := fun hTB => z54 ⟨dYT,dAB,hTB⟩
          have nohYB : ¬ h 1 3 := fun hYB => z55 ⟨dYT,dAB,hYB⟩
          exact (Or.inl ⟨(Or.inr (Or.inr (Or.inr ⟨nodTY,nodTA,nodTB⟩))), (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨dAT,nodAY,nodTA,nodTB,nodYA,nodYB,hTA,nohTB,nohYA,nohYB⟩)))))⟩)
        · by_cases hAB : h 2 3
          · have nodTB : ¬ d 0 3 := fun dTB => z30 ⟨dTB,dYT,hAB⟩
            have nodYB : ¬ d 1 3 := fun dYB => z49 ⟨dYT,dYB,hAB⟩
            have nohTB : ¬ h 0 3 := fun hTB => z62 ⟨dYT,hTB,hAB⟩
            have nohYB : ¬ h 1 3 := fun hYB => z63 ⟨dYT,hYB,hAB⟩
            exact (Or.inl ⟨(Or.inr (Or.inl ⟨nodTY,nodTB,nodAY,dAB⟩)), (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨dAT,nodAY,nodTA,nodTB,nodYA,nodYB,hTA,nohTB,nohYA,nohYB⟩)))))⟩)
          · by_cases dTB : d 0 3
            · have nodBY : ¬ d 3 1 := fun dBY => z5 ⟨dTB,dBY⟩
              exact (Or.inl ⟨(Or.inl ⟨nodTY,nodAY,nodBY⟩), (Or.inl (Or.inr (Or.inr (Or.inl ⟨dAT,nodAY,dAB,nodTA,nodYA,hTA,nohYA,hAB⟩))))⟩)
            · exact (Or.inl ⟨(Or.inr (Or.inl ⟨nodTY,dTB,nodAY,dAB⟩)), (Or.inl (Or.inr (Or.inr (Or.inl ⟨dAT,nodAY,dAB,nodTA,nodYA,hTA,nohYA,hAB⟩))))⟩)
  · by_cases hTA : h 0 2
    · have nodYA : ¬ d 1 2 := fun dYA => z11 ⟨dYA,hTA⟩
      have nodAY : ¬ d 2 1 := fun dAY => z14 ⟨dAY,hTA⟩
      have nohYA : ¬ h 1 2 := fun hYA => z15 ⟨hTA,hYA⟩
      by_cases hTY : h 0 1
      · have nodTA : ¬ d 0 2 := fun dTA => z3 ⟨dTA,hTY⟩
        have nodTB : ¬ d 0 3 := fun dTB => z43 ⟨dTB,hTY,hTA⟩
        have nodYB : ¬ d 1 3 := fun dYB => z76 ⟨dYB,hTY,hTA⟩
        have nodBT : ¬ d 3 0 := fun dBT => z96 ⟨dBT,hTY,hTA⟩
        have nodBA : ¬ d 3 2 := fun dBA => z102 ⟨dBA,hTY,hTA⟩
        have nohTB : ¬ h 0 3 := fun hTB => z104 ⟨hTY,hTA,hTB⟩
        have nohAB : ¬ h 2 3 := fun hAB => z105 ⟨hTY,hTA,hAB⟩
        by_cases dAB : d 2 3
        · have nodBY : ¬ d 3 1 := fun dBY => z91 ⟨dAB,dBY,hTA⟩
          exact (Or.inl ⟨(Or.inl ⟨nodTY,nodAY,nodBY⟩), (Or.inr (Or.inr ⟨(Or.inl ⟨nodTY,nodAY,nodBY,nodTA,nodYA,nodBA,nohYA⟩), (Or.inl ⟨dYT,nodYA,nodBT,nodBA,nodTB,nodYB,nohTB,nohAB⟩)⟩))⟩)
        · exact (Or.inl ⟨(Or.inr (Or.inl ⟨nodTY,nodTB,nodAY,dAB⟩)), (Or.inr (Or.inr ⟨(Or.inr (Or.inl ⟨nodTY,nodTB,nodAY,dAB,nodTA,nodYA,nodBA,nohYA,nohAB⟩)), (Or.inl ⟨dYT,nodYA,nodBT,nodBA,nodTB,nodYB,nohTB,nohAB⟩)⟩))⟩)
      · by_cases dBY : d 3 1
        · have nodTB : ¬ d 0 3 := fun dTB => z5 ⟨dTB,dBY⟩
          have nodAB : ¬ d 2 3 := fun dAB => z91 ⟨dAB,dBY,hTA⟩
          have nodBT : ¬ d 3 0 := fun dBT => z95 ⟨dBT,dBY,hTA⟩
          have nodBA : ¬ d 3 2 := fun dBA => z98 ⟨dBY,dBA,hTA⟩
          have nohTB : ¬ h 0 3 := fun hTB => z99 ⟨dBY,hTA,hTB⟩
          have nohAB : ¬ h 2 3 := fun hAB => z100 ⟨dBY,hTA,hAB⟩
          exact (Or.inl ⟨(Or.inr (Or.inl ⟨nodTY,nodTB,nodAY,nodAB⟩)), (Or.inr (Or.inl (Or.inr (Or.inl ⟨nodTY,nodTB,nodAY,nodAB,dYT,nodYA,nodBT,nodBA,hTY,nohYA,nohTB,nohAB⟩))))⟩)
        · by_cases dYB : d 1 3
          · have nodBT : ¬ d 3 0 := fun dBT => z74 ⟨dYB,dBT,hTA⟩
            have nodBA : ¬ d 3 2 := fun dBA => z75 ⟨dYB,dBA,hTA⟩
            exact (Or.inl ⟨(Or.inl ⟨nodTY,nodAY,dBY⟩), (Or.inr (Or.inl (Or.inl ⟨nodTY,nodAY,dBY,dYT,nodYA,nodBT,nodBA,hTY,nohYA⟩)))⟩)
          · by_cases hYB : h 1 3
            · have nodBT : ¬ d 3 0 := fun dBT => z97 ⟨dBT,hTA,hYB⟩
              have nodBA : ¬ d 3 2 := fun dBA => z103 ⟨dBA,hTA,hYB⟩
              exact (Or.inl ⟨(Or.inl ⟨nodTY,nodAY,dBY⟩), (Or.inr (Or.inl (Or.inl ⟨nodTY,nodAY,dBY,dYT,nodYA,nodBT,nodBA,hTY,nohYA⟩)))⟩)
            · exact (Or.inl ⟨(Or.inl ⟨nodTY,nodAY,dBY⟩), (Or.inr (Or.inl (Or.inr (Or.inr ⟨nodTY,nodAY,dBY,dYT,nodYA,dYB,hTY,nohYA,hYB⟩))))⟩)
    · by_cases dAT : d 2 0
      · have nodYA : ¬ d 1 2 := fun dYA => z9 ⟨dYA,dAT⟩
        have nodAY : ¬ d 2 1 := fun dAY => z12 ⟨dAT,dAY⟩
        have nohYA : ¬ h 1 2 := fun hYA => z13 ⟨dAT,hYA⟩
        by_cases dBY : d 3 1
        · have nodTB : ¬ d 0 3 := fun dTB => z5 ⟨dTB,dBY⟩
          have nodAB : ¬ d 2 3 := fun dAB => z80 ⟨dAT,dAB,dBY⟩
          have nodBT : ¬ d 3 0 := fun dBT => z81 ⟨dAT,dBT,dBY⟩
          have nodBA : ¬ d 3 2 := fun dBA => z84 ⟨dAT,dBY,dBA⟩
          have nohTB : ¬ h 0 3 := fun hTB => z85 ⟨dAT,dBY,hTB⟩
          have nohAB : ¬ h 2 3 := fun hAB => z86 ⟨dAT,dBY,hAB⟩
          by_cases hTY : h 0 1
          · have nodTA : ¬ d 0 2 := fun dTA => z3 ⟨dTA,hTY⟩
            have nodYB : ¬ d 1 3 := fun dYB => z70 ⟨dYB,dAT,hTY⟩
            exact (Or.inl ⟨(Or.inr (Or.inl ⟨nodTY,nodTB,nodAY,nodAB⟩)), (Or.inr (Or.inr ⟨(Or.inr (Or.inl ⟨nodTY,nodTB,nodAY,nodAB,nodTA,nodYA,nodBA,nohYA,nohAB⟩)), (Or.inl ⟨dYT,nodYA,nodBT,nodBA,nodTB,nodYB,nohTB,nohAB⟩)⟩))⟩)
          · exact (Or.inl ⟨(Or.inr (Or.inl ⟨nodTY,nodTB,nodAY,nodAB⟩)), (Or.inr (Or.inl (Or.inr (Or.inl ⟨nodTY,nodTB,nodAY,nodAB,dYT,nodYA,nodBT,nodBA,hTY,nohYA,nohTB,nohAB⟩))))⟩)
        · by_cases hTY : h 0 1
          · have nodTA : ¬ d 0 2 := fun dTA => z3 ⟨dTA,hTY⟩
            have nodTB : ¬ d 0 3 := fun dTB => z37 ⟨dTB,dAT,hTY⟩
            have nodYB : ¬ d 1 3 := fun dYB => z70 ⟨dYB,dAT,hTY⟩
            have nodBT : ¬ d 3 0 := fun dBT => z82 ⟨dAT,dBT,hTY⟩
            have nohTB : ¬ h 0 3 := fun hTB => z88 ⟨dAT,hTY,hTB⟩
            by_cases dBA : d 3 2
            · have nohYB : ¬ h 1 3 := fun hYB => z87 ⟨dAT,dBA,hYB⟩
              exact (Or.inl ⟨(Or.inl ⟨nodTY,nodAY,dBY⟩), (Or.inr (Or.inr ⟨(Or.inr (Or.inr (Or.inl ⟨nodTY,nodAY,dBY,nodTA,nodTB,nodYA,nodYB,nohYA,nohYB⟩))), (Or.inr (Or.inl ⟨dYT,nodBT,nodTA,nodTB,nodYA,nodYB,hTA,nohTB⟩))⟩))⟩)
            · exact (Or.inl ⟨(Or.inl ⟨nodTY,nodAY,dBY⟩), (Or.inr (Or.inr ⟨(Or.inl ⟨nodTY,nodAY,dBY,nodTA,nodYA,dBA,nohYA⟩), (Or.inr (Or.inl ⟨dYT,nodBT,nodTA,nodTB,nodYA,nodYB,hTA,nohTB⟩))⟩))⟩)
          · by_cases dYB : d 1 3
            · have nodBT : ¬ d 3 0 := fun dBT => z68 ⟨dYB,dAT,dBT⟩
              have nodBA : ¬ d 3 2 := fun dBA => z69 ⟨dYB,dAT,dBA⟩
              exact (Or.inl ⟨(Or.inl ⟨nodTY,nodAY,dBY⟩), (Or.inr (Or.inl (Or.inl ⟨nodTY,nodAY,dBY,dYT,nodYA,nodBT,nodBA,hTY,nohYA⟩)))⟩)
            · by_cases hYB : h 1 3
              · have nodBT : ¬ d 3 0 := fun dBT => z83 ⟨dAT,dBT,hYB⟩
                have nodBA : ¬ d 3 2 := fun dBA => z87 ⟨dAT,dBA,hYB⟩
                exact (Or.inl ⟨(Or.inl ⟨nodTY,nodAY,dBY⟩), (Or.inr (Or.inl (Or.inl ⟨nodTY,nodAY,dBY,dYT,nodYA,nodBT,nodBA,hTY,nohYA⟩)))⟩)
              · exact (Or.inl ⟨(Or.inl ⟨nodTY,nodAY,dBY⟩), (Or.inr (Or.inl (Or.inr (Or.inr ⟨nodTY,nodAY,dBY,dYT,nodYA,dYB,hTY,nohYA,hYB⟩))))⟩)
      · by_cases dTA : d 0 2
        · have nodYA : ¬ d 1 2 := fun dYA => z2 ⟨dTA,dYA⟩
          have nohTY : ¬ h 0 1 := fun hTY => z3 ⟨dTA,hTY⟩
          have nohYA : ¬ h 1 2 := fun hYA => z4 ⟨dTA,hYA⟩
          by_cases dBY : d 3 1
          · have nodTB : ¬ d 0 3 := fun dTB => z5 ⟨dTB,dBY⟩
            have nodAB : ¬ d 2 3 := fun dAB => z20 ⟨dTA,dAB,dBY⟩
            have nodBT : ¬ d 3 0 := fun dBT => z21 ⟨dTA,dBT,dBY⟩
            have nodBA : ¬ d 3 2 := fun dBA => z23 ⟨dTA,dBY,dBA⟩
            have nohTB : ¬ h 0 3 := fun hTB => z24 ⟨dTA,dBY,hTB⟩
            have nohAB : ¬ h 2 3 := fun hAB => z25 ⟨dTA,dBY,hAB⟩
            by_cases dYB : d 1 3
            · have nodAY : ¬ d 2 1 := fun dAY => z16 ⟨dTA,dYB,dAY⟩
              exact (Or.inl ⟨(Or.inr (Or.inl ⟨nodTY,nodTB,nodAY,nodAB⟩)), (Or.inr (Or.inl (Or.inr (Or.inl ⟨nodTY,nodTB,nodAY,nodAB,dYT,nodYA,nodBT,nodBA,nohTY,nohYA,nohTB,nohAB⟩))))⟩)
            · exact (Or.inr ⟨(Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨nodTY,nodTB,dYT,nodYA,nodBT,nodBA,nohTY,nohYA,nohTB,nohAB⟩))))), (Or.inl ⟨(Or.inl ⟨nodTB,dYB,nodAB⟩), (Or.inl ⟨nodYA,dYB,dYT,dAT,hTA,nohTB⟩)⟩)⟩)
          · by_cases dYB : d 1 3
            · have nodAY : ¬ d 2 1 := fun dAY => z16 ⟨dTA,dYB,dAY⟩
              have nodBT : ¬ d 3 0 := fun dBT => z17 ⟨dTA,dYB,dBT⟩
              have nodBA : ¬ d 3 2 := fun dBA => z18 ⟨dTA,dYB,dBA⟩
              exact (Or.inl ⟨(Or.inl ⟨nodTY,nodAY,dBY⟩), (Or.inr (Or.inl (Or.inl ⟨nodTY,nodAY,dBY,dYT,nodYA,nodBT,nodBA,nohTY,nohYA⟩)))⟩)
            · by_cases hYB : h 1 3
              · have nodBT : ¬ d 3 0 := fun dBT => z22 ⟨dTA,dBT,hYB⟩
                have nodBA : ¬ d 3 2 := fun dBA => z26 ⟨dTA,dBA,hYB⟩
                by_cases dAY : d 2 1
                · have nodAB : ¬ d 2 3 := fun dAB => z19 ⟨dTA,dAY,dAB⟩
                  by_cases hAB : h 2 3
                  · have nodTB : ¬ d 0 3 := fun dTB => z40 ⟨dTB,dAY,hAB⟩
                    have nohTB : ¬ h 0 3 := fun hTB => z90 ⟨dAY,hTB,hAB⟩
                    exact (Or.inr ⟨(Or.inr (Or.inr (Or.inr (Or.inl ⟨nodTY,dBY,dYT,nodYA,nodBT,nodBA,nohTY,nohYA⟩)))), (Or.inl ⟨(Or.inl ⟨nodTB,dYB,nodAB⟩), (Or.inl ⟨nodYA,dYB,dYT,dAT,hTA,nohTB⟩)⟩)⟩)
                  · exact (Or.inr ⟨(Or.inr (Or.inr (Or.inr (Or.inl ⟨nodTY,dBY,dYT,nodYA,nodBT,nodBA,nohTY,nohYA⟩)))), (Or.inr ⟨(Or.inr (Or.inr (Or.inr (Or.inl ⟨nodYA,nodBA,dYT,dYB,dAT,nodAB,hTA,hAB⟩)))), (Or.inl ⟨nodYA,nodBA,dYT,dAT,nodBT,hTA⟩)⟩)⟩)
                · exact (Or.inl ⟨(Or.inl ⟨nodTY,dAY,dBY⟩), (Or.inr (Or.inl (Or.inl ⟨nodTY,dAY,dBY,dYT,nodYA,nodBT,nodBA,nohTY,nohYA⟩)))⟩)
              · by_cases dAY : d 2 1
                · have nodAB : ¬ d 2 3 := fun dAB => z19 ⟨dTA,dAY,dAB⟩
                  by_cases dTB : d 0 3
                  · have nodBA : ¬ d 3 2 := fun dBA => z39 ⟨dTB,dAY,dBA⟩
                    have nohAB : ¬ h 2 3 := fun hAB => z40 ⟨dTB,dAY,hAB⟩
                    exact (Or.inr ⟨(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨nodTY,dBY,dYT,nodYA,dYB,nohTY,nohYA,hYB⟩))))), (Or.inr ⟨(Or.inr (Or.inr (Or.inr (Or.inl ⟨nodYA,nodBA,dYT,dYB,dAT,nodAB,hTA,nohAB⟩)))), (Or.inr (Or.inr (Or.inl ⟨nodYA,nodBA,dYT,dYB,dAT,nodAB,hTA,nohAB⟩)))⟩)⟩)
                  · by_cases hTB : h 0 3
                    · have nohAB : ¬ h 2 3 := fun hAB => z90 ⟨dAY,hTB,hAB⟩
                      exact (Or.inr ⟨(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨nodTY,dBY,dYT,nodYA,dYB,nohTY,nohYA,hYB⟩))))), (Or.inl ⟨(Or.inl ⟨dTB,dYB,nodAB⟩), (Or.inr (Or.inl ⟨nodYA,dYT,dYB,dAT,nodAB,hTA,nohAB⟩))⟩)⟩)
                    · exact (Or.inr ⟨(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨nodTY,dBY,dYT,nodYA,dYB,nohTY,nohYA,hYB⟩))))), (Or.inl ⟨(Or.inl ⟨dTB,dYB,nodAB⟩), (Or.inl ⟨nodYA,dYB,dYT,dAT,hTA,hTB⟩)⟩)⟩)
                · exact (Or.inl ⟨(Or.inl ⟨nodTY,dAY,dBY⟩), (Or.inr (Or.inl (Or.inr (Or.inr ⟨nodTY,dAY,dBY,dYT,nodYA,dYB,nohTY,nohYA,hYB⟩))))⟩)
        · by_cases dTB : d 0 3
          · have nodBY : ¬ d 3 1 := fun dBY => z5 ⟨dTB,dBY⟩
            by_cases dAB : d 2 3
            · have nodYA : ¬ d 1 2 := fun dYA => z32 ⟨dTB,dYA,dAB⟩
              have nodAY : ¬ d 2 1 := fun dAY => z38 ⟨dTB,dAY,dAB⟩
              have nohTY : ¬ h 0 1 := fun hTY => z41 ⟨dTB,dAB,hTY⟩
              have nohYA : ¬ h 1 2 := fun hYA => z42 ⟨dTB,dAB,hYA⟩
              by_cases dYB : d 1 3
              · have nodBT : ¬ d 3 0 := fun dBT => z108 ⟨dTB,dYB,dAB,dBT⟩
                have nodBA : ¬ d 3 2 := fun dBA => z109 ⟨dTB,dYB,dAB,dBA⟩
                exact (Or.inl ⟨(Or.inl ⟨nodTY,nodAY,nodBY⟩), (Or.inr (Or.inl (Or.inl ⟨nodTY,nodAY,nodBY,dYT,nodYA,nodBT,nodBA,nohTY,nohYA⟩)))⟩)
              · by_cases hYB : h 1 3
                · have nodBT : ¬ d 3 0 := fun dBT => z112 ⟨dTB,dAB,dBT,hYB⟩
                  have nodBA : ¬ d 3 2 := fun dBA => z113 ⟨dTB,dAB,dBA,hYB⟩
                  exact (Or.inl ⟨(Or.inl ⟨nodTY,nodAY,nodBY⟩), (Or.inr (Or.inl (Or.inl ⟨nodTY,nodAY,nodBY,dYT,nodYA,nodBT,nodBA,nohTY,nohYA⟩)))⟩)
                · exact (Or.inl ⟨(Or.inl ⟨nodTY,nodAY,nodBY⟩), (Or.inr (Or.inl (Or.inr (Or.inr ⟨nodTY,nodAY,nodBY,dYT,nodYA,dYB,nohTY,nohYA,hYB⟩))))⟩)
            · by_cases hAB : h 2 3
              · have nodYA : ¬ d 1 2 := fun dYA => z34 ⟨dTB,dYA,hAB⟩
                have nodAY : ¬ d 2 1 := fun dAY => z40 ⟨dTB,dAY,hAB⟩
                have nohTY : ¬ h 0 1 := fun hTY => z44 ⟨dTB,hTY,hAB⟩
                have nohYA : ¬ h 1 2 := fun hYA => z45 ⟨dTB,hYA,hAB⟩
                by_cases dYB : d 1 3
                · have nodBT : ¬ d 3 0 := fun dBT => z110 ⟨dTB,dYB,dBT,hAB⟩
                  have nodBA : ¬ d 3 2 := fun dBA => z111 ⟨dTB,dYB,dBA,hAB⟩
                  exact (Or.inl ⟨(Or.inl ⟨nodTY,nodAY,nodBY⟩), (Or.inr (Or.inl (Or.inl ⟨nodTY,nodAY,nodBY,dYT,nodYA,nodBT,nodBA,nohTY,nohYA⟩)))⟩)
                · by_cases hYB : h 1 3
                  · have nodBT : ¬ d 3 0 := fun dBT => z114 ⟨dTB,dBT,hYB,hAB⟩
                    have nodBA : ¬ d 3 2 := fun dBA => z115 ⟨dTB,dBA,hYB,hAB⟩
                    exact (Or.inl ⟨(Or.inl ⟨nodTY,nodAY,nodBY⟩), (Or.inr (Or.inl (Or.inl ⟨nodTY,nodAY,nodBY,dYT,nodYA,nodBT,nodBA,nohTY,nohYA⟩)))⟩)
                  · exact (Or.inl ⟨(Or.inl ⟨nodTY,nodAY,nodBY⟩), (Or.inr (Or.inl (Or.inr (Or.inr ⟨nodTY,nodAY,nodBY,dYT,nodYA,dYB,nohTY,nohYA,hYB⟩))))⟩)
              · by_cases dYB : d 1 3
                · have nodYA : ¬ d 1 2 := fun dYA => z31 ⟨dTB,dYA,dYB⟩
                  have nodAY : ¬ d 2 1 := fun dAY => z35 ⟨dTB,dYB,dAY⟩
                  have nohYA : ¬ h 1 2 := fun hYA => z36 ⟨dTB,dYB,hYA⟩
                  exact (Or.inl ⟨(Or.inl ⟨nodTY,nodAY,nodBY⟩), (Or.inl (Or.inr (Or.inr (Or.inl ⟨dAT,nodAY,dAB,dTA,nodYA,hTA,nohYA,hAB⟩))))⟩)
                · by_cases dYA : d 1 2
                  · have nohTY : ¬ h 0 1 := fun hTY => z10 ⟨dYA,hTY⟩
                    have nohYB : ¬ h 1 3 := fun hYB => z33 ⟨dTB,dYA,hYB⟩
                    by_cases dAY : d 2 1
                    · have nodBA : ¬ d 3 2 := fun dBA => z39 ⟨dTB,dAY,dBA⟩
                      exact (Or.inl ⟨(Or.inr (Or.inr (Or.inl ⟨nodTY,dTA,nodBY,nodBA⟩))), (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨dYT,dYB,dAT,dAB,nodTY,dTA,nohTY,hTA,nohYB,hAB⟩))))))⟩)
                    · exact (Or.inl ⟨(Or.inl ⟨nodTY,dAY,nodBY⟩), (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨dYT,dYB,dAT,dAB,nodTY,dTA,nohTY,hTA,nohYB,hAB⟩))))))⟩)
                  · by_cases dAY : d 2 1
                    · have nodBA : ¬ d 3 2 := fun dBA => z39 ⟨dTB,dAY,dBA⟩
                      exact (Or.inl ⟨(Or.inr (Or.inr (Or.inl ⟨nodTY,dTA,nodBY,nodBA⟩))), (Or.inl (Or.inl ⟨dYT,dYB,dAT,dAB,dTA,dYA,hTA,hAB⟩))⟩)
                    · exact (Or.inl ⟨(Or.inl ⟨nodTY,dAY,nodBY⟩), (Or.inl (Or.inl ⟨dYT,dYB,dAT,dAB,dTA,dYA,hTA,hAB⟩))⟩)
          · by_cases hTB : h 0 3
            · by_cases dAB : d 2 3
              · have nodYA : ¬ d 1 2 := fun dYA => z65 ⟨dYA,dAB,hTB⟩
                have nodAY : ¬ d 2 1 := fun dAY => z89 ⟨dAY,dAB,hTB⟩
                have nodBY : ¬ d 3 1 := fun dBY => z92 ⟨dAB,dBY,hTB⟩
                have nohTY : ¬ h 0 1 := fun hTY => z93 ⟨dAB,hTY,hTB⟩
                have nohYA : ¬ h 1 2 := fun hYA => z94 ⟨dAB,hTB,hYA⟩
                by_cases dYB : d 1 3
                · have nodBT : ¬ d 3 0 := fun dBT => z116 ⟨dYB,dAB,dBT,hTB⟩
                  have nodBA : ¬ d 3 2 := fun dBA => z117 ⟨dYB,dAB,dBA,hTB⟩
                  exact (Or.inl ⟨(Or.inl ⟨nodTY,nodAY,nodBY⟩), (Or.inr (Or.inl (Or.inl ⟨nodTY,nodAY,nodBY,dYT,nodYA,nodBT,nodBA,nohTY,nohYA⟩)))⟩)
                · by_cases hYB : h 1 3
                  · have nodBT : ¬ d 3 0 := fun dBT => z120 ⟨dAB,dBT,hTB,hYB⟩
                    have nodBA : ¬ d 3 2 := fun dBA => z121 ⟨dAB,dBA,hTB,hYB⟩
                    exact (Or.inl ⟨(Or.inl ⟨nodTY,nodAY,nodBY⟩), (Or.inr (Or.inl (Or.inl ⟨nodTY,nodAY,nodBY,dYT,nodYA,nodBT,nodBA,nohTY,nohYA⟩)))⟩)
                  · exact (Or.inl ⟨(Or.inl ⟨nodTY,nodAY,nodBY⟩), (Or.inr (Or.inl (Or.inr (Or.inr ⟨nodTY,nodAY,nodBY,dYT,nodYA,dYB,nohTY,nohYA,hYB⟩))))⟩)
              · by_cases hAB : h 2 3
                · have nodYA : ¬ d 1 2 := fun dYA => z67 ⟨dYA,hTB,hAB⟩
                  have nodAY : ¬ d 2 1 := fun dAY => z90 ⟨dAY,hTB,hAB⟩
                  have nodBY : ¬ d 3 1 := fun dBY => z101 ⟨dBY,hTB,hAB⟩
                  have nohTY : ¬ h 0 1 := fun hTY => z106 ⟨hTY,hTB,hAB⟩
                  have nohYA : ¬ h 1 2 := fun hYA => z107 ⟨hTB,hYA,hAB⟩
                  by_cases dYB : d 1 3
                  · have nodBT : ¬ d 3 0 := fun dBT => z118 ⟨dYB,dBT,hTB,hAB⟩
                    have nodBA : ¬ d 3 2 := fun dBA => z119 ⟨dYB,dBA,hTB,hAB⟩
                    exact (Or.inl ⟨(Or.inl ⟨nodTY,nodAY,nodBY⟩), (Or.inr (Or.inl (Or.inl ⟨nodTY,nodAY,nodBY,dYT,nodYA,nodBT,nodBA,nohTY,nohYA⟩)))⟩)
                  · by_cases hYB : h 1 3
                    · have nodBT : ¬ d 3 0 := fun dBT => z122 ⟨dBT,hTB,hYB,hAB⟩
                      have nodBA : ¬ d 3 2 := fun dBA => z123 ⟨dBA,hTB,hYB,hAB⟩
                      exact (Or.inl ⟨(Or.inl ⟨nodTY,nodAY,nodBY⟩), (Or.inr (Or.inl (Or.inl ⟨nodTY,nodAY,nodBY,dYT,nodYA,nodBT,nodBA,nohTY,nohYA⟩)))⟩)
                    · exact (Or.inl ⟨(Or.inl ⟨nodTY,nodAY,nodBY⟩), (Or.inr (Or.inl (Or.inr (Or.inr ⟨nodTY,nodAY,nodBY,dYT,nodYA,dYB,nohTY,nohYA,hYB⟩))))⟩)
                · by_cases dYB : d 1 3
                  · have nodYA : ¬ d 1 2 := fun dYA => z64 ⟨dYA,dYB,hTB⟩
                    have nodAY : ¬ d 2 1 := fun dAY => z72 ⟨dYB,dAY,hTB⟩
                    have nohYA : ¬ h 1 2 := fun hYA => z79 ⟨dYB,hTB,hYA⟩
                    exact (Or.inl ⟨(Or.inr (Or.inl ⟨nodTY,dTB,nodAY,dAB⟩)), (Or.inl (Or.inr (Or.inr (Or.inl ⟨dAT,nodAY,dAB,dTA,nodYA,hTA,nohYA,hAB⟩))))⟩)
                  · by_cases dYA : d 1 2
                    · have nohTY : ¬ h 0 1 := fun hTY => z10 ⟨dYA,hTY⟩
                      have nohYB : ¬ h 1 3 := fun hYB => z66 ⟨dYA,hTB,hYB⟩
                      exact (Or.inl ⟨(Or.inr (Or.inr (Or.inr ⟨nodTY,dTA,dTB⟩))), (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨dYT,dYB,dAT,dAB,nodTY,dTA,nohTY,hTA,nohYB,hAB⟩))))))⟩)
                    · exact (Or.inl ⟨(Or.inr (Or.inr (Or.inr ⟨nodTY,dTA,dTB⟩))), (Or.inl (Or.inl ⟨dYT,dYB,dAT,dAB,dTA,dYA,hTA,hAB⟩))⟩)
            · by_cases hTY : h 0 1
              · have nodYA : ¬ d 1 2 := fun dYA => z10 ⟨dYA,hTY⟩
                by_cases dYB : d 1 3
                · have nodAY : ¬ d 2 1 := fun dAY => z71 ⟨dYB,dAY,hTY⟩
                  have nodAB : ¬ d 2 3 := fun dAB => z73 ⟨dYB,dAB,hTY⟩
                  have nohYA : ¬ h 1 2 := fun hYA => z77 ⟨dYB,hTY,hYA⟩
                  have nohAB : ¬ h 2 3 := fun hAB => z78 ⟨dYB,hTY,hAB⟩
                  exact (Or.inl ⟨(Or.inr (Or.inl ⟨nodTY,dTB,nodAY,nodAB⟩)), (Or.inl (Or.inr (Or.inr (Or.inl ⟨dAT,nodAY,nodAB,dTA,nodYA,hTA,nohYA,nohAB⟩))))⟩)
                · exact (Or.inl ⟨(Or.inr (Or.inr (Or.inr ⟨nodTY,dTA,dTB⟩))), (Or.inl (Or.inr (Or.inl ⟨dYT,dAT,dTA,dTB,nodYA,dYB,hTA,hTB⟩)))⟩)
              · exact (Or.inl ⟨(Or.inr (Or.inr (Or.inr ⟨nodTY,dTA,dTB⟩))), (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨dYT,dAT,nodTY,dTA,dTB,hTY,hTA,hTB⟩))))))⟩)

theorem necessary : Formula.Necessary F C := by
  intro n G hg r inj hv
  have h := combine (D G r) (H G r)
    (rule0 hg inj hv)
    (rule1 hg inj hv)
    (rule2 hg inj hv)
    (rule3 hg inj hv)
    (rule4 hg inj hv)
    (rule5 hg inj hv)
    (rule6 hg inj hv)
    (rule7 hg inj hv)
    (rule8 hg inj hv)
    (rule9 hg inj hv)
    (rule10 hg inj hv)
    (rule11 hg inj hv)
    (rule12 hg inj hv)
    (rule13 hg inj hv)
    (rule14 hg inj hv)
    (rule15 hg inj hv)
    (rule16 hg inj hv)
    (rule17 hg inj hv)
    (rule18 hg inj hv)
    (rule19 hg inj hv)
    (rule20 hg inj hv)
    (rule21 hg inj hv)
    (rule22 hg inj hv)
    (rule23 hg inj hv)
    (rule24 hg inj hv)
    (rule25 hg inj hv)
    (rule26 hg inj hv)
    (rule27 hg inj hv)
    (rule28 hg inj hv)
    (rule29 hg inj hv)
    (rule30 hg inj hv)
    (rule31 hg inj hv)
    (rule32 hg inj hv)
    (rule33 hg inj hv)
    (rule34 hg inj hv)
    (rule35 hg inj hv)
    (rule36 hg inj hv)
    (rule37 hg inj hv)
    (rule38 hg inj hv)
    (rule39 hg inj hv)
    (rule40 hg inj hv)
    (rule41 hg inj hv)
    (rule42 hg inj hv)
    (rule43 hg inj hv)
    (rule44 hg inj hv)
    (rule45 hg inj hv)
    (rule46 hg inj hv)
    (rule47 hg inj hv)
    (rule48 hg inj hv)
    (rule49 hg inj hv)
    (rule50 hg inj hv)
    (rule51 hg inj hv)
    (rule52 hg inj hv)
    (rule53 hg inj hv)
    (rule54 hg inj hv)
    (rule55 hg inj hv)
    (rule56 hg inj hv)
    (rule57 hg inj hv)
    (rule58 hg inj hv)
    (rule59 hg inj hv)
    (rule60 hg inj hv)
    (rule61 hg inj hv)
    (rule62 hg inj hv)
    (rule63 hg inj hv)
    (rule64 hg inj hv)
    (rule65 hg inj hv)
    (rule66 hg inj hv)
    (rule67 hg inj hv)
    (rule68 hg inj hv)
    (rule69 hg inj hv)
    (rule70 hg inj hv)
    (rule71 hg inj hv)
    (rule72 hg inj hv)
    (rule73 hg inj hv)
    (rule74 hg inj hv)
    (rule75 hg inj hv)
    (rule76 hg inj hv)
    (rule77 hg inj hv)
    (rule78 hg inj hv)
    (rule79 hg inj hv)
    (rule80 hg inj hv)
    (rule81 hg inj hv)
    (rule82 hg inj hv)
    (rule83 hg inj hv)
    (rule84 hg inj hv)
    (rule85 hg inj hv)
    (rule86 hg inj hv)
    (rule87 hg inj hv)
    (rule88 hg inj hv)
    (rule89 hg inj hv)
    (rule90 hg inj hv)
    (rule91 hg inj hv)
    (rule92 hg inj hv)
    (rule93 hg inj hv)
    (rule94 hg inj hv)
    (rule95 hg inj hv)
    (rule96 hg inj hv)
    (rule97 hg inj hv)
    (rule98 hg inj hv)
    (rule99 hg inj hv)
    (rule100 hg inj hv)
    (rule101 hg inj hv)
    (rule102 hg inj hv)
    (rule103 hg inj hv)
    (rule104 hg inj hv)
    (rule105 hg inj hv)
    (rule106 hg inj hv)
    (rule107 hg inj hv)
    (fun h => noTwo hg 0 3 ⟨h.1,h.2.2.2⟩)
    (fun h => noTwo hg 2 3 ⟨h.2.2.1,h.2.2.2⟩)
    (fun h => noTwo hg 0 3 ⟨h.1,h.2.2.1⟩)
    (rule111 hg inj hv)
    (fun h => noTwo hg 0 3 ⟨h.1,h.2.2.1⟩)
    (fun h => noTwo hg 2 3 ⟨h.2.1,h.2.2.1⟩)
    (fun h => noTwo hg 0 3 ⟨h.1,h.2.1⟩)
    (rule115 hg inj hv)
    (rule116 hg inj hv)
    (fun h => noTwo hg 2 3 ⟨h.2.1,h.2.2.1⟩)
    (rule118 hg inj hv)
    (rule119 hg inj hv)
    (rule120 hg inj hv)
    (fun h => noTwo hg 2 3 ⟨h.1,h.2.1⟩)
    (rule122 hg inj hv)
    (rule123 hg inj hv)
  have trn := h.imp
    (And.imp (sound0 inj) (Or.imp (sound1 inj) (Or.imp (sound2 inj)
      (And.imp (sound3 inj) (sound4 inj)))))
    (And.imp (sound5 inj) (Or.imp (And.imp (sound6 inj) (sound7 inj))
      (And.imp (sound8 inj) (sound9 inj))))
  simpa only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, bar_empty, under_empty] using trn

end

end IdTheory.Discovered.Shape49

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape49.F IdTheory.Discovered.Shape49.C :=
  IdTheory.Discovered.Shape49.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape49.F IdTheory.Discovered.Shape49.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape49.necessary

#print axioms IdTheory.Discovered.Shape49.necessary
