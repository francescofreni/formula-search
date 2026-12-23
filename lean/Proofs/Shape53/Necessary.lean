import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape53

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b) (P(t | a, b, y) P(y | b)) / ((sum_{y} P(t | a, b, y) P(y | b)))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.div (.mul (.prob 0 {1, 2, 3}) (.prob 1 {3})) (.sum {1} (.mul (.prob 0 {1, 2, 3}) (.prob 1 {3})))))))

/-- The criterion: ((({A} ⊥ {T} | {B, Y} in G) ∧ ((({T} ⊥ {B} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G)))) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {A, B} in G))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [2] [0] [3, 1]) (.or (.and (.dsep ⟨[0], []⟩ [0] [3] []) (.dsep ⟨[], [0]⟩ [0] [1] [3])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [3] [1] [0])))) (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2, 3])))
/-
The proof has three parts.

1. Validity extends to nonnegative tables if their marginal on the four
   roles has full support. Projecting before taking the limit keeps every
   denominator positive at zero.
2. A directed path D has only hidden internal vertices. A pair H has
   a shared hidden source with such paths to both roles. The layout
   construction realizes small binary networks along these paths, even
   when different paths overlap. Each exclusion in Sound follows by
   evaluating one of these networks with rational arithmetic.
3. A coloring of relevant roles extends to the ancestral moral graph.
   The exclusions supply the required colorings, with cases according
   to the presence of D from T to Y and from T to B.
-/

noncomputable section
set_option maxHeartbeats 800000

-- Right continuity at zero, for passing from positive to nonnegative tables.
def RC (f : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ x, 0 < x → x < d → |f x - f 0| < ε

namespace RC
variable {f g : ℝ → ℝ}

theorem const (a : ℝ) : RC (fun _ => a) :=
  fun _ he => ⟨1, one_pos, fun _ _ _ => by simpa⟩

theorem ident : RC (fun x => x) :=
  fun e he => ⟨e, he, fun x hx h => by simpa [abs_of_pos hx]⟩

theorem add (hf : RC f) (hg : RC g) : RC (fun x => f x + g x) := by
  intro ε he
  obtain ⟨d, hd, h⟩ := hf (ε/2) (half_pos he)
  obtain ⟨e, he', k⟩ := hg (ε/2) (half_pos he)
  refine ⟨min d e, lt_min hd he', fun x hx hde => ?_⟩
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans_lt (by
    linarith [h x hx (lt_min_iff.mp hde).1, k x hx (lt_min_iff.mp hde).2])

theorem mul (hf : RC f) (hg : RC g) : RC (fun x => f x * g x) := by
  intro ε he
  let A := |f 0| + 1
  let B := |g 0| + 1
  have ha : 0 < A := by unfold A; linarith [abs_nonneg (f 0)]
  have hb : 0 < B := by unfold B; linarith [abs_nonneg (g 0)]
  obtain ⟨d,hd,h⟩ := hf (min 1 (ε/2 / B)) (lt_min one_pos (div_pos (half_pos he) hb))
  obtain ⟨e,he',k⟩ := hg (ε/2 / A) (div_pos (half_pos he) ha)
  refine ⟨min d e, lt_min hd he', fun x hx hde => ?_⟩
  obtain ⟨h1,h2⟩ := lt_min_iff.mp (h x hx (lt_min_iff.mp hde).1)
  have h3 := (lt_div_iff₀ ha).mp (k x hx (lt_min_iff.mp hde).2)
  rw [show f x * g x - f 0 * g 0 =
      (f x - f 0) * g 0 + (g x - g 0) * f x by ring]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, abs_mul]
  have hxA : |f x| ≤ A := by unfold A; linarith [abs_sub_abs_le_abs_sub (f x) (f 0)]
  have hgB : |g 0| ≤ B := le_add_of_nonneg_right zero_le_one
  linarith [(lt_div_iff₀ hb).mp h2, mul_le_mul_of_nonneg_left hxA (abs_nonneg (g x - g 0)),
    mul_le_mul_of_nonneg_left hgB (abs_nonneg (f x - f 0))]

theorem inv (hf : RC f) (hp : 0 < f 0) : RC (fun x => (f x)⁻¹) := by
  intro ε he
  have hh := half_pos hp
  obtain ⟨d,hd,h⟩ := hf (min (f 0/2) (ε*(f 0/2*f 0))) (lt_min hh (mul_pos he (mul_pos hh hp)))
  refine ⟨d, hd, fun x hx hxd => ?_⟩
  obtain ⟨h1,h2⟩ := lt_min_iff.mp (h x hx hxd)
  have h3 : f 0 / 2 < f x := by linarith [(abs_lt.mp h1).1]
  rw [inv_sub_inv (hh.trans h3).ne' hp.ne', abs_div, abs_sub_comm, abs_of_pos (mul_pos (hh.trans h3) hp)]
  exact (div_lt_iff₀ (mul_pos (hh.trans h3) hp)).mpr
    (h2.trans (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h3 hp) he))

theorem div (hf : RC f) (hg : RC g) (hp : 0 < g 0) : RC (fun x => f x / g x) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hp)

theorem sum {α : Type} (S : Finset α) (u : ℝ → α → ℝ)
    (h : ∀ i ∈ S, RC (fun x => u x i)) : RC (fun x => ∑ i ∈ S, u x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const _
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem prod {α : Type} (S : Finset α) (u : ℝ → α → ℝ)
    (h : ∀ i ∈ S, RC (fun x => u x i)) : RC (fun x => ∏ i ∈ S, u x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty]; exact const _
  | @insert i S hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem equal (hf : RC f) (hg : RC g) (h : ∀ x, 0 < x → x < 1 → f x = g x) :
    f 0 = g 0 := by
  by_contra hne
  have hp := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  obtain ⟨d, hd, h1⟩ := hf _ hp
  obtain ⟨e, he, h2⟩ := hg _ hp
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min (lt_min hd he) one_pos)
  obtain ⟨hde,hx1⟩ := lt_min_iff.mp hx'
  have a := h1 x hx (lt_min_iff.mp hde).1
  have b := h2 x hx (lt_min_iff.mp hde).2
  rw [h x hx hx1, abs_sub_comm] at a
  have c := abs_add_le (f 0 - g x) (g x - g 0)
  rw [sub_add_sub_cancel] at c
  linarith
end RC

abbrev R := Fin 4
abbrev Bits := R → Bool
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

-- Nonnegative conditional tables.
structure Tables (G : Graph (Fin n)) (V : Fin n → Type) [∀ i, Fintype (V i)] where
  p : ∀ i, (∀ j, V j) → V i → ℝ
  loc : ∀ i x x', (∀ j ∈ G i, x j = x' j) → p i x = p i x'
  nn : ∀ i x v, 0 ≤ p i x v
  norm : ∀ i x, ∑ v, p i x v = 1

namespace Tables
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (m : Tables G V)

def joint (x : ∀ i, V i) := ∏ i, m.p i x (x i)
def cut (t : Fin n) (x₀ x : ∀ i, V i) :=
  if x t = x₀ t then ∏ i ∈ univ \ {t}, m.p i x (x i) else 0

def mix (s : ℝ) (i : Fin n) (x : ∀ j, V j) (v : V i) :=
  (1 + -1 * s) * m.p i x v + s * (Fintype.card (V i) : ℝ)⁻¹

omit [∀ i, DecidableEq (V i)] in
theorem cont (i : Fin n) (x : ∀ j, V j) (v : V i) : RC (fun s => m.mix s i x v) :=
  ((RC.add (RC.const 1) ((RC.const (-1)).mul RC.ident)).mul (RC.const _)).add
    (RC.ident.mul (RC.const _))

def smooth (s : ℝ) (hs : 0 < s) (hs' : s < 1) [∀ i, Nonempty (V i)] : Model G V where
  cpt := m.mix s
  local_ i x x' h := by funext v; unfold mix; rw [m.loc i x x' h]
  pos i x v := by
    have hp : 0 < (Fintype.card (V i) : ℝ) := by exact_mod_cast Fintype.card_pos
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (m.nn i x v)) (mul_pos hs (inv_pos.mpr hp))
  norm i x := by
    have hp : 0 < (Fintype.card (V i) : ℝ) := by exact_mod_cast Fintype.card_pos
    simp only [mix, sum_add_distrib, ← mul_sum, m.norm, sum_const, card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ hp.ne']
    ring
end Tables

section Project
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (e : ∀ i, V (r i) ≃ Bool)

def readBits (x : ∀ i, V i) : Bits := fun i => e i (x (r i))

def push (f : (∀ i, V i) → ℝ) (b : Bits) : ℝ :=
  ∑ z ∈ univ.filter (fun z => readBits e z = b), f z

theorem push_marg (f : (∀ i, V i) → ℝ) (x : ∀ i, V i) (S : Finset R) :
    marg f (S.image r) x = marg (push e f) S (readBits e x) := by
  unfold marg push
  rw [sum_filter, sum_filter, ← sum_fiberwise _ (readBits e)]
  refine sum_congr rfl fun b _ => ?_
  by_cases h : ∀ i ∈ S, b i = readBits e x i
  · rw [ite_eq_left h]
    refine sum_congr rfl fun z hz => ite_eq_left ?_
    rw [forall_mem_image]
    intro i hi
    apply (e i).injective
    change readBits e z i = _
    rw [(mem_filter.mp hz).2, h i hi]
    rfl
  · rw [ite_eq_right h]
    refine sum_eq_zero fun z hz => ite_eq_right ?_
    rw [forall_mem_image]
    intro he
    apply h
    rw [← (mem_filter.mp hz).2]
    exact fun i hi => congrArg (e i) (he hi)

-- Rebinding a set of roles commutes with projection because each
-- assignment in the inner sum has a unique lift with the other nodes fixed.
theorem push_eval (hr : Function.Injective r) (f : (∀ i, V i) → ℝ)
    (P : Formula R) (x : ∀ i, V i) :
    (P.map r).eval f x = P.eval (push e f) (readBits e x) := by
  induction P generalizing x with
  | prob v C =>
    simp only [Formula.map, Formula.eval_prob, cond]
    rw [← image_singleton (f := r) (a := v), ← image_union, push_marg e, push_marg e]
  | mul _ _ ih jh => simp only [Formula.map, Formula.eval_mul, ih, jh]
  | div _ _ ih jh => simp only [Formula.map, Formula.eval_div, ih, jh]
  | sum S P ih =>
    simp only [Formula.map, Formula.eval_sum]
    refine sum_nbij (readBits e) ?_ ?_ ?_ (fun z _ => ih z)
    · intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz ⊢
      exact fun i hi => congrArg (e i) (hz (r i) (by simpa [hr.eq_iff]))
    · intro z hz w hw eq
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hz hw
      funext j
      by_cases h : j ∈ S.image r
      · obtain ⟨i,_,rfl⟩ := mem_image.mp h
        exact (e i).injective (congrFun eq i)
      · exact (hz j h).trans (hw j h).symm
    · intro b hb
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hb
      let get (j) (h : j ∈ S.image r) (i : R) (he : r i = j) : V j :=
        he ▸ ((e i).symm (b i))
      let z : ∀ j, V j := fun j => if h : j ∈ S.image r then
          get j h (mem_image.mp h).choose (mem_image.mp h).choose_spec.2 else x j
      refine ⟨z, ?_, ?_⟩
      · simp only [mem_coe, mem_filter, mem_univ, true_and]
        exact fun j hj => dite_eq_right hj
      funext i
      change e i (z (r i)) = b i
      by_cases hi : i ∈ S
      · have h := mem_image_of_mem r hi
        unfold z
        rw [dite_eq_left h]
        have he : ∀ (j : R) (hh : r j = r i), e i (get (r i) h j hh) = b i := by
          intro j hh
          obtain rfl := hr hh
          exact (e j).apply_symm_apply _
        exact he _ _
      · have h : r i ∉ S.image r := by simpa [hr.eq_iff]
        rw [show z (r i) = x (r i) from dite_eq_right h]
        exact (hb i hi).symm
end Project

theorem rc_eval (P : Formula R) (f : ℝ → Bits → ℝ)
    (hf : ∀ b, RC (fun s => f s b)) (hp : ∀ b, 0 < f 0 b) (b : Bits) :
    RC (fun s => P.eval (f s) b) ∧ 0 < P.eval (f 0) b := by
  induction P generalizing b with
  | prob v C =>
    have hm (S : Finset R) : RC (fun s => marg (f s) S b) := by
      unfold marg; exact RC.sum _ f (fun i _ => hf i)
    have h (S : Finset R) := marg_pos (fun z => (hp z).le) S (hp b)
    simp only [Formula.eval_prob, cond]
    exact ⟨(hm _).div (hm _) (h _), div_pos (h _) (h _)⟩
  | mul _ _ ih jh => simp only [Formula.eval_mul]; exact ⟨(ih b).1.mul (jh b).1, mul_pos (ih b).2 (jh b).2⟩
  | div _ _ ih jh => simp only [Formula.eval_div]; exact ⟨(ih b).1.div (jh b).1 (jh b).2, div_pos (ih b).2 (jh b).2⟩
  | sum S Q ih =>
    simp only [Formula.eval_sum]
    exact ⟨RC.sum _ (fun s z => Q.eval (f s) z) (fun z _ => (ih z).1),
      sum_pos (fun z _ => (ih z).2) ⟨b, by simp⟩⟩

end

noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}
theorem extend_valid {P : Formula R} {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (m : Tables G V)
    (e : ∀ i, V (r i) ≃ Bool) (hr : Function.Injective r)
    (hv : Formula.Valid G V (P.map r) (r 0) (r 1)) (x : ∀ i, V i)
    (hp : ∀ b, 0 < push e m.joint b) :
    P.eval (push e m.joint) (readBits e x) =
      marg (push e (m.cut (r 0) x)) {1} (readBits e x) := by
  let _ : ∀ i, Nonempty (V i) := fun i => ⟨x i⟩
  let f := fun s z => ∏ i, m.mix s i z (z i)
  let g := fun (s : ℝ) (z : ∀ i, V i) =>
    if z (r 0) = x (r 0) then ∏ i ∈ univ \ {r 0}, m.mix s i z (z i) else 0
  have hf : f 0 = m.joint := by funext z; simp [f, Tables.joint, Tables.mix]
  have hg : g 0 = m.cut (r 0) x := by funext z; simp [g, Tables.cut, Tables.mix]
  have hcont : ∀ b, RC (fun s => push e (f s) b) := by
    intro b
    unfold push
    refine RC.sum _ f fun z _ => ?_
    exact RC.prod univ (fun s i => m.mix s i z (z i)) (fun i _ => m.cont i z (z i))
  have hpos : ∀ b, 0 < push e (f 0) b := by rw [hf]; exact hp
  have hh := (rc_eval P (fun s => push e (f s)) hcont hpos (readBits e x)).1
  have hh' : RC (fun s => marg (g s) {r 1} x) := by
    unfold marg
    refine RC.sum _ g fun z _ => ?_
    unfold g
    by_cases h : z (r 0) = x (r 0)
    · simp only [ite_eq_left h]
      exact RC.prod _ (fun s i => m.mix s i z (z i)) fun i _ => m.cont i z (z i)
    · simp only [ite_eq_right h]; exact RC.const _
  have eq : ∀ s, 0 < s → s < 1 → P.eval (push e (f s)) (readBits e x) = marg (g s) {r 1} x := by
    intro s hs hs'
    rw [← push_eval (V := V) e hr (f s) P x]
    have h := hv (m.smooth s hs hs') x
    have hdo : (m.smooth s hs hs').doJoint {r 0} x = g s := by
      funext z
      simp [Model.doJoint, g, Tables.smooth]
    rw [Model.effect, hdo] at h
    exact h
  have he := RC.equal hh hh' eq
  rw [hf, hg] at he
  rw [← push_marg (r := r) (V := V) e (m.cut (r 0) x) x {1}, image_singleton]
  exact he

end

noncomputable section
set_option maxHeartbeats 800000
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

-- A directed path through nodes outside the four roles.
def Hidden (r : R → Fin n) (i : Fin n) := ∀ a, i ≠ r a

inductive Wire (G : Graph (Fin n)) (r : R → Fin n) (u : Fin n) : Fin n → Prop
  | edge {i} : u ∈ G i → Wire G r u i
  | step {i j} : Wire G r u j → Hidden r j → j ∈ G i → Wire G r u i

def D (G : Graph (Fin n)) (r : R → Fin n) (a b : R) := Wire G r (r a) (r b)
def H (G : Graph (Fin n)) (r : R → Fin n) (a b : R) :=
  ∃ u, Hidden r u ∧ Wire G r u (r a) ∧ Wire G r u (r b)

theorem H.symm {a b : R} (h : H G r a b) : H G r b a := by
  obtain ⟨u,h,e,f⟩ := h
  exact ⟨u,h,f,e⟩

theorem Wire.lt {u v : Fin n} {ρ : Fin n → ℕ} (h : Wire G r u v)
    (hρ : ∀ i, ∀ j ∈ G i, ρ j < ρ i) : ρ u < ρ v := by
  induction h with
  | edge e => exact hρ _ _ e
  | step _ _ e ih => exact ih.trans (hρ _ _ e)

-- A bit is created at each of the four roles and at k auxiliary sources.
-- At a hidden vertex the value records every bit that can reach it.
abbrev J (k : ℕ) := R ⊕ Fin k
variable {k : ℕ}
structure Layout (G : Graph (Fin n)) (r : R → Fin n) (k : ℕ) where
  inj : Function.Injective r
  site : Fin k → Fin n
  hid : ∀ j, Hidden r (site j)

namespace Layout
variable (L : Layout G r k)

def src : J k → Fin n := Sum.elim r L.site

def Live (i : Fin n) (j : J k) :=
  L.src j = i ∨ (Hidden r i ∧ Wire G r (L.src j) i)

abbrev Ports (i : Fin n) := {j // L.Live i j}
instance portsFin (i : Fin n) : Fintype (L.Ports i) := by
  classical
  exact Subtype.fintype _

def size (i : Fin n) := Fintype.card (L.Ports i → Bool)
abbrev Val (i : Fin n) := Fin (L.size i)
abbrev State := ∀ i, L.Val i

def unpack (i : Fin n) : L.Val i ≃ (L.Ports i → Bool) := (Fintype.equivFin _).symm
def home (j : J k) : L.Ports (L.src j) := ⟨j, Or.inl rfl⟩

theorem uniquePort (a : R) (p : L.Ports (r a)) : p = L.home (.inl a) := by
  apply Subtype.ext
  obtain ⟨j,h|⟨h,_⟩⟩ := p
  · cases j with
    | inl b => exact congrArg Sum.inl (L.inj h)
    | inr b => exact (L.hid b a h).elim
  · exact (h a rfl).elim

def view (a : R) : L.Val (r a) ≃ Bool where
  toFun v := L.unpack _ v (L.home (.inl a))
  invFun b := (L.unpack _).symm (fun _ => b)
  left_inv v := by
    apply (L.unpack _).injective
    rw [Equiv.apply_symm_apply]
    funext p
    rw [L.uniquePort a p]
  right_inv b := by simp

theorem prev {j : J k} {i : Fin n} (h : Wire G r (L.src j) i) :
    ∃ u, u ∈ G i ∧ L.Live u j := by
  cases h with
  | edge e => exact ⟨_,e,Or.inl rfl⟩
  | step h' hh e => exact ⟨_,e,Or.inr ⟨hh,h'⟩⟩

def inputs (x : L.State) (i : Fin n) (j : J k) : Bool := by
  classical
  exact if h : Wire G r (L.src j) i then
    L.unpack _ (x (L.prev h).choose) ⟨j, (L.prev h).choose_spec.2⟩ else false

theorem inputs_eq {x y : L.State} {i : Fin n}
    (he : ∀ u ∈ G i, x u = y u) : L.inputs x i = L.inputs y i := by
  funext j
  unfold inputs
  split
  · rename_i h
    rw [he _ (L.prev h).choose_spec.1]
  · rfl

def pack (w : J k → Bool) : L.State :=
  fun i => (L.unpack i).symm fun p => w p.val

def extract (x : L.State) (j : J k) : Bool := L.unpack _ (x (L.src j)) (L.home j)

@[simp] theorem unpack_pack (w : J k → Bool) (i) (p : L.Ports i) :
    L.unpack i (L.pack w i) p = w p.val := by simp [pack]

@[simp] theorem extract_pack (w : J k → Bool) : L.extract (L.pack w) = w := by
  funext j
  simp [extract, home]

@[simp] theorem view_pack (w : J k → Bool) : readBits L.view (L.pack w) = fun a => w (.inl a) := by
  funext a
  exact L.unpack_pack w _ (L.home (.inl a))

theorem inputs_pack (w : J k → Bool) (i j) (h : Wire G r (L.src j) i) :
    L.inputs (L.pack w) i j = w j := by
  unfold inputs
  rw [dite_eq_left h, unpack_pack]

abbrev Kernel (k : ℕ) := J k → (J k → Bool) → Bool → ℝ
structure Fits (q : Kernel k) : Prop where
  loc : ∀ j w w', (∀ l, Wire G r (L.src l) (L.src j) → w l = w' l) → q j w = q j w'
  nn : ∀ j w b, 0 ≤ q j w b
  norm : ∀ j w, ∑ b, q j w b = 1

variable {L} {q : Kernel k}
namespace Fits
variable (h : L.Fits q)
include h

def factor (_h : L.Fits q) (i : Fin n) (x : L.State) (p : L.Ports i) (b : Bool) : ℝ :=
  if L.src p.val = i then q p.val (L.inputs x i) b
  else if b = L.inputs x i p.val then 1 else 0

def model (h : L.Fits q) : Tables G L.Val where
  p i x v := ∏ p, h.factor i x p (L.unpack i v p)
  loc i x y he := by funext v; simp only [factor,L.inputs_eq he]
  nn i x v := prod_nonneg fun p _ => by
    unfold factor
    split
    · exact h.nn ..
    · split <;> simp
  norm i x := by
    rw [Equiv.sum_comp (L.unpack i) (fun v => ∏ p, h.factor i x p (v p)), ← Fintype.prod_sum]
    apply prod_eq_one
    intro p _
    unfold factor
    split
    · exact h.norm ..
    · simp

-- At a consistent assignment the copy factors are all one. Each
-- source contributes exactly one factor at its own site.
theorem packed (w : J k → Bool) :
    h.model.joint (L.pack w) = ∏ j, q j w (w j) := by
  classical
  rw [Tables.joint, ← prod_fiberwise univ L.src]
  refine prod_congr rfl fun i _ => ?_
  let f := fun j => if L.src j = i then q j w (w j) else 1
  have he : ∏ j ∈ univ.filter (fun j => L.Live i j), f j =
      ∏ j ∈ univ.filter (fun j => L.src j = i), q j w (w j) := by
    rw [prod_filter, prod_filter]
    refine prod_congr rfl fun j _ => ?_
    by_cases e : L.src j = i
    · simp [f,e,Live]
    · simp [f,e]
  rw [← he, prod_subtype _ (show ∀ j, j ∈ univ.filter (fun j => L.Live i j) ↔ L.Live i j by simp)]
  change (∏ p, h.factor i (L.pack w) p (L.unpack i (L.pack w i) p)) = _
  refine prod_congr rfl fun p _ => ?_
  change h.factor i (L.pack w) p (L.unpack i _ p) = f p.val
  rw [unpack_pack]
  unfold factor f
  by_cases e : L.src p.val = i
  · rw [ite_eq_left e, ite_eq_left e, h.loc _ _ w (fun l hl => L.inputs_pack w i l (e ▸ hl))]
  · rw [ite_eq_right e, ite_eq_right e, L.inputs_pack w i _ (p.property.resolve_left e).2, ite_eq_left rfl]

-- Acyclicity lets us trace each nonzero copy factor back to its source.
theorem support (ac : Acyclic G) {x : L.State} (hx : h.model.joint x ≠ 0) :
    L.pack (L.extract x) = x := by
  obtain ⟨ρ,hr⟩ := ac
  have key (i) (p : L.Ports i) : L.unpack i (x i) p = L.extract x p.val := by
    induction i using (measure ρ).wf.induction with
    | h i ih =>
      by_cases e : L.src p.val = i
      · obtain ⟨j,hj⟩ := p
        change L.src j = i at e
        subst i
        exact congrArg (L.unpack _ (x _)) (Subtype.ext rfl)
      have hn := prod_ne_zero_iff.mp hx i (mem_univ _)
      change (∏ p, h.factor i x p (L.unpack i (x i) p)) ≠ 0 at hn
      have hp : h.factor i x p (L.unpack i (x i) p) ≠ 0 := prod_ne_zero_iff.mp hn p (mem_univ _)
      rw [factor, ite_eq_right e] at hp
      have eq : L.unpack i (x i) p = L.inputs x i p.val := by
        by_contra ne
        exact hp (ite_eq_right ne)
      have hw := (p.property.resolve_left e).2
      rw [eq, inputs, dite_eq_left hw]
      exact ih _ (hr i _ (L.prev hw).choose_spec.1) _
  funext i
  apply (L.unpack i).injective
  funext p
  rw [unpack_pack, key i p]
end Fits
end Layout

end

noncomputable section
set_option maxHeartbeats 800000
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n} {k : ℕ}

namespace Layout

def pin (q : Kernel k) : Kernel k := fun j w b =>
  if j = .inl 0 then (if b then 1 else 0) else q j w b

def law (q : Kernel k) (b : Bits) : ℝ :=
  ∑ u : Fin k → Bool, ∏ j, q j (Sum.elim b u) ((Sum.elim b u) j)

variable {L : Layout G r k} {q : Kernel k}

namespace Fits
variable (h : L.Fits q)
include h

-- Sum only over the auxiliary bits. All other hidden values are forced.
theorem projected (ac : Acyclic G) : push L.view h.model.joint = law q := by
  funext b
  let f (u : Fin k → Bool) := L.pack (Sum.elim b u)
  have hf (u) : readBits L.view (f u) = b := L.view_pack _
  have hi : Function.Injective f := by
    intro u v he
    have he' := congrArg L.extract he
    simp only [f, extract_pack] at he'
    exact funext fun i => congrFun he' (.inr i)
  unfold push law
  rw [← sum_subset (s₁ := univ.image f) (s₂ := univ.filter (fun z => readBits L.view z = b))
    (f := h.model.joint) ?_ ?_, sum_image hi.injOn]
  · exact sum_congr rfl fun u _ => h.packed _
  · intro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    simp [hf]
  · intro x hx hne
    by_contra nx
    have hb := (mem_filter.mp hx).2
    have he : Sum.elim b (fun i => L.extract x (.inr i)) = L.extract x := by
      funext j
      cases j with
      | inl a => exact congrFun hb.symm a
      | inr i => rfl
    apply hne
    refine mem_image.mpr ⟨fun i => L.extract x (.inr i), mem_univ _, ?_⟩
    unfold f
    rw [he, h.support ac nx]

theorem pinned : L.Fits (pin q) where
  loc j w v he := by funext b; simp only [pin, h.loc j w v he]
  nn j w b := by unfold pin; split; split <;> simp; exact h.nn ..
  norm j w := by
    by_cases e : j = .inl 0
    · simp [pin,e]
    · simp only [pin, ite_eq_right e]; exact h.norm ..

-- Pinning the treatment bit implements the truncated factorization.
theorem pinned_joint (x : L.State) (he : L.view 0 (x (r 0)) = true) :
    h.pinned.model.joint = h.model.cut (r 0) x := by
  funext z
  have same (i) (hi : i ≠ r 0) :
      h.pinned.model.p i z (z i) = h.model.p i z (z i) := by
    simp only [model, factor, pin]
    refine prod_congr rfl fun p _ => ?_
    by_cases eq : p.val = .inl 0
    · have hn : L.src p.val ≠ i := by rw [eq]; exact hi.symm
      rw [ite_eq_right hn, ite_eq_right hn]
    · rw [ite_eq_right eq]
  have ht : h.pinned.model.p (r 0) z (z (r 0)) =
      if z (r 0) = x (r 0) then 1 else 0 := by
    let o : L.Ports (r 0) := L.home (.inl 0)
    simp only [model]
    rw [prod_eq_single o]
    · change (if L.src (.inl 0) = r 0 then pin q _ _ (L.view 0 (z (r 0))) else _) = _
      rw [ite_eq_left (show L.src (.inl 0) = r 0 from rfl), pin, ite_eq_left (show o.val = Sum.inl 0 from rfl),
        ← he]
      simp only [(L.view 0).injective.eq_iff]
    · exact fun p _ ne => False.elim (ne (L.uniquePort 0 p))
    · simp
  unfold Tables.joint Tables.cut
  rw [← mul_prod_erase _ _ (mem_univ (r 0)), ht, sdiff_singleton_eq_erase]
  split
  · rw [one_mul]
    exact prod_congr rfl fun i hi => same i (ne_of_mem_erase hi)
  · simp

theorem consequence {P : Formula R} (ac : Acyclic G)
    (hv : Formula.ValidAll G (P.map r) (r 0) (r 1))
    (hp : ∀ b, 0 < law q b) :
    P.eval (law q) (fun _ => true) = marg (law (pin q)) {1} (fun _ => true) := by
  let x := L.pack (fun _ => true)
  have he : readBits L.view x = fun _ => true := L.view_pack _
  have e := extend_valid (V := L.Val) (P := P) (r := r) h.model L.view L.inj (hv L.size)
    x (by rw [h.projected ac]; exact hp)
  rw [h.projected ac, ← h.pinned_joint x (congrFun he 0), h.pinned.projected ac, he] at e
  exact e
end Fits
end Layout

end

noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n} {k : ℕ}

-- Code a binary table by the number of quarters assigned to true.
inductive Gate (k : ℕ)
  | fair
  | one (f : Bool → Fin 5) (j : J k)
  | two (f : Bool → Bool → Fin 5) (j l : J k)

def copyBit (x : Bool) : Fin 5 := if x then 4 else 0
def noisy (x : Bool) : Fin 5 := if x then 3 else 1
def boost (x y : Bool) : Fin 5 := if x && y then 3 else 2
def switchBit (x y : Bool) : Fin 5 := if x then copyBit y else 2
def switchNoisy (x y : Bool) : Fin 5 := if x then noisy y else 2
def xorBit (x y : Bool) : Fin 5 := copyBit (xor x y)
def xorNoisy (x y : Bool) : Fin 5 := noisy (xor x y)

def Gate.run (w : J k → Bool) : Gate k → Fin 5
  | .fair => 2
  | .one f i => f (w i)
  | .two f i j => f (w i) (w j)

def Gate.needs (p : J k → Prop) : Gate k → Prop
  | .fair => True
  | .one _ i => p i
  | .two _ i j => p i ∧ p j

theorem Gate.agree (g : Gate k) {p : J k → Prop} (hg : g.needs p)
    (w v : J k → Bool) (h : ∀ i, p i → w i = v i) : g.run w = g.run v := by
  cases g with
  | fair => rfl
  | one f i => exact congrArg f (h i hg)
  | two f i j => exact congrArg₂ f (h i hg.1) (h j hg.2)

abbrev Circuit (k : ℕ) := R → Gate k
def probBit (i : Fin 5) (b : Bool) : ℚ :=
  if b then (i.val : ℚ) / 4 else ((4 - i.val : ℕ) : ℚ) / 4

def draw (c : Circuit k) (j : J k) (w : J k → Bool) (b : Bool) : ℚ :=
  probBit ((Sum.elim c (fun _ => .fair) j).run w) b
def realK (c : Circuit k) : Layout.Kernel k := fun j w b => (draw c j w b : ℝ)

def Runs (L : Layout G r k) (c : Circuit k) :=
  ∀ a, (c a).needs (fun i => Wire G r (L.src i) (r a))

theorem fits_real {L : Layout G r k} {c : Circuit k} (hc : Runs L c) : L.Fits (realK c) where
  loc j w v h := by
    funext b
    cases j with
    | inr => rfl
    | inl a =>
      change (probBit ((c a).run w) b : ℝ) = (probBit ((c a).run v) b : ℝ)
      rw [Gate.agree _ (hc a) w v h]
  nn j w b := by
    have hp : ∀ i b, 0 ≤ probBit i b := by decide +kernel
    exact Rat.cast_nonneg.mpr (hp _ _)
  norm j w := by
    have hp : ∀ i, probBit i true + probBit i false = 1 := by decide +kernel
    rw [Fintype.sum_bool]
    unfold realK draw
    rw [← Rat.cast_add, hp, Rat.cast_one]

def calcLaw (c : Circuit k) (doT : Bool) (b : Bits) : ℚ :=
  ∑ u : Fin k → Bool, ∏ j : J k,
    if doT = true ∧ j = .inl 0 then (if Sum.elim b u j then 1 else 0)
    else draw c j (Sum.elim b u) (Sum.elim b u j)

theorem obs_cast (c : Circuit k) :
    Layout.law (realK c) = fun b => (calcLaw c false b : ℝ) := by
  funext b
  simp [Layout.law,calcLaw,realK]

theorem do_cast (c : Circuit k) :
    Layout.law (Layout.pin (realK c)) = fun b => (calcLaw c true b : ℝ) := by
  funext b
  simp only [Layout.law, calcLaw, Rat.cast_sum, Rat.cast_prod]
  refine sum_congr rfl fun u _ => prod_congr rfl fun j _ => ?_
  by_cases hj : j = .inl 0
  · simp only [Layout.pin,hj,true_and, ite_true]
    split <;> simp
  · simp [hj, Layout.pin, realK]

def fails (c : Circuit k) :=
  (∀ b, 0 < calcLaw c false b) ∧
  F.eval (calcLaw c false) (fun _ => true) ≠ marg (calcLaw c true) {1} (fun _ => true)

instance (c : Circuit k) : Decidable (fails c) := by unfold fails; infer_instance

structure Sound (G : Graph (Fin n)) (r : R → Fin n) : Prop where
  ac : Acyclic G
  inj : Function.Injective r
  valid : Formula.ValidAll G (F.map r) (r 0) (r 1)

theorem Sound.exclude (s : Sound G r) (c : Circuit k) (bad : fails c)
    (site : Fin k → Fin n) (hid : ∀ i, Hidden r (site i))
    (hc : Runs (⟨s.inj,site,hid⟩ : Layout G r k) c) : False := by
  have h := (fits_real hc).consequence (P := F) s.ac s.valid
    (by rw [obs_cast]; exact fun b => Rat.cast_pos.mpr (bad.1 b))
  rw [obs_cast, do_cast, Formula.eval_cast, marg_cast] at h
  exact bad.2 (by exact_mod_cast h)

end

noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

-- An arrowhead at j from i can come from either type of path.
def U (G : Graph (Fin n)) (r : R → Fin n) (i j : R) := D G r i j ∨ H G r i j

-- Each witness is evaluated on just the four observed bits and its independent
-- binary sources. The sites witnessing H need not be distinct.
namespace Sound
variable (s : Sound G r)
include s

theorem reverse (e0 : U G r 1 0) : False := by
  rcases e0 with e0 | ⟨z0, h0, a0, b0⟩
  · refine s.exclude (k := 0) ![.one noisy (.inl 1), .fair, .fair, .fair]
      (by decide +kernel) ![] (fun i => Fin.elim0 i) ?_
    simp only [Runs, R, Fin.forall_fin_succ]
    exact ⟨e0, trivial, trivial, trivial, fun i => Fin.elim0 i⟩
  · refine s.exclude (k := 1) ![.one noisy (.inr 0), .one copyBit (.inr 0), .fair, .fair]
      (by decide +kernel) ![z0] (by simp only [Fin.forall_fin_succ]; exact ⟨h0, fun i => Fin.elim0 i⟩) ?_
    simp only [Runs, R, Fin.forall_fin_succ]
    exact ⟨b0, a0, trivial, trivial, fun i => Fin.elim0 i⟩

theorem throughA (e0 : D G r 0 2) (e1 : D G r 2 1) : False := by
  refine s.exclude (k := 0) ![.fair, .one noisy (.inl 2), .one noisy (.inl 0), .fair]
    (by decide +kernel) ![] (fun i => Fin.elim0 i) ?_
  simp only [Runs, R, Fin.forall_fin_succ]
  exact ⟨trivial, e1, e0, trivial, fun i => Fin.elim0 i⟩

theorem throughB (e0 : D G r 0 3) (e1 : D G r 3 1) : False := by
  refine s.exclude (k := 0) ![.fair, .one noisy (.inl 3), .fair, .one noisy (.inl 0)]
    (by decide +kernel) ![] (fun i => Fin.elim0 i) ?_
  simp only [Runs, R, Fin.forall_fin_succ]
  exact ⟨trivial, e1, trivial, e0, fun i => Fin.elim0 i⟩

theorem throughAB (e0 : D G r 0 2) (e1 : D G r 2 3) (e2 : D G r 3 1) : False := by
  refine s.exclude (k := 0) ![.fair, .one noisy (.inl 3), .one noisy (.inl 0), .one noisy (.inl 2)]
    (by decide +kernel) ![] (fun i => Fin.elim0 i) ?_
  simp only [Runs, R, Fin.forall_fin_succ]
  exact ⟨trivial, e2, e0, e1, fun i => Fin.elim0 i⟩

theorem throughBA (e0 : D G r 0 3) (e1 : D G r 3 2) (e2 : D G r 2 1) : False := by
  refine s.exclude (k := 0) ![.fair, .one noisy (.inl 2), .one noisy (.inl 3), .one noisy (.inl 0)]
    (by decide +kernel) ![] (fun i => Fin.elim0 i) ?_
  simp only [Runs, R, Fin.forall_fin_succ]
  exact ⟨trivial, e2, e1, e0, fun i => Fin.elim0 i⟩

theorem collA (e0 : U G r 0 2) (e1 : U G r 1 2) : False := by
  rcases e0 with e0 | ⟨z0, h0, a0, b0⟩ <;> rcases e1 with e1 | ⟨z1, h1, a1, b1⟩
  · refine s.exclude (k := 0) ![.fair, .fair, .two boost (.inl 0) (.inl 1), .fair]
      (by decide +kernel) ![] (fun i => Fin.elim0 i) ?_
    simp only [Runs, R, Fin.forall_fin_succ]
    exact ⟨trivial, trivial, ⟨e0, e1⟩, trivial, fun i => Fin.elim0 i⟩
  · refine s.exclude (k := 1) ![.fair, .one copyBit (.inr 0), .two boost (.inl 0) (.inr 0), .fair]
      (by decide +kernel) ![z1] (by simp only [Fin.forall_fin_succ]; exact ⟨h1, fun i => Fin.elim0 i⟩) ?_
    simp only [Runs, R, Fin.forall_fin_succ]
    exact ⟨trivial, a1, ⟨e0, b1⟩, trivial, fun i => Fin.elim0 i⟩
  · refine s.exclude (k := 1) ![.one copyBit (.inr 0), .fair, .two boost (.inr 0) (.inl 1), .fair]
      (by decide +kernel) ![z0] (by simp only [Fin.forall_fin_succ]; exact ⟨h0, fun i => Fin.elim0 i⟩) ?_
    simp only [Runs, R, Fin.forall_fin_succ]
    exact ⟨a0, trivial, ⟨b0, e1⟩, trivial, fun i => Fin.elim0 i⟩
  · refine s.exclude (k := 2) ![.one copyBit (.inr 0), .one copyBit (.inr 1), .two boost (.inr 0) (.inr 1), .fair]
      (by decide +kernel) ![z0, z1] (by simp only [Fin.forall_fin_succ]; exact ⟨h0, h1, fun i => Fin.elim0 i⟩) ?_
    simp only [Runs, R, Fin.forall_fin_succ]
    exact ⟨a0, a1, ⟨b0, b1⟩, trivial, fun i => Fin.elim0 i⟩

theorem collB (e0 : U G r 0 3) (e1 : U G r 1 3) : False := by
  rcases e0 with e0 | ⟨z0, h0, a0, b0⟩ <;> rcases e1 with e1 | ⟨z1, h1, a1, b1⟩
  · refine s.exclude (k := 0) ![.fair, .fair, .fair, .two boost (.inl 0) (.inl 1)]
      (by decide +kernel) ![] (fun i => Fin.elim0 i) ?_
    simp only [Runs, R, Fin.forall_fin_succ]
    exact ⟨trivial, trivial, trivial, ⟨e0, e1⟩, fun i => Fin.elim0 i⟩
  · refine s.exclude (k := 1) ![.fair, .one copyBit (.inr 0), .fair, .two boost (.inl 0) (.inr 0)]
      (by decide +kernel) ![z1] (by simp only [Fin.forall_fin_succ]; exact ⟨h1, fun i => Fin.elim0 i⟩) ?_
    simp only [Runs, R, Fin.forall_fin_succ]
    exact ⟨trivial, a1, trivial, ⟨e0, b1⟩, fun i => Fin.elim0 i⟩
  · refine s.exclude (k := 1) ![.one copyBit (.inr 0), .fair, .fair, .two boost (.inr 0) (.inl 1)]
      (by decide +kernel) ![z0] (by simp only [Fin.forall_fin_succ]; exact ⟨h0, fun i => Fin.elim0 i⟩) ?_
    simp only [Runs, R, Fin.forall_fin_succ]
    exact ⟨a0, trivial, trivial, ⟨b0, e1⟩, fun i => Fin.elim0 i⟩
  · refine s.exclude (k := 2) ![.one copyBit (.inr 0), .one copyBit (.inr 1), .fair, .two boost (.inr 0) (.inr 1)]
      (by decide +kernel) ![z0, z1] (by simp only [Fin.forall_fin_succ]; exact ⟨h0, h1, fun i => Fin.elim0 i⟩) ?_
    simp only [Runs, R, Fin.forall_fin_succ]
    exact ⟨a0, a1, trivial, ⟨b0, b1⟩, fun i => Fin.elim0 i⟩

theorem collAB (e0 : U G r 0 2) (e1 : H G r 2 3) (e2 : U G r 1 3) : False := by
  obtain ⟨z1, h1, a1, b1⟩ := e1
  rcases e0 with e0 | ⟨z0, h0, a0, b0⟩ <;> rcases e2 with e2 | ⟨z2, h2, a2, b2⟩
  · refine s.exclude (k := 1) ![.fair, .fair, .two switchBit (.inl 0) (.inr 0), .two switchNoisy (.inl 1) (.inr 0)]
      (by decide +kernel) ![z1] (by simp only [Fin.forall_fin_succ]; exact ⟨h1, fun i => Fin.elim0 i⟩) ?_
    simp only [Runs, R, Fin.forall_fin_succ]
    exact ⟨trivial, trivial, ⟨e0, a1⟩, ⟨e2, b1⟩, fun i => Fin.elim0 i⟩
  · refine s.exclude (k := 2) ![.fair, .one copyBit (.inr 1), .two switchBit (.inl 0) (.inr 0), .two switchNoisy (.inr 1) (.inr 0)]
      (by decide +kernel) ![z1, z2] (by simp only [Fin.forall_fin_succ]; exact ⟨h1, h2, fun i => Fin.elim0 i⟩) ?_
    simp only [Runs, R, Fin.forall_fin_succ]
    exact ⟨trivial, a2, ⟨e0, a1⟩, ⟨b2, b1⟩, fun i => Fin.elim0 i⟩
  · refine s.exclude (k := 2) ![.one copyBit (.inr 0), .fair, .two switchBit (.inr 0) (.inr 1), .two switchNoisy (.inl 1) (.inr 1)]
      (by decide +kernel) ![z0, z1] (by simp only [Fin.forall_fin_succ]; exact ⟨h0, h1, fun i => Fin.elim0 i⟩) ?_
    simp only [Runs, R, Fin.forall_fin_succ]
    exact ⟨a0, trivial, ⟨b0, a1⟩, ⟨e2, b1⟩, fun i => Fin.elim0 i⟩
  · refine s.exclude (k := 3) ![.one copyBit (.inr 0), .one copyBit (.inr 2), .two switchBit (.inr 0) (.inr 1), .two switchNoisy (.inr 2) (.inr 1)]
      (by decide +kernel) ![z0, z1, z2] (by simp only [Fin.forall_fin_succ]; exact ⟨h0, h1, h2, fun i => Fin.elim0 i⟩) ?_
    simp only [Runs, R, Fin.forall_fin_succ]
    exact ⟨a0, a2, ⟨b0, a1⟩, ⟨b2, b1⟩, fun i => Fin.elim0 i⟩

theorem collBA (e0 : U G r 0 3) (e1 : H G r 3 2) (e2 : U G r 1 2) : False := by
  obtain ⟨z1, h1, a1, b1⟩ := e1
  rcases e0 with e0 | ⟨z0, h0, a0, b0⟩ <;> rcases e2 with e2 | ⟨z2, h2, a2, b2⟩
  · refine s.exclude (k := 1) ![.fair, .fair, .two switchNoisy (.inl 1) (.inr 0), .two switchBit (.inl 0) (.inr 0)]
      (by decide +kernel) ![z1] (by simp only [Fin.forall_fin_succ]; exact ⟨h1, fun i => Fin.elim0 i⟩) ?_
    simp only [Runs, R, Fin.forall_fin_succ]
    exact ⟨trivial, trivial, ⟨e2, b1⟩, ⟨e0, a1⟩, fun i => Fin.elim0 i⟩
  · refine s.exclude (k := 2) ![.fair, .one copyBit (.inr 1), .two switchNoisy (.inr 1) (.inr 0), .two switchBit (.inl 0) (.inr 0)]
      (by decide +kernel) ![z1, z2] (by simp only [Fin.forall_fin_succ]; exact ⟨h1, h2, fun i => Fin.elim0 i⟩) ?_
    simp only [Runs, R, Fin.forall_fin_succ]
    exact ⟨trivial, a2, ⟨b2, b1⟩, ⟨e0, a1⟩, fun i => Fin.elim0 i⟩
  · refine s.exclude (k := 2) ![.one copyBit (.inr 0), .fair, .two switchNoisy (.inl 1) (.inr 1), .two switchBit (.inr 0) (.inr 1)]
      (by decide +kernel) ![z0, z1] (by simp only [Fin.forall_fin_succ]; exact ⟨h0, h1, fun i => Fin.elim0 i⟩) ?_
    simp only [Runs, R, Fin.forall_fin_succ]
    exact ⟨a0, trivial, ⟨e2, b1⟩, ⟨b0, a1⟩, fun i => Fin.elim0 i⟩
  · refine s.exclude (k := 3) ![.one copyBit (.inr 0), .one copyBit (.inr 2), .two switchNoisy (.inr 2) (.inr 1), .two switchBit (.inr 0) (.inr 1)]
      (by decide +kernel) ![z0, z1, z2] (by simp only [Fin.forall_fin_succ]; exact ⟨h0, h1, h2, fun i => Fin.elim0 i⟩) ?_
    simp only [Runs, R, Fin.forall_fin_succ]
    exact ⟨a0, a2, ⟨b2, b1⟩, ⟨b0, a1⟩, fun i => Fin.elim0 i⟩

theorem toA (e0 : D G r 0 1) (e1 : U G r 0 2) : False := by
  rcases e1 with e1 | ⟨z1, h1, a1, b1⟩
  · refine s.exclude (k := 0) ![.fair, .one noisy (.inl 0), .one noisy (.inl 0), .fair]
      (by decide +kernel) ![] (fun i => Fin.elim0 i) ?_
    simp only [Runs, R, Fin.forall_fin_succ]
    exact ⟨trivial, e0, e1, trivial, fun i => Fin.elim0 i⟩
  · refine s.exclude (k := 1) ![.one copyBit (.inr 0), .one noisy (.inl 0), .one noisy (.inr 0), .fair]
      (by decide +kernel) ![z1] (by simp only [Fin.forall_fin_succ]; exact ⟨h1, fun i => Fin.elim0 i⟩) ?_
    simp only [Runs, R, Fin.forall_fin_succ]
    exact ⟨a1, e0, b1, trivial, fun i => Fin.elim0 i⟩

theorem fromA (e0 : D G r 0 1) (e1 : D G r 2 0) : False := by
  refine s.exclude (k := 0) ![.one noisy (.inl 2), .one noisy (.inl 0), .fair, .fair]
    (by decide +kernel) ![] (fun i => Fin.elim0 i) ?_
  simp only [Runs, R, Fin.forall_fin_succ]
  exact ⟨e1, e0, trivial, trivial, fun i => Fin.elim0 i⟩

theorem meetB (e0 : D G r 0 1) (e1 : U G r 0 3) (e2 : U G r 2 3) : False := by
  rcases e1 with e1 | ⟨z1, h1, a1, b1⟩ <;> rcases e2 with e2 | ⟨z2, h2, a2, b2⟩
  · refine s.exclude (k := 0) ![.fair, .one noisy (.inl 0), .fair, .two xorNoisy (.inl 0) (.inl 2)]
      (by decide +kernel) ![] (fun i => Fin.elim0 i) ?_
    simp only [Runs, R, Fin.forall_fin_succ]
    exact ⟨trivial, e0, trivial, ⟨e1, e2⟩, fun i => Fin.elim0 i⟩
  · refine s.exclude (k := 1) ![.fair, .one noisy (.inl 0), .one copyBit (.inr 0), .two xorNoisy (.inl 0) (.inr 0)]
      (by decide +kernel) ![z2] (by simp only [Fin.forall_fin_succ]; exact ⟨h2, fun i => Fin.elim0 i⟩) ?_
    simp only [Runs, R, Fin.forall_fin_succ]
    exact ⟨trivial, e0, a2, ⟨e1, b2⟩, fun i => Fin.elim0 i⟩
  · refine s.exclude (k := 1) ![.one copyBit (.inr 0), .one noisy (.inl 0), .fair, .two xorNoisy (.inr 0) (.inl 2)]
      (by decide +kernel) ![z1] (by simp only [Fin.forall_fin_succ]; exact ⟨h1, fun i => Fin.elim0 i⟩) ?_
    simp only [Runs, R, Fin.forall_fin_succ]
    exact ⟨a1, e0, trivial, ⟨b1, e2⟩, fun i => Fin.elim0 i⟩
  · refine s.exclude (k := 2) ![.one copyBit (.inr 0), .one noisy (.inl 0), .one copyBit (.inr 1), .two xorNoisy (.inr 0) (.inr 1)]
      (by decide +kernel) ![z1, z2] (by simp only [Fin.forall_fin_succ]; exact ⟨h1, h2, fun i => Fin.elim0 i⟩) ?_
    simp only [Runs, R, Fin.forall_fin_succ]
    exact ⟨a1, e0, a2, ⟨b1, b2⟩, fun i => Fin.elim0 i⟩

theorem intoY (e0 : D G r 0 1) (e1 : U G r 2 1) : False := by
  rcases e1 with e1 | ⟨z1, h1, a1, b1⟩
  · refine s.exclude (k := 0) ![.fair, .two boost (.inl 0) (.inl 2), .fair, .fair]
      (by decide +kernel) ![] (fun i => Fin.elim0 i) ?_
    simp only [Runs, R, Fin.forall_fin_succ]
    exact ⟨trivial, ⟨e0, e1⟩, trivial, trivial, fun i => Fin.elim0 i⟩
  · refine s.exclude (k := 1) ![.fair, .two boost (.inl 0) (.inr 0), .one copyBit (.inr 0), .fair]
      (by decide +kernel) ![z1] (by simp only [Fin.forall_fin_succ]; exact ⟨h1, fun i => Fin.elim0 i⟩) ?_
    simp only [Runs, R, Fin.forall_fin_succ]
    exact ⟨trivial, ⟨e0, b1⟩, a1, trivial, fun i => Fin.elim0 i⟩

theorem sharedBY (e0 : D G r 0 1) (e1 : U G r 2 3) (e2 : H G r 3 1) : False := by
  obtain ⟨z2, h2, a2, b2⟩ := e2
  rcases e1 with e1 | ⟨z1, h1, a1, b1⟩
  · refine s.exclude (k := 1) ![.fair, .two boost (.inl 0) (.inr 0), .fair, .two xorBit (.inl 2) (.inr 0)]
      (by decide +kernel) ![z2] (by simp only [Fin.forall_fin_succ]; exact ⟨h2, fun i => Fin.elim0 i⟩) ?_
    simp only [Runs, R, Fin.forall_fin_succ]
    exact ⟨trivial, ⟨e0, b2⟩, trivial, ⟨e1, a2⟩, fun i => Fin.elim0 i⟩
  · refine s.exclude (k := 2) ![.fair, .two boost (.inl 0) (.inr 1), .one copyBit (.inr 0), .two xorBit (.inr 0) (.inr 1)]
      (by decide +kernel) ![z1, z2] (by simp only [Fin.forall_fin_succ]; exact ⟨h1, h2, fun i => Fin.elim0 i⟩) ?_
    simp only [Runs, R, Fin.forall_fin_succ]
    exact ⟨trivial, ⟨e0, b2⟩, a1, ⟨b1, a2⟩, fun i => Fin.elim0 i⟩

theorem afterY (e0 : D G r 0 1) (e1 : D G r 1 3) : False := by
  refine s.exclude (k := 0) ![.fair, .one noisy (.inl 0), .fair, .one noisy (.inl 1)]
    (by decide +kernel) ![] (fun i => Fin.elim0 i) ?_
  simp only [Runs, R, Fin.forall_fin_succ]
  exact ⟨trivial, e0, trivial, e1, fun i => Fin.elim0 i⟩

theorem afterYA (e0 : D G r 0 1) (e1 : D G r 1 2) (e2 : D G r 2 3) : False := by
  refine s.exclude (k := 0) ![.fair, .one noisy (.inl 0), .one noisy (.inl 1), .one noisy (.inl 2)]
    (by decide +kernel) ![] (fun i => Fin.elim0 i) ?_
  simp only [Runs, R, Fin.forall_fin_succ]
  exact ⟨trivial, e0, e1, e2, fun i => Fin.elim0 i⟩

end Sound

end

noncomputable section
set_option maxHeartbeats 800000
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

theorem Wire.prepend {i j k : Fin n} (h : Wire G r j k) (hj : Hidden r j) (he : i ∈ G j) :
    Wire G r i k := by
  induction h with
  | edge e => exact .step (.edge he) hj e
  | step _ hm e ih => exact .step ih hm e

theorem Wire.sub {Q : Graph (Fin n)} {i j : Fin n}
    (h : Wire Q r i j) (hQ : Graph.Sub Q G) : Wire G r i j := by
  induction h with
  | edge e => exact .edge (hQ _ e)
  | step _ hm e ih => exact .step ih hm (hQ _ e)

theorem H.sub {Q : Graph (Fin n)} {a b : R} (h : H Q r a b) (hQ : Graph.Sub Q G) :
    H G r a b := by
  obtain ⟨u,hu,e,f⟩ := h
  exact ⟨u,hu,e.sub hQ,f.sub hQ⟩

theorem Wire.into {i j t : Fin n} (h : Wire (bar G {t}) r i j) : j ≠ t := by
  cases h with
  | edge e => intro eq; simp [bar,eq] at e
  | step _ _ e => intro eq; simp [bar,eq] at e

theorem Wire.out {i j t : Fin n} (h : Wire (under G {t}) r i j) : i ≠ t := by
  induction h with
  | edge e => exact fun eq => (mem_sdiff.mp e).2 (mem_singleton.mpr eq)
  | step _ _ _ ih => exact ih

-- A separation certificate colors each relevant role and its incoming
-- paths. At a conditioned role the outgoing paths can have a different color.
def Leads (G : Graph (Fin n)) (r : R → Fin n) (i : Fin n) (a : R) :=
  i = r a ∨ (Hidden r i ∧ Wire G r i (r a))

theorem Leads.up {i j : Fin n} {a : R} (h : Leads G r i a) (e : j ∈ G i) :
    Wire G r j (r a) := by
  rcases h with h | ⟨hi,h⟩
  · exact Wire.edge (h ▸ e)
  · exact h.prepend hi e

theorem colorDir (hr : Function.Injective r) (P c : R → Prop)
    {x y : R} {Z : Finset (Fin n)} (hx : P x) (hy : P y)
    (hz : ∀ i ∈ Z, ∃ a, P a ∧ i = r a) (hne : ¬(c x ↔ c y))
    (hd : ∀ a b, D G r a b → P b → P a ∧ (r a ∉ Z → (c a ↔ c b)))
    (hh : ∀ a b, H G r a b → P a → P b → (c a ↔ c b)) :
    DSepDir G {r x} {r y} Z := by
  let good := fun i => ∃ a, P a ∧ Leads G r i a
  let red := fun i => ∃ a, P a ∧ Leads G r i a ∧ c a
  have lead {i a} (pa : P a) (h : Leads G r i a) : red i ↔ c a := by
    refine ⟨?_,fun ha => ⟨a,pa,h,ha⟩⟩
    rintro ⟨b,pb,hb,cb⟩
    rcases h with rfl | ⟨hi,h⟩ <;> rcases hb with h' | ⟨hi',h'⟩
    · exact hr h' ▸ cb
    · exact (hi' a rfl).elim
    · exact (hi b h').elim
    · exact (hh b a ⟨i,hi,h',h⟩ pb pa).mp cb
  have up {i j a} (pa : P a) (h : Leads G r i a) (e : j ∈ G i) :
      good j ∧ (j ∉ Z → (red j ↔ c a)) := by
    have w := h.up e
    by_cases hj : ∃ b, j = r b
    · obtain ⟨b,rfl⟩ := hj
      obtain ⟨pb,hb⟩ := hd b a w pa
      exact ⟨⟨b,pb,Or.inl rfl⟩, fun hn => (lead pb (Or.inl rfl)).trans (hb hn)⟩
    · have l : Leads G r j a := Or.inr ⟨fun b e => hj ⟨b,e⟩,w⟩
      exact ⟨⟨a,pa,l⟩,fun _ => lead pa l⟩
  let S : Finset (Fin n) := {r x} ∪ {r y} ∪ Z
  have anc (m : ℕ) : ∀ i ∈ (addParents G)^[m] S, good i := by
    induction m with
    | zero =>
      intro i hi
      change i ∈ S at hi
      rcases mem_union.mp hi with h|h
      · rcases mem_union.mp h with h|h
        · exact ⟨x,hx,Or.inl (mem_singleton.mp h)⟩
        · exact ⟨y,hy,Or.inl (mem_singleton.mp h)⟩
      · obtain ⟨a,ha,e⟩ := hz i h
        exact ⟨a,ha,Or.inl e⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with h|h
      · exact ih j h
      · simp only [mem_filter, mem_univ, true_and] at h
        obtain ⟨i,hi,e⟩ := h
        obtain ⟨a,pa,l⟩ := ih i hi
        exact (up pa l e).1
  let A := ancestors G S
  have ga : ∀ i ∈ A, good i := anc _
  have adj {i j} (ni : i ∉ Z) (nj : j ∉ Z) (h : moralAdj G A i j) : red i ↔ red j := by
    rcases h with ⟨hi,hj,e|e|⟨k,hk,ei,ej⟩⟩
    · obtain ⟨a,pa,l⟩ := ga i hi
      exact (lead pa l).trans ((up pa l e).2 nj).symm
    · obtain ⟨a,pa,l⟩ := ga j hj
      exact ((up pa l e).2 ni).trans (lead pa l).symm
    · obtain ⟨a,pa,l⟩ := ga k hk
      exact ((up pa l ei).2 ni).trans ((up pa l ej).2 nj).symm
  have reach (m : ℕ) : ∀ i ∈ (addNeighbours G A Z)^[m] ({r x} \ Z),
      i ∉ Z ∧ (c x ↔ red i) := by
    induction m with
    | zero =>
      intro i hi
      obtain ⟨h,hn⟩ := mem_sdiff.mp hi
      exact ⟨hn,(lead hx (Or.inl (mem_singleton.mp h))).symm⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with h|h
      · exact ih j h
      · simp only [mem_filter, mem_univ, true_and] at h
        obtain ⟨nj,i,hi,e⟩ := h
        obtain ⟨ni,hix⟩ := ih i hi
        exact ⟨nj,hix.trans (adj ni nj e)⟩
  apply disjoint_left.mpr
  intro i hi hj
  exact hne (((reach _ i hi).2).trans (lead hy (Or.inl (mem_singleton.mp (mem_sdiff.mp hj).1))))

theorem colorSep (hr : Function.Injective r) (P c : R → Prop)
    {x y : R} {Z : Finset (Fin n)} (hx : P x) (hy : P y)
    (hz : ∀ i ∈ Z, ∃ a, P a ∧ i = r a) (hne : ¬(c x ↔ c y))
    (hd : ∀ a b, D G r a b → P b → P a ∧ (r a ∉ Z → (c a ↔ c b)))
    (hh : ∀ a b, H G r a b → P a → P b → (c a ↔ c b)) :
    DSep G {r x} {r y} Z :=
  ⟨colorDir hr P c hx hy hz hne hd hh,
   colorDir hr P c hy hx hz (fun h => hne h.symm) hd hh⟩

theorem sepBar (hr : Function.Injective r) (P : R → Prop) {y : R}
    (ht : ¬P 0) (hy : P y) (hd : ∀ a b, D G r a b → P b → P a) :
    DSep (bar G {r 0}) {r 0} {r y} ∅ := by
  have hs : Graph.Sub (bar G {r 0}) G := by intro i; unfold bar; split <;> simp
  refine colorSep hr (fun i => i = 0 ∨ P i) P (.inl rfl) (.inr hy) (by simp)
    (fun e => ht (e.mpr hy)) ?_ ?_
  · intro a b h hb
    have ne : b ≠ 0 := fun e => Wire.into h (congrArg r e)
    have pb := hb.resolve_left ne
    have pa := hd a b (Wire.sub h hs) pb
    exact ⟨.inr pa, fun _ => iff_of_true pa pb⟩
  · rintro a b ⟨u,hu,ha,hb⟩ h1 h2
    exact iff_of_true (h1.resolve_left fun e => ha.into (congrArg r e))
      (h2.resolve_left fun e => hb.into (congrArg r e))

theorem sepUnder (hr : Function.Injective r) (P c : R → Prop)
    {Z : Finset (Fin n)} (hx : P 0) (hy : P 1)
    (hz : ∀ i ∈ Z, ∃ a, P a ∧ i = r a) (hne : ¬(c 0 ↔ c 1))
    (hd : ∀ a b, a ≠ 0 → D G r a b → P b → P a ∧ (r a ∉ Z → (c a ↔ c b)))
    (hh : ∀ a b, H G r a b → P a → P b → (c a ↔ c b)) :
    DSep (under G {r 0}) {r 0} {r 1} Z := by
  have hs : Graph.Sub (under G {r 0}) G := fun _ => sdiff_subset
  refine colorSep hr P c hx hy hz hne ?_ ?_
  · intro a b h
    exact hd a b (fun e => Wire.out h (congrArg r e)) (Wire.sub h hs)
  · intro a b h
    exact hh a b (h.sub hs)

theorem four_all (P : R → Prop) :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  constructor
  · exact fun h => ⟨h _,h _,h _,h _⟩
  · rintro ⟨h0,h1,h2,h3⟩ i
    have e : ∀ i : R, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases e i with rfl|rfl|rfl|rfl <;> assumption

theorem at2 {α : Type} (a b c d : α) : ![a,b,c,d] (2 : R) = c := rfl
theorem at3 {α : Type} (a b c d : α) : ![a,b,c,d] (3 : R) = d := rfl

end

noncomputable section
set_option maxHeartbeats 1000000
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

namespace Sound
variable (s : Sound G r)
include s

-- Without a direct projected arrow, the possible ancestors of Y among
-- A and B can be included while excluding T.
theorem no_effect (ne : ¬D G r 0 1) :
    DSep (bar G {r 0}) {r 0} {r 1} ∅ := by
  refine sepBar s.inj ![False,True,D G r 2 1 ∨ (D G r 2 3 ∧ D G r 3 1),
    D G r 3 1 ∨ (D G r 3 2 ∧ D G r 2 1)] (fun h => h) trivial ?_
  simp [four_all,at2,at3,ne]

  refine ⟨⟨fun e => ⟨s.throughA e, s.throughAB e⟩, fun e => ⟨s.throughB e, s.throughBA e⟩⟩,
    ⟨Or.inl, ?_⟩, Or.inl, ?_⟩
  · rintro e (h|h)
    · exact .inr ⟨e,h⟩
    · exact .inl h.2
  · rintro e (h|h)
    · exact .inr ⟨e,h⟩
    · exact .inl h.2

-- With A and B conditioned, the color of T can spread to either
-- through an arrowhead and then to the other through a shared source.
theorem no_assoc (ne : ¬D G r 0 1) :
    DSep G {r 0} {r 1} {r 2,r 3} := by
  have ca (h : U G r 1 2) : ¬U G r 0 2 ∧ (U G r 0 3 → ¬H G r 3 2) :=
    ⟨fun e => s.collA e h, fun e w => s.collBA e w h⟩
  have cb (h : U G r 1 3) : ¬U G r 0 3 ∧ (U G r 0 2 → ¬H G r 2 3) :=
    ⟨fun e => s.collB e h, fun e w => s.collAB e w h⟩
  have both (h : H G r 2 3) :
      (U G r 0 2 ∨ U G r 0 3 ∧ H G r 3 2 ↔ U G r 0 3 ∨ U G r 0 2 ∧ H G r 2 3) := by
    simp [h,h.symm,or_comm]
  refine colorSep s.inj (fun _ => True)
    ![True,False,U G r 0 2 ∨ (U G r 0 3 ∧ H G r 3 2),
      U G r 0 3 ∨ (U G r 0 2 ∧ H G r 2 3)] trivial trivial
      (by simp) (fun e => e.mp trivial) ?_ ?_
  · simp [four_all,at2,at3,ne,s.inj.eq_iff]
    exact ⟨⟨fun h => .inl (.inl h), fun h => .inl (.inl h)⟩, fun h => s.reverse (.inl h),
      fun h => ca (.inl h), fun h => cb (.inl h)⟩
  · simp [four_all,at2,at3]
    exact ⟨⟨fun h => s.reverse (.inr h.symm), fun h => .inl (.inr h), fun h => .inl (.inr h)⟩,
      ⟨fun h => s.reverse (.inr h), fun h => ca (.inr h), fun h => cb (.inr h)⟩,
      ⟨fun h => .inl (.inr h.symm), fun h => ca (.inr h.symm), both⟩,
      fun h => .inl (.inr h.symm), fun h => cb (.inr h.symm), fun h => (both h.symm).symm⟩

-- With a direct projected arrow, first separate A from T given B,Y.
theorem sepA (e : D G r 0 1) : DSep G {r 2} {r 0} {r 3,r 1} := by
  refine colorSep s.inj (fun _ => True) ![False,False,True,U G r 2 3]
    trivial trivial (by simp) (fun h => h.mp trivial) ?_ ?_
  · simp [four_all,at2,at3,s.inj.eq_iff]
    exact ⟨⟨fun h => s.toA e (.inl h), fun h => s.meetB e (.inl h)⟩,
      s.fromA e, fun h => s.intoY e (.inl h), Or.inl⟩
  · simp [four_all,at2,at3]
    exact ⟨⟨fun h => s.toA e (.inr h), fun h => s.meetB e (.inr h)⟩,
      ⟨fun h => s.intoY e (.inr h.symm), fun h u => s.sharedBY e u h.symm⟩,
      ⟨fun h => s.toA e (.inr h.symm), fun h => s.intoY e (.inr h), Or.inr⟩,
      fun h => s.meetB e (.inr h.symm), fun h u => s.sharedBY e u h, fun h => .inr h.symm⟩

theorem nonDesc (e : D G r 0 1) (nb : ¬D G r 0 3) :
    DSep (bar G {r 0}) {r 0} {r 3} ∅ := by
  refine sepBar s.inj ![False,False,D G r 2 3,True] (fun h => h) trivial ?_
  simp [four_all,at2,at3,nb]
  exact ⟨fun h _ => s.toA e (.inl h), s.afterYA e, s.afterY e⟩

theorem back (e : D G r 0 1) :
    DSep (under G {r 0}) {r 0} {r 1} {r 3} := by
  refine sepUnder s.inj (fun _ => True) ![True,False,False,H G r 0 3]
    trivial trivial (by simp) (fun h => h.mp trivial) ?_ ?_
  · simp [four_all,at2,at3,s.inj.eq_iff]
    exact ⟨⟨fun h => s.reverse (.inl h), fun h _ => s.afterY e h⟩, s.fromA e,
      fun d h => s.meetB e (.inr h) (.inl d)⟩
  · simp [four_all,at2,at3]
    exact ⟨⟨fun h => s.reverse (.inr h.symm), fun h => s.toA e (.inr h)⟩,
      ⟨fun h => s.reverse (.inr h), fun h k => s.collB (.inr k) (.inr h)⟩,
      ⟨fun h => s.toA e (.inr h.symm), fun h k => s.meetB e (.inr k) (.inr h)⟩,
      H.symm, fun h k => s.collB (.inr k) (.inr h.symm),
      fun h k => s.meetB e (.inr k) (.inr h.symm)⟩

theorem unconf (e : D G r 0 1) (b : D G r 0 3) :
    DSep (under G {r 0}) {r 0} {r 1} ∅ := by
  refine sepUnder s.inj ![True,True,False,False] ![True,False,False,False]
    trivial trivial (by simp) (fun h => h.mp trivial) ?_ ?_
  · simp [four_all,at2,at3]
    refine ⟨fun h => s.reverse (.inl h), ⟨s.fromA e, fun h => s.intoY e (.inl h)⟩,
      ?_, s.throughB b⟩
    intro h
    obtain ⟨ρ,hρ⟩ := s.ac
    exact (Wire.lt b hρ).not_ge (Wire.lt h hρ).le
  · simp [four_all,at2,at3]
    exact ⟨fun h => s.reverse (.inr h.symm), fun h => s.reverse (.inr h)⟩

theorem sepB (e : D G r 0 1) (b : D G r 0 3) :
    DSep G {r 3} {r 1} {r 0} := by
  refine colorSep s.inj ![True,True,False,True] ![False,True,False,False]
    trivial trivial (by simp; exact ⟨0,trivial,rfl⟩) (fun h => h.mpr trivial) ?_ ?_
  · simp [four_all,at2,at3,s.inj.eq_iff]
    exact ⟨⟨fun h => s.reverse (.inl h), s.afterY e⟩,
      ⟨s.fromA e, fun h => s.intoY e (.inl h), fun h => s.meetB e (.inl b) (.inl h)⟩,
      s.throughB b⟩
  · simp [four_all,at2,at3]
    exact ⟨fun h => s.reverse (.inr h.symm),
      ⟨fun h => s.reverse (.inr h), fun h => s.collB (.inl b) (.inr h)⟩,
      fun h => s.collB (.inl b) (.inr h.symm)⟩

end Sound

theorem necessary : Formula.Necessary F C := by
  intro n G ac r hr hv
  have s : Sound G r := ⟨ac,hr,hv⟩
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty, under_empty,
    insert_empty_eq]
  by_cases e : D G r 0 1
  · left
    refine ⟨s.sepA e, ?_⟩
    by_cases b : D G r 0 3
    · exact .inr ⟨s.unconf e b,s.sepB e b⟩
    · exact .inl ⟨s.nonDesc e b,s.back e⟩
  · exact .inr ⟨s.no_effect e,s.no_assoc e⟩

end


end IdTheory.Discovered.Shape53

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape53.F IdTheory.Discovered.Shape53.C :=
  IdTheory.Discovered.Shape53.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape53.F IdTheory.Discovered.Shape53.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape53.necessary

#print axioms IdTheory.Discovered.Shape53.necessary
