import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape40

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b) (sum_{t} P(t | b) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 ∅) (.sum {0} (.mul (.prob 0 {3}) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {Y} | {T, B} in G)) ∨ (¬(T ∈ An(Y) in G[bar A]) ∧ (({A} ⊥ {B} | {T} in G) ∨ ({Y} ⊥ {B} | {A, T} in G)) ∧ (({T} ⊥ {A} | {} in G) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]))))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [2] [1] [0, 3])) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[], []⟩ [1] [3] [2, 0])) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], [2]⟩ [2] [1] [0]))))))
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-
We prove necessity by combining two kinds of certificates.

* A set of paths and forks can realize a binary model. The lemmas ban0 through
  ban50 rule out specific sets under the hypothesis of validity.
* A coloring of the roles can certify a separation or non-ancestry from the
  absence of specific paths and forks. The cert lemmas give these implications.

The final resolution proof combines the implications. The only finite
calculations involving models are sums over binary values for fixed gates.
-/

-- Exact counts for the four roles and m independent fair bits. Each gate
-- yields a Bernoulli probability of 1/2 when true, and 1/4 otherwise.
section

abbrev Role := Fin 4
abbrev Bits (m : ℕ) := Fin m → Bool
abbrev Gate (m : ℕ) := Role → Bits 4 → Bits m → Bool
variable {m : ℕ}

def bs {α : Type} [Add α] (f : Bool → α) : α := f true + f false

def countBits : (k : ℕ) → (Bits k → ℕ) → ℕ
  | 0, f => f (fun _ => false)
  | k+1, f => bs fun b => countBits k (fun z => f (Fin.cons b z))

theorem countBits_eq (k : ℕ) (f : Bits k → ℕ) : countBits k f = ∑ x, f x := by
  induction k with
  | zero =>
    rw [countBits, Fintype.sum_unique]
    exact congrArg f (Subsingleton.elim _ _)
  | succ k ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => Bool)) f,
      Fintype.sum_prod_type, Fintype.sum_bool, countBits, bs, ih, ih]
    rfl

def wt (b v : Bool) : ℕ := if b then 2 else if v then 1 else 3

def total (p : Gate m) (act : Bool) (test : Bits 4 → Bool) : ℕ :=
  countBits 4 fun x => if test x then
    countBits m fun z =>
      let w := fun i => wt (p i x z) (x i)
      (if act then 1 else w 0) * w 1 * w 2 * w 3
    else 0

def prob (p : Gate m) (act : Bool) (test : Bits 4 → Bool) : ℚ :=
  (total p act test : ℚ) / (2^m * (if act then 64 else 256))

def calcF (p : Gate m) : ℚ :=
  let P := prob p false
  bs fun b => bs fun a =>
    (P (fun w => (w 2 == a) && w 0) / P (fun w => w 0)) *
    ((P (fun w => w 3 == b) / P (fun _ => true)) *
      bs fun t =>
        (P (fun w => (w 0 == t) && (w 3 == b)) / P (fun w => w 3 == b)) *
        (P (fun w => w 1 && (w 0 == t) && (w 2 == a) && (w 3 == b)) /
          P (fun w => (w 0 == t) && (w 2 == a) && (w 3 == b))))

def calcY (p : Gate m) : ℚ := prob p true (fun w => w 1 && w 0)

end

-- Passing validity to tables with zeros by mixing with uniform noise.

-- A local linear bound as the mixing parameter tends to zero from above.
def Stable (f : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, 0 < t → t < d → |f t - f 0| ≤ c * t

namespace Stable

variable {f g : ℝ → ℝ}

theorem const (x : ℝ) : Stable (fun _ => x) :=
  ⟨1, one_pos, 1, one_pos, fun t ht _ => by simp [ht.le]⟩

theorem add (hf : Stable f) (hg : Stable g) : Stable (fun t => f t + g t) := by
  obtain ⟨c,hc,d,hd,H⟩ := hf
  obtain ⟨a,ha,b,hb,K⟩ := hg
  refine ⟨c+a, add_pos hc ha, min d b, lt_min hd hb, fun t ht h => ?_⟩
  rw [add_sub_add_comm, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (H t ht (lt_min_iff.mp h).1)
    (K t ht (lt_min_iff.mp h).2))

theorem mul (hf : Stable f) (hg : Stable g) : Stable (fun t => f t * g t) := by
  obtain ⟨c,hc,d,hd,H⟩ := hf
  obtain ⟨a,ha,b,hb,K⟩ := hg
  refine ⟨c * (a + |g 0|) + |f 0| * a, add_pos_of_pos_of_nonneg
    (mul_pos hc (add_pos_of_pos_of_nonneg ha (abs_nonneg _)))
    (mul_nonneg (abs_nonneg _) ha.le), min (min d b) 1, lt_min (lt_min hd hb) one_pos,
    fun t ht h => ?_⟩
  obtain ⟨hdb,h1⟩ := lt_min_iff.mp h
  have hft := H t ht (lt_min_iff.mp hdb).1
  have hgt := K t ht (lt_min_iff.mp hdb).2
  have hv : |g t| ≤ a + |g 0| := by
    linarith [abs_sub_abs_le_abs_sub (g t) (g 0), mul_lt_mul_of_pos_left h1 ha]
  rw [show f t * g t - f 0 * g 0 = (f t - f 0) * g t + f 0 * (g t - g 0) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, add_mul, mul_right_comm c, mul_assoc |f 0|]
  exact add_le_add (mul_le_mul hft hv (abs_nonneg _) (mul_pos hc ht).le)
    (mul_le_mul_of_nonneg_left hgt (abs_nonneg _))

theorem inv (hf : Stable f) (h0 : 0 < f 0) : Stable (fun t => (f t)⁻¹) := by
  obtain ⟨c,hc,d,hd,H⟩ := hf
  have hp := half_pos h0
  refine ⟨c / (f 0 / 2 * f 0), div_pos hc (mul_pos hp h0),
    min d (f 0 / 2 / c), lt_min hd (div_pos hp hc), fun t ht h => ?_⟩
  obtain ⟨hd',ht'⟩ := lt_min_iff.mp h
  have hv := H t ht hd'
  have hl : f 0 / 2 < f t := by
    linarith [(lt_div_iff₀ hc).mp ht', (abs_le.mp hv).1]
  have ht0 := hp.trans hl
  dsimp only
  rw [← one_div, ← one_div, div_sub_div _ _ ht0.ne' h0.ne', one_mul, mul_one,
    abs_div, abs_sub_comm, abs_of_pos (mul_pos ht0 h0), div_mul_eq_mul_div]
  exact div_le_div₀ (mul_pos hc ht).le hv (mul_pos hp h0)
    (mul_le_mul_of_nonneg_right hl.le h0.le)

theorem div (hf : Stable f) (hg : Stable g) (h0 : 0 < g 0) :
    Stable (fun t => f t / g t) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv h0)

theorem sum {α : Type} (s : Finset α) (u : ℝ → α → ℝ)
    (h : ∀ i, Stable (fun t => u t i)) : Stable (fun t => ∑ i ∈ s, u t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const _
  | insert a s ha ih => simp only [sum_insert ha]; exact (h a).add ih

theorem prod {α : Type} (s : Finset α) (u : ℝ → α → ℝ)
    (h : ∀ i, Stable (fun t => u t i)) : Stable (fun t => ∏ i ∈ s, u t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact const _
  | insert a s ha ih => simp only [prod_insert ha]; exact (h a).mul ih

theorem agree (hf : Stable f) (hg : Stable g)
    (he : ∀ t : ℝ, 0 < t → t < 1 → f t = g t) : f 0 = g 0 := by
  obtain ⟨c,hc,d,hd,H⟩ := hf
  obtain ⟨a,ha,b,hb,K⟩ := hg
  by_contra h
  have hp := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨t,ht,hk⟩ := exists_between (lt_min (lt_min hd hb)
    (lt_min one_pos (div_pos hp (add_pos hc ha))))
  simp only [lt_min_iff] at hk
  have hv := H t ht hk.1.1
  rw [he t ht hk.2.1, abs_sub_comm] at hv
  linarith [abs_sub_le (f 0) (g t) (g 0), K t ht hk.1.2,
    (lt_div_iff₀ (add_pos hc ha)).mp hk.2.2]

end Stable

noncomputable section

variable {n : ℕ} {G : Graph (Fin n)} {r : Role → Fin n} {card : Fin n → ℕ}

abbrev Val (card : Fin n → ℕ) (i : Fin n) := Fin (card i)
abbrev Assign (card : Fin n → ℕ) := ∀ i, Val card i

structure Tab (G : Graph (Fin n)) (card : Fin n → ℕ) where
  f : ∀ i, Assign card → Val card i → ℝ
  loc : ∀ i x x', (∀ j ∈ G i, x j = x' j) → f i x = f i x'
  nn : ∀ i x v, 0 ≤ f i x v
  norm : ∀ i x, ∑ v, f i x v = 1

namespace Tab
variable (M : Tab G card)

def mix (t : ℝ) (i : Fin n) (x : Assign card) (v : Val card i) : ℝ :=
  (1-t) * M.f i x v + t * (card i : ℝ)⁻¹

def smoothed (t : ℝ) (ht : 0 < t) (ht' : t < 1) : Model G (Val card) where
  cpt := M.mix t
  local_ i x y e := by unfold mix; rw [M.loc i x y e]
  pos i x v := add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr ht'.le) (M.nn i x v))
    (mul_pos ht (inv_pos.mpr (Nat.cast_pos.mpr (Nat.zero_lt_of_lt v.isLt))))
  norm i x := by
    have hn : (card i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.zero_lt_of_lt (x i).isLt)).ne'
    simp only [mix, sum_add_distrib, ← mul_sum, M.norm, sum_const, card_univ, Val,
      Fintype.card_fin, nsmul_eq_mul]
    rw [mul_inv_cancel₀ hn]
    ring

def law (T : Fin n) (act : Bool) (t : ℝ) (x : Assign card) : ℝ :=
  ∏ i, if act = true ∧ i = T then 1 else M.mix t i x (x i)

theorem law_zero (T : Fin n) (act : Bool) (x : Assign card) :
    M.law T act 0 x = ∏ i, if act = true ∧ i = T then 1 else M.f i x (x i) := by
  simp [law, mix]

theorem continuousMarg (T : Fin n) (act : Bool) (S : Finset (Fin n)) (x : Assign card) :
    Stable (fun t => marg (M.law T act t) S x) := by
  unfold marg
  apply Stable.sum
  intro z
  unfold law
  apply Stable.prod
  intro i
  by_cases h : act = true ∧ i = T
  · simp only [ite_eq_left h]; exact Stable.const _
  simp only [ite_eq_right h, mix]
  have idt : Stable (fun t => t) :=
    ⟨1, one_pos, 1, one_pos, fun t ht _ => by simp [abs_of_pos ht]⟩
  have sub : Stable (fun t => 1 - t) :=
    ⟨1, one_pos, 1, one_pos, fun t ht _ => by simp [abs_of_pos ht]⟩
  exact (sub.mul (Stable.const _)).add (idt.mul (Stable.const _))

theorem extension (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (x : Assign card)
    (hp : ∀ (S : Finset (Fin n)), S ⊆ univ.image r →
      ∀ z, 0 < marg (M.law (r 0) false 0) S z) :
    (F.map r).eval (M.law (r 0) false 0) x =
      marg (M.law (r 0) true 0) {r 1, r 0} x := by
  refine Stable.agree (f := fun t => (F.map r).eval (M.law (r 0) false t) x)
    ?_ (M.continuousMarg (r 0) true {r 1, r 0} x) ?_
  · have hcond (i : Fin n) (s : Finset Role) (z : Assign card) :
        Stable (fun t => cond (M.law (r 0) false t) {i} (s.image r) z) :=
      (M.continuousMarg _ _ _ z).div (M.continuousMarg _ _ _ z)
        (hp _ (image_mono r (subset_univ s)) z)
    simp only [F, Formula.map, Formula.eval_sum, Formula.eval_mul, Formula.eval_prob]
    apply Stable.sum
    intro z
    apply Stable.mul (hcond _ _ z)
    apply Stable.mul (hcond _ _ z)
    apply Stable.sum
    intro w
    exact (hcond _ _ w).mul (hcond _ _ w)
  · intro t ht ht'
    have hj : M.law (r 0) false t = (M.smoothed t ht ht').joint := by
      funext z; simp [law, Model.joint, smoothed]
    rw [hj, hv card (M.smoothed t ht ht') x]
    unfold Model.effect marg
    rw [sum_filter, sum_filter]
    apply sum_congr rfl
    intro z _
    simp only [Model.doJoint, mem_singleton, forall_eq, mem_insert, forall_eq_or_imp]
    by_cases hy : z (r 1) = x (r 1)
    · by_cases ht0 : z (r 0) = x (r 0)
      · simp only [hy, ht0, and_self, ite_true, law, true_and, smoothed]
        rw [prod_ite, prod_const_one, one_mul]
        congr 1
        ext i
        simp
      · simp [hy, ht0]
    · simp [hy]

end Tab
end

-- Encoding canonical assignments. Each hidden node stores the role values
-- and latent bits available through paths with no internal role.

section
variable {n m : ℕ} {G : Graph (Fin n)} {r : Role → Fin n}

def Hidden (r : Role → Fin n) (i : Fin n) := ∀ a, i ≠ r a

-- A nonempty directed path with no internal role.
inductive Wire (G : Graph (Fin n)) (r : Role → Fin n) (u : Fin n) : Fin n → Prop
  | edge {v} : u ∈ G v → Wire G r u v
  | step {v w} : Wire G r u v → Hidden r v → v ∈ G w → Wire G r u w

def Arrow (G : Graph (Fin n)) (r : Role → Fin n) (a b : Role) := Wire G r (r a) (r b)
def Fork (G : Graph (Fin n)) (r : Role → Fin n) (a b : Role) :=
  ∃ i, Hidden r i ∧ Wire G r i (r a) ∧ Wire G r i (r b)

theorem Fork.flip {a b : Role} (e : Fork G r a b) : Fork G r b a := by
  obtain ⟨u,h,h1,h2⟩ := e
  exact ⟨u,h,h2,h1⟩

-- A routing request. Each random coordinate originates at a nonrole node.
structure Plan (G : Graph (Fin n)) (r : Role → Fin n) (p : Gate m) where
  inj : Function.Injective r
  src : Fin m → Fin n
  hid : ∀ j, Hidden r (src j)
  reads : ∀ (a : Role) (x y : Bits 4) (z w : Bits m),
    (∀ b, Arrow G r b a → x b = y b) →
    (∀ j, Wire G r (src j) (r a) → z j = w j) → p a x z = p a y w

abbrev Packet (m : ℕ) := Bits 4 × Bits m

structure Codec (r : Role → Fin n) (m : ℕ) (c : Fin n → ℕ) where
  vis : ∀ a, Bool ≃ Val c (r a)
  aux : ∀ i, Hidden r i → Packet m ≃ Val c i

theorem existsCodec (r : Role → Fin n) (m : ℕ) : ∃ c, Nonempty (Codec r m c) := by
  classical
  let c := fun i => if Hidden r i then Fintype.card (Packet m) else Fintype.card Bool
  refine ⟨c, ⟨⟨?_,?_⟩⟩⟩
  · intro a
    have hn : ¬ Hidden r (r a) := fun h => h a rfl
    unfold Val c
    rw [ite_eq_right hn]
    exact Fintype.equivFin _
  · intro i h
    unfold Val c
    rw [ite_eq_left h]
    exact Fintype.equivFin _

namespace Plan
open Classical
noncomputable section
variable {p : Gate m} {c : Fin n → ℕ} (P : Plan G r p) (E : Codec r m c)

def packet (i : Fin n) (x : Bits 4) (z : Bits m) : Packet m :=
  (fun a => if Wire G r (r a) i then x a else false,
   fun j => if P.src j = i ∨ Wire G r (P.src j) i then z j else false)

def pack (x : Bits 4) (z : Bits m) : Assign c := fun i =>
  if h : Hidden r i then E.aux i h (P.packet i x z)
  else
    let a := Function.invFun r i
    have he : r a = i := Function.invFun_eq (by
      by_contra hn
      exact h fun b hb => hn ⟨b,hb.symm⟩)
    he ▸ E.vis a (x a)

theorem pack_aux (i : Fin n) (h : Hidden r i) (x : Bits 4) (z : Bits m) :
    P.pack E x z i = E.aux i h (P.packet i x z) := by
  simp [pack, h]

theorem pack_vis (a : Role) (x : Bits 4) (z : Bits m) :
    P.pack E x z (r a) = E.vis a (x a) := by
  have hn : ¬ Hidden r (r a) := fun h => h a rfl
  have hu (b : Role) (e : r b = r a) : (e ▸ E.vis b (x b) : Val c (r a)) = E.vis a (x a) := by
    cases P.inj e
    rfl
  simp only [pack, dite_eq_right hn]
  apply hu

def obs (u : Assign c) : Bits 4 := fun a => (E.vis a).symm (u (r a))

def noise (u : Assign c) : Bits m :=
  fun j => ((E.aux (P.src j) (P.hid j)).symm (u (P.src j))).2 j

theorem obs_pack (x : Bits 4) (z : Bits m) : obs E (P.pack E x z) = x := by
  funext a
  simp [obs, pack_vis]

theorem noise_pack (x : Bits 4) (z : Bits m) : P.noise E (P.pack E x z) = z := by
  funext j
  simp [noise, pack_aux P E _ (P.hid j), packet]

theorem pack_inj : Function.Injective (fun q : Packet m => P.pack E q.1 q.2) := by
  intro q s h
  exact Prod.ext (by simpa only [obs_pack] using congrArg (obs E) h)
    (by simpa only [noise_pack] using congrArg (P.noise E) h)

theorem recvVis {x y : Bits 4} {z w : Bits m} {i : Fin n}
    (he : ∀ j ∈ G i, P.pack E x z j = P.pack E y w j)
    (a : Role) (h : Wire G r (r a) i) : x a = y a := by
  cases h with
  | edge h => exact (E.vis a).injective (by simpa only [pack_vis] using he _ h)
  | @step v _ h hv e =>
    have hk := he _ e
    rw [pack_aux P E v hv, pack_aux P E v hv] at hk
    simpa [packet,h] using congrFun (congrArg Prod.fst ((E.aux v hv).injective hk)) a

theorem recvBit {x y : Bits 4} {z w : Bits m} {i : Fin n}
    (he : ∀ j ∈ G i, P.pack E x z j = P.pack E y w j)
    (j : Fin m) (h : Wire G r (P.src j) i) : z j = w j := by
  obtain ⟨v,hv,e,ha⟩ : ∃ v, Hidden r v ∧ v ∈ G i ∧
      (P.src j = v ∨ Wire G r (P.src j) v) := by
    cases h with
    | edge h => exact ⟨_,P.hid j,h,.inl rfl⟩
    | step h hv e => exact ⟨_,hv,e,.inr h⟩
  have hk := he _ e
  rw [pack_aux P E v hv, pack_aux P E v hv] at hk
  simpa only [packet, ite_eq_left ha] using congrFun (congrArg Prod.snd ((E.aux v hv).injective hk)) j

end
end Plan
end

-- A hidden node samples only the bits sourced there. It copies incoming
-- signals, and fills all remaining coordinates with false.

namespace Plan
open Classical
noncomputable section
variable {n m : ℕ} {G : Graph (Fin n)} {r : Role → Fin n}
  {p : Gate m} {c : Fin n → ℕ} (P : Plan G r p) (E : Codec r m c)

def toss (i : Fin n) (j : Fin m) (w b : Bool) : ℝ :=
  if P.src j = i then 1/2 else if b = w then 1 else 0

def auxWt (i : Fin n) (s q : Packet m) : ℝ :=
  (if q.1 = s.1 then 1 else 0) * ∏ j, P.toss i j (s.2 j) (q.2 j)

theorem sum_auxWt (i : Fin n) (s : Packet m) :
    ∑ q, P.auxWt i s q = 1 := by
  have ht (j : Fin m) : ∑ b, P.toss i j (s.2 j) b = 1 := by
    unfold toss
    by_cases h : P.src j = i
    · simp only [h, ite_true, Fintype.sum_bool]; norm_num
    · simp [h]
  unfold auxWt
  rw [Fintype.sum_prod_type]
  simp
  rw [← Fintype.prod_sum (fun j b => P.toss i j (s.2 j) b)]
  simp only [ht,prod_const_one]

def row (i : Fin n) (x : Bits 4) (z : Bits m) : Val c i → ℝ :=
  if h : Hidden r i then fun v => P.auxWt i (P.packet i x z) ((E.aux i h).symm v)
  else
    let a := Function.invFun r i
    have he : r a = i := Function.invFun_eq (by
      by_contra hn
      exact h fun b hb => hn ⟨b,hb.symm⟩)
    he ▸ (fun v : Val c (r a) => (wt (p a x z) ((E.vis a).symm v) : ℝ) / 4)

theorem row_aux (i : Fin n) (h : Hidden r i) (x : Bits 4) (z : Bits m) :
    P.row E i x z = fun v => P.auxWt i (P.packet i x z) ((E.aux i h).symm v) := by
  simp [row,h]

theorem row_vis (a : Role) (x : Bits 4) (z : Bits m) :
    P.row E (r a) x z = fun v => (wt (p a x z) ((E.vis a).symm v) : ℝ) / 4 := by
  have hn : ¬ Hidden r (r a) := fun h => h a rfl
  have hu (b : Role) (e : r b = r a) :
      (e ▸ (fun v : Val c (r b) => (wt (p b x z) ((E.vis b).symm v) : ℝ) / 4) :
        Val c (r a) → ℝ) = fun v => (wt (p a x z) ((E.vis a).symm v) : ℝ) / 4 := by
    cases P.inj e
    rfl
  simp only [row, dite_eq_right hn]
  apply hu

theorem row_norm (i : Fin n) (x : Bits 4) (z : Bits m) : ∑ v, P.row E i x z v = 1 := by
  by_cases hi : Hidden r i
  · rw [row_aux P E i hi, Equiv.sum_comp (E.aux i hi).symm, sum_auxWt]
  · unfold Hidden at hi
    push Not at hi
    obtain ⟨a,rfl⟩ := hi
    rw [row_vis, ← Equiv.sum_comp (E.vis a), Fintype.sum_bool]
    simp only [Equiv.symm_apply_apply]
    cases p a x z <;> norm_num [wt]

theorem row_nn (i : Fin n) (x : Bits 4) (z : Bits m) (v : Val c i) :
    0 ≤ P.row E i x z v := by
  by_cases hi : Hidden r i
  · rw [row_aux P E i hi]
    unfold auxWt
    apply mul_nonneg
    · split <;> norm_num
    · apply prod_nonneg
      intro j _
      unfold toss
      split_ifs <;> norm_num
  · unfold Hidden at hi
    push Not at hi
    obtain ⟨a,rfl⟩ := hi
    rw [row_vis]
    exact div_nonneg (Nat.cast_nonneg _) (by norm_num)

theorem row_local (i : Fin n) (x y : Bits 4) (z w : Bits m)
    (e : ∀ j ∈ G i, P.pack E x z j = P.pack E y w j) :
    P.row E i x z = P.row E i y w := by
  by_cases hi : Hidden r i
  · rw [row_aux P E i hi, row_aux P E i hi]
    funext v
    unfold auxWt
    have h1 : (P.packet i x z).1 = (P.packet i y w).1 := by
      funext a
      by_cases h : Wire G r (r a) i
      · simp [packet,h,P.recvVis E e a h]
      · simp [packet,h]
    rw [h1]
    congr 1
    apply prod_congr rfl
    intro j _
    by_cases h : P.src j = i
    · simp [toss,h]
    by_cases k : Wire G r (P.src j) i
    · simp [packet,k,P.recvBit E e j k]
    · simp [packet,h,k]
  · unfold Hidden at hi
    push Not at hi
    obtain ⟨a,rfl⟩ := hi
    rw [row_vis, row_vis, P.reads a x y z w (P.recvVis E e) (P.recvBit E e)]

def compatible (i : Fin n) (u : Assign c) (s : Packet m) : Prop :=
  ∀ j ∈ G i, P.pack E s.1 s.2 j = u j

def pick (q : Packet m → Prop) : Packet m :=
  if h : ∃ s, q s then h.choose else (fun _ => false, fun _ => false)

def table : Tab G c where
  f i u := P.row E i (pick (P.compatible E i u)).1 (pick (P.compatible E i u)).2
  loc i u v e := by
    have he : P.compatible E i u = P.compatible E i v := by
      funext s
      exact propext (forall₂_congr fun j hj => by rw [e j hj])
    rw [he]
  nn _ _ _ := P.row_nn E _ _ _ _
  norm _ _ := P.row_norm E _ _ _

theorem table_eq (i : Fin n) (u : Assign c) (x : Bits 4) (z : Bits m)
    (e : ∀ j ∈ G i, P.pack E x z j = u j) :
    (P.table E).f i u = P.row E i x z := by
  have h : ∃ s, P.compatible E i u s := ⟨(x,z),e⟩
  have hs : P.compatible E i u (pick (P.compatible E i u)) := by
    rw [pick, dite_eq_left h]
    exact h.choose_spec
  exact P.row_local E i _ _ _ _ fun j hj => (hs j hj).trans (e j hj).symm

end
end Plan

-- Topological induction gives the support. On this support the hidden
-- factors multiply to 2^(-m), including after intervening at T.

namespace Plan
open Classical
noncomputable section
variable {n m : ℕ} {G : Graph (Fin n)} {r : Role → Fin n}
  {p : Gate m} {c : Fin n → ℕ} (P : Plan G r p) (E : Codec r m c)

theorem aux_equal {i : Fin n} {s q : Packet m} (h : P.auxWt i s q ≠ 0)
    (e : ∀ j, P.src j = i → s.2 j = q.2 j) : s = q := by
  unfold auxWt at h
  obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp h
  refine Prod.ext (by by_contra hn; exact h1 (ite_eq_right (Ne.symm hn))) ?_
  funext j
  by_cases hj : P.src j = i
  · exact e j hj
  have hn := prod_ne_zero_iff.mp h2 j (mem_univ _)
  by_contra hk
  exact hn (by simp [toss,hj,Ne.symm hk])

theorem support (hg : Acyclic G) (act : Bool) (u : Assign c)
    (h : (P.table E).law (r 0) act 0 u ≠ 0) :
    P.pack E (obs E u) (P.noise E u) = u := by
  rw [Tab.law_zero] at h
  obtain ⟨rank,hr⟩ := hg
  funext i
  induction i using WellFounded.induction (InvImage.wf rank Nat.lt_wfRel.wf) with
  | h i ih =>
    by_cases hi : Hidden r i
    · have hn := prod_ne_zero_iff.mp h i (mem_univ _)
      have he : ∀ j ∈ G i, P.pack E (obs E u) (P.noise E u) j = u j :=
        fun j hj => ih j (hr _ _ hj)
      rw [ite_eq_right (fun ha => hi 0 ha.2), P.table_eq E i u _ _ he, P.row_aux E i hi] at hn
      rw [P.pack_aux E i hi]
      apply (E.aux i hi).eq_symm_apply.mp
      apply P.aux_equal hn
      intro j hj
      subst i
      simp [packet,noise]
    · unfold Hidden at hi
      push Not at hi
      obtain ⟨a,rfl⟩ := hi
      simp [pack_vis, obs]

def coinWt (i : Fin n) : ℝ := ∏ j, if P.src j = i then (1:ℝ)/2 else 1

theorem coin_prod : ∏ i ∈ univ \ univ.image r, P.coinWt i = 1 / (2:ℝ)^m := by
  have hc : ∏ i, P.coinWt i = 1 / (2:ℝ)^m := by
    unfold coinWt
    rw [prod_comm]
    simp
  rw [← hc]
  apply prod_subset (subset_univ _)
  intro i _ hi
  have hr : i ∈ univ.image r := by simpa using hi
  obtain ⟨a,_,rfl⟩ := mem_image.mp hr
  simp [coinWt, fun j => P.hid j a]

def raw (p : Gate m) (act : Bool) (x : Bits 4) (z : Bits m) : ℕ :=
  let w := fun i => wt (p i x z) (x i)
  (if act then 1 else w 0) * w 1 * w 2 * w 3

def denom (m : ℕ) (act : Bool) : ℝ := 2^m * (if act then 64 else 256)

theorem packed_mass (act : Bool) (x : Bits 4) (z : Bits m) :
    (P.table E).law (r 0) act 0 (P.pack E x z) =
      (raw p act x z : ℝ) / denom m act := by
  rw [Tab.law_zero]
  let f := fun i => if act = true ∧ i = r 0 then (1:ℝ) else
    (P.table E).f i (P.pack E x z) (P.pack E x z i)
  have ha (i : Fin n) (hi : i ∈ univ \ univ.image r) : f i = P.coinWt i := by
    have hh : Hidden r i := fun a e => (mem_sdiff.mp hi).2 (mem_image.mpr ⟨a,mem_univ _,e.symm⟩)
    unfold f
    rw [ite_eq_right (fun h => hh 0 h.2), P.table_eq E i _ x z (fun _ _ => rfl),
      P.row_aux E i hh, P.pack_aux E i hh]
    simp [auxWt, toss, coinWt]
  have hv (a : Role) : f (r a) = if act = true ∧ a = 0 then (1:ℝ)
      else (wt (p a x z) (x a) : ℝ) / 4 := by
    unfold f
    simp only [P.inj.eq_iff, P.table_eq E (r a) _ x z (fun _ _ => rfl),
      P.row_vis, P.pack_vis, Equiv.symm_apply_apply]
  rw [← prod_sdiff (f := f) (subset_univ (univ.image r)), prod_congr rfl ha, coin_prod,
    prod_image P.inj.injOn, Fin.prod_univ_four, hv, hv, hv, hv]
  cases act <;> norm_num [raw,denom,div_eq_mul_inv] <;> ring

theorem packed_pos (x : Bits 4) (z : Bits m) :
    0 < (P.table E).law (r 0) false 0 (P.pack E x z) := by
  rw [packed_mass]
  have hw (i : Role) : 0 < wt (p i x z) (x i) := by unfold wt; split_ifs <;> decide
  apply div_pos
  · exact Nat.cast_pos.mpr (mul_pos (mul_pos (mul_pos (hw 0) (hw 1)) (hw 2)) (hw 3))
  · exact mul_pos (pow_pos (by norm_num) _) (by norm_num)

theorem margin_pos (S : Finset (Fin n)) (hs : S ⊆ univ.image r) (u : Assign c) :
    0 < marg ((P.table E).law (r 0) false 0) S u := by
  unfold marg
  apply sum_pos'
  · intro v _
    rw [Tab.law_zero]
    simp only [Bool.false_eq_true, false_and, ite_false]
    exact prod_nonneg fun _ _ => (P.table E).nn _ _ _
  · refine ⟨P.pack E (obs E u) (fun _ => false), ?_,
      P.packed_pos E _ _⟩
    simp only [mem_filter,mem_univ,true_and]
    intro i hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp (hs hi)
    simp [pack_vis, obs]

theorem margin (hg : Acyclic G) (act : Bool) (S : Finset (Fin n)) (u : Assign c)
    (test : Bits 4 → Bool)
    (he : ∀ x z, (∀ i ∈ S, P.pack E x z i = u i) ↔ test x = true) :
    marg ((P.table E).law (r 0) act 0) S u = (prob p act test : ℝ) := by
  let g := fun v : Assign c => if ∀ i ∈ S, v i = u i then
    (P.table E).law (r 0) act 0 v else 0
  have hzero (v : Assign c) (h : v ∉ Set.range (fun q : Packet m => P.pack E q.1 q.2)) :
      g v = 0 := by
    unfold g
    split
    · by_contra hn
      exact h ⟨(obs E v,P.noise E v),P.support E hg act v hn⟩
    · rfl
  unfold marg
  rw [sum_filter]
  trans ∑ v, g v
  · apply sum_congr rfl
    intro v _
    unfold g
    split_ifs <;> rfl
  rw [← Fintype.sum_of_injective _ (P.pack_inj E)
      (fun q => g (P.pack E q.1 q.2)) g hzero (fun _ => rfl), Fintype.sum_prod_type]
  unfold prob total
  rw [Rat.cast_div, Rat.cast_natCast, countBits_eq, Nat.cast_sum, sum_div]
  apply sum_congr rfl
  intro x _
  have hd : ((2^m * (if act then 64 else 256) : ℚ) : ℝ) = denom m act := by
    cases act <;> simp [denom] <;> exact (map_pow (Rat.castHom ℝ) 2 m).trans (by simp)
  rw [hd]
  simp only [g, he, packed_mass]
  by_cases hx : test x = true
  · simp only [hx, ite_true, countBits_eq, Nat.cast_sum, sum_div]; rfl
  · simp [hx]

end
end Plan

-- Convert the two sums and their conditioning events to the exact counts.

namespace Plan
noncomputable section
variable {n m : ℕ} {G : Graph (Fin n)} {r : Role → Fin n}
  {p : Gate m} {c : Fin n → ℕ} (P : Plan G r p) (E : Codec r m c)

theorem sum_bits {α : Type} [Fintype α] (e : Bool ≃ α)
    {f : α → ℝ} {g : Bool → ℚ} (h : ∀ b, f (e b) = (g b : ℝ)) :
    (∑ v, f v) = ((bs g : ℚ) : ℝ) := by
  rw [← Equiv.sum_comp e, Fintype.sum_bool, h, h, bs, Rat.cast_add]

theorem sum_one {i : Fin n} (u : Assign c) (f : Assign c → ℝ) :
    (∑ z ∈ off {i} u, f z) = ∑ v, f (Function.update u i v) := by
  rw [show ({i} : Finset _) = insert i ∅ by simp, sum_off_insert (notMem_empty i),
    off_empty, sum_singleton]

theorem sum_two {i j : Fin n} (hn : i ≠ j) (u : Assign c) (f : Assign c → ℝ) :
    (∑ z ∈ off {i,j} u, f z) =
    ∑ v, ∑ w, f (Function.update (Function.update u j v) i w) := by
  rw [sum_off_insert (show i ∉ ({j} : Finset _) by simp [hn]), sum_one]

theorem eval_sum_off (f : Assign c → ℝ) (S : Finset (Fin n)) (A : Formula (Fin n)) (u : Assign c) :
    (Formula.sum S A).eval f u = ∑ z ∈ off S u, A.eval f z := rfl

theorem eval_shape (hg : Acyclic G) (u : Assign c) (ht : u (r 0) = E.vis 0 true)
    (hy : u (r 1) = E.vis 1 true) :
    (F.map r).eval ((P.table E).law (r 0) false 0) u = (calcF p : ℝ) := by
  have hn {a b : Role} (h : a ≠ b) : r a ≠ r b := P.inj.ne h
  have n02 := hn (a:=0) (b:=2) (by decide)
  have n03 := hn (a:=0) (b:=3) (by decide)
  have n12 := hn (a:=1) (b:=2) (by decide)
  have n13 := hn (a:=1) (b:=3) (by decide)
  have n10 := hn (a:=1) (b:=0) (by decide)
  have n23 := hn (a:=2) (b:=3) (by decide)
  simp only [F, Formula.map, image_insert, image_singleton, image_empty,
    eval_sum_off, Formula.eval_mul, Formula.eval_prob, calcF]
  rw [sum_two n23]
  apply sum_bits (E.vis 3)
  intro b
  apply sum_bits (E.vis 2)
  intro a
  simp only [cond, singleton_union, Rat.cast_mul, Rat.cast_div, sum_one]
  congr 1
  · congr 1 <;> apply P.margin E hg <;> intro x z <;>
      simp [pack_vis, Function.update_of_ne n02, Function.update_of_ne n03, ht]
  congr 1
  · congr 1 <;> apply P.margin E hg <;> intro x z <;>
      simp [pack_vis, Function.update_of_ne n23.symm]
  apply sum_bits (E.vis 0)
  intro t
  simp only [Rat.cast_mul, Rat.cast_div]
  congr 1 <;> congr 1 <;> apply P.margin E hg <;> intro x z <;>
    simp [pack_vis, Function.update_of_ne n23.symm, Function.update_of_ne n02.symm,
      Function.update_of_ne n03.symm, Function.update_of_ne n10, Function.update_of_ne n12,
      Function.update_of_ne n13, hy, and_assoc]

theorem agree (hg : Acyclic G) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (P : Plan G r p) : calcF p = calcY p := by
  obtain ⟨c,⟨E⟩⟩ := existsCodec r m
  let u := P.pack E (fun _ => true) (fun _ => false)
  have he := (P.table E).extension hv u (P.margin_pos E)
  rw [P.eval_shape E hg u (P.pack_vis E 0 _ _) (P.pack_vis E 1 _ _)] at he
  apply Rat.cast_injective (α := ℝ)
  rw [he]
  unfold calcY
  apply P.margin E hg
  intro x z
  simp [u,pack_vis]

end
end Plan

-- Forbidden collections of paths and forks. The order of the gate outputs
-- is T, Y, A, B. The gap is tested at t = y = true.

theorem four : ∀ a : Role, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide

section
variable {n : ℕ} {G : Graph (Fin n)} {r : Role → Fin n}

def gate0 : Gate 0 := fun a x _ => ![false, x 0, false, false] a

theorem ban0 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 0 1) := by
  intro d01
  have gap : calcF gate0 ≠ calcY gate0 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, (fun i => Fin.elim0 i), ?_, ?_⟩)
  · exact fun i => Fin.elim0 i
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · rfl
    · change (x 0) = (y 0)
      rw [hx 0 d01]
    · rfl
    · rfl

def gate1 : Gate 0 := fun a x _ => ![false, false, x 0 || x 1, false] a

theorem ban1 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 0 2 ∧ Arrow G r 1 2) := by
  rintro ⟨d02, d12⟩
  have gap : calcF gate1 ≠ calcY gate1 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, (fun i => Fin.elim0 i), ?_, ?_⟩)
  · exact fun i => Fin.elim0 i
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · change (x 0 || x 1) = (y 0 || y 1)
      rw [hx 0 d02, hx 1 d12]
    · rfl

def gate2 : Gate 1 := fun a x z => ![false, z 0, x 0 || z 0, false] a

theorem ban2 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 0 2 ∧ Fork G r 1 2) := by
  rintro ⟨d02, h12⟩
  obtain ⟨u0,hu0,u0a,u0b⟩ := h12
  have gap : calcF gate2 ≠ calcY gate2 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, ![u0], ?_, ?_⟩)
  · simp only [Fin.forall_fin_succ]
    exact ⟨hu0, fun i => Fin.elim0 i⟩
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · rfl
    · change (z 0) = (w 0)
      rw [hz 0 u0a]
    · change (x 0 || z 0) = (y 0 || w 0)
      rw [hx 0 d02, hz 0 u0b]
    · rfl

def gate3 : Gate 0 := fun a x _ => ![false, x 3, false, x 0] a

theorem ban3 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 0 3 ∧ Arrow G r 3 1) := by
  rintro ⟨d03, d31⟩
  have gap : calcF gate3 ≠ calcY gate3 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, (fun i => Fin.elim0 i), ?_, ?_⟩)
  · exact fun i => Fin.elim0 i
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · rfl
    · change (x 3) = (y 3)
      rw [hx 3 d31]
    · rfl
    · change (x 0) = (y 0)
      rw [hx 0 d03]

def gate4 : Gate 0 := fun a x _ => ![x 1, false, x 1, false] a

theorem ban4 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 1 0 ∧ Arrow G r 1 2) := by
  rintro ⟨d10, d12⟩
  have gap : calcF gate4 ≠ calcY gate4 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, (fun i => Fin.elim0 i), ?_, ?_⟩)
  · exact fun i => Fin.elim0 i
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · change (x 1) = (y 1)
      rw [hx 1 d10]
    · rfl
    · change (x 1) = (y 1)
      rw [hx 1 d12]
    · rfl

def gate5 : Gate 0 := fun a x _ => ![x 1 || x 2, false, false, false] a

theorem ban5 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 1 0 ∧ Arrow G r 2 0) := by
  rintro ⟨d10, d20⟩
  have gap : calcF gate5 ≠ calcY gate5 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, (fun i => Fin.elim0 i), ?_, ?_⟩)
  · exact fun i => Fin.elim0 i
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · change (x 1 || x 2) = (y 1 || y 2)
      rw [hx 1 d10, hx 2 d20]
    · rfl
    · rfl
    · rfl

def gate6 : Gate 0 := fun a x _ => ![x 1, x 2, false, false] a

theorem ban6 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 1 0 ∧ Arrow G r 2 1) := by
  rintro ⟨d10, d21⟩
  have gap : calcF gate6 ≠ calcY gate6 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, (fun i => Fin.elim0 i), ?_, ?_⟩)
  · exact fun i => Fin.elim0 i
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · change (x 1) = (y 1)
      rw [hx 1 d10]
    · change (x 2) = (y 2)
      rw [hx 2 d21]
    · rfl
    · rfl

def gate7 : Gate 1 := fun a x z => ![x 1 || z 0, false, z 0, false] a

theorem ban7 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 1 0 ∧ Fork G r 0 2) := by
  rintro ⟨d10, h02⟩
  obtain ⟨u0,hu0,u0a,u0b⟩ := h02
  have gap : calcF gate7 ≠ calcY gate7 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, ![u0], ?_, ?_⟩)
  · simp only [Fin.forall_fin_succ]
    exact ⟨hu0, fun i => Fin.elim0 i⟩
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · change (x 1 || z 0) = (y 1 || w 0)
      rw [hx 1 d10, hz 0 u0a]
    · rfl
    · change (z 0) = (w 0)
      rw [hz 0 u0b]
    · rfl

def gate8 : Gate 1 := fun a x z => ![x 1, z 0, z 0, false] a

theorem ban8 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 1 0 ∧ Fork G r 1 2) := by
  rintro ⟨d10, h12⟩
  obtain ⟨u0,hu0,u0a,u0b⟩ := h12
  have gap : calcF gate8 ≠ calcY gate8 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, ![u0], ?_, ?_⟩)
  · simp only [Fin.forall_fin_succ]
    exact ⟨hu0, fun i => Fin.elim0 i⟩
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · change (x 1) = (y 1)
      rw [hx 1 d10]
    · change (z 0) = (w 0)
      rw [hz 0 u0a]
    · change (z 0) = (w 0)
      rw [hz 0 u0b]
    · rfl

def gate9 : Gate 0 := fun a x _ => ![false, false, x 1, x 1] a

theorem ban9 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 1 2 ∧ Arrow G r 1 3) := by
  rintro ⟨d12, d13⟩
  have gap : calcF gate9 ≠ calcY gate9 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, (fun i => Fin.elim0 i), ?_, ?_⟩)
  · exact fun i => Fin.elim0 i
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · change (x 1) = (y 1)
      rw [hx 1 d12]
    · change (x 1) = (y 1)
      rw [hx 1 d13]

def gate10 : Gate 0 := fun a x _ => ![x 2, false, x 1, false] a

theorem ban10 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 1 2 ∧ Arrow G r 2 0) := by
  rintro ⟨d12, d20⟩
  have gap : calcF gate10 ≠ calcY gate10 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, (fun i => Fin.elim0 i), ?_, ?_⟩)
  · exact fun i => Fin.elim0 i
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · change (x 2) = (y 2)
      rw [hx 2 d20]
    · rfl
    · change (x 1) = (y 1)
      rw [hx 1 d12]
    · rfl

def gate11 : Gate 0 := fun a x _ => ![false, x 3, x 1, false] a

theorem ban11 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 1 2 ∧ Arrow G r 3 1) := by
  rintro ⟨d12, d31⟩
  have gap : calcF gate11 ≠ calcY gate11 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, (fun i => Fin.elim0 i), ?_, ?_⟩)
  · exact fun i => Fin.elim0 i
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · rfl
    · change (x 3) = (y 3)
      rw [hx 3 d31]
    · change (x 1) = (y 1)
      rw [hx 1 d12]
    · rfl

def gate12 : Gate 0 := fun a x _ => ![false, false, x 1 || x 3, false] a

theorem ban12 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 1 2 ∧ Arrow G r 3 2) := by
  rintro ⟨d12, d32⟩
  have gap : calcF gate12 ≠ calcY gate12 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, (fun i => Fin.elim0 i), ?_, ?_⟩)
  · exact fun i => Fin.elim0 i
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · change (x 1 || x 3) = (y 1 || y 3)
      rw [hx 1 d12, hx 3 d32]
    · rfl

def gate13 : Gate 1 := fun a x z => ![z 0, z 0, x 1, false] a

theorem ban13 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 1 2 ∧ Fork G r 0 1) := by
  rintro ⟨d12, h01⟩
  obtain ⟨u0,hu0,u0a,u0b⟩ := h01
  have gap : calcF gate13 ≠ calcY gate13 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, ![u0], ?_, ?_⟩)
  · simp only [Fin.forall_fin_succ]
    exact ⟨hu0, fun i => Fin.elim0 i⟩
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · change (z 0) = (w 0)
      rw [hz 0 u0a]
    · change (z 0) = (w 0)
      rw [hz 0 u0b]
    · change (x 1) = (y 1)
      rw [hx 1 d12]
    · rfl

def gate14 : Gate 1 := fun a x z => ![z 0, false, x 1 || z 0, false] a

theorem ban14 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 1 2 ∧ Fork G r 0 2) := by
  rintro ⟨d12, h02⟩
  obtain ⟨u0,hu0,u0a,u0b⟩ := h02
  have gap : calcF gate14 ≠ calcY gate14 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, ![u0], ?_, ?_⟩)
  · simp only [Fin.forall_fin_succ]
    exact ⟨hu0, fun i => Fin.elim0 i⟩
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · change (z 0) = (w 0)
      rw [hz 0 u0a]
    · rfl
    · change (x 1 || z 0) = (y 1 || w 0)
      rw [hx 1 d12, hz 0 u0b]
    · rfl

def gate15 : Gate 1 := fun a x z => ![false, z 0, x 1, z 0] a

theorem ban15 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 1 2 ∧ Fork G r 1 3) := by
  rintro ⟨d12, h13⟩
  obtain ⟨u0,hu0,u0a,u0b⟩ := h13
  have gap : calcF gate15 ≠ calcY gate15 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, ![u0], ?_, ?_⟩)
  · simp only [Fin.forall_fin_succ]
    exact ⟨hu0, fun i => Fin.elim0 i⟩
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · rfl
    · change (z 0) = (w 0)
      rw [hz 0 u0a]
    · change (x 1) = (y 1)
      rw [hx 1 d12]
    · change (z 0) = (w 0)
      rw [hz 0 u0b]

def gate16 : Gate 1 := fun a x z => ![false, false, x 1 || z 0, z 0] a

theorem ban16 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 1 2 ∧ Fork G r 2 3) := by
  rintro ⟨d12, h23⟩
  obtain ⟨u0,hu0,u0a,u0b⟩ := h23
  have gap : calcF gate16 ≠ calcY gate16 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, ![u0], ?_, ?_⟩)
  · simp only [Fin.forall_fin_succ]
    exact ⟨hu0, fun i => Fin.elim0 i⟩
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · change (x 1 || z 0) = (y 1 || w 0)
      rw [hx 1 d12, hz 0 u0a]
    · change (z 0) = (w 0)
      rw [hz 0 u0b]

def gate17 : Gate 0 := fun a x _ => ![false, x 2, false, x 1] a

theorem ban17 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 1 3 ∧ Arrow G r 2 1) := by
  rintro ⟨d13, d21⟩
  have gap : calcF gate17 ≠ calcY gate17 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, (fun i => Fin.elim0 i), ?_, ?_⟩)
  · exact fun i => Fin.elim0 i
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · rfl
    · change (x 2) = (y 2)
      rw [hx 2 d21]
    · rfl
    · change (x 1) = (y 1)
      rw [hx 1 d13]

def gate18 : Gate 0 := fun a x _ => ![false, false, false, x 1 || x 2] a

theorem ban18 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 1 3 ∧ Arrow G r 2 3) := by
  rintro ⟨d13, d23⟩
  have gap : calcF gate18 ≠ calcY gate18 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, (fun i => Fin.elim0 i), ?_, ?_⟩)
  · exact fun i => Fin.elim0 i
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · change (x 1 || x 2) = (y 1 || y 2)
      rw [hx 1 d13, hx 2 d23]

def gate19 : Gate 1 := fun a x z => ![false, z 0, z 0, x 1] a

theorem ban19 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 1 3 ∧ Fork G r 1 2) := by
  rintro ⟨d13, h12⟩
  obtain ⟨u0,hu0,u0a,u0b⟩ := h12
  have gap : calcF gate19 ≠ calcY gate19 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, ![u0], ?_, ?_⟩)
  · simp only [Fin.forall_fin_succ]
    exact ⟨hu0, fun i => Fin.elim0 i⟩
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · rfl
    · change (z 0) = (w 0)
      rw [hz 0 u0a]
    · change (z 0) = (w 0)
      rw [hz 0 u0b]
    · change (x 1) = (y 1)
      rw [hx 1 d13]

def gate20 : Gate 1 := fun a x z => ![false, false, z 0, x 1 || z 0] a

theorem ban20 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 1 3 ∧ Fork G r 2 3) := by
  rintro ⟨d13, h23⟩
  obtain ⟨u0,hu0,u0a,u0b⟩ := h23
  have gap : calcF gate20 ≠ calcY gate20 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, ![u0], ?_, ?_⟩)
  · simp only [Fin.forall_fin_succ]
    exact ⟨hu0, fun i => Fin.elim0 i⟩
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · change (z 0) = (w 0)
      rw [hz 0 u0a]
    · change (x 1 || z 0) = (y 1 || w 0)
      rw [hx 1 d13, hz 0 u0b]

def gate21 : Gate 0 := fun a x _ => ![x 2, x 2, false, false] a

theorem ban21 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 2 0 ∧ Arrow G r 2 1) := by
  rintro ⟨d20, d21⟩
  have gap : calcF gate21 ≠ calcY gate21 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, (fun i => Fin.elim0 i), ?_, ?_⟩)
  · exact fun i => Fin.elim0 i
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · change (x 2) = (y 2)
      rw [hx 2 d20]
    · change (x 2) = (y 2)
      rw [hx 2 d21]
    · rfl
    · rfl

def gate22 : Gate 1 := fun a x z => ![x 2 || z 0, z 0, false, false] a

theorem ban22 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 2 0 ∧ Fork G r 0 1) := by
  rintro ⟨d20, h01⟩
  obtain ⟨u0,hu0,u0a,u0b⟩ := h01
  have gap : calcF gate22 ≠ calcY gate22 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, ![u0], ?_, ?_⟩)
  · simp only [Fin.forall_fin_succ]
    exact ⟨hu0, fun i => Fin.elim0 i⟩
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · change (x 2 || z 0) = (y 2 || w 0)
      rw [hx 2 d20, hz 0 u0a]
    · change (z 0) = (w 0)
      rw [hz 0 u0b]
    · rfl
    · rfl

def gate23 : Gate 1 := fun a x z => ![x 2, z 0, z 0, false] a

theorem ban23 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 2 0 ∧ Fork G r 1 2) := by
  rintro ⟨d20, h12⟩
  obtain ⟨u0,hu0,u0a,u0b⟩ := h12
  have gap : calcF gate23 ≠ calcY gate23 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, ![u0], ?_, ?_⟩)
  · simp only [Fin.forall_fin_succ]
    exact ⟨hu0, fun i => Fin.elim0 i⟩
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · change (x 2) = (y 2)
      rw [hx 2 d20]
    · change (z 0) = (w 0)
      rw [hz 0 u0a]
    · change (z 0) = (w 0)
      rw [hz 0 u0b]
    · rfl

def gate24 : Gate 1 := fun a x z => ![z 0, x 2, z 0, false] a

theorem ban24 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 2 1 ∧ Fork G r 0 2) := by
  rintro ⟨d21, h02⟩
  obtain ⟨u0,hu0,u0a,u0b⟩ := h02
  have gap : calcF gate24 ≠ calcY gate24 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, ![u0], ?_, ?_⟩)
  · simp only [Fin.forall_fin_succ]
    exact ⟨hu0, fun i => Fin.elim0 i⟩
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · change (z 0) = (w 0)
      rw [hz 0 u0a]
    · change (x 2) = (y 2)
      rw [hx 2 d21]
    · change (z 0) = (w 0)
      rw [hz 0 u0b]
    · rfl

def gate25 : Gate 1 := fun a x z => ![false, z 0, false, x 2 || z 0] a

theorem ban25 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 2 3 ∧ Fork G r 1 3) := by
  rintro ⟨d23, h13⟩
  obtain ⟨u0,hu0,u0a,u0b⟩ := h13
  have gap : calcF gate25 ≠ calcY gate25 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, ![u0], ?_, ?_⟩)
  · simp only [Fin.forall_fin_succ]
    exact ⟨hu0, fun i => Fin.elim0 i⟩
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · rfl
    · change (z 0) = (w 0)
      rw [hz 0 u0a]
    · rfl
    · change (x 2 || z 0) = (y 2 || w 0)
      rw [hx 2 d23, hz 0 u0b]

def gate26 : Gate 1 := fun a x z => ![false, z 0, x 3 || z 0, false] a

theorem ban26 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 3 2 ∧ Fork G r 1 2) := by
  rintro ⟨d32, h12⟩
  obtain ⟨u0,hu0,u0a,u0b⟩ := h12
  have gap : calcF gate26 ≠ calcY gate26 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, ![u0], ?_, ?_⟩)
  · simp only [Fin.forall_fin_succ]
    exact ⟨hu0, fun i => Fin.elim0 i⟩
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · rfl
    · change (z 0) = (w 0)
      rw [hz 0 u0a]
    · change (x 3 || z 0) = (y 3 || w 0)
      rw [hx 3 d32, hz 0 u0b]
    · rfl

def gate27 : Gate 2 := fun a _ z => ![z 0 || z 1, z 0, z 1, false] a

theorem ban27 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Fork G r 0 1 ∧ Fork G r 0 2) := by
  rintro ⟨h01, h02⟩
  obtain ⟨u0,hu0,u0a,u0b⟩ := h01
  obtain ⟨u1,hu1,u1a,u1b⟩ := h02
  have gap : calcF gate27 ≠ calcY gate27 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, ![u0, u1], ?_, ?_⟩)
  · simp only [Fin.forall_fin_succ]
    exact ⟨hu0, hu1, fun i => Fin.elim0 i⟩
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · change (z 0 || z 1) = (w 0 || w 1)
      rw [hz 0 u0a, hz 1 u1a]
    · change (z 0) = (w 0)
      rw [hz 0 u0b]
    · change (z 1) = (w 1)
      rw [hz 1 u1b]
    · rfl

def gate28 : Gate 2 := fun a _ z => ![z 0, z 1, z 0 || z 1, false] a

theorem ban28 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Fork G r 0 2 ∧ Fork G r 1 2) := by
  rintro ⟨h02, h12⟩
  obtain ⟨u0,hu0,u0a,u0b⟩ := h02
  obtain ⟨u1,hu1,u1a,u1b⟩ := h12
  have gap : calcF gate28 ≠ calcY gate28 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, ![u0, u1], ?_, ?_⟩)
  · simp only [Fin.forall_fin_succ]
    exact ⟨hu0, hu1, fun i => Fin.elim0 i⟩
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · change (z 0) = (w 0)
      rw [hz 0 u0a]
    · change (z 1) = (w 1)
      rw [hz 1 u1a]
    · change (z 0 || z 1) = (w 0 || w 1)
      rw [hz 0 u0b, hz 1 u1b]
    · rfl

def gate29 : Gate 2 := fun a _ z => ![false, z 0, z 0 || z 1, z 1] a

theorem ban29 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Fork G r 1 2 ∧ Fork G r 2 3) := by
  rintro ⟨h12, h23⟩
  obtain ⟨u0,hu0,u0a,u0b⟩ := h12
  obtain ⟨u1,hu1,u1a,u1b⟩ := h23
  have gap : calcF gate29 ≠ calcY gate29 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, ![u0, u1], ?_, ?_⟩)
  · simp only [Fin.forall_fin_succ]
    exact ⟨hu0, hu1, fun i => Fin.elim0 i⟩
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · rfl
    · change (z 0) = (w 0)
      rw [hz 0 u0a]
    · change (z 0 || z 1) = (w 0 || w 1)
      rw [hz 0 u0b, hz 1 u1a]
    · change (z 1) = (w 1)
      rw [hz 1 u1b]

def gate30 : Gate 2 := fun a _ z => ![false, z 0, z 1, z 0 || z 1] a

theorem ban30 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Fork G r 1 3 ∧ Fork G r 2 3) := by
  rintro ⟨h13, h23⟩
  obtain ⟨u0,hu0,u0a,u0b⟩ := h13
  obtain ⟨u1,hu1,u1a,u1b⟩ := h23
  have gap : calcF gate30 ≠ calcY gate30 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, ![u0, u1], ?_, ?_⟩)
  · simp only [Fin.forall_fin_succ]
    exact ⟨hu0, hu1, fun i => Fin.elim0 i⟩
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · rfl
    · change (z 0) = (w 0)
      rw [hz 0 u0a]
    · change (z 1) = (w 1)
      rw [hz 1 u1a]
    · change (z 0 || z 1) = (w 0 || w 1)
      rw [hz 0 u0b, hz 1 u1b]

def gate31 : Gate 0 := fun a x _ => ![false, x 3, x 0, x 2] a

theorem ban31 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 0 2 ∧ Arrow G r 2 3 ∧ Arrow G r 3 1) := by
  rintro ⟨d02, d23, d31⟩
  have gap : calcF gate31 ≠ calcY gate31 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, (fun i => Fin.elim0 i), ?_, ?_⟩)
  · exact fun i => Fin.elim0 i
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · rfl
    · change (x 3) = (y 3)
      rw [hx 3 d31]
    · change (x 0) = (y 0)
      rw [hx 0 d02]
    · change (x 2) = (y 2)
      rw [hx 2 d23]

def gate32 : Gate 1 := fun a x z => ![x 1 || z 0, false, false, x 2 || z 0] a

theorem ban32 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 1 0 ∧ Arrow G r 2 3 ∧ Fork G r 0 3) := by
  rintro ⟨d10, d23, h03⟩
  obtain ⟨u0,hu0,u0a,u0b⟩ := h03
  have gap : calcF gate32 ≠ calcY gate32 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, ![u0], ?_, ?_⟩)
  · simp only [Fin.forall_fin_succ]
    exact ⟨hu0, fun i => Fin.elim0 i⟩
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · change (x 1 || z 0) = (y 1 || w 0)
      rw [hx 1 d10, hz 0 u0a]
    · rfl
    · rfl
    · change (x 2 || z 0) = (y 2 || w 0)
      rw [hx 2 d23, hz 0 u0b]

def gate33 : Gate 2 := fun a x z => ![x 1 || z 0, false, z 1, z 0 || z 1] a

theorem ban33 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 1 0 ∧ Fork G r 0 3 ∧ Fork G r 2 3) := by
  rintro ⟨d10, h03, h23⟩
  obtain ⟨u0,hu0,u0a,u0b⟩ := h03
  obtain ⟨u1,hu1,u1a,u1b⟩ := h23
  have gap : calcF gate33 ≠ calcY gate33 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, ![u0, u1], ?_, ?_⟩)
  · simp only [Fin.forall_fin_succ]
    exact ⟨hu0, hu1, fun i => Fin.elim0 i⟩
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · change (x 1 || z 0) = (y 1 || w 0)
      rw [hx 1 d10, hz 0 u0a]
    · rfl
    · change (z 1) = (w 1)
      rw [hz 1 u1a]
    · change (z 0 || z 1) = (w 0 || w 1)
      rw [hz 0 u0b, hz 1 u1b]

def gate34 : Gate 0 := fun a x _ => ![x 3, false, x 1, x 2] a

theorem ban34 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 1 2 ∧ Arrow G r 2 3 ∧ Arrow G r 3 0) := by
  rintro ⟨d12, d23, d30⟩
  have gap : calcF gate34 ≠ calcY gate34 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, (fun i => Fin.elim0 i), ?_, ?_⟩)
  · exact fun i => Fin.elim0 i
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · change (x 3) = (y 3)
      rw [hx 3 d30]
    · rfl
    · change (x 1) = (y 1)
      rw [hx 1 d12]
    · change (x 2) = (y 2)
      rw [hx 2 d23]

def gate35 : Gate 1 := fun a x z => ![x 2 || z 0, false, false, x 1 || z 0] a

theorem ban35 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 1 3 ∧ Arrow G r 2 0 ∧ Fork G r 0 3) := by
  rintro ⟨d13, d20, h03⟩
  obtain ⟨u0,hu0,u0a,u0b⟩ := h03
  have gap : calcF gate35 ≠ calcY gate35 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, ![u0], ?_, ?_⟩)
  · simp only [Fin.forall_fin_succ]
    exact ⟨hu0, fun i => Fin.elim0 i⟩
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · change (x 2 || z 0) = (y 2 || w 0)
      rw [hx 2 d20, hz 0 u0a]
    · rfl
    · rfl
    · change (x 1 || z 0) = (y 1 || w 0)
      rw [hx 1 d13, hz 0 u0b]

def gate36 : Gate 2 := fun a x z => ![z 0 || z 1, false, z 0, x 1 || z 1] a

theorem ban36 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 1 3 ∧ Fork G r 0 2 ∧ Fork G r 0 3) := by
  rintro ⟨d13, h02, h03⟩
  obtain ⟨u0,hu0,u0a,u0b⟩ := h02
  obtain ⟨u1,hu1,u1a,u1b⟩ := h03
  have gap : calcF gate36 ≠ calcY gate36 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, ![u0, u1], ?_, ?_⟩)
  · simp only [Fin.forall_fin_succ]
    exact ⟨hu0, hu1, fun i => Fin.elim0 i⟩
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · change (z 0 || z 1) = (w 0 || w 1)
      rw [hz 0 u0a, hz 1 u1a]
    · rfl
    · change (z 0) = (w 0)
      rw [hz 0 u0b]
    · change (x 1 || z 1) = (y 1 || w 1)
      rw [hx 1 d13, hz 1 u1b]

def gate37 : Gate 2 := fun a x z => ![x 2 || z 0, z 1, false, z 0 || z 1] a

theorem ban37 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 2 0 ∧ Fork G r 0 3 ∧ Fork G r 1 3) := by
  rintro ⟨d20, h03, h13⟩
  obtain ⟨u0,hu0,u0a,u0b⟩ := h03
  obtain ⟨u1,hu1,u1a,u1b⟩ := h13
  have gap : calcF gate37 ≠ calcY gate37 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, ![u0, u1], ?_, ?_⟩)
  · simp only [Fin.forall_fin_succ]
    exact ⟨hu0, hu1, fun i => Fin.elim0 i⟩
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · change (x 2 || z 0) = (y 2 || w 0)
      rw [hx 2 d20, hz 0 u0a]
    · change (z 1) = (w 1)
      rw [hz 1 u1a]
    · rfl
    · change (z 0 || z 1) = (w 0 || w 1)
      rw [hz 0 u0b, hz 1 u1b]

def gate38 : Gate 0 := fun a x _ => ![x 3, x 2, false, x 2] a

theorem ban38 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 2 1 ∧ Arrow G r 2 3 ∧ Arrow G r 3 0) := by
  rintro ⟨d21, d23, d30⟩
  have gap : calcF gate38 ≠ calcY gate38 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, (fun i => Fin.elim0 i), ?_, ?_⟩)
  · exact fun i => Fin.elim0 i
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · change (x 3) = (y 3)
      rw [hx 3 d30]
    · change (x 2) = (y 2)
      rw [hx 2 d21]
    · rfl
    · change (x 2) = (y 2)
      rw [hx 2 d23]

def gate39 : Gate 0 := fun a x _ => ![false, x 2 || x 3, false, x 2] a

theorem ban39 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 2 1 ∧ Arrow G r 2 3 ∧ Arrow G r 3 1) := by
  rintro ⟨d21, d23, d31⟩
  have gap : calcF gate39 ≠ calcY gate39 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, (fun i => Fin.elim0 i), ?_, ?_⟩)
  · exact fun i => Fin.elim0 i
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · rfl
    · change (x 2 || x 3) = (y 2 || y 3)
      rw [hx 2 d21, hx 3 d31]
    · rfl
    · change (x 2) = (y 2)
      rw [hx 2 d23]

def gate40 : Gate 0 := fun a x _ => ![x 3, x 2, x 3, false] a

theorem ban40 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 2 1 ∧ Arrow G r 3 0 ∧ Arrow G r 3 2) := by
  rintro ⟨d21, d30, d32⟩
  have gap : calcF gate40 ≠ calcY gate40 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, (fun i => Fin.elim0 i), ?_, ?_⟩)
  · exact fun i => Fin.elim0 i
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · change (x 3) = (y 3)
      rw [hx 3 d30]
    · change (x 2) = (y 2)
      rw [hx 2 d21]
    · change (x 3) = (y 3)
      rw [hx 3 d32]
    · rfl

def gate41 : Gate 1 := fun a x z => ![x 3, x 2, z 0, z 0] a

theorem ban41 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 2 1 ∧ Arrow G r 3 0 ∧ Fork G r 2 3) := by
  rintro ⟨d21, d30, h23⟩
  obtain ⟨u0,hu0,u0a,u0b⟩ := h23
  have gap : calcF gate41 ≠ calcY gate41 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, ![u0], ?_, ?_⟩)
  · simp only [Fin.forall_fin_succ]
    exact ⟨hu0, fun i => Fin.elim0 i⟩
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · change (x 3) = (y 3)
      rw [hx 3 d30]
    · change (x 2) = (y 2)
      rw [hx 2 d21]
    · change (z 0) = (w 0)
      rw [hz 0 u0a]
    · change (z 0) = (w 0)
      rw [hz 0 u0b]

def gate42 : Gate 0 := fun a x _ => ![false, x 2 || x 3, x 3, false] a

theorem ban42 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 2 1 ∧ Arrow G r 3 1 ∧ Arrow G r 3 2) := by
  rintro ⟨d21, d31, d32⟩
  have gap : calcF gate42 ≠ calcY gate42 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, (fun i => Fin.elim0 i), ?_, ?_⟩)
  · exact fun i => Fin.elim0 i
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · rfl
    · change (x 2 || x 3) = (y 2 || y 3)
      rw [hx 2 d21, hx 3 d31]
    · change (x 3) = (y 3)
      rw [hx 3 d32]
    · rfl

def gate43 : Gate 1 := fun a x z => ![false, x 2 || x 3, z 0, z 0] a

theorem ban43 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 2 1 ∧ Arrow G r 3 1 ∧ Fork G r 2 3) := by
  rintro ⟨d21, d31, h23⟩
  obtain ⟨u0,hu0,u0a,u0b⟩ := h23
  have gap : calcF gate43 ≠ calcY gate43 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, ![u0], ?_, ?_⟩)
  · simp only [Fin.forall_fin_succ]
    exact ⟨hu0, fun i => Fin.elim0 i⟩
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · rfl
    · change (x 2 || x 3) = (y 2 || y 3)
      rw [hx 2 d21, hx 3 d31]
    · change (z 0) = (w 0)
      rw [hz 0 u0a]
    · change (z 0) = (w 0)
      rw [hz 0 u0b]

def gate44 : Gate 1 := fun a x z => ![z 0, x 2, x 3, z 0] a

theorem ban44 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 2 1 ∧ Arrow G r 3 2 ∧ Fork G r 0 3) := by
  rintro ⟨d21, d32, h03⟩
  obtain ⟨u0,hu0,u0a,u0b⟩ := h03
  have gap : calcF gate44 ≠ calcY gate44 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, ![u0], ?_, ?_⟩)
  · simp only [Fin.forall_fin_succ]
    exact ⟨hu0, fun i => Fin.elim0 i⟩
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · change (z 0) = (w 0)
      rw [hz 0 u0a]
    · change (x 2) = (y 2)
      rw [hx 2 d21]
    · change (x 3) = (y 3)
      rw [hx 3 d32]
    · change (z 0) = (w 0)
      rw [hz 0 u0b]

def gate45 : Gate 1 := fun a x z => ![false, x 2 || z 0, x 3, z 0] a

theorem ban45 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 2 1 ∧ Arrow G r 3 2 ∧ Fork G r 1 3) := by
  rintro ⟨d21, d32, h13⟩
  obtain ⟨u0,hu0,u0a,u0b⟩ := h13
  have gap : calcF gate45 ≠ calcY gate45 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, ![u0], ?_, ?_⟩)
  · simp only [Fin.forall_fin_succ]
    exact ⟨hu0, fun i => Fin.elim0 i⟩
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · rfl
    · change (x 2 || z 0) = (y 2 || w 0)
      rw [hx 2 d21, hz 0 u0a]
    · change (x 3) = (y 3)
      rw [hx 3 d32]
    · change (z 0) = (w 0)
      rw [hz 0 u0b]

def gate46 : Gate 1 := fun a x z => ![x 3, z 0, z 0, x 2] a

theorem ban46 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 2 3 ∧ Arrow G r 3 0 ∧ Fork G r 1 2) := by
  rintro ⟨d23, d30, h12⟩
  obtain ⟨u0,hu0,u0a,u0b⟩ := h12
  have gap : calcF gate46 ≠ calcY gate46 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, ![u0], ?_, ?_⟩)
  · simp only [Fin.forall_fin_succ]
    exact ⟨hu0, fun i => Fin.elim0 i⟩
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · change (x 3) = (y 3)
      rw [hx 3 d30]
    · change (z 0) = (w 0)
      rw [hz 0 u0a]
    · change (z 0) = (w 0)
      rw [hz 0 u0b]
    · change (x 2) = (y 2)
      rw [hx 2 d23]

def gate47 : Gate 1 := fun a x z => ![false, x 3 || z 0, z 0, x 2] a

theorem ban47 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 2 3 ∧ Arrow G r 3 1 ∧ Fork G r 1 2) := by
  rintro ⟨d23, d31, h12⟩
  obtain ⟨u0,hu0,u0a,u0b⟩ := h12
  have gap : calcF gate47 ≠ calcY gate47 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, ![u0], ?_, ?_⟩)
  · simp only [Fin.forall_fin_succ]
    exact ⟨hu0, fun i => Fin.elim0 i⟩
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · rfl
    · change (x 3 || z 0) = (y 3 || w 0)
      rw [hx 3 d31, hz 0 u0a]
    · change (z 0) = (w 0)
      rw [hz 0 u0b]
    · change (x 2) = (y 2)
      rw [hx 2 d23]

def gate48 : Gate 2 := fun a x z => ![z 0 || z 1, z 0, false, x 2 || z 1] a

theorem ban48 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Arrow G r 2 3 ∧ Fork G r 0 1 ∧ Fork G r 0 3) := by
  rintro ⟨d23, h01, h03⟩
  obtain ⟨u0,hu0,u0a,u0b⟩ := h01
  obtain ⟨u1,hu1,u1a,u1b⟩ := h03
  have gap : calcF gate48 ≠ calcY gate48 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, ![u0, u1], ?_, ?_⟩)
  · simp only [Fin.forall_fin_succ]
    exact ⟨hu0, hu1, fun i => Fin.elim0 i⟩
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · change (z 0 || z 1) = (w 0 || w 1)
      rw [hz 0 u0a, hz 1 u1a]
    · change (z 0) = (w 0)
      rw [hz 0 u0b]
    · rfl
    · change (x 2 || z 1) = (y 2 || w 1)
      rw [hx 2 d23, hz 1 u1b]

def gate49 : Gate 3 := fun a _ z => ![z 0 || z 1, z 0, z 2, z 1 || z 2] a

theorem ban49 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Fork G r 0 1 ∧ Fork G r 0 3 ∧ Fork G r 2 3) := by
  rintro ⟨h01, h03, h23⟩
  obtain ⟨u0,hu0,u0a,u0b⟩ := h01
  obtain ⟨u1,hu1,u1a,u1b⟩ := h03
  obtain ⟨u2,hu2,u2a,u2b⟩ := h23
  have gap : calcF gate49 ≠ calcY gate49 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, ![u0, u1, u2], ?_, ?_⟩)
  · simp only [Fin.forall_fin_succ]
    exact ⟨hu0, hu1, hu2, fun i => Fin.elim0 i⟩
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · change (z 0 || z 1) = (w 0 || w 1)
      rw [hz 0 u0a, hz 1 u1a]
    · change (z 0) = (w 0)
      rw [hz 0 u0b]
    · change (z 2) = (w 2)
      rw [hz 2 u2a]
    · change (z 1 || z 2) = (w 1 || w 2)
      rw [hz 1 u1b, hz 2 u2b]

def gate50 : Gate 3 := fun a _ z => ![z 0 || z 1, z 2, z 0, z 1 || z 2] a

theorem ban50 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (Fork G r 0 2 ∧ Fork G r 0 3 ∧ Fork G r 1 3) := by
  rintro ⟨h02, h03, h13⟩
  obtain ⟨u0,hu0,u0a,u0b⟩ := h02
  obtain ⟨u1,hu1,u1a,u1b⟩ := h03
  obtain ⟨u2,hu2,u2a,u2b⟩ := h13
  have gap : calcF gate50 ≠ calcY gate50 := by decide +kernel
  refine gap (Plan.agree hg hv ⟨hr, ![u0, u1, u2], ?_, ?_⟩)
  · simp only [Fin.forall_fin_succ]
    exact ⟨hu0, hu1, hu2, fun i => Fin.elim0 i⟩
  · intro a x y z w hx hz
    rcases four a with rfl | rfl | rfl | rfl
    · change (z 0 || z 1) = (w 0 || w 1)
      rw [hz 0 u0a, hz 1 u1a]
    · change (z 2) = (w 2)
      rw [hz 2 u2a]
    · change (z 0) = (w 0)
      rw [hz 0 u0b]
    · change (z 1 || z 2) = (w 1 || w 2)
      rw [hz 1 u1b, hz 2 u2b]
end

-- Lift cuts on roles to cuts in the full ancestral moral graph.

section
variable {n : ℕ} {G H : Graph (Fin n)} {r : Role → Fin n}
  {u v w : Fin n} {a b : Role}

theorem Wire.prepend (h : Wire G r v w) (hv : Hidden r v) (he : u ∈ G v) :
    Wire G r u w := by
  induction h with
  | edge e => exact .step (.edge he) hv e
  | step _ hk e ih => exact .step ih hk e

theorem Wire.mono (h : Wire H r u v) (sub : H.Sub G) : Wire G r u v := by
  induction h with
  | edge e => exact .edge (sub _ e)
  | step _ hk e ih => exact .step ih hk (sub _ e)

theorem Wire.from_under {s : Finset (Fin n)} (h : Wire (under G s) r u v) : u ∉ s := by
  induction h with
  | edge e => exact (mem_sdiff.mp e).2
  | step _ _ _ ih => exact ih

theorem Wire.to_bar {s : Finset (Fin n)} (h : Wire (bar G s) r u v) : v ∉ s := by
  intro hv
  cases h with
  | edge e => simp [bar,hv] at e
  | step _ _ e => simp [bar,hv] at e

-- Color 2 denotes roles outside the ancestor set. Each of the other colors
-- denotes a side of a cut of the moral graph after removing the conditioning set.
abbrev Coloring := Role → ℕ

def Closed (G : Graph (Fin n)) (r : Role → Fin n) (c : Coloring) : Prop :=
  ∀ i j, c i = 2 → c j ≠ 2 → ¬ Arrow G r i j

def Mark (G : Graph (Fin n)) (r : Role → Fin n) (c : Coloring) (v : Fin n) (b : Role) :=
  c b ≠ 2 ∧ (v = r b ∨ Wire G r v (r b))

variable {c : Coloring}

theorem Mark.active (hr : Function.Injective r) (hc : Closed G r c)
    (h : Mark G r c (r a) b) : c a ≠ 2 := by
  rcases h with ⟨hb,he | he⟩
  · exact (hr he).symm ▸ hb
  · exact fun ha => hc a b ha hb he

theorem family (hr : Function.Injective r) (hc : Closed G r c)
    (h : ∃ b, Mark G r c v b) :
    ∃ b, Mark G r c v b ∧ ∀ i ∈ G v, Mark G r c i b := by
  obtain ⟨j,hj⟩ := h
  by_cases hv : Hidden r v
  · refine ⟨j,hj,fun i hi => ⟨hj.1, .inr ?_⟩⟩
    exact (hj.2.resolve_left (hv j)).prepend hv hi
  · unfold Hidden at hv
    push Not at hv
    obtain ⟨a,rfl⟩ := hv
    have ha := hj.active hr hc
    exact ⟨a,⟨ha,.inl rfl⟩,fun i hi => ⟨ha,.inr (.edge hi)⟩⟩

theorem markedAnc (hr : Function.Injective r) (hc : Closed G r c)
    (s : Finset (Fin n)) (hs : ∀ i ∈ s, ∃ j, Mark G r c i j) :
    ∀ i ∈ ancestors G s, ∃ j, Mark G r c i j := by
  suffices ∀ k : ℕ, ∀ i ∈ (addParents G)^[k] s, ∃ j, Mark G r c i j from this _
  intro k
  induction k with
  | zero => exact hs
  | succ k ih =>
    intro i hi
    rw [Function.iterate_succ_apply',addParents] at hi
    rcases mem_union.mp hi with h | h
    · exact ih _ h
    simp only [mem_filter, mem_univ, true_and] at h
    obtain ⟨j,hj,he⟩ := h
    obtain ⟨b,_,hb⟩ := family hr hc (ih _ hj)
    exact ⟨b,hb _ he⟩

def AncCut (B : Finset Role) (c : Coloring) (G : Graph (Fin n)) (r : Role → Fin n) :=
  ∀ i j, c i = 2 → c j ≠ 2 → j ∉ B → ¬ Arrow G r i j

theorem noAncestor {B : Finset Role} (hr : Function.Injective r) (c : Coloring)
    (ha : c a = 2) (hb : c b ≠ 2) (cut : AncCut B c G r) :
    r a ∉ ancestors (bar G (B.image r)) {r b} := by
  have sub : (bar G (B.image r)).Sub G := by
    intro i; unfold bar; split <;> simp
  have hc : Closed (bar G (B.image r)) r c := by
    intro i j hi hj he
    exact cut _ _ hi hj (fun h => Wire.to_bar he (mem_image_of_mem r h)) (Wire.mono he sub)
  intro h
  have hs : ∀ i ∈ ({r b} : Finset _), ∃ j, Mark (bar G (B.image r)) r c i j := by
    intro i hi
    rw [mem_singleton.mp hi]
    exact ⟨b,hb,.inl rfl⟩
  obtain ⟨_,hm⟩ := markedAnc hr hc _ hs _ h
  exact hm.active hr hc ha

def Cut (U Z : Finset Role) (c : Coloring) (G : Graph (Fin n)) (r : Role → Fin n) :=
  (∀ i j, c j ≠ 2 → c i ≠ c j → i ∉ Z → i ∉ U → ¬ Arrow G r i j) ∧
  (∀ i j, c j ≠ 2 → c i ≠ c j → c i ≠ 2 → ¬ Fork G r i j)

variable {Z U : Finset Role}

theorem Cut.underCut (h : Cut U Z c G r) :
    Cut ∅ Z c (under G (U.image r)) r := by
  have sub : (under G (U.image r)).Sub G := fun _ => sdiff_subset
  constructor
  · intro i j hj hn hz _ he
    exact h.1 i j hj hn hz (fun hu => Wire.from_under he (mem_image_of_mem r hu)) (Wire.mono he sub)
  · rintro i j hj hn hi ⟨v,hv,e,f⟩
    exact h.2 i j hj hn hi ⟨v,hv,e.mono sub,f.mono sub⟩

theorem Cut.closed (h : Cut ∅ Z c G r) (hz : ∀ i ∈ Z, c i ≠ 2) : Closed G r c := by
  intro i j hi hj
  exact h.1 i j hj (fun he => hj (he.symm.trans hi)) (fun he => hz i he hi) (notMem_empty _)

theorem Cut.unique (h : Cut ∅ Z c G r) (hr : Function.Injective r) (hv : v ∉ Z.image r)
    (ha : Mark G r c v a) (hb : Mark G r c v b) : c a = c b := by
  by_cases ht : Hidden r v
  · exact Classical.byContradiction fun hn => h.2 a b hb.1 hn ha.1
      ⟨v,ht,ha.2.resolve_left (ht a),hb.2.resolve_left (ht b)⟩
  · unfold Hidden at ht
    push Not at ht
    obtain ⟨i,rfl⟩ := ht
    have aux (j : Role) (hm : Mark G r c (r i) j) : c i = c j := by
      rcases hm with ⟨hj, he | he⟩
      · exact congrArg c (hr he)
      · exact Classical.byContradiction fun hn => h.1 i j hj hn
          (fun hi => hv (mem_image_of_mem r hi)) (notMem_empty _) he
    exact (aux a ha).symm.trans (aux b hb)

theorem moralMarked {A : Finset (Fin n)} (hr : Function.Injective r) (hc : Closed G r c)
    (hA : ∀ i ∈ A, ∃ j, Mark G r c i j) (he : moralAdj G A u v) :
    ∃ j, Mark G r c u j ∧ Mark G r c v j := by
  rcases he with ⟨hu,hv,e | e | ⟨k,hk,e,f⟩⟩
  · obtain ⟨j,hj,p⟩ := family hr hc (hA _ hu)
    exact ⟨j,hj,p _ e⟩
  · obtain ⟨j,hj,p⟩ := family hr hc (hA _ hv)
    exact ⟨j,p _ e,hj⟩
  · obtain ⟨j,_,p⟩ := family hr hc (hA _ hk)
    exact ⟨j,p _ e,p _ f⟩

theorem Cut.sepDir (h : Cut ∅ Z c G r) (hr : Function.Injective r)
    (hz : ∀ i ∈ Z, c i ≠ 2) (ha : c a ≠ 2) (hb : c b ≠ 2) (hne : c a ≠ c b) :
    DSepDir G {r a} {r b} (Z.image r) := by
  let A := ancestors G ({r a} ∪ {r b} ∪ Z.image r)
  have hc := h.closed hz
  have hA : ∀ i ∈ A, ∃ j, Mark G r c i j := by
    apply markedAnc hr hc
    intro i hi
    simp only [mem_union, mem_singleton, mem_image] at hi
    rcases hi with (rfl | rfl) | ⟨j,hj,rfl⟩
    · exact ⟨a,ha,.inl rfl⟩
    · exact ⟨b,hb,.inl rfl⟩
    · exact ⟨j,hz j hj,.inl rfl⟩
  have walk (k : ℕ) : ∀ i ∈ (addNeighbours G A (Z.image r))^[k] ({r a} \ Z.image r),
      i ∉ Z.image r ∧ ∃ j, Mark G r c i j ∧ c a = c j := by
    induction k with
    | zero =>
      intro i hi
      obtain ⟨e,hz'⟩ := mem_sdiff.mp hi
      exact ⟨hz',a,⟨ha,.inl (mem_singleton.mp e)⟩,rfl⟩
    | succ k ih =>
      intro i hi
      rw [Function.iterate_succ_apply',addNeighbours] at hi
      rcases mem_union.mp hi with h1 | h1
      · exact ih _ h1
      simp only [mem_filter, mem_univ, true_and] at h1
      obtain ⟨hi',j,hj,he⟩ := h1
      obtain ⟨hj',l,hl,cl⟩ := ih _ hj
      obtain ⟨q,hq,hm⟩ := moralMarked hr hc hA he
      exact ⟨hi',q,hm,cl.trans (h.unique hr hj' hl hq)⟩
  apply disjoint_left.mpr
  intro i hi he
  obtain ⟨hi',j,hj,cj⟩ := walk (Fintype.card (Fin n)) i hi
  exact hne (cj.trans (h.unique hr hi' hj ⟨hb,.inl (mem_singleton.mp (mem_sdiff.mp he).1)⟩))

theorem separated (hr : Function.Injective r) (c : Coloring)
    (hz : ∀ i ∈ Z, c i ≠ 2) (ha : c a ≠ 2) (hb : c b ≠ 2) (hne : c a ≠ c b)
    (h : Cut U Z c G r) : DSep (under G (U.image r)) {r a} {r b} (Z.image r) :=
  ⟨h.underCut.sepDir hr hz ha hb hne,h.underCut.sepDir hr hz hb ha (Ne.symm hne)⟩
end

-- Sufficient cuts for individual atoms of the criterion.

section
variable {n : ℕ} {G : Graph (Fin n)} {r : Role → Fin n}

theorem eachRole (P : Role → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h => ⟨h _, h _, h _, h _⟩, fun h i => by rcases four i with rfl|rfl|rfl|rfl <;> tauto⟩

theorem certN0 (hr : Function.Injective r)
    (d01 : ¬ Arrow G r 0 1) (d02 : ¬ Arrow G r 0 2) (d03 : ¬ Arrow G r 0 3) :
    r 0 ∉ ancestors G {r 1} := by
  suffices AncCut ∅ ![2, 1, 1, 1] G r by
    simpa using noAncestor (a:=0) (b:=1) hr _ (by decide) (by decide) this
  simp [AncCut, eachRole, d01, d02, d03]

theorem certN2 (hr : Function.Injective r)
    (d01 : ¬ Arrow G r 0 1) (d03 : ¬ Arrow G r 0 3) (d21 : ¬ Arrow G r 2 1) (d23 : ¬ Arrow G r 2 3) :
    r 0 ∉ ancestors G {r 1} := by
  suffices AncCut ∅ ![2, 1, 2, 1] G r by
    simpa using noAncestor (a:=0) (b:=1) hr _ (by decide) (by decide) this
  simp [AncCut, eachRole, d01, d03, d21, d23]

theorem certN3 (hr : Function.Injective r)
    (d01 : ¬ Arrow G r 0 1) (d21 : ¬ Arrow G r 2 1) (d31 : ¬ Arrow G r 3 1) :
    r 0 ∉ ancestors G {r 1} := by
  suffices AncCut ∅ ![2, 1, 2, 2] G r by
    simpa using noAncestor (a:=0) (b:=1) hr _ (by decide) (by decide) this
  simp [AncCut, eachRole, d01, d21, d31]

theorem certD0 (hr : Function.Injective r)
    (d10 : ¬ Arrow G r 1 0) (d12 : ¬ Arrow G r 1 2) (d13 : ¬ Arrow G r 1 3)
    (d21 : ¬ Arrow G r 2 1) (h01 : ¬ Fork G r 0 1) (h12 : ¬ Fork G r 1 2)
    (h13 : ¬ Fork G r 1 3) :
    DSep G {r 2} {r 1} {r 0, r 3} := by
  suffices Cut ∅ {0, 3} ![0, 1, 0, 0] G r by
    simpa using separated (a:=2) (b:=1) hr _ (by decide) (by decide) (by decide) (by decide) this
  have h10 : ¬ Fork G r 1 0 := fun e => h01 e.flip
  have h21 : ¬ Fork G r 2 1 := fun e => h12 e.flip
  have h31 : ¬ Fork G r 3 1 := fun e => h13 e.flip
  simp [Cut, eachRole, d10, d12, d13, d21, h01, h12, h13, h10, h21, h31]

theorem certD1 (hr : Function.Injective r)
    (d10 : ¬ Arrow G r 1 0) (d12 : ¬ Arrow G r 1 2) (d21 : ¬ Arrow G r 2 1)
    (d23 : ¬ Arrow G r 2 3) (h01 : ¬ Fork G r 0 1) (h03 : ¬ Fork G r 0 3)
    (h12 : ¬ Fork G r 1 2) (h23 : ¬ Fork G r 2 3) :
    DSep G {r 2} {r 1} {r 0, r 3} := by
  suffices Cut ∅ {0, 3} ![0, 1, 0, 1] G r by
    simpa using separated (a:=2) (b:=1) hr _ (by decide) (by decide) (by decide) (by decide) this
  have h10 : ¬ Fork G r 1 0 := fun e => h01 e.flip
  have h30 : ¬ Fork G r 3 0 := fun e => h03 e.flip
  have h21 : ¬ Fork G r 2 1 := fun e => h12 e.flip
  have h32 : ¬ Fork G r 3 2 := fun e => h23 e.flip
  simp [Cut, eachRole, d10, d12, d21, d23, h01, h03, h12, h23, h10, h30, h21, h32]

theorem certD2 (hr : Function.Injective r)
    (d12 : ¬ Arrow G r 1 2) (d13 : ¬ Arrow G r 1 3) (d20 : ¬ Arrow G r 2 0)
    (d21 : ¬ Arrow G r 2 1) (h02 : ¬ Fork G r 0 2) (h03 : ¬ Fork G r 0 3)
    (h12 : ¬ Fork G r 1 2) (h13 : ¬ Fork G r 1 3) :
    DSep G {r 2} {r 1} {r 0, r 3} := by
  suffices Cut ∅ {0, 3} ![1, 1, 0, 0] G r by
    simpa using separated (a:=2) (b:=1) hr _ (by decide) (by decide) (by decide) (by decide) this
  have h20 : ¬ Fork G r 2 0 := fun e => h02 e.flip
  have h30 : ¬ Fork G r 3 0 := fun e => h03 e.flip
  have h21 : ¬ Fork G r 2 1 := fun e => h12 e.flip
  have h31 : ¬ Fork G r 3 1 := fun e => h13 e.flip
  simp [Cut, eachRole, d12, d13, d20, d21, h02, h03, h12, h13, h20, h30, h21, h31]

theorem certD3 (hr : Function.Injective r)
    (d12 : ¬ Arrow G r 1 2) (d20 : ¬ Arrow G r 2 0) (d21 : ¬ Arrow G r 2 1)
    (d23 : ¬ Arrow G r 2 3) (h02 : ¬ Fork G r 0 2) (h12 : ¬ Fork G r 1 2)
    (h23 : ¬ Fork G r 2 3) :
    DSep G {r 2} {r 1} {r 0, r 3} := by
  suffices Cut ∅ {0, 3} ![1, 1, 0, 1] G r by
    simpa using separated (a:=2) (b:=1) hr _ (by decide) (by decide) (by decide) (by decide) this
  have h20 : ¬ Fork G r 2 0 := fun e => h02 e.flip
  have h21 : ¬ Fork G r 2 1 := fun e => h12 e.flip
  have h32 : ¬ Fork G r 3 2 := fun e => h23 e.flip
  simp [Cut, eachRole, d12, d20, d21, d23, h02, h12, h23, h20, h21, h32]

theorem certH0 (hr : Function.Injective r)
    (d01 : ¬ Arrow G r 0 1) (d03 : ¬ Arrow G r 0 3) :
    r 0 ∉ ancestors (bar G {r 2}) {r 1} := by
  suffices AncCut {2} ![2, 1, 1, 1] G r by
    simpa using noAncestor (a:=0) (b:=1) hr _ (by decide) (by decide) this
  simp [AncCut, eachRole, d01, d03]

theorem certH1 (hr : Function.Injective r)
    (d01 : ¬ Arrow G r 0 1) (d31 : ¬ Arrow G r 3 1) :
    r 0 ∉ ancestors (bar G {r 2}) {r 1} := by
  suffices AncCut {2} ![2, 1, 1, 2] G r by
    simpa using noAncestor (a:=0) (b:=1) hr _ (by decide) (by decide) this
  simp [AncCut, eachRole, d01, d31]

theorem certE5 (hr : Function.Injective r)
    (d10 : ¬ Arrow G r 1 0) (d12 : ¬ Arrow G r 1 2) (d13 : ¬ Arrow G r 1 3)
    (d20 : ¬ Arrow G r 2 0) (d23 : ¬ Arrow G r 2 3) (d32 : ¬ Arrow G r 3 2)
    (h02 : ¬ Fork G r 0 2) (h23 : ¬ Fork G r 2 3) :
    DSep G {r 2} {r 3} {r 0} := by
  suffices Cut ∅ {0} ![1, 2, 0, 1] G r by
    simpa using separated (a:=2) (b:=3) hr _ (by decide) (by decide) (by decide) (by decide) this
  have h20 : ¬ Fork G r 2 0 := fun e => h02 e.flip
  have h32 : ¬ Fork G r 3 2 := fun e => h23 e.flip
  simp [Cut, eachRole, d10, d12, d13, d20, d23, d32, h02, h23, h20, h32]

theorem certJ0 (hr : Function.Injective r)
    (d13 : ¬ Arrow G r 1 3) (d30 : ¬ Arrow G r 3 0) (d31 : ¬ Arrow G r 3 1)
    (d32 : ¬ Arrow G r 3 2) (h03 : ¬ Fork G r 0 3) (h13 : ¬ Fork G r 1 3)
    (h23 : ¬ Fork G r 2 3) :
    DSep G {r 1} {r 3} {r 2, r 0} := by
  suffices Cut ∅ {2, 0} ![0, 0, 0, 1] G r by
    simpa using separated (a:=1) (b:=3) hr _ (by decide) (by decide) (by decide) (by decide) this
  have h30 : ¬ Fork G r 3 0 := fun e => h03 e.flip
  have h31 : ¬ Fork G r 3 1 := fun e => h13 e.flip
  have h32 : ¬ Fork G r 3 2 := fun e => h23 e.flip
  simp [Cut, eachRole, d13, d30, d31, d32, h03, h13, h23, h30, h31, h32]

theorem certJ1 (hr : Function.Injective r)
    (d12 : ¬ Arrow G r 1 2) (d13 : ¬ Arrow G r 1 3) (d30 : ¬ Arrow G r 3 0)
    (d31 : ¬ Arrow G r 3 1) (h02 : ¬ Fork G r 0 2) (h03 : ¬ Fork G r 0 3)
    (h12 : ¬ Fork G r 1 2) (h13 : ¬ Fork G r 1 3) :
    DSep G {r 1} {r 3} {r 2, r 0} := by
  suffices Cut ∅ {2, 0} ![0, 0, 1, 1] G r by
    simpa using separated (a:=1) (b:=3) hr _ (by decide) (by decide) (by decide) (by decide) this
  have h20 : ¬ Fork G r 2 0 := fun e => h02 e.flip
  have h30 : ¬ Fork G r 3 0 := fun e => h03 e.flip
  have h21 : ¬ Fork G r 2 1 := fun e => h12 e.flip
  have h31 : ¬ Fork G r 3 1 := fun e => h13 e.flip
  simp [Cut, eachRole, d12, d13, d30, d31, h02, h03, h12, h13, h20, h30, h21, h31]

theorem certJ2 (hr : Function.Injective r)
    (d10 : ¬ Arrow G r 1 0) (d13 : ¬ Arrow G r 1 3) (d31 : ¬ Arrow G r 3 1)
    (d32 : ¬ Arrow G r 3 2) (h01 : ¬ Fork G r 0 1) (h02 : ¬ Fork G r 0 2)
    (h13 : ¬ Fork G r 1 3) (h23 : ¬ Fork G r 2 3) :
    DSep G {r 1} {r 3} {r 2, r 0} := by
  suffices Cut ∅ {2, 0} ![1, 0, 0, 1] G r by
    simpa using separated (a:=1) (b:=3) hr _ (by decide) (by decide) (by decide) (by decide) this
  have h10 : ¬ Fork G r 1 0 := fun e => h01 e.flip
  have h20 : ¬ Fork G r 2 0 := fun e => h02 e.flip
  have h31 : ¬ Fork G r 3 1 := fun e => h13 e.flip
  have h32 : ¬ Fork G r 3 2 := fun e => h23 e.flip
  simp [Cut, eachRole, d10, d13, d31, d32, h01, h02, h13, h23, h10, h20, h31, h32]

theorem certJ3 (hr : Function.Injective r)
    (d10 : ¬ Arrow G r 1 0) (d12 : ¬ Arrow G r 1 2) (d13 : ¬ Arrow G r 1 3)
    (d31 : ¬ Arrow G r 3 1) (h01 : ¬ Fork G r 0 1) (h12 : ¬ Fork G r 1 2)
    (h13 : ¬ Fork G r 1 3) :
    DSep G {r 1} {r 3} {r 2, r 0} := by
  suffices Cut ∅ {2, 0} ![1, 0, 1, 1] G r by
    simpa using separated (a:=1) (b:=3) hr _ (by decide) (by decide) (by decide) (by decide) this
  have h10 : ¬ Fork G r 1 0 := fun e => h01 e.flip
  have h21 : ¬ Fork G r 2 1 := fun e => h12 e.flip
  have h31 : ¬ Fork G r 3 1 := fun e => h13 e.flip
  simp [Cut, eachRole, d10, d12, d13, d31, h01, h12, h13, h10, h21, h31]

theorem certI3 (hr : Function.Injective r)
    (d01 : ¬ Arrow G r 0 1) (d02 : ¬ Arrow G r 0 2) (d10 : ¬ Arrow G r 1 0)
    (d13 : ¬ Arrow G r 1 3) (d20 : ¬ Arrow G r 2 0) (d23 : ¬ Arrow G r 2 3)
    (d31 : ¬ Arrow G r 3 1) (d32 : ¬ Arrow G r 3 2) (h01 : ¬ Fork G r 0 1)
    (h02 : ¬ Fork G r 0 2) (h13 : ¬ Fork G r 1 3) (h23 : ¬ Fork G r 2 3) :
    DSep G {r 0} {r 2} ∅ := by
  suffices Cut ∅ ∅ ![0, 1, 1, 0] G r by
    simpa using separated (a:=0) (b:=2) hr _ (by decide) (by decide) (by decide) (by decide) this
  have h10 : ¬ Fork G r 1 0 := fun e => h01 e.flip
  have h20 : ¬ Fork G r 2 0 := fun e => h02 e.flip
  have h31 : ¬ Fork G r 3 1 := fun e => h13 e.flip
  have h32 : ¬ Fork G r 3 2 := fun e => h23 e.flip
  simp [Cut, eachRole, d01, d02, d10, d13, d20, d23, d31, d32, h01, h02, h13, h23, h10, h20, h31, h32]

theorem certI5 (hr : Function.Injective r)
    (d01 : ¬ Arrow G r 0 1) (d02 : ¬ Arrow G r 0 2) (d10 : ¬ Arrow G r 1 0)
    (d20 : ¬ Arrow G r 2 0) (d30 : ¬ Arrow G r 3 0) (d31 : ¬ Arrow G r 3 1)
    (d32 : ¬ Arrow G r 3 2) (h01 : ¬ Fork G r 0 1) (h02 : ¬ Fork G r 0 2) :
    DSep G {r 0} {r 2} ∅ := by
  suffices Cut ∅ ∅ ![0, 1, 1, 2] G r by
    simpa using separated (a:=0) (b:=2) hr _ (by decide) (by decide) (by decide) (by decide) this
  have h10 : ¬ Fork G r 1 0 := fun e => h01 e.flip
  have h20 : ¬ Fork G r 2 0 := fun e => h02 e.flip
  simp [Cut, eachRole, d01, d02, d10, d20, d30, d31, d32, h01, h02, h10, h20]

theorem certI6 (hr : Function.Injective r)
    (d02 : ¬ Arrow G r 0 2) (d10 : ¬ Arrow G r 1 0) (d12 : ¬ Arrow G r 1 2)
    (d13 : ¬ Arrow G r 1 3) (d20 : ¬ Arrow G r 2 0) (d23 : ¬ Arrow G r 2 3)
    (d32 : ¬ Arrow G r 3 2) (h02 : ¬ Fork G r 0 2) (h23 : ¬ Fork G r 2 3) :
    DSep G {r 0} {r 2} ∅ := by
  suffices Cut ∅ ∅ ![0, 2, 1, 0] G r by
    simpa using separated (a:=0) (b:=2) hr _ (by decide) (by decide) (by decide) (by decide) this
  have h20 : ¬ Fork G r 2 0 := fun e => h02 e.flip
  have h32 : ¬ Fork G r 3 2 := fun e => h23 e.flip
  simp [Cut, eachRole, d02, d10, d12, d13, d20, d23, d32, h02, h23, h20, h32]

theorem certI8 (hr : Function.Injective r)
    (d02 : ¬ Arrow G r 0 2) (d10 : ¬ Arrow G r 1 0) (d12 : ¬ Arrow G r 1 2)
    (d20 : ¬ Arrow G r 2 0) (d30 : ¬ Arrow G r 3 0) (d32 : ¬ Arrow G r 3 2)
    (h02 : ¬ Fork G r 0 2) :
    DSep G {r 0} {r 2} ∅ := by
  suffices Cut ∅ ∅ ![0, 2, 1, 2] G r by
    simpa using separated (a:=0) (b:=2) hr _ (by decide) (by decide) (by decide) (by decide) this
  have h20 : ¬ Fork G r 2 0 := fun e => h02 e.flip
  simp [Cut, eachRole, d02, d10, d12, d20, d30, d32, h02, h20]

theorem certL5 (hr : Function.Injective r)
    (d10 : ¬ Arrow G r 1 0) (d20 : ¬ Arrow G r 2 0) (d30 : ¬ Arrow G r 3 0)
    (d31 : ¬ Arrow G r 3 1) (d32 : ¬ Arrow G r 3 2) (h01 : ¬ Fork G r 0 1)
    (h02 : ¬ Fork G r 0 2) :
    DSep (under G {r 0}) {r 0} {r 2} ∅ := by
  suffices Cut {0} ∅ ![0, 1, 1, 2] G r by
    simpa using separated (a:=0) (b:=2) hr _ (by decide) (by decide) (by decide) (by decide) this
  have h10 : ¬ Fork G r 1 0 := fun e => h01 e.flip
  have h20 : ¬ Fork G r 2 0 := fun e => h02 e.flip
  simp [Cut, eachRole, d10, d20, d30, d31, d32, h01, h02, h10, h20]

theorem certL6 (hr : Function.Injective r)
    (d10 : ¬ Arrow G r 1 0) (d12 : ¬ Arrow G r 1 2) (d13 : ¬ Arrow G r 1 3)
    (d20 : ¬ Arrow G r 2 0) (d23 : ¬ Arrow G r 2 3) (d32 : ¬ Arrow G r 3 2)
    (h02 : ¬ Fork G r 0 2) (h23 : ¬ Fork G r 2 3) :
    DSep (under G {r 0}) {r 0} {r 2} ∅ := by
  suffices Cut {0} ∅ ![0, 2, 1, 0] G r by
    simpa using separated (a:=0) (b:=2) hr _ (by decide) (by decide) (by decide) (by decide) this
  have h20 : ¬ Fork G r 2 0 := fun e => h02 e.flip
  have h32 : ¬ Fork G r 3 2 := fun e => h23 e.flip
  simp [Cut, eachRole, d10, d12, d13, d20, d23, d32, h02, h23, h20, h32]

theorem certL7 (hr : Function.Injective r)
    (d10 : ¬ Arrow G r 1 0) (d12 : ¬ Arrow G r 1 2) (d13 : ¬ Arrow G r 1 3)
    (d20 : ¬ Arrow G r 2 0) (d30 : ¬ Arrow G r 3 0) (h02 : ¬ Fork G r 0 2)
    (h03 : ¬ Fork G r 0 3) :
    DSep (under G {r 0}) {r 0} {r 2} ∅ := by
  suffices Cut {0} ∅ ![0, 2, 1, 1] G r by
    simpa using separated (a:=0) (b:=2) hr _ (by decide) (by decide) (by decide) (by decide) this
  have h20 : ¬ Fork G r 2 0 := fun e => h02 e.flip
  have h30 : ¬ Fork G r 3 0 := fun e => h03 e.flip
  simp [Cut, eachRole, d10, d12, d13, d20, d30, h02, h03, h20, h30]

theorem certR0 (hr : Function.Injective r)
    (d10 : ¬ Arrow G r 1 0) (d12 : ¬ Arrow G r 1 2) (d13 : ¬ Arrow G r 1 3)
    (d31 : ¬ Arrow G r 3 1) (h01 : ¬ Fork G r 0 1) (h12 : ¬ Fork G r 1 2)
    (h13 : ¬ Fork G r 1 3) :
    DSep (under G {r 2}) {r 2} {r 1} {r 0} := by
  suffices Cut {2} {0} ![0, 1, 0, 0] G r by
    simpa using separated (a:=2) (b:=1) hr _ (by decide) (by decide) (by decide) (by decide) this
  have h10 : ¬ Fork G r 1 0 := fun e => h01 e.flip
  have h21 : ¬ Fork G r 2 1 := fun e => h12 e.flip
  have h31 : ¬ Fork G r 3 1 := fun e => h13 e.flip
  simp [Cut, eachRole, d10, d12, d13, d31, h01, h12, h13, h10, h21, h31]

theorem certR3 (hr : Function.Injective r)
    (d12 : ¬ Arrow G r 1 2) (d13 : ¬ Arrow G r 1 3) (d30 : ¬ Arrow G r 3 0)
    (d31 : ¬ Arrow G r 3 1) (h02 : ¬ Fork G r 0 2) (h03 : ¬ Fork G r 0 3)
    (h12 : ¬ Fork G r 1 2) (h13 : ¬ Fork G r 1 3) :
    DSep (under G {r 2}) {r 2} {r 1} {r 0} := by
  suffices Cut {2} {0} ![1, 1, 0, 0] G r by
    simpa using separated (a:=2) (b:=1) hr _ (by decide) (by decide) (by decide) (by decide) this
  have h20 : ¬ Fork G r 2 0 := fun e => h02 e.flip
  have h30 : ¬ Fork G r 3 0 := fun e => h03 e.flip
  have h21 : ¬ Fork G r 2 1 := fun e => h12 e.flip
  have h31 : ¬ Fork G r 3 1 := fun e => h13 e.flip
  simp [Cut, eachRole, d12, d13, d30, d31, h02, h03, h12, h13, h20, h30, h21, h31]

theorem certR4 (hr : Function.Injective r)
    (d12 : ¬ Arrow G r 1 2) (d32 : ¬ Arrow G r 3 2) (h02 : ¬ Fork G r 0 2)
    (h12 : ¬ Fork G r 1 2) (h23 : ¬ Fork G r 2 3) :
    DSep (under G {r 2}) {r 2} {r 1} {r 0} := by
  suffices Cut {2} {0} ![1, 1, 0, 1] G r by
    simpa using separated (a:=2) (b:=1) hr _ (by decide) (by decide) (by decide) (by decide) this
  have h20 : ¬ Fork G r 2 0 := fun e => h02 e.flip
  have h21 : ¬ Fork G r 2 1 := fun e => h12 e.flip
  have h32 : ¬ Fork G r 3 2 := fun e => h23 e.flip
  simp [Cut, eachRole, d12, d32, h02, h12, h23, h20, h21, h32]

end

-- Propositional resolution. Here d denotes a directed wire and h a hidden fork.
-- N and H express non-ancestry before and after cutting incoming edges at A.
-- D separates A from Y given T,B. E and J are the two alternatives for B.
-- I and L separate T from A before and after cutting outgoing edges at T.
-- R separates A from Y given T after cutting outgoing edges at A.
-- Each res lemma eliminates one literal by applying two previous implications.
set_option maxHeartbeats 5000000
theorem combine (d01 d02 d03 d10 d12 d13 d20 d21 d23 d30 d31 d32 h01 h02 h03 h12 h13 h23 N D H E J I L R : Prop)
    (b0 : ¬ (d01))
    (b1 : ¬ (d02 ∧ d12))
    (b2 : ¬ (d02 ∧ h12))
    (b3 : ¬ (d03 ∧ d31))
    (b4 : ¬ (d10 ∧ d12))
    (b5 : ¬ (d10 ∧ d20))
    (b6 : ¬ (d10 ∧ d21))
    (b7 : ¬ (d10 ∧ h02))
    (b8 : ¬ (d10 ∧ h12))
    (b9 : ¬ (d12 ∧ d13))
    (b10 : ¬ (d12 ∧ d20))
    (b11 : ¬ (d12 ∧ d31))
    (b12 : ¬ (d12 ∧ d32))
    (b13 : ¬ (d12 ∧ h01))
    (b14 : ¬ (d12 ∧ h02))
    (b15 : ¬ (d12 ∧ h13))
    (b16 : ¬ (d12 ∧ h23))
    (b17 : ¬ (d13 ∧ d21))
    (b18 : ¬ (d13 ∧ d23))
    (b19 : ¬ (d13 ∧ h12))
    (b20 : ¬ (d13 ∧ h23))
    (b21 : ¬ (d20 ∧ d21))
    (b22 : ¬ (d20 ∧ h01))
    (b23 : ¬ (d20 ∧ h12))
    (b24 : ¬ (d21 ∧ h02))
    (b25 : ¬ (d23 ∧ h13))
    (b26 : ¬ (d32 ∧ h12))
    (b27 : ¬ (h01 ∧ h02))
    (b28 : ¬ (h02 ∧ h12))
    (b29 : ¬ (h12 ∧ h23))
    (b30 : ¬ (h13 ∧ h23))
    (b31 : ¬ (d02 ∧ d23 ∧ d31))
    (b32 : ¬ (d10 ∧ d23 ∧ h03))
    (b33 : ¬ (d10 ∧ h03 ∧ h23))
    (b34 : ¬ (d12 ∧ d23 ∧ d30))
    (b35 : ¬ (d13 ∧ d20 ∧ h03))
    (b36 : ¬ (d13 ∧ h02 ∧ h03))
    (b37 : ¬ (d20 ∧ h03 ∧ h13))
    (b38 : ¬ (d21 ∧ d23 ∧ d30))
    (b39 : ¬ (d21 ∧ d23 ∧ d31))
    (b40 : ¬ (d21 ∧ d30 ∧ d32))
    (b41 : ¬ (d21 ∧ d30 ∧ h23))
    (b42 : ¬ (d21 ∧ d31 ∧ d32))
    (b43 : ¬ (d21 ∧ d31 ∧ h23))
    (b44 : ¬ (d21 ∧ d32 ∧ h03))
    (b45 : ¬ (d21 ∧ d32 ∧ h13))
    (b46 : ¬ (d23 ∧ d30 ∧ h12))
    (b47 : ¬ (d23 ∧ d31 ∧ h12))
    (b48 : ¬ (d23 ∧ h01 ∧ h03))
    (b49 : ¬ (h01 ∧ h03 ∧ h23))
    (b50 : ¬ (h02 ∧ h03 ∧ h13))
    (cN0 : ¬ d01 → ¬ d02 → ¬ d03 → N)
    (cN2 : ¬ d01 → ¬ d03 → ¬ d21 → ¬ d23 → N)
    (cN3 : ¬ d01 → ¬ d21 → ¬ d31 → N)
    (cD0 : ¬ d10 → ¬ d12 → ¬ d13 → ¬ d21 → ¬ h01 → ¬ h12 → ¬ h13 → D)
    (cD1 : ¬ d10 → ¬ d12 → ¬ d21 → ¬ d23 → ¬ h01 → ¬ h03 → ¬ h12 → ¬ h23 → D)
    (cD2 : ¬ d12 → ¬ d13 → ¬ d20 → ¬ d21 → ¬ h02 → ¬ h03 → ¬ h12 → ¬ h13 → D)
    (cD3 : ¬ d12 → ¬ d20 → ¬ d21 → ¬ d23 → ¬ h02 → ¬ h12 → ¬ h23 → D)
    (cH0 : ¬ d01 → ¬ d03 → H)
    (cH1 : ¬ d01 → ¬ d31 → H)
    (cE5 : ¬ d10 → ¬ d12 → ¬ d13 → ¬ d20 → ¬ d23 → ¬ d32 → ¬ h02 → ¬ h23 → E)
    (cJ0 : ¬ d13 → ¬ d30 → ¬ d31 → ¬ d32 → ¬ h03 → ¬ h13 → ¬ h23 → J)
    (cJ1 : ¬ d12 → ¬ d13 → ¬ d30 → ¬ d31 → ¬ h02 → ¬ h03 → ¬ h12 → ¬ h13 → J)
    (cJ2 : ¬ d10 → ¬ d13 → ¬ d31 → ¬ d32 → ¬ h01 → ¬ h02 → ¬ h13 → ¬ h23 → J)
    (cJ3 : ¬ d10 → ¬ d12 → ¬ d13 → ¬ d31 → ¬ h01 → ¬ h12 → ¬ h13 → J)
    (cI3 : ¬ d01 → ¬ d02 → ¬ d10 → ¬ d13 → ¬ d20 → ¬ d23 → ¬ d31 → ¬ d32 → ¬ h01 → ¬ h02 → ¬ h13 → ¬ h23 → I)
    (cI5 : ¬ d01 → ¬ d02 → ¬ d10 → ¬ d20 → ¬ d30 → ¬ d31 → ¬ d32 → ¬ h01 → ¬ h02 → I)
    (cI6 : ¬ d02 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d20 → ¬ d23 → ¬ d32 → ¬ h02 → ¬ h23 → I)
    (cI8 : ¬ d02 → ¬ d10 → ¬ d12 → ¬ d20 → ¬ d30 → ¬ d32 → ¬ h02 → I)
    (cL5 : ¬ d10 → ¬ d20 → ¬ d30 → ¬ d31 → ¬ d32 → ¬ h01 → ¬ h02 → L)
    (cL6 : ¬ d10 → ¬ d12 → ¬ d13 → ¬ d20 → ¬ d23 → ¬ d32 → ¬ h02 → ¬ h23 → L)
    (cL7 : ¬ d10 → ¬ d12 → ¬ d13 → ¬ d20 → ¬ d30 → ¬ h02 → ¬ h03 → L)
    (cR0 : ¬ d10 → ¬ d12 → ¬ d13 → ¬ d31 → ¬ h01 → ¬ h12 → ¬ h13 → R)
    (cR3 : ¬ d12 → ¬ d13 → ¬ d30 → ¬ d31 → ¬ h02 → ¬ h03 → ¬ h12 → ¬ h13 → R)
    (cR4 : ¬ d12 → ¬ d32 → ¬ h02 → ¬ h12 → ¬ h23 → R)
    : N ∧ D ∨ H ∧ (E ∨ J) ∧ (I ∨ L ∧ R) := by
  by_contra hn
  have neg0 : N → D → False := fun pN pD => hn (.inl ⟨pN,pD⟩)
  have neg1 : H → E → I → False := fun pH pE pI => hn (.inr ⟨pH,.inl pE,.inl pI⟩)
  have neg2 : H → E → L → R → False := fun pH pE pL pR => hn (.inr ⟨pH,.inl pE,.inr ⟨pL,pR⟩⟩)
  have neg3 : H → J → I → False := fun pH pJ pI => hn (.inr ⟨pH,.inr pJ,.inl pI⟩)
  have neg4 : H → J → L → R → False := fun pH pJ pL pR => hn (.inr ⟨pH,.inr pJ,.inr ⟨pL,pR⟩⟩)
  have res0 : d31 → ¬ H → ¬ d01 → False :=
    fun pd31 pH pd01 => pH (cH0 pd01 (fun pd03 => b3 ⟨pd03, pd31⟩))
  have res1 : d31 → ¬ N → ¬ d01 → ¬ d02 → False :=
    fun pd31 pN pd01 pd02 => pN (cN0 pd01 pd02 (fun pd03 => b3 ⟨pd03, pd31⟩))
  have res2 : d31 → ¬ N → ¬ d01 → ¬ d21 → ¬ d23 → False :=
    fun pd31 pN pd01 pd21 pd23 => pN (cN2 pd01 (fun pd03 => b3 ⟨pd03, pd31⟩) pd21 pd23)
  have res5 : d31 → ¬ H → False :=
    fun pd31 pH => res0 pd31 pH (fun pd01 => b0 pd01)
  have res6 : ¬ H → ¬ d31 → False :=
    fun pH pd31 => pH (cH1 (fun pd01 => b0 pd01) pd31)
  have res7 : d31 → ¬ N → ¬ d02 → False :=
    fun pd31 pN pd02 => res1 pd31 pN (fun pd01 => b0 pd01) pd02
  have res8 : ¬ N → ¬ d21 → ¬ d31 → False :=
    fun pN pd21 pd31 => pN (cN3 (fun pd01 => b0 pd01) pd21 pd31)
  have res9 : d31 → ¬ N → ¬ d21 → ¬ d23 → False :=
    fun pd31 pN pd21 pd23 => res2 pd31 pN (fun pd01 => b0 pd01) pd21 pd23
  have res12 : ¬ I → ¬ d02 → ¬ d10 → ¬ d20 → ¬ d30 → ¬ d31 → ¬ d32 → ¬ h01 → ¬ h02 → False :=
    fun pI pd02 pd10 pd20 pd30 pd31 pd32 ph01 ph02 =>
      pI (cI5 (fun pd01 => b0 pd01) pd02 pd10 pd20 pd30 pd31 pd32 ph01 ph02)
  have res13 : ¬ I → ¬ d02 → ¬ d10 → ¬ d13 → ¬ d20 → ¬ d23 → ¬ d31 → ¬ d32 → ¬ h01 → ¬ h02 → ¬ h13 → ¬ h23 → False :=
    fun pI pd02 pd10 pd13 pd20 pd23 pd31 pd32 ph01 ph02 ph13 ph23 =>
      pI (cI3 (fun pd01 => b0 pd01) pd02 pd10 pd13 pd20 pd23 pd31 pd32 ph01 ph02 ph13 ph23)
  have res14 : N → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d21 → ¬ h01 → ¬ h12 → ¬ h13 → False :=
    fun pN pd10 pd12 pd13 pd21 ph01 ph12 ph13 =>
      (fun pD => neg0 pN pD) (cD0 pd10 pd12 pd13 pd21 ph01 ph12 ph13)
  have res15 : N → ¬ d12 → ¬ d20 → ¬ d21 → ¬ d23 → ¬ h02 → ¬ h12 → ¬ h23 → False :=
    fun pN pd12 pd20 pd21 pd23 ph02 ph12 ph23 =>
      (fun pD => neg0 pN pD) (cD3 pd12 pd20 pd21 pd23 ph02 ph12 ph23)
  have res16 : N → ¬ d10 → ¬ d12 → ¬ d21 → ¬ d23 → ¬ h01 → ¬ h03 → ¬ h12 → ¬ h23 → False :=
    fun pN pd10 pd12 pd21 pd23 ph01 ph03 ph12 ph23 =>
      (fun pD => neg0 pN pD) (cD1 pd10 pd12 pd21 pd23 ph01 ph03 ph12 ph23)
  have res17 : N → ¬ d12 → ¬ d13 → ¬ d20 → ¬ d21 → ¬ h02 → ¬ h03 → ¬ h12 → ¬ h13 → False :=
    fun pN pd12 pd13 pd20 pd21 ph02 ph03 ph12 ph13 =>
      (fun pD => neg0 pN pD) (cD2 pd12 pd13 pd20 pd21 ph02 ph03 ph12 ph13)
  have res18 : E → I → d31 → False :=
    fun pE pI pd31 => res5 pd31 (fun pH => neg1 pH pE pI)
  have res19 : E → I → ¬ d31 → False :=
    fun pE pI pd31 => res6 (fun pH => neg1 pH pE pI) pd31
  have res21 : I → J → ¬ d31 → False :=
    fun pI pJ pd31 => res6 (fun pH => neg3 pH pJ pI) pd31
  have res22 : E → L → R → d31 → False :=
    fun pE pL pR pd31 => res5 pd31 (fun pH => neg2 pH pE pL pR)
  have res23 : E → L → R → ¬ d31 → False :=
    fun pE pL pR pd31 => res6 (fun pH => neg2 pH pE pL pR) pd31
  have res25 : J → L → R → ¬ d31 → False :=
    fun pJ pL pR pd31 => res6 (fun pH => neg4 pH pJ pL pR) pd31
  have res27 : I → ¬ d13 → ¬ d30 → ¬ d31 → ¬ d32 → ¬ h03 → ¬ h13 → ¬ h23 → False :=
    fun pI pd13 pd30 pd31 pd32 ph03 ph13 ph23 =>
      (fun pJ => res21 pI pJ pd31) (cJ0 pd13 pd30 pd31 pd32 ph03 ph13 ph23)
  have res28 : I → ¬ d10 → ¬ d13 → ¬ d31 → ¬ d32 → ¬ h01 → ¬ h02 → ¬ h13 → ¬ h23 → False :=
    fun pI pd10 pd13 pd31 pd32 ph01 ph02 ph13 ph23 =>
      (fun pJ => res21 pI pJ pd31) (cJ2 pd10 pd13 pd31 pd32 ph01 ph02 ph13 ph23)
  have res30 : L → R → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d31 → ¬ h01 → ¬ h12 → ¬ h13 → False :=
    fun pL pR pd10 pd12 pd13 pd31 ph01 ph12 ph13 =>
      (fun pJ => res25 pJ pL pR pd31) (cJ3 pd10 pd12 pd13 pd31 ph01 ph12 ph13)
  have res33 : L → R → ¬ d12 → ¬ d13 → ¬ d30 → ¬ d31 → ¬ h02 → ¬ h03 → ¬ h12 → ¬ h13 → False :=
    fun pL pR pd12 pd13 pd30 pd31 ph02 ph03 ph12 ph13 =>
      (fun pJ => res25 pJ pL pR pd31) (cJ1 pd12 pd13 pd30 pd31 ph02 ph03 ph12 ph13)
  have res34 : E → L → d31 → ¬ d12 → ¬ d32 → ¬ h02 → ¬ h12 → ¬ h23 → False :=
    fun pE pL pd31 pd12 pd32 ph02 ph12 ph23 => (fun pR => res22 pE pL pR pd31) (cR4 pd12 pd32 ph02 ph12 ph23)
  have res36 : E → L → ¬ d12 → ¬ d31 → ¬ d32 → ¬ h02 → ¬ h12 → ¬ h23 → False :=
    fun pE pL pd12 pd31 pd32 ph02 ph12 ph23 => (fun pR => res23 pE pL pR pd31) (cR4 pd12 pd32 ph02 ph12 ph23)
  have res37 : L → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d31 → ¬ h01 → ¬ h12 → ¬ h13 → False :=
    fun pL pd10 pd12 pd13 pd31 ph01 ph12 ph13 =>
      (fun pR => res30 pL pR pd10 pd12 pd13 pd31 ph01 ph12 ph13) (cR0 pd10 pd12 pd13 pd31 ph01 ph12 ph13)
  have res39 : L → ¬ d12 → ¬ d13 → ¬ d30 → ¬ d31 → ¬ h02 → ¬ h03 → ¬ h12 → ¬ h13 → False :=
    fun pL pd12 pd13 pd30 pd31 ph02 ph03 ph12 ph13 =>
      (fun pR => res33 pL pR pd12 pd13 pd30 pd31 ph02 ph03 ph12 ph13) (cR3 pd12 pd13 pd30 pd31 ph02 ph03 ph12 ph13)
  have res46 : ¬ d10 → ¬ d12 → ¬ d13 → ¬ d20 → ¬ d30 → ¬ d31 → ¬ h02 → ¬ h03 → ¬ h12 → ¬ h13 → False :=
    fun pd10 pd12 pd13 pd20 pd30 pd31 ph02 ph03 ph12 ph13 =>
      (fun pL => res39 pL pd12 pd13 pd30 pd31 ph02 ph03 ph12 ph13) (cL7 pd10 pd12 pd13 pd20 pd30 ph02 ph03)
  have res48 : E → d31 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d20 → ¬ d23 → ¬ d32 → ¬ h02 → ¬ h12 → ¬ h23 → False :=
    fun pE pd31 pd10 pd12 pd13 pd20 pd23 pd32 ph02 ph12 ph23 =>
      (fun pL => res34 pE pL pd31 pd12 pd32 ph02 ph12 ph23) (cL6 pd10 pd12 pd13 pd20 pd23 pd32 ph02 ph23)
  have res49 : E → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d20 → ¬ d23 → ¬ d31 → ¬ d32 → ¬ h02 → ¬ h12 → ¬ h23 → False :=
    fun pE pd10 pd12 pd13 pd20 pd23 pd31 pd32 ph02 ph12 ph23 =>
      (fun pL => res36 pE pL pd12 pd31 pd32 ph02 ph12 ph23) (cL6 pd10 pd12 pd13 pd20 pd23 pd32 ph02 ph23)
  have res50 : ¬ d10 → ¬ d12 → ¬ d13 → ¬ d20 → ¬ d30 → ¬ d31 → ¬ d32 → ¬ h01 → ¬ h02 → ¬ h12 → ¬ h13 → False :=
    fun pd10 pd12 pd13 pd20 pd30 pd31 pd32 ph01 ph02 ph12 ph13 =>
      (fun pL => res37 pL pd10 pd12 pd13 pd31 ph01 ph12 ph13) (cL5 pd10 pd20 pd30 pd31 pd32 ph01 ph02)
  have res54 : I → d31 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d20 → ¬ d23 → ¬ d32 → ¬ h02 → ¬ h23 → False :=
    fun pI pd31 pd10 pd12 pd13 pd20 pd23 pd32 ph02 ph23 =>
      (fun pE => res18 pE pI pd31) (cE5 pd10 pd12 pd13 pd20 pd23 pd32 ph02 ph23)
  have res56 : I → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d20 → ¬ d23 → ¬ d31 → ¬ d32 → ¬ h02 → ¬ h23 → False :=
    fun pI pd10 pd12 pd13 pd20 pd23 pd31 pd32 ph02 ph23 =>
      (fun pE => res19 pE pI pd31) (cE5 pd10 pd12 pd13 pd20 pd23 pd32 ph02 ph23)
  have res58 : d31 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d20 → ¬ d23 → ¬ d32 → ¬ h02 → ¬ h12 → ¬ h23 → False :=
    fun pd31 pd10 pd12 pd13 pd20 pd23 pd32 ph02 ph12 ph23 =>
      (fun pE => res48 pE pd31 pd10 pd12 pd13 pd20 pd23 pd32 ph02 ph12 ph23) (cE5 pd10 pd12 pd13 pd20 pd23 pd32 ph02 ph23)
  have res59 : ¬ d10 → ¬ d12 → ¬ d13 → ¬ d20 → ¬ d23 → ¬ d31 → ¬ d32 → ¬ h02 → ¬ h12 → ¬ h23 → False :=
    fun pd10 pd12 pd13 pd20 pd23 pd31 pd32 ph02 ph12 ph23 =>
      (fun pE => res49 pE pd10 pd12 pd13 pd20 pd23 pd31 pd32 ph02 ph12 ph23) (cE5 pd10 pd12 pd13 pd20 pd23 pd32 ph02 ph23)
  have res62 : d31 → ¬ d02 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d20 → ¬ d23 → ¬ d32 → ¬ h02 → ¬ h23 → False :=
    fun pd31 pd02 pd10 pd12 pd13 pd20 pd23 pd32 ph02 ph23 =>
      (fun pI => res54 pI pd31 pd10 pd12 pd13 pd20 pd23 pd32 ph02 ph23) (cI6 pd02 pd10 pd12 pd13 pd20 pd23 pd32 ph02 ph23)
  have res63 : ¬ d02 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d20 → ¬ d23 → ¬ d31 → ¬ d32 → ¬ h02 → ¬ h23 → False :=
    fun pd02 pd10 pd12 pd13 pd20 pd23 pd31 pd32 ph02 ph23 =>
      (fun pI => res56 pI pd10 pd12 pd13 pd20 pd23 pd31 pd32 ph02 ph23) (cI6 pd02 pd10 pd12 pd13 pd20 pd23 pd32 ph02 ph23)
  have res64 : ¬ d02 → ¬ d10 → ¬ d13 → ¬ d20 → ¬ d23 → ¬ d31 → ¬ d32 → ¬ h01 → ¬ h02 → ¬ h13 → ¬ h23 → False :=
    fun pd02 pd10 pd13 pd20 pd23 pd31 pd32 ph01 ph02 ph13 ph23 =>
      res13 (fun pI => res28 pI pd10 pd13 pd31 pd32 ph01 ph02 ph13 ph23) pd02 pd10 pd13 pd20 pd23 pd31 pd32 ph01 ph02 ph13 ph23
  have res65 : ¬ d02 → ¬ d10 → ¬ d13 → ¬ d20 → ¬ d30 → ¬ d31 → ¬ d32 → ¬ h01 → ¬ h02 → ¬ h13 → ¬ h23 → False :=
    fun pd02 pd10 pd13 pd20 pd30 pd31 pd32 ph01 ph02 ph13 ph23 =>
      res12 (fun pI => res28 pI pd10 pd13 pd31 pd32 ph01 ph02 ph13 ph23) pd02 pd10 pd20 pd30 pd31 pd32 ph01 ph02
  have res66 : ¬ d02 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d20 → ¬ d30 → ¬ d31 → ¬ d32 → ¬ h02 → ¬ h03 → ¬ h13 → ¬ h23 → False :=
    fun pd02 pd10 pd12 pd13 pd20 pd30 pd31 pd32 ph02 ph03 ph13 ph23 =>
      (fun pI => res27 pI pd13 pd30 pd31 pd32 ph03 ph13 ph23) (cI8 pd02 pd10 pd12 pd20 pd30 pd32 ph02)
  have res67 : d31 → ¬ d12 → ¬ d20 → ¬ d21 → ¬ d23 → ¬ h02 → ¬ h12 → ¬ h23 → False :=
    fun pd31 pd12 pd20 pd21 pd23 ph02 ph12 ph23 =>
      res9 pd31 (fun pN => res15 pN pd12 pd20 pd21 pd23 ph02 ph12 ph23) pd21 pd23
  have res68 : ¬ d10 → ¬ d12 → ¬ d13 → ¬ d21 → ¬ d31 → ¬ h01 → ¬ h12 → ¬ h13 → False :=
    fun pd10 pd12 pd13 pd21 pd31 ph01 ph12 ph13 =>
      res8 (fun pN => res14 pN pd10 pd12 pd13 pd21 ph01 ph12 ph13) pd21 pd31
  have res69 : ¬ d12 → ¬ d20 → ¬ d21 → ¬ d23 → ¬ d31 → ¬ h02 → ¬ h12 → ¬ h23 → False :=
    fun pd12 pd20 pd21 pd23 pd31 ph02 ph12 ph23 =>
      res8 (fun pN => res15 pN pd12 pd20 pd21 pd23 ph02 ph12 ph23) pd21 pd31
  have res70 : d31 → ¬ d02 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d21 → ¬ h01 → ¬ h12 → ¬ h13 → False :=
    fun pd31 pd02 pd10 pd12 pd13 pd21 ph01 ph12 ph13 =>
      res7 pd31 (fun pN => res14 pN pd10 pd12 pd13 pd21 ph01 ph12 ph13) pd02
  have res71 : d31 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d21 → ¬ d23 → ¬ h01 → ¬ h12 → ¬ h13 → False :=
    fun pd31 pd10 pd12 pd13 pd21 pd23 ph01 ph12 ph13 =>
      res9 pd31 (fun pN => res14 pN pd10 pd12 pd13 pd21 ph01 ph12 ph13) pd21 pd23
  have res72 : d31 → ¬ d10 → ¬ d12 → ¬ d21 → ¬ d23 → ¬ h01 → ¬ h03 → ¬ h12 → ¬ h23 → False :=
    fun pd31 pd10 pd12 pd21 pd23 ph01 ph03 ph12 ph23 =>
      res9 pd31 (fun pN => res16 pN pd10 pd12 pd21 pd23 ph01 ph03 ph12 ph23) pd21 pd23
  have res73 : ¬ d10 → ¬ d12 → ¬ d21 → ¬ d23 → ¬ d31 → ¬ h01 → ¬ h03 → ¬ h12 → ¬ h23 → False :=
    fun pd10 pd12 pd21 pd23 pd31 ph01 ph03 ph12 ph23 =>
      res8 (fun pN => res16 pN pd10 pd12 pd21 pd23 ph01 ph03 ph12 ph23) pd21 pd31
  have res74 : ¬ d12 → ¬ d13 → ¬ d20 → ¬ d21 → ¬ d31 → ¬ h02 → ¬ h03 → ¬ h12 → ¬ h13 → False :=
    fun pd12 pd13 pd20 pd21 pd31 ph02 ph03 ph12 ph13 =>
      res8 (fun pN => res17 pN pd12 pd13 pd20 pd21 ph02 ph03 ph12 ph13) pd21 pd31
  have res75 : d31 → ¬ d02 → ¬ d12 → ¬ d13 → ¬ d20 → ¬ d21 → ¬ h02 → ¬ h03 → ¬ h12 → ¬ h13 → False :=
    fun pd31 pd02 pd12 pd13 pd20 pd21 ph02 ph03 ph12 ph13 =>
      res7 pd31 (fun pN => res17 pN pd12 pd13 pd20 pd21 ph02 ph03 ph12 ph13) pd02
  have res76 : d31 → ¬ d12 → ¬ d13 → ¬ d20 → ¬ d21 → ¬ d23 → ¬ h02 → ¬ h03 → ¬ h12 → ¬ h13 → False :=
    fun pd31 pd12 pd13 pd20 pd21 pd23 ph02 ph03 ph12 ph13 =>
      res9 pd31 (fun pN => res17 pN pd12 pd13 pd20 pd21 ph02 ph03 ph12 ph13) pd21 pd23
  have res77 : d23 → d31 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d21 → ¬ h01 → ¬ h12 → ¬ h13 → False :=
    fun pd23 pd31 pd10 pd12 pd13 pd21 ph01 ph12 ph13 =>
      res70 pd31 (fun pd02 => b31 ⟨pd02, pd23, pd31⟩) pd10 pd12 pd13 pd21 ph01 ph12 ph13
  have res78 : d23 → d31 → ¬ d12 → ¬ d13 → ¬ d20 → ¬ d21 → ¬ h02 → ¬ h03 → ¬ h12 → ¬ h13 → False :=
    fun pd23 pd31 pd12 pd13 pd20 pd21 ph02 ph03 ph12 ph13 =>
      res75 pd31 (fun pd02 => b31 ⟨pd02, pd23, pd31⟩) pd12 pd13 pd20 pd21 ph02 ph03 ph12 ph13
  have res79 : d31 → h12 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d20 → ¬ d23 → ¬ d32 → ¬ h02 → ¬ h23 → False :=
    fun pd31 ph12 pd10 pd12 pd13 pd20 pd23 pd32 ph02 ph23 =>
      res62 pd31 (fun pd02 => b2 ⟨pd02, ph12⟩) pd10 pd12 pd13 pd20 pd23 pd32 ph02 ph23
  have res80 : h12 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d20 → ¬ d23 → ¬ d31 → ¬ d32 → ¬ h02 → ¬ h23 → False :=
    fun ph12 pd10 pd12 pd13 pd20 pd23 pd31 pd32 ph02 ph23 =>
      res63 (fun pd02 => b2 ⟨pd02, ph12⟩) pd10 pd12 pd13 pd20 pd23 pd31 pd32 ph02 ph23
  have res81 : d12 → ¬ d10 → ¬ d13 → ¬ d20 → ¬ d23 → ¬ d31 → ¬ d32 → ¬ h01 → ¬ h02 → ¬ h13 → ¬ h23 → False :=
    fun pd12 pd10 pd13 pd20 pd23 pd31 pd32 ph01 ph02 ph13 ph23 =>
      res64 (fun pd02 => b1 ⟨pd02, pd12⟩) pd10 pd13 pd20 pd23 pd31 pd32 ph01 ph02 ph13 ph23
  have res82 : d12 → ¬ d10 → ¬ d13 → ¬ d20 → ¬ d30 → ¬ d31 → ¬ d32 → ¬ h01 → ¬ h02 → ¬ h13 → ¬ h23 → False :=
    fun pd12 pd10 pd13 pd20 pd30 pd31 pd32 ph01 ph02 ph13 ph23 =>
      res65 (fun pd02 => b1 ⟨pd02, pd12⟩) pd10 pd13 pd20 pd30 pd31 pd32 ph01 ph02 ph13 ph23
  have res84 : h12 → ¬ d10 → ¬ d13 → ¬ d20 → ¬ d30 → ¬ d31 → ¬ d32 → ¬ h01 → ¬ h02 → ¬ h13 → ¬ h23 → False :=
    fun ph12 pd10 pd13 pd20 pd30 pd31 pd32 ph01 ph02 ph13 ph23 =>
      res65 (fun pd02 => b2 ⟨pd02, ph12⟩) pd10 pd13 pd20 pd30 pd31 pd32 ph01 ph02 ph13 ph23
  have res85 : h12 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d20 → ¬ d30 → ¬ d31 → ¬ d32 → ¬ h02 → ¬ h03 → ¬ h13 → ¬ h23 → False :=
    fun ph12 pd10 pd12 pd13 pd20 pd30 pd31 pd32 ph02 ph03 ph13 ph23 =>
      res66 (fun pd02 => b2 ⟨pd02, ph12⟩) pd10 pd12 pd13 pd20 pd30 pd31 pd32 ph02 ph03 ph13 ph23
  have res86 : ¬ d12 → ¬ d20 → ¬ d21 → ¬ d23 → ¬ h02 → ¬ h12 → ¬ h23 → False :=
    fun pd12 pd20 pd21 pd23 ph02 ph12 ph23 =>
      res69 pd12 pd20 pd21 pd23 (fun pd31 => res67 pd31 pd12 pd20 pd21 pd23 ph02 ph12 ph23) ph02 ph12 ph23
  have res87 : d23 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d21 → ¬ h01 → ¬ h12 → ¬ h13 → False :=
    fun pd23 pd10 pd12 pd13 pd21 ph01 ph12 ph13 =>
      res68 pd10 pd12 pd13 pd21 (fun pd31 => res77 pd23 pd31 pd10 pd12 pd13 pd21 ph01 ph12 ph13) ph01 ph12 ph13
  have res88 : ¬ d10 → ¬ d12 → ¬ d13 → ¬ d21 → ¬ d23 → ¬ h01 → ¬ h12 → ¬ h13 → False :=
    fun pd10 pd12 pd13 pd21 pd23 ph01 ph12 ph13 =>
      res68 pd10 pd12 pd13 pd21 (fun pd31 => res71 pd31 pd10 pd12 pd13 pd21 pd23 ph01 ph12 ph13) ph01 ph12 ph13
  have res89 : ¬ d10 → ¬ d12 → ¬ d21 → ¬ d23 → ¬ h01 → ¬ h03 → ¬ h12 → ¬ h23 → False :=
    fun pd10 pd12 pd21 pd23 ph01 ph03 ph12 ph23 =>
      res73 pd10 pd12 pd21 pd23 (fun pd31 => res72 pd31 pd10 pd12 pd21 pd23 ph01 ph03 ph12 ph23) ph01 ph03 ph12 ph23
  have res90 : d23 → ¬ d12 → ¬ d13 → ¬ d20 → ¬ d21 → ¬ h02 → ¬ h03 → ¬ h12 → ¬ h13 → False :=
    fun pd23 pd12 pd13 pd20 pd21 ph02 ph03 ph12 ph13 =>
      res74 pd12 pd13 pd20 pd21 (fun pd31 => res78 pd23 pd31 pd12 pd13 pd20 pd21 ph02 ph03 ph12 ph13) ph02 ph03 ph12 ph13
  have res91 : h12 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d20 → ¬ d23 → ¬ d32 → ¬ h02 → ¬ h23 → False :=
    fun ph12 pd10 pd12 pd13 pd20 pd23 pd32 ph02 ph23 =>
      res80 ph12 pd10 pd12 pd13 pd20 pd23 (fun pd31 => res79 pd31 ph12 pd10 pd12 pd13 pd20 pd23 pd32 ph02 ph23) pd32 ph02 ph23
  have res92 : ¬ d10 → ¬ d12 → ¬ d13 → ¬ d20 → ¬ d23 → ¬ d32 → ¬ h02 → ¬ h12 → ¬ h23 → False :=
    fun pd10 pd12 pd13 pd20 pd23 pd32 ph02 ph12 ph23 =>
      res59 pd10 pd12 pd13 pd20 pd23 (fun pd31 => res58 pd31 pd10 pd12 pd13 pd20 pd23 pd32 ph02 ph12 ph23) pd32 ph02 ph12 ph23
  have res93 : ¬ d12 → ¬ d13 → ¬ d20 → ¬ d21 → ¬ d23 → ¬ h02 → ¬ h03 → ¬ h12 → ¬ h13 → False :=
    fun pd12 pd13 pd20 pd21 pd23 ph02 ph03 ph12 ph13 =>
      res74 pd12 pd13 pd20 pd21 (fun pd31 => res76 pd31 pd12 pd13 pd20 pd21 pd23 ph02 ph03 ph12 ph13) ph02 ph03 ph12 ph13
  have res94 : d12 → ¬ d10 → ¬ d13 → ¬ d20 → ¬ d23 → ¬ d32 → ¬ h01 → ¬ h02 → ¬ h13 → ¬ h23 → False :=
    fun pd12 pd10 pd13 pd20 pd23 pd32 ph01 ph02 ph13 ph23 =>
      res81 pd12 pd10 pd13 pd20 pd23 (fun pd31 => b11 ⟨pd12, pd31⟩) pd32 ph01 ph02 ph13 ph23
  have res95 : d12 → ¬ d10 → ¬ d13 → ¬ d20 → ¬ d30 → ¬ d32 → ¬ h01 → ¬ h02 → ¬ h13 → ¬ h23 → False :=
    fun pd12 pd10 pd13 pd20 pd30 pd32 ph01 ph02 ph13 ph23 =>
      res82 pd12 pd10 pd13 pd20 pd30 (fun pd31 => b11 ⟨pd12, pd31⟩) pd32 ph01 ph02 ph13 ph23
  have res96 : d21 → d23 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d20 → ¬ d30 → ¬ h02 → ¬ h03 → ¬ h12 → ¬ h13 → False :=
    fun pd21 pd23 pd10 pd12 pd13 pd20 pd30 ph02 ph03 ph12 ph13 =>
      res46 pd10 pd12 pd13 pd20 pd30 (fun pd31 => b39 ⟨pd21, pd23, pd31⟩) ph02 ph03 ph12 ph13
  have res97 : d21 → d32 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d20 → ¬ d30 → ¬ h02 → ¬ h03 → ¬ h12 → ¬ h13 → False :=
    fun pd21 pd32 pd10 pd12 pd13 pd20 pd30 ph02 ph03 ph12 ph13 =>
      res46 pd10 pd12 pd13 pd20 pd30 (fun pd31 => b42 ⟨pd21, pd31, pd32⟩) ph02 ph03 ph12 ph13
  have res98 : d21 → h23 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d20 → ¬ d30 → ¬ h02 → ¬ h03 → ¬ h12 → ¬ h13 → False :=
    fun pd21 ph23 pd10 pd12 pd13 pd20 pd30 ph02 ph03 ph12 ph13 =>
      res46 pd10 pd12 pd13 pd20 pd30 (fun pd31 => b43 ⟨pd21, pd31, ph23⟩) ph02 ph03 ph12 ph13
  have res99 : d23 → h12 → ¬ d10 → ¬ d13 → ¬ d20 → ¬ d30 → ¬ d32 → ¬ h01 → ¬ h02 → ¬ h13 → ¬ h23 → False :=
    fun pd23 ph12 pd10 pd13 pd20 pd30 pd32 ph01 ph02 ph13 ph23 =>
      res84 ph12 pd10 pd13 pd20 pd30 (fun pd31 => b47 ⟨pd23, pd31, ph12⟩) pd32 ph01 ph02 ph13 ph23
  have res100 : d21 → d23 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d20 → ¬ d30 → ¬ d32 → ¬ h01 → ¬ h02 → ¬ h12 → ¬ h13 → False :=
    fun pd21 pd23 pd10 pd12 pd13 pd20 pd30 pd32 ph01 ph02 ph12 ph13 =>
      res50 pd10 pd12 pd13 pd20 pd30 (fun pd31 => b39 ⟨pd21, pd23, pd31⟩) pd32 ph01 ph02 ph12 ph13
  have res101 : d21 → h23 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d20 → ¬ d30 → ¬ d32 → ¬ h01 → ¬ h02 → ¬ h12 → ¬ h13 → False :=
    fun pd21 ph23 pd10 pd12 pd13 pd20 pd30 pd32 ph01 ph02 ph12 ph13 =>
      res50 pd10 pd12 pd13 pd20 pd30 (fun pd31 => b43 ⟨pd21, pd31, ph23⟩) pd32 ph01 ph02 ph12 ph13
  have res102 : d23 → h12 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d20 → ¬ d30 → ¬ d32 → ¬ h02 → ¬ h03 → ¬ h13 → ¬ h23 → False :=
    fun pd23 ph12 pd10 pd12 pd13 pd20 pd30 pd32 ph02 ph03 ph13 ph23 =>
      res85 ph12 pd10 pd12 pd13 pd20 pd30 (fun pd31 => b47 ⟨pd23, pd31, ph12⟩) pd32 ph02 ph03 ph13 ph23
  have res103 : d12 → d23 → ¬ d10 → ¬ d13 → ¬ d20 → ¬ d32 → ¬ h01 → ¬ h02 → ¬ h13 → ¬ h23 → False :=
    fun pd12 pd23 pd10 pd13 pd20 pd32 ph01 ph02 ph13 ph23 =>
      res95 pd12 pd10 pd13 pd20 (fun pd30 => b34 ⟨pd12, pd23, pd30⟩) pd32 ph01 ph02 ph13 ph23
  have res104 : d21 → d23 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d20 → ¬ h02 → ¬ h03 → ¬ h12 → ¬ h13 → False :=
    fun pd21 pd23 pd10 pd12 pd13 pd20 ph02 ph03 ph12 ph13 =>
      res96 pd21 pd23 pd10 pd12 pd13 pd20 (fun pd30 => b38 ⟨pd21, pd23, pd30⟩) ph02 ph03 ph12 ph13
  have res105 : d21 → d32 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d20 → ¬ h02 → ¬ h03 → ¬ h12 → ¬ h13 → False :=
    fun pd21 pd32 pd10 pd12 pd13 pd20 ph02 ph03 ph12 ph13 =>
      res97 pd21 pd32 pd10 pd12 pd13 pd20 (fun pd30 => b40 ⟨pd21, pd30, pd32⟩) ph02 ph03 ph12 ph13
  have res106 : d21 → h23 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d20 → ¬ h02 → ¬ h03 → ¬ h12 → ¬ h13 → False :=
    fun pd21 ph23 pd10 pd12 pd13 pd20 ph02 ph03 ph12 ph13 =>
      res98 pd21 ph23 pd10 pd12 pd13 pd20 (fun pd30 => b41 ⟨pd21, pd30, ph23⟩) ph02 ph03 ph12 ph13
  have res107 : d23 → h12 → ¬ d10 → ¬ d13 → ¬ d20 → ¬ d32 → ¬ h01 → ¬ h02 → ¬ h13 → ¬ h23 → False :=
    fun pd23 ph12 pd10 pd13 pd20 pd32 ph01 ph02 ph13 ph23 =>
      res99 pd23 ph12 pd10 pd13 pd20 (fun pd30 => b46 ⟨pd23, pd30, ph12⟩) pd32 ph01 ph02 ph13 ph23
  have res108 : d21 → d23 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d20 → ¬ d32 → ¬ h01 → ¬ h02 → ¬ h12 → ¬ h13 → False :=
    fun pd21 pd23 pd10 pd12 pd13 pd20 pd32 ph01 ph02 ph12 ph13 =>
      res100 pd21 pd23 pd10 pd12 pd13 pd20 (fun pd30 => b38 ⟨pd21, pd23, pd30⟩) pd32 ph01 ph02 ph12 ph13
  have res109 : d21 → h23 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d20 → ¬ d32 → ¬ h01 → ¬ h02 → ¬ h12 → ¬ h13 → False :=
    fun pd21 ph23 pd10 pd12 pd13 pd20 pd32 ph01 ph02 ph12 ph13 =>
      res101 pd21 ph23 pd10 pd12 pd13 pd20 (fun pd30 => b41 ⟨pd21, pd30, ph23⟩) pd32 ph01 ph02 ph12 ph13
  have res110 : d23 → h12 → ¬ d10 → ¬ d12 → ¬ d13 → ¬ d20 → ¬ d32 → ¬ h02 → ¬ h03 → ¬ h13 → ¬ h23 → False :=
    fun pd23 ph12 pd10 pd12 pd13 pd20 pd32 ph02 ph03 ph13 ph23 =>
      res102 pd23 ph12 pd10 pd12 pd13 pd20 (fun pd30 => b46 ⟨pd23, pd30, ph12⟩) pd32 ph02 ph03 ph13 ph23
  have res111 : d23 → ¬ d10 → ¬ d12 → ¬ d21 → ¬ h01 → ¬ h12 → ¬ h13 → False :=
    fun pd23 pd10 pd12 pd21 ph01 ph12 ph13 =>
      res87 pd23 pd10 pd12 (fun pd13 => b18 ⟨pd13, pd23⟩) pd21 ph01 ph12 ph13
  have res112 : d23 → ¬ d12 → ¬ d20 → ¬ d21 → ¬ h02 → ¬ h03 → ¬ h12 → ¬ h13 → False :=
    fun pd23 pd12 pd20 pd21 ph02 ph03 ph12 ph13 =>
      res90 pd23 pd12 (fun pd13 => b18 ⟨pd13, pd23⟩) pd20 pd21 ph02 ph03 ph12 ph13
  have res113 : h12 → ¬ d10 → ¬ d12 → ¬ d20 → ¬ d23 → ¬ d32 → ¬ h02 → ¬ h23 → False :=
    fun ph12 pd10 pd12 pd20 pd23 pd32 ph02 ph23 =>
      res91 ph12 pd10 pd12 (fun pd13 => b19 ⟨pd13, ph12⟩) pd20 pd23 pd32 ph02 ph23
  have res114 : h23 → ¬ d10 → ¬ d12 → ¬ d21 → ¬ d23 → ¬ h01 → ¬ h12 → ¬ h13 → False :=
    fun ph23 pd10 pd12 pd21 pd23 ph01 ph12 ph13 =>
      res88 pd10 pd12 (fun pd13 => b20 ⟨pd13, ph23⟩) pd21 pd23 ph01 ph12 ph13
  have res115 : d12 → d23 → ¬ d10 → ¬ d20 → ¬ d32 → ¬ h01 → ¬ h02 → ¬ h13 → ¬ h23 → False :=
    fun pd12 pd23 pd10 pd20 pd32 ph01 ph02 ph13 ph23 =>
      res103 pd12 pd23 pd10 (fun pd13 => b18 ⟨pd13, pd23⟩) pd20 pd32 ph01 ph02 ph13 ph23
  have res116 : d12 → ¬ d10 → ¬ d20 → ¬ d23 → ¬ d32 → ¬ h01 → ¬ h02 → ¬ h13 → ¬ h23 → False :=
    fun pd12 pd10 pd20 pd23 pd32 ph01 ph02 ph13 ph23 =>
      res94 pd12 pd10 (fun pd13 => b9 ⟨pd12, pd13⟩) pd20 pd23 pd32 ph01 ph02 ph13 ph23
  have res117 : d20 → h03 → ¬ d10 → ¬ d12 → ¬ d21 → ¬ d23 → ¬ h01 → ¬ h12 → ¬ h13 → False :=
    fun pd20 ph03 pd10 pd12 pd21 pd23 ph01 ph12 ph13 =>
      res88 pd10 pd12 (fun pd13 => b35 ⟨pd13, pd20, ph03⟩) pd21 pd23 ph01 ph12 ph13
  have res118 : d21 → d23 → ¬ d10 → ¬ d12 → ¬ d20 → ¬ h02 → ¬ h03 → ¬ h12 → ¬ h13 → False :=
    fun pd21 pd23 pd10 pd12 pd20 ph02 ph03 ph12 ph13 =>
      res104 pd21 pd23 pd10 pd12 (fun pd13 => b18 ⟨pd13, pd23⟩) pd20 ph02 ph03 ph12 ph13
  have res119 : d21 → d32 → ¬ d10 → ¬ d12 → ¬ d20 → ¬ h02 → ¬ h03 → ¬ h12 → ¬ h13 → False :=
    fun pd21 pd32 pd10 pd12 pd20 ph02 ph03 ph12 ph13 =>
      res105 pd21 pd32 pd10 pd12 (fun pd13 => b17 ⟨pd13, pd21⟩) pd20 ph02 ph03 ph12 ph13
  have res120 : d21 → h23 → ¬ d10 → ¬ d12 → ¬ d20 → ¬ h02 → ¬ h03 → ¬ h12 → ¬ h13 → False :=
    fun pd21 ph23 pd10 pd12 pd20 ph02 ph03 ph12 ph13 =>
      res106 pd21 ph23 pd10 pd12 (fun pd13 => b20 ⟨pd13, ph23⟩) pd20 ph02 ph03 ph12 ph13
  have res121 : d21 → ¬ d10 → ¬ d12 → ¬ d20 → ¬ d23 → ¬ d32 → ¬ h02 → ¬ h12 → ¬ h23 → False :=
    fun pd21 pd10 pd12 pd20 pd23 pd32 ph02 ph12 ph23 =>
      res92 pd10 pd12 (fun pd13 => b17 ⟨pd13, pd21⟩) pd20 pd23 pd32 ph02 ph12 ph23
  have res122 : d23 → h12 → ¬ d10 → ¬ d20 → ¬ d32 → ¬ h01 → ¬ h02 → ¬ h13 → ¬ h23 → False :=
    fun pd23 ph12 pd10 pd20 pd32 ph01 ph02 ph13 ph23 =>
      res107 pd23 ph12 pd10 (fun pd13 => b19 ⟨pd13, ph12⟩) pd20 pd32 ph01 ph02 ph13 ph23
  have res123 : h02 → h03 → ¬ d10 → ¬ d12 → ¬ d21 → ¬ d23 → ¬ h01 → ¬ h12 → ¬ h13 → False :=
    fun ph02 ph03 pd10 pd12 pd21 pd23 ph01 ph12 ph13 =>
      res88 pd10 pd12 (fun pd13 => b36 ⟨pd13, ph02, ph03⟩) pd21 pd23 ph01 ph12 ph13
  have res124 : h23 → ¬ d12 → ¬ d20 → ¬ d21 → ¬ d23 → ¬ h02 → ¬ h03 → ¬ h12 → ¬ h13 → False :=
    fun ph23 pd12 pd20 pd21 pd23 ph02 ph03 ph12 ph13 =>
      res93 pd12 (fun pd13 => b20 ⟨pd13, ph23⟩) pd20 pd21 pd23 ph02 ph03 ph12 ph13
  have res125 : d21 → d23 → ¬ d10 → ¬ d12 → ¬ d20 → ¬ d32 → ¬ h01 → ¬ h02 → ¬ h12 → ¬ h13 → False :=
    fun pd21 pd23 pd10 pd12 pd20 pd32 ph01 ph02 ph12 ph13 =>
      res108 pd21 pd23 pd10 pd12 (fun pd13 => b18 ⟨pd13, pd23⟩) pd20 pd32 ph01 ph02 ph12 ph13
  have res126 : d21 → h23 → ¬ d10 → ¬ d12 → ¬ d20 → ¬ d32 → ¬ h01 → ¬ h02 → ¬ h12 → ¬ h13 → False :=
    fun pd21 ph23 pd10 pd12 pd20 pd32 ph01 ph02 ph12 ph13 =>
      res109 pd21 ph23 pd10 pd12 (fun pd13 => b20 ⟨pd13, ph23⟩) pd20 pd32 ph01 ph02 ph12 ph13
  have res127 : d23 → h12 → ¬ d10 → ¬ d12 → ¬ d20 → ¬ d32 → ¬ h02 → ¬ h03 → ¬ h13 → ¬ h23 → False :=
    fun pd23 ph12 pd10 pd12 pd20 pd32 ph02 ph03 ph13 ph23 =>
      res110 pd23 ph12 pd10 pd12 (fun pd13 => b19 ⟨pd13, ph12⟩) pd20 pd32 ph02 ph03 ph13 ph23
  have res128 : d23 → ¬ d10 → ¬ d12 → ¬ d21 → ¬ h01 → ¬ h12 → False :=
    fun pd23 pd10 pd12 pd21 ph01 ph12 => res111 pd23 pd10 pd12 pd21 ph01 ph12 (fun ph13 => b25 ⟨pd23, ph13⟩)
  have res129 : d23 → ¬ d12 → ¬ d20 → ¬ d21 → ¬ h02 → ¬ h03 → ¬ h12 → False :=
    fun pd23 pd12 pd20 pd21 ph02 ph03 ph12 =>
      res112 pd23 pd12 pd20 pd21 ph02 ph03 ph12 (fun ph13 => b25 ⟨pd23, ph13⟩)
  have res130 : h23 → ¬ d10 → ¬ d12 → ¬ d21 → ¬ d23 → ¬ h01 → ¬ h12 → False :=
    fun ph23 pd10 pd12 pd21 pd23 ph01 ph12 =>
      res114 ph23 pd10 pd12 pd21 pd23 ph01 ph12 (fun ph13 => b30 ⟨ph13, ph23⟩)
  have res131 : d12 → d23 → ¬ d10 → ¬ d20 → ¬ d32 → ¬ h01 → ¬ h02 → ¬ h23 → False :=
    fun pd12 pd23 pd10 pd20 pd32 ph01 ph02 ph23 =>
      res115 pd12 pd23 pd10 pd20 pd32 ph01 ph02 (fun ph13 => b25 ⟨pd23, ph13⟩) ph23
  have res132 : d12 → ¬ d10 → ¬ d20 → ¬ d23 → ¬ d32 → ¬ h01 → ¬ h02 → ¬ h23 → False :=
    fun pd12 pd10 pd20 pd23 pd32 ph01 ph02 ph23 =>
      res116 pd12 pd10 pd20 pd23 pd32 ph01 ph02 (fun ph13 => b15 ⟨pd12, ph13⟩) ph23
  have res133 : d20 → h03 → ¬ d10 → ¬ d12 → ¬ d21 → ¬ d23 → ¬ h01 → ¬ h12 → False :=
    fun pd20 ph03 pd10 pd12 pd21 pd23 ph01 ph12 =>
      res117 pd20 ph03 pd10 pd12 pd21 pd23 ph01 ph12 (fun ph13 => b37 ⟨pd20, ph03, ph13⟩)
  have res134 : d21 → d23 → ¬ d10 → ¬ d12 → ¬ d20 → ¬ h02 → ¬ h03 → ¬ h12 → False :=
    fun pd21 pd23 pd10 pd12 pd20 ph02 ph03 ph12 =>
      res118 pd21 pd23 pd10 pd12 pd20 ph02 ph03 ph12 (fun ph13 => b25 ⟨pd23, ph13⟩)
  have res135 : d21 → d32 → ¬ d10 → ¬ d12 → ¬ d20 → ¬ h02 → ¬ h03 → ¬ h12 → False :=
    fun pd21 pd32 pd10 pd12 pd20 ph02 ph03 ph12 =>
      res119 pd21 pd32 pd10 pd12 pd20 ph02 ph03 ph12 (fun ph13 => b45 ⟨pd21, pd32, ph13⟩)
  have res136 : d21 → h23 → ¬ d10 → ¬ d12 → ¬ d20 → ¬ h02 → ¬ h03 → ¬ h12 → False :=
    fun pd21 ph23 pd10 pd12 pd20 ph02 ph03 ph12 =>
      res120 pd21 ph23 pd10 pd12 pd20 ph02 ph03 ph12 (fun ph13 => b30 ⟨ph13, ph23⟩)
  have res137 : d23 → h12 → ¬ d10 → ¬ d20 → ¬ d32 → ¬ h01 → ¬ h02 → ¬ h23 → False :=
    fun pd23 ph12 pd10 pd20 pd32 ph01 ph02 ph23 =>
      res122 pd23 ph12 pd10 pd20 pd32 ph01 ph02 (fun ph13 => b25 ⟨pd23, ph13⟩) ph23
  have res138 : h02 → h03 → ¬ d10 → ¬ d12 → ¬ d21 → ¬ d23 → ¬ h01 → ¬ h12 → False :=
    fun ph02 ph03 pd10 pd12 pd21 pd23 ph01 ph12 =>
      res123 ph02 ph03 pd10 pd12 pd21 pd23 ph01 ph12 (fun ph13 => b50 ⟨ph02, ph03, ph13⟩)
  have res139 : h23 → ¬ d12 → ¬ d20 → ¬ d21 → ¬ d23 → ¬ h02 → ¬ h03 → ¬ h12 → False :=
    fun ph23 pd12 pd20 pd21 pd23 ph02 ph03 ph12 =>
      res124 ph23 pd12 pd20 pd21 pd23 ph02 ph03 ph12 (fun ph13 => b30 ⟨ph13, ph23⟩)
  have res140 : d21 → d23 → ¬ d10 → ¬ d12 → ¬ d20 → ¬ d32 → ¬ h01 → ¬ h02 → ¬ h12 → False :=
    fun pd21 pd23 pd10 pd12 pd20 pd32 ph01 ph02 ph12 =>
      res125 pd21 pd23 pd10 pd12 pd20 pd32 ph01 ph02 ph12 (fun ph13 => b25 ⟨pd23, ph13⟩)
  have res141 : d21 → h23 → ¬ d10 → ¬ d12 → ¬ d20 → ¬ d32 → ¬ h01 → ¬ h02 → ¬ h12 → False :=
    fun pd21 ph23 pd10 pd12 pd20 pd32 ph01 ph02 ph12 =>
      res126 pd21 ph23 pd10 pd12 pd20 pd32 ph01 ph02 ph12 (fun ph13 => b30 ⟨ph13, ph23⟩)
  have res142 : d23 → h12 → ¬ d10 → ¬ d12 → ¬ d20 → ¬ d32 → ¬ h02 → ¬ h03 → ¬ h23 → False :=
    fun pd23 ph12 pd10 pd12 pd20 pd32 ph02 ph03 ph23 =>
      res127 pd23 ph12 pd10 pd12 pd20 pd32 ph02 ph03 (fun ph13 => b25 ⟨pd23, ph13⟩) ph23
  have res143 : d12 → d23 → ¬ d10 → ¬ d20 → ¬ h01 → ¬ h02 → ¬ h23 → False :=
    fun pd12 pd23 pd10 pd20 ph01 ph02 ph23 =>
      res131 pd12 pd23 pd10 pd20 (fun pd32 => b12 ⟨pd12, pd32⟩) ph01 ph02 ph23
  have res144 : d12 → ¬ d10 → ¬ d20 → ¬ d23 → ¬ h01 → ¬ h02 → ¬ h23 → False :=
    fun pd12 pd10 pd20 pd23 ph01 ph02 ph23 =>
      res132 pd12 pd10 pd20 pd23 (fun pd32 => b12 ⟨pd12, pd32⟩) ph01 ph02 ph23
  have res145 : d23 → h12 → ¬ d10 → ¬ d20 → ¬ h01 → ¬ h02 → ¬ h23 → False :=
    fun pd23 ph12 pd10 pd20 ph01 ph02 ph23 =>
      res137 pd23 ph12 pd10 pd20 (fun pd32 => b26 ⟨pd32, ph12⟩) ph01 ph02 ph23
  have res146 : h12 → ¬ d10 → ¬ d12 → ¬ d20 → ¬ d23 → ¬ h02 → ¬ h23 → False :=
    fun ph12 pd10 pd12 pd20 pd23 ph02 ph23 =>
      res113 ph12 pd10 pd12 pd20 pd23 (fun pd32 => b26 ⟨pd32, ph12⟩) ph02 ph23
  have res147 : d23 → h12 → ¬ d10 → ¬ d12 → ¬ d20 → ¬ h02 → ¬ h03 → ¬ h23 → False :=
    fun pd23 ph12 pd10 pd12 pd20 ph02 ph03 ph23 =>
      res142 pd23 ph12 pd10 pd12 pd20 (fun pd32 => b26 ⟨pd32, ph12⟩) ph02 ph03 ph23
  have res148 : d21 → d23 → h03 → ¬ d10 → ¬ d12 → ¬ d20 → ¬ h01 → ¬ h02 → ¬ h12 → False :=
    fun pd21 pd23 ph03 pd10 pd12 pd20 ph01 ph02 ph12 =>
      res140 pd21 pd23 pd10 pd12 pd20 (fun pd32 => b44 ⟨pd21, pd32, ph03⟩) ph01 ph02 ph12
  have res149 : d21 → h03 → h23 → ¬ d10 → ¬ d12 → ¬ d20 → ¬ h01 → ¬ h02 → ¬ h12 → False :=
    fun pd21 ph03 ph23 pd10 pd12 pd20 ph01 ph02 ph12 =>
      res141 pd21 ph23 pd10 pd12 pd20 (fun pd32 => b44 ⟨pd21, pd32, ph03⟩) ph01 ph02 ph12
  have res150 : d21 → h03 → ¬ d10 → ¬ d12 → ¬ d20 → ¬ d23 → ¬ h02 → ¬ h12 → ¬ h23 → False :=
    fun pd21 ph03 pd10 pd12 pd20 pd23 ph02 ph12 ph23 =>
      res121 pd21 pd10 pd12 pd20 pd23 (fun pd32 => b44 ⟨pd21, pd32, ph03⟩) ph02 ph12 ph23
  have res151 : d21 → ¬ d10 → ¬ d12 → ¬ d20 → ¬ d23 → ¬ h02 → ¬ h03 → ¬ h12 → ¬ h23 → False :=
    fun pd21 pd10 pd12 pd20 pd23 ph02 ph03 ph12 ph23 =>
      res121 pd21 pd10 pd12 pd20 pd23 (fun pd32 => res135 pd21 pd32 pd10 pd12 pd20 ph02 ph03 ph12) ph02 ph12 ph23
  have res152 : d10 → d23 → ¬ d12 → ¬ d20 → ¬ d21 → ¬ h02 → ¬ h12 → False :=
    fun pd10 pd23 pd12 pd20 pd21 ph02 ph12 =>
      res129 pd23 pd12 pd20 pd21 ph02 (fun ph03 => b32 ⟨pd10, pd23, ph03⟩) ph12
  have res153 : d23 → h01 → ¬ d12 → ¬ d20 → ¬ d21 → ¬ h02 → ¬ h12 → False :=
    fun pd23 ph01 pd12 pd20 pd21 ph02 ph12 =>
      res129 pd23 pd12 pd20 pd21 ph02 (fun ph03 => b48 ⟨pd23, ph01, ph03⟩) ph12
  have res154 : d10 → h23 → ¬ d12 → ¬ d20 → ¬ d21 → ¬ d23 → ¬ h02 → ¬ h12 → False :=
    fun pd10 ph23 pd12 pd20 pd21 pd23 ph02 ph12 =>
      res139 ph23 pd12 pd20 pd21 pd23 ph02 (fun ph03 => b33 ⟨pd10, ph03, ph23⟩) ph12
  have res155 : d20 → ¬ d10 → ¬ d12 → ¬ d21 → ¬ d23 → ¬ h01 → ¬ h12 → ¬ h23 → False :=
    fun pd20 pd10 pd12 pd21 pd23 ph01 ph12 ph23 =>
      res89 pd10 pd12 pd21 pd23 ph01 (fun ph03 => res133 pd20 ph03 pd10 pd12 pd21 pd23 ph01 ph12) ph12 ph23
  have res156 : d21 → d23 → h01 → ¬ d10 → ¬ d12 → ¬ d20 → ¬ h02 → ¬ h12 → False :=
    fun pd21 pd23 ph01 pd10 pd12 pd20 ph02 ph12 =>
      res134 pd21 pd23 pd10 pd12 pd20 ph02 (fun ph03 => b48 ⟨pd23, ph01, ph03⟩) ph12
  have res157 : d21 → d23 → ¬ d10 → ¬ d12 → ¬ d20 → ¬ h01 → ¬ h02 → ¬ h12 → False :=
    fun pd21 pd23 pd10 pd12 pd20 ph01 ph02 ph12 =>
      res134 pd21 pd23 pd10 pd12 pd20 ph02 (fun ph03 => res148 pd21 pd23 ph03 pd10 pd12 pd20 ph01 ph02 ph12) ph12
  have res158 : d21 → h01 → h23 → ¬ d10 → ¬ d12 → ¬ d20 → ¬ h02 → ¬ h12 → False :=
    fun pd21 ph01 ph23 pd10 pd12 pd20 ph02 ph12 =>
      res136 pd21 ph23 pd10 pd12 pd20 ph02 (fun ph03 => b49 ⟨ph01, ph03, ph23⟩) ph12
  have res159 : d21 → h23 → ¬ d10 → ¬ d12 → ¬ d20 → ¬ h01 → ¬ h02 → ¬ h12 → False :=
    fun pd21 ph23 pd10 pd12 pd20 ph01 ph02 ph12 =>
      res136 pd21 ph23 pd10 pd12 pd20 ph02 (fun ph03 => res149 pd21 ph03 ph23 pd10 pd12 pd20 ph01 ph02 ph12) ph12
  have res160 : d21 → ¬ d10 → ¬ d12 → ¬ d20 → ¬ d23 → ¬ h02 → ¬ h12 → ¬ h23 → False :=
    fun pd21 pd10 pd12 pd20 pd23 ph02 ph12 ph23 =>
      res151 pd21 pd10 pd12 pd20 pd23 ph02 (fun ph03 => res150 pd21 ph03 pd10 pd12 pd20 pd23 ph02 ph12 ph23) ph12 ph23
  have res161 : d23 → h01 → h12 → ¬ d10 → ¬ d12 → ¬ d20 → ¬ h02 → ¬ h23 → False :=
    fun pd23 ph01 ph12 pd10 pd12 pd20 ph02 ph23 =>
      res147 pd23 ph12 pd10 pd12 pd20 ph02 (fun ph03 => b48 ⟨pd23, ph01, ph03⟩) ph23
  have res162 : h01 → h23 → ¬ d12 → ¬ d20 → ¬ d21 → ¬ d23 → ¬ h02 → ¬ h12 → False :=
    fun ph01 ph23 pd12 pd20 pd21 pd23 ph02 ph12 =>
      res139 ph23 pd12 pd20 pd21 pd23 ph02 (fun ph03 => b49 ⟨ph01, ph03, ph23⟩) ph12
  have res163 : h02 → ¬ d10 → ¬ d12 → ¬ d21 → ¬ d23 → ¬ h01 → ¬ h12 → ¬ h23 → False :=
    fun ph02 pd10 pd12 pd21 pd23 ph01 ph12 ph23 =>
      res89 pd10 pd12 pd21 pd23 ph01 (fun ph03 => res138 ph02 ph03 pd10 pd12 pd21 pd23 ph01 ph12) ph12 ph23
  have res164 : d12 → ¬ d10 → ¬ d20 → ¬ h01 → ¬ h02 → ¬ h23 → False :=
    fun pd12 pd10 pd20 ph01 ph02 ph23 =>
      res144 pd12 pd10 pd20 (fun pd23 => res143 pd12 pd23 pd10 pd20 ph01 ph02 ph23) ph01 ph02 ph23
  have res165 : h23 → ¬ d10 → ¬ d12 → ¬ d21 → ¬ h01 → ¬ h12 → False :=
    fun ph23 pd10 pd12 pd21 ph01 ph12 =>
      res130 ph23 pd10 pd12 pd21 (fun pd23 => res128 pd23 pd10 pd12 pd21 ph01 ph12) ph01 ph12
  have res166 : d10 → h23 → ¬ d12 → ¬ d20 → ¬ d21 → ¬ h02 → ¬ h12 → False :=
    fun pd10 ph23 pd12 pd20 pd21 ph02 ph12 =>
      res154 pd10 ph23 pd12 pd20 pd21 (fun pd23 => res152 pd10 pd23 pd12 pd20 pd21 ph02 ph12) ph02 ph12
  have res167 : d10 → ¬ d12 → ¬ d20 → ¬ d21 → ¬ h02 → ¬ h12 → ¬ h23 → False :=
    fun pd10 pd12 pd20 pd21 ph02 ph12 ph23 =>
      res86 pd12 pd20 pd21 (fun pd23 => res152 pd10 pd23 pd12 pd20 pd21 ph02 ph12) ph02 ph12 ph23
  have res168 : d20 → ¬ d10 → ¬ d12 → ¬ d21 → ¬ h01 → ¬ h12 → ¬ h23 → False :=
    fun pd20 pd10 pd12 pd21 ph01 ph12 ph23 =>
      res155 pd20 pd10 pd12 pd21 (fun pd23 => res128 pd23 pd10 pd12 pd21 ph01 ph12) ph01 ph12 ph23
  have res169 : h01 → h12 → ¬ d10 → ¬ d12 → ¬ d20 → ¬ h02 → ¬ h23 → False :=
    fun ph01 ph12 pd10 pd12 pd20 ph02 ph23 =>
      res146 ph12 pd10 pd12 pd20 (fun pd23 => res161 pd23 ph01 ph12 pd10 pd12 pd20 ph02 ph23) ph02 ph23
  have res170 : h01 → h23 → ¬ d12 → ¬ d20 → ¬ d21 → ¬ h02 → ¬ h12 → False :=
    fun ph01 ph23 pd12 pd20 pd21 ph02 ph12 =>
      res162 ph01 ph23 pd12 pd20 pd21 (fun pd23 => res153 pd23 ph01 pd12 pd20 pd21 ph02 ph12) ph02 ph12
  have res171 : h01 → ¬ d12 → ¬ d20 → ¬ d21 → ¬ h02 → ¬ h12 → ¬ h23 → False :=
    fun ph01 pd12 pd20 pd21 ph02 ph12 ph23 =>
      res86 pd12 pd20 pd21 (fun pd23 => res153 pd23 ph01 pd12 pd20 pd21 ph02 ph12) ph02 ph12 ph23
  have res172 : h02 → ¬ d10 → ¬ d12 → ¬ d21 → ¬ h01 → ¬ h12 → ¬ h23 → False :=
    fun ph02 pd10 pd12 pd21 ph01 ph12 ph23 =>
      res163 ph02 pd10 pd12 pd21 (fun pd23 => res128 pd23 pd10 pd12 pd21 ph01 ph12) ph01 ph12 ph23
  have res173 : h12 → ¬ d10 → ¬ d12 → ¬ d20 → ¬ h01 → ¬ h02 → ¬ h23 → False :=
    fun ph12 pd10 pd12 pd20 ph01 ph02 ph23 =>
      res146 ph12 pd10 pd12 pd20 (fun pd23 => res145 pd23 ph12 pd10 pd20 ph01 ph02 ph23) ph02 ph23
  have res174 : d21 → h01 → ¬ d10 → ¬ d12 → ¬ d20 → ¬ h02 → ¬ h12 → ¬ h23 → False :=
    fun pd21 ph01 pd10 pd12 pd20 ph02 ph12 ph23 =>
      res160 pd21 pd10 pd12 pd20 (fun pd23 => res156 pd21 pd23 ph01 pd10 pd12 pd20 ph02 ph12) ph02 ph12 ph23
  have res175 : d21 → ¬ d10 → ¬ d12 → ¬ d20 → ¬ h01 → ¬ h02 → ¬ h12 → ¬ h23 → False :=
    fun pd21 pd10 pd12 pd20 ph01 ph02 ph12 ph23 =>
      res160 pd21 pd10 pd12 pd20 (fun pd23 => res157 pd21 pd23 pd10 pd12 pd20 ph01 ph02 ph12) ph02 ph12 ph23
  have res176 : ¬ d10 → ¬ d12 → ¬ d20 → ¬ d21 → ¬ h01 → ¬ h02 → ¬ h12 → ¬ h23 → False :=
    fun pd10 pd12 pd20 pd21 ph01 ph02 ph12 ph23 =>
      res86 pd12 pd20 pd21 (fun pd23 => res128 pd23 pd10 pd12 pd21 ph01 ph12) ph02 ph12 ph23
  have res177 : d12 → ¬ d10 → ¬ d20 → ¬ h01 → ¬ h02 → False :=
    fun pd12 pd10 pd20 ph01 ph02 => res164 pd12 pd10 pd20 ph01 ph02 (fun ph23 => b16 ⟨pd12, ph23⟩)
  have res178 : d10 → ¬ d12 → ¬ d20 → ¬ d21 → ¬ h02 → ¬ h12 → False :=
    fun pd10 pd12 pd20 pd21 ph02 ph12 =>
      res167 pd10 pd12 pd20 pd21 ph02 ph12 (fun ph23 => res166 pd10 ph23 pd12 pd20 pd21 ph02 ph12)
  have res179 : d20 → ¬ d10 → ¬ d12 → ¬ d21 → ¬ h01 → ¬ h12 → False :=
    fun pd20 pd10 pd12 pd21 ph01 ph12 =>
      res168 pd20 pd10 pd12 pd21 ph01 ph12 (fun ph23 => res165 ph23 pd10 pd12 pd21 ph01 ph12)
  have res180 : h01 → h12 → ¬ d10 → ¬ d12 → ¬ d20 → ¬ h02 → False :=
    fun ph01 ph12 pd10 pd12 pd20 ph02 => res169 ph01 ph12 pd10 pd12 pd20 ph02 (fun ph23 => b29 ⟨ph12, ph23⟩)
  have res181 : h01 → ¬ d12 → ¬ d20 → ¬ d21 → ¬ h02 → ¬ h12 → False :=
    fun ph01 pd12 pd20 pd21 ph02 ph12 =>
      res171 ph01 pd12 pd20 pd21 ph02 ph12 (fun ph23 => res170 ph01 ph23 pd12 pd20 pd21 ph02 ph12)
  have res182 : h02 → ¬ d10 → ¬ d12 → ¬ d21 → ¬ h01 → ¬ h12 → False :=
    fun ph02 pd10 pd12 pd21 ph01 ph12 =>
      res172 ph02 pd10 pd12 pd21 ph01 ph12 (fun ph23 => res165 ph23 pd10 pd12 pd21 ph01 ph12)
  have res183 : h12 → ¬ d10 → ¬ d12 → ¬ d20 → ¬ h01 → ¬ h02 → False :=
    fun ph12 pd10 pd12 pd20 ph01 ph02 => res173 ph12 pd10 pd12 pd20 ph01 ph02 (fun ph23 => b29 ⟨ph12, ph23⟩)
  have res184 : d21 → h01 → ¬ d10 → ¬ d12 → ¬ d20 → ¬ h02 → ¬ h12 → False :=
    fun pd21 ph01 pd10 pd12 pd20 ph02 ph12 =>
      res174 pd21 ph01 pd10 pd12 pd20 ph02 ph12 (fun ph23 => res158 pd21 ph01 ph23 pd10 pd12 pd20 ph02 ph12)
  have res185 : d21 → ¬ d10 → ¬ d12 → ¬ d20 → ¬ h01 → ¬ h02 → ¬ h12 → False :=
    fun pd21 pd10 pd12 pd20 ph01 ph02 ph12 =>
      res175 pd21 pd10 pd12 pd20 ph01 ph02 ph12 (fun ph23 => res159 pd21 ph23 pd10 pd12 pd20 ph01 ph02 ph12)
  have res186 : ¬ d10 → ¬ d12 → ¬ d20 → ¬ d21 → ¬ h01 → ¬ h02 → ¬ h12 → False :=
    fun pd10 pd12 pd20 pd21 ph01 ph02 ph12 =>
      res176 pd10 pd12 pd20 pd21 ph01 ph02 ph12 (fun ph23 => res165 ph23 pd10 pd12 pd21 ph01 ph12)
  have res187 : d12 → ¬ d10 → ¬ d20 → ¬ h02 → False :=
    fun pd12 pd10 pd20 ph02 => res177 pd12 pd10 pd20 (fun ph01 => b13 ⟨pd12, ph01⟩) ph02
  have res188 : d20 → ¬ d10 → ¬ d12 → ¬ d21 → ¬ h12 → False :=
    fun pd20 pd10 pd12 pd21 ph12 => res179 pd20 pd10 pd12 pd21 (fun ph01 => b22 ⟨pd20, ph01⟩) ph12
  have res189 : h02 → ¬ d10 → ¬ d12 → ¬ d21 → ¬ h12 → False :=
    fun ph02 pd10 pd12 pd21 ph12 => res182 ph02 pd10 pd12 pd21 (fun ph01 => b27 ⟨ph01, ph02⟩) ph12
  have res190 : h12 → ¬ d10 → ¬ d12 → ¬ d20 → ¬ h02 → False :=
    fun ph12 pd10 pd12 pd20 ph02 =>
      res183 ph12 pd10 pd12 pd20 (fun ph01 => res180 ph01 ph12 pd10 pd12 pd20 ph02) ph02
  have res191 : d21 → ¬ d10 → ¬ d12 → ¬ d20 → ¬ h02 → ¬ h12 → False :=
    fun pd21 pd10 pd12 pd20 ph02 ph12 =>
      res185 pd21 pd10 pd12 pd20 (fun ph01 => res184 pd21 ph01 pd10 pd12 pd20 ph02 ph12) ph02 ph12
  have res192 : ¬ d10 → ¬ d12 → ¬ d20 → ¬ d21 → ¬ h02 → ¬ h12 → False :=
    fun pd10 pd12 pd20 pd21 ph02 ph12 =>
      res186 pd10 pd12 pd20 pd21 (fun ph01 => res181 ph01 pd12 pd20 pd21 ph02 ph12) ph02 ph12
  have res193 : d12 → ¬ d20 → ¬ h02 → False :=
    fun pd12 pd20 ph02 => res187 pd12 (fun pd10 => b4 ⟨pd10, pd12⟩) pd20 ph02
  have res194 : d20 → ¬ d12 → ¬ d21 → ¬ h12 → False :=
    fun pd20 pd12 pd21 ph12 => res188 pd20 (fun pd10 => b5 ⟨pd10, pd20⟩) pd12 pd21 ph12
  have res195 : h02 → ¬ d12 → ¬ d21 → ¬ h12 → False :=
    fun ph02 pd12 pd21 ph12 => res189 ph02 (fun pd10 => b7 ⟨pd10, ph02⟩) pd12 pd21 ph12
  have res196 : h12 → ¬ d12 → ¬ d20 → ¬ h02 → False :=
    fun ph12 pd12 pd20 ph02 => res190 ph12 (fun pd10 => b8 ⟨pd10, ph12⟩) pd12 pd20 ph02
  have res197 : d21 → ¬ d12 → ¬ d20 → ¬ h02 → ¬ h12 → False :=
    fun pd21 pd12 pd20 ph02 ph12 => res191 pd21 (fun pd10 => b6 ⟨pd10, pd21⟩) pd12 pd20 ph02 ph12
  have res198 : ¬ d12 → ¬ d20 → ¬ d21 → ¬ h02 → ¬ h12 → False :=
    fun pd12 pd20 pd21 ph02 ph12 =>
      res192 (fun pd10 => res178 pd10 pd12 pd20 pd21 ph02 ph12) pd12 pd20 pd21 ph02 ph12
  have res199 : d12 → ¬ h02 → False :=
    fun pd12 ph02 => res193 pd12 (fun pd20 => b10 ⟨pd12, pd20⟩) ph02
  have res200 : h12 → ¬ d12 → ¬ h02 → False :=
    fun ph12 pd12 ph02 => res196 ph12 pd12 (fun pd20 => b23 ⟨pd20, ph12⟩) ph02
  have res201 : d21 → ¬ d12 → ¬ h02 → ¬ h12 → False :=
    fun pd21 pd12 ph02 ph12 => res197 pd21 pd12 (fun pd20 => b21 ⟨pd20, pd21⟩) ph02 ph12
  have res202 : ¬ d12 → ¬ d21 → ¬ h02 → ¬ h12 → False :=
    fun pd12 pd21 ph02 ph12 => res198 pd12 (fun pd20 => res194 pd20 pd12 pd21 ph12) pd21 ph02 ph12
  have res203 : d12 → False :=
    fun pd12 => res199 pd12 (fun ph02 => b14 ⟨pd12, ph02⟩)
  have res204 : h12 → ¬ d12 → False :=
    fun ph12 pd12 => res200 ph12 pd12 (fun ph02 => b28 ⟨ph02, ph12⟩)
  have res205 : d21 → ¬ d12 → ¬ h12 → False :=
    fun pd21 pd12 ph12 => res201 pd21 pd12 (fun ph02 => b24 ⟨pd21, ph02⟩) ph12
  have res206 : ¬ d12 → ¬ d21 → ¬ h12 → False :=
    fun pd12 pd21 ph12 => res202 pd12 pd21 (fun ph02 => res195 ph02 pd12 pd21 ph12) ph12
  have res207 : ¬ d12 → ¬ h12 → False :=
    fun pd12 ph12 => res206 pd12 (fun pd21 => res205 pd21 pd12 ph12) ph12
  have res208 : ¬ d12 → False :=
    fun pd12 => res207 pd12 (fun ph12 => res204 ph12 pd12)
  exact res208 (fun pd12 => res203 pd12)

theorem necessary : Formula.Necessary F C := by
  intro n G hg r hr hv
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty, under_empty]
  exact combine
    (Arrow G r 0 1) (Arrow G r 0 2) (Arrow G r 0 3) (Arrow G r 1 0)
    (Arrow G r 1 2) (Arrow G r 1 3) (Arrow G r 2 0) (Arrow G r 2 1)
    (Arrow G r 2 3) (Arrow G r 3 0) (Arrow G r 3 1) (Arrow G r 3 2)
    (Fork G r 0 1) (Fork G r 0 2) (Fork G r 0 3) (Fork G r 1 2)
    (Fork G r 1 3) (Fork G r 2 3)
    (r 0 ∉ ancestors G {r 1}) (DSep G {r 2} {r 1} {r 0, r 3}) (r 0 ∉ ancestors (bar G {r 2}) {r 1}) (DSep G {r 2} {r 3} {r 0})
    (DSep G {r 1} {r 3} {r 2, r 0}) (DSep G {r 0} {r 2} ∅) (DSep (under G {r 0}) {r 0} {r 2} ∅) (DSep (under G {r 2}) {r 2} {r 1} {r 0})
    (ban0 hg hr hv) (ban1 hg hr hv) (ban2 hg hr hv) (ban3 hg hr hv)
    (ban4 hg hr hv) (ban5 hg hr hv) (ban6 hg hr hv) (ban7 hg hr hv)
    (ban8 hg hr hv) (ban9 hg hr hv) (ban10 hg hr hv) (ban11 hg hr hv)
    (ban12 hg hr hv) (ban13 hg hr hv) (ban14 hg hr hv) (ban15 hg hr hv)
    (ban16 hg hr hv) (ban17 hg hr hv) (ban18 hg hr hv) (ban19 hg hr hv)
    (ban20 hg hr hv) (ban21 hg hr hv) (ban22 hg hr hv) (ban23 hg hr hv)
    (ban24 hg hr hv) (ban25 hg hr hv) (ban26 hg hr hv) (ban27 hg hr hv)
    (ban28 hg hr hv) (ban29 hg hr hv) (ban30 hg hr hv) (ban31 hg hr hv)
    (ban32 hg hr hv) (ban33 hg hr hv) (ban34 hg hr hv) (ban35 hg hr hv)
    (ban36 hg hr hv) (ban37 hg hr hv) (ban38 hg hr hv) (ban39 hg hr hv)
    (ban40 hg hr hv) (ban41 hg hr hv) (ban42 hg hr hv) (ban43 hg hr hv)
    (ban44 hg hr hv) (ban45 hg hr hv) (ban46 hg hr hv) (ban47 hg hr hv)
    (ban48 hg hr hv) (ban49 hg hr hv) (ban50 hg hr hv)
    (certN0 hr) (certN2 hr) (certN3 hr)
    (certD0 hr) (certD1 hr) (certD2 hr) (certD3 hr)
    (certH0 hr) (certH1 hr)
    (certE5 hr)
    (certJ0 hr) (certJ1 hr) (certJ2 hr) (certJ3 hr)
    (certI3 hr)
    (certI5 hr) (certI6 hr)
    (certI8 hr)
    (certL5 hr) (certL6 hr) (certL7 hr)
    (certR0 hr) (certR3 hr)
    (certR4 hr)

end IdTheory.Discovered.Shape40

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape40.F IdTheory.Discovered.Shape40.C :=
  IdTheory.Discovered.Shape40.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape40.F IdTheory.Discovered.Shape40.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape40.necessary

#print axioms IdTheory.Discovered.Shape40.necessary
