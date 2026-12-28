/-!
Versions of variables, for formulas that read a variable and a copy of it in one scope.

A term of `DoCalc.Expr` is read at one assignment, so it has one value for each variable.
A formula such as `sum_{X', Z, Z'} { p(X', Z) p(Z' | X') ... }` needs two values of `Z` at
once. Here an assignment gives a value to every *version* `(v, k)` of every variable `v`,
and each term says which version of each variable it reads. Version 0 is the variable
itself; the copies `Z'`, `Z'1`, ... are versions 1, 2, ...

`VExpr` is the type of such formulas and `veval` their value. Everything below is proved
from the definitions of PearlDoCalculus; nothing is assumed. The link to the library is
`veval_lift`: a derivation `Derives G U e₁ e₂` holds at every choice of versions.
-/

open PearlDoCalculus DAG DAG.CausalModel DoCalculus DoCalc Formula

open scoped ENNReal

namespace CausalLean

variable {V : Type*} [DecidableEq V] [Fintype V] {G : DAG V} {U : Finset V} {α : V → Type*}

/-! ## Formulas with versions -/

/-- The version of `v` that the list `l` names; a variable that is not listed has
version 0. -/
def ver (l : List (V × ℕ)) (v : V) : ℕ := (l.lookup v).getD 0

/-- Formulas whose terms read chosen versions of the variables. -/
inductive VExpr (V : Type*) where
  /-- The expression `e`, with each variable `v` read at version `ver l v`. -/
  | atom (e : Expr V) (l : List (V × ℕ))
  /-- The product of two formulas. -/
  | mul (a b : VExpr V)
  /-- The quotient of two formulas. -/
  | div (a b : VExpr V)
  /-- The sum of `e` over all values of version `k` of the variables in `S`. -/
  | sum (S : Finset V) (k : ℕ) (e : VExpr V)
  deriving DecidableEq

/-- The assignment of the variables that reads version `ρ v` of each variable `v`. -/
def readAt (ρ : V → ℕ) (σ : ∀ p : V × ℕ, α p.1) : ∀ v, α v := fun v => σ (v, ρ v)

/-- `σ` with the values of version `k` of the variables in `S` replaced by `τ`. -/
def vupdate (σ : ∀ p : V × ℕ, α p.1) (S : Finset V) (k : ℕ) (τ : Assignment (α := α) S) :
    ∀ p : V × ℕ, α p.1 :=
  fun p => if h : p.1 ∈ S ∧ p.2 = k then τ ⟨p.1, h.1⟩ else σ p

omit [DecidableEq V] [Fintype V] in
/-- Two versions that are equal have the same value. -/
theorem read_congr (σ : ∀ p : V × ℕ, α p.1) (v : V) {n m : ℕ} (h : n = m) :
    σ (v, n) = σ (v, m) := by
  subst h; rfl

/-- The value of a formula with versions in the model `M`, at an assignment of every
version of every variable. -/
noncomputable def veval (M : G.CausalModel α) : VExpr V → (∀ p : V × ℕ, α p.1) → ℝ≥0∞
  | .atom e l, σ => eval M e (readAt (ver l) σ)
  | .mul a b, σ => veval M a σ * veval M b σ
  | .div a b, σ => veval M a σ / veval M b σ
  | .sum S k e, σ => ∑' τ : Assignment (α := α) S, veval M e (vupdate σ S k τ)

/-! ## Congruence -/

theorem veval_mul {M : G.CausalModel α} {a a' b b' : VExpr V} (h₁ : veval M a = veval M a')
    (h₂ : veval M b = veval M b') : veval M (.mul a b) = veval M (.mul a' b') := by
  funext σ; simp only [veval, h₁, h₂]

theorem veval_div {M : G.CausalModel α} {a a' b b' : VExpr V} (h₁ : veval M a = veval M a')
    (h₂ : veval M b = veval M b') : veval M (.div a b) = veval M (.div a' b') := by
  funext σ; simp only [veval, h₁, h₂]

theorem veval_sum {M : G.CausalModel α} (S : Finset V) (k : ℕ) {e e' : VExpr V}
    (h : veval M e = veval M e') : veval M (.sum S k e) = veval M (.sum S k e') := by
  funext σ; simp only [veval, h]

/-! ## The link to `DoCalc.Expr` -/

/-- **A derivation holds at every choice of versions.** The two lists need to agree only
on the variables that `e₂` reads. -/
theorem veval_lift {M : G.CausalModel α} (hpos : ∀ a, M.marginal Uᶜ a ≠ 0) {e₁ e₂ : Expr V}
    (h : Derives G U e₁ e₂) (l₁ l₂ : List (V × ℕ))
    (hl : ∀ v ∈ e₂.free, ver l₁ v = ver l₂ v) :
    veval M (.atom e₁ l₁) = veval M (.atom e₂ l₂) := by
  funext σ
  show eval M e₁ (readAt (ver l₁) σ) = eval M e₂ (readAt (ver l₂) σ)
  rw [derives_sound h M hpos]
  exact eval_congr_free M e₂ (fun v hv => read_congr σ v (hl v hv))

/-- The formula without its versions: every sum rebinds its variables by name. -/
def lower : VExpr V → Expr V
  | .atom e _ => e
  | .mul a b => .mul (lower a) (lower b)
  | .div a b => .div (lower a) (lower b)
  | .sum S _ e => .sum S (lower e)

/-- Every term of the formula reads the version that its scope gives: `ρ` outside every
sum, and `k` for the variables of an enclosing `sum S k`. -/
def scopedAt : (V → ℕ) → VExpr V → Bool
  | ρ, .atom e l => decide (∀ v ∈ e.free, ver l v = ρ v)
  | ρ, .mul a b => scopedAt ρ a && scopedAt ρ b
  | ρ, .div a b => scopedAt ρ a && scopedAt ρ b
  | ρ, .sum S k e => scopedAt (fun v => if v ∈ S then k else ρ v) e

omit [Fintype V] in
theorem readAt_vupdate (ρ : V → ℕ) (σ : ∀ p : V × ℕ, α p.1) (S : Finset V) (k : ℕ)
    (τ : Assignment (α := α) S) :
    readAt (fun v => if v ∈ S then k else ρ v) (vupdate σ S k τ) =
      updateOn (readAt ρ σ) S τ := by
  funext v
  by_cases hv : v ∈ S
  · simp [readAt, vupdate, updateOn, hv]
  · simp only [readAt, vupdate, updateOn, hv, false_and, dite_false]
    exact read_congr σ v (if_neg hv)

/-- **A scoped formula is an expression.** Its value is that of `lower`, read at the
versions of the scope. -/
theorem veval_of_scoped (M : G.CausalModel α) (F : VExpr V) :
    ∀ ρ : V → ℕ, scopedAt ρ F = true → ∀ σ : (∀ p : V × ℕ, α p.1),
      veval M F σ = eval M (lower F) (readAt ρ σ) := by
  induction F with
  | atom e l =>
    intro ρ h σ
    have h' : ∀ v ∈ e.free, ver l v = ρ v := by simpa [scopedAt] using h
    exact eval_congr_free M e (fun v hv => read_congr σ v (h' v hv))
  | mul a b iha ihb =>
    intro ρ h σ
    simp only [scopedAt, Bool.and_eq_true] at h
    simp only [veval, lower, eval_mul, iha ρ h.1 σ, ihb ρ h.2 σ]
  | div a b iha ihb =>
    intro ρ h σ
    simp only [scopedAt, Bool.and_eq_true] at h
    simp only [veval, lower, eval_div, iha ρ h.1 σ, ihb ρ h.2 σ]
  | sum S k e ih =>
    intro ρ h σ
    simp only [scopedAt] at h
    simp only [veval, lower, eval_sum]
    refine tsum_congr fun τ => ?_
    rw [ih _ h, readAt_vupdate]

/-- A scoped formula equals its expression, read at the versions `l`. -/
theorem veval_collapse {M : G.CausalModel α} (F : VExpr V) (l : List (V × ℕ))
    (h : scopedAt (ver l) F = true) : veval M F = veval M (.atom (lower F) l) := by
  funext σ
  exact veval_of_scoped M F _ h σ

/-- Two expressions that are equal as formulas at version 0 are equal. -/
theorem eval_of_veval {M : G.CausalModel α} {a b : Expr V}
    (h : veval M (.atom a []) = veval M (.atom b [])) : eval M a = eval M b := by
  funext σ
  exact congrFun h (fun p => σ p.1)

/-- **The formula identifies the query.** If the formula equals an expression that the
query derives, it equals the query, read at version 0. -/
theorem identifies {M : G.CausalModel α} (hpos : ∀ a, M.marginal Uᶜ a ≠ 0) {F : VExpr V}
    {q e : Expr V} (h : veval M F = veval M (.atom e [])) (hd : Derives G U q e)
    (σ : ∀ p : V × ℕ, α p.1) : veval M F σ = eval M q (fun v => σ (v, 0)) := by
  rw [h, derives_sound hd M hpos]
  rfl

/-! ## Sums -/

/-- The versions of variables that a formula reads from the assignment. -/
def vfree : VExpr V → Finset (V × ℕ)
  | .atom e l => e.free.image (fun v => (v, ver l v))
  | .mul a b => vfree a ∪ vfree b
  | .div a b => vfree a ∪ vfree b
  | .sum S k e => (vfree e).filter (fun p => ¬ (p.1 ∈ S ∧ p.2 = k))

/-- `veval` reads only the free versions. -/
theorem veval_congr_vfree (M : G.CausalModel α) (F : VExpr V) :
    ∀ σ σ' : (∀ p : V × ℕ, α p.1), (∀ p ∈ vfree F, σ p = σ' p) →
      veval M F σ = veval M F σ' := by
  induction F with
  | atom e l =>
    intro σ σ' h
    exact eval_congr_free M e
      (fun v hv => h (v, ver l v) (Finset.mem_image_of_mem _ hv))
  | mul a b iha ihb =>
    intro σ σ' h
    simp only [veval]
    rw [iha σ σ' (fun p hp => h p (Finset.mem_union_left _ hp)),
      ihb σ σ' (fun p hp => h p (Finset.mem_union_right _ hp))]
  | div a b iha ihb =>
    intro σ σ' h
    simp only [veval]
    rw [iha σ σ' (fun p hp => h p (Finset.mem_union_left _ hp)),
      ihb σ σ' (fun p hp => h p (Finset.mem_union_right _ hp))]
  | sum S k e ih =>
    intro σ σ' h
    simp only [veval]
    refine tsum_congr fun τ => ih _ _ fun p hp => ?_
    by_cases hb : p.1 ∈ S ∧ p.2 = k
    · simp only [vupdate, dif_pos hb]
    · simp only [vupdate, dif_neg hb]
      exact h p (Finset.mem_filter.mpr ⟨hp, hb⟩)

/-- **Pulling a factor out of a sum**, when the factor does not read the summed
versions. -/
theorem veval_sum_mul {M : G.CausalModel α} (S : Finset V) (k : ℕ) (a e : VExpr V)
    (h : ∀ p ∈ vfree a, ¬ (p.1 ∈ S ∧ p.2 = k)) :
    veval M (.sum S k (.mul a e)) = veval M (.mul a (.sum S k e)) := by
  funext σ
  simp only [veval]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun τ => ?_
  rw [veval_congr_vfree M a (vupdate σ S k τ) σ
    (fun p hp => by simp only [vupdate, dif_neg (h p hp)])]

omit [Fintype V] in
theorem vupdate_comm (σ : ∀ p : V × ℕ, α p.1) {S T : Finset V} {k j : ℕ}
    (h : k ≠ j ∨ Disjoint S T) (τ₁ : Assignment (α := α) S) (τ₂ : Assignment (α := α) T) :
    vupdate (vupdate σ S k τ₁) T j τ₂ = vupdate (vupdate σ T j τ₂) S k τ₁ := by
  funext p
  unfold vupdate
  by_cases hS : p.1 ∈ S ∧ p.2 = k
  · have hT : ¬ (p.1 ∈ T ∧ p.2 = j) := by
      rintro ⟨hT, hj⟩
      rcases h with h | h
      · exact h (hS.2.symm.trans hj)
      · exact Finset.disjoint_left.mp h hS.1 hT
    simp only [dif_pos hS, dif_neg hT]
  · by_cases hT : p.1 ∈ T ∧ p.2 = j
    · simp only [dif_neg hS, dif_pos hT]
    · simp only [dif_neg hS, dif_neg hT]

/-- **Two sums can be swapped**, when they bind different versions or disjoint sets. -/
theorem veval_sum_comm {M : G.CausalModel α} (S : Finset V) (k : ℕ) (T : Finset V) (j : ℕ)
    (e : VExpr V) (h : k ≠ j ∨ Disjoint S T) :
    veval M (.sum S k (.sum T j e)) = veval M (.sum T j (.sum S k e)) := by
  funext σ
  simp only [veval]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun τ₂ => tsum_congr fun τ₁ => ?_
  rw [vupdate_comm σ h]

/-- **A sum over a disjoint union is a double sum.** The union is a set `R` of its own, so
that it can be written in any way. -/
theorem veval_sum_union {M : G.CausalModel α} (S T R : Finset V) (k : ℕ) (e : VExpr V)
    (hR : R = S ∪ T) (h : Disjoint S T) :
    veval M (.sum R k e) = veval M (.sum S k (.sum T k e)) := by
  subst hR
  funext σ
  simp only [veval]
  let inj : (∀ v, α v) → (∀ p : V × ℕ, α p.1) := fun s p => if p.2 = k then s p.1 else σ p
  have key : ∀ (R : Finset V) (s : ∀ v, α v) (τ : Assignment (α := α) R),
      vupdate (inj s) R k τ = inj (updateOn s R τ) := by
    intro R s τ
    funext p
    by_cases hk : p.2 = k
    · by_cases hR : p.1 ∈ R
      · simp [vupdate, inj, updateOn, hk, hR]
      · simp [vupdate, inj, updateOn, hk, hR]
    · simp [vupdate, inj, hk]
  have h0 : inj (readAt (fun _ => k) σ) = σ := by
    funext p
    obtain ⟨v, n⟩ := p
    by_cases hk : n = k
    · subst hk
      simp [inj, readAt]
    · simp [inj, hk]
  have e1 : ∀ τ : Assignment (α := α) (S ∪ T),
      vupdate σ (S ∪ T) k τ = inj (updateOn (readAt (fun _ => k) σ) (S ∪ T) τ) := by
    intro τ
    rw [← key, h0]
  have e2 : ∀ (τ₁ : Assignment (α := α) S) (τ₂ : Assignment (α := α) T),
      vupdate (vupdate σ S k τ₁) T k τ₂ =
        inj (updateOn (updateOn (readAt (fun _ => k) σ) S τ₁) T τ₂) := by
    intro τ₁ τ₂
    rw [← key, ← key, h0]
  simp only [e1, e2]
  exact tsum_updateOn_union (fun s => veval M e (inj s)) (readAt (fun _ => k) σ) h

/-! ## Reordering products -/

/-- The factors of a product, in order; the constant one has none. -/
def vfactors : VExpr V → List (VExpr V)
  | .mul a b => vfactors a ++ vfactors b
  | .atom .one _ => []
  | e => [e]

theorem veval_vfactors (M : G.CausalModel α) (F : VExpr V) (σ : ∀ p : V × ℕ, α p.1) :
    veval M F σ = ((vfactors F).map (fun f => veval M f σ)).prod := by
  induction F with
  | atom e l => cases e <;> simp [vfactors, veval]
  | mul a b iha ihb => simp [vfactors, veval, iha, ihb]
  | div a b _ _ => simp [vfactors]
  | sum S k e _ => simp [vfactors]

/-- Two products with the same factors, in any order and bracketing, are equal. -/
theorem veval_of_perm {M : G.CausalModel α} {a b : VExpr V}
    (h : (vfactors a).Perm (vfactors b)) : veval M a = veval M b := by
  funext σ
  rw [veval_vfactors, veval_vfactors]
  exact (h.map _).prod_eq

/-! ## Cancelling a divisor -/

/-- Every `prob` of the expression is over observed variables, so that it is `Positive`. -/
def positiveB (U : Finset V) : Expr V → Bool
  | .prob Y Z X => decide (Y ∪ Z ∪ X ⊆ Uᶜ)
  | .one => true
  | .mul a b => positiveB U a && positiveB U b
  | .div a b => positiveB U a && positiveB U b
  | .sum _ e => positiveB U e

theorem positive_of_positiveB (e : Expr V) (h : positiveB U e = true) : e.Positive U := by
  induction e with
  | prob Y Z X => simpa [positiveB] using h
  | one => trivial
  | mul a b iha ihb =>
    simp only [positiveB, Bool.and_eq_true] at h
    exact ⟨iha h.1, ihb h.2⟩
  | div a b iha ihb =>
    simp only [positiveB, Bool.and_eq_true] at h
    exact ⟨iha h.1, ihb h.2⟩
  | sum S e ih => exact ih (by simpa [positiveB] using h)

/-- Every `prob` of the formula is over observed variables. -/
def vpositive (U : Finset V) : VExpr V → Bool
  | .atom e _ => positiveB U e
  | .mul a b => vpositive U a && vpositive U b
  | .div a b => vpositive U a && vpositive U b
  | .sum _ _ e => vpositive U e

/-- A formula over observed variables is positive and finite, as `eval_positive`. -/
theorem veval_positive (M : G.CausalModel α) (hpos : ∀ a, M.marginal Uᶜ a ≠ 0) (F : VExpr V) :
    vpositive U F = true → ∀ σ : (∀ p : V × ℕ, α p.1), veval M F σ ≠ 0 ∧ veval M F σ ≠ ⊤ := by
  induction F with
  | atom e l =>
    intro h σ
    exact eval_positive M U hpos (positive_of_positiveB e h) _
  | mul a b iha ihb =>
    intro h σ
    simp only [vpositive, Bool.and_eq_true] at h
    obtain ⟨a0, at'⟩ := iha h.1 σ
    obtain ⟨b0, bt⟩ := ihb h.2 σ
    exact ⟨mul_ne_zero a0 b0, ENNReal.mul_ne_top at' bt⟩
  | div a b iha ihb =>
    intro h σ
    simp only [vpositive, Bool.and_eq_true] at h
    obtain ⟨a0, at'⟩ := iha h.1 σ
    obtain ⟨b0, bt⟩ := ihb h.2 σ
    simp only [veval]
    exact ⟨ENNReal.div_ne_zero.mpr ⟨a0, bt⟩, ENNReal.div_ne_top at' b0⟩
  | sum S k e ih =>
    intro h σ
    have : ∀ v, Nonempty (α v) := nonempty_of_model M
    have : ∀ v, Fintype (α v) := M.fin
    have : Fintype (Assignment (α := α) S) :=
      inferInstanceAs (Fintype (∀ v : {v // v ∈ S}, α v.1))
    let τ : Assignment (α := α) S := fun _ => Classical.arbitrary _
    simp only [veval]
    refine ⟨fun h0 => (ih h _).1 (ENNReal.tsum_eq_zero.mp h0 τ), ?_⟩
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.mpr fun τ _ => (ih h _).2

/-- `(a · b) / b = a`, for a divisor over observed variables. -/
theorem veval_mul_div_cancel {M : G.CausalModel α} (hpos : ∀ a, M.marginal Uᶜ a ≠ 0)
    (a b : VExpr V) (hb : vpositive U b = true) :
    veval M (.div (.mul a b) b) = veval M a := by
  funext σ
  obtain ⟨h0, ht⟩ := veval_positive M hpos b hb σ
  simp only [veval]
  exact ENNReal.mul_div_cancel_right h0 ht

/-- `b / b = 1`, for a divisor over observed variables. -/
theorem veval_div_self {M : G.CausalModel α} (hpos : ∀ a, M.marginal Uᶜ a ≠ 0)
    (b : VExpr V) (hb : vpositive U b = true) :
    veval M (.div b b) = veval M (.atom .one []) := by
  funext σ
  obtain ⟨h0, ht⟩ := veval_positive M hpos b hb σ
  simp only [veval, eval_one]
  exact ENNReal.div_self h0 ht

end CausalLean
