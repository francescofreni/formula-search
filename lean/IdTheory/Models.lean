import IdTheory.Basic

/-!
# Models with rational tables

A model whose tables are rational is a model in the sense of `Basic`
(through the cast to `ℝ`), and its formulas and effects are the casts of
their rational values. So a single rational model with `F ≠ P(y | do t)`
refutes the validity of `F`; such a model can be built on any graph.
-/

open Finset

namespace IdTheory

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- A strictly positive model on `G` with rational tables. -/
structure RatModel (G : Graph ι) (V : ι → Type*) [∀ i, Fintype (V i)] where
  cpt : ∀ i, (∀ j, V j) → V i → ℚ
  local_ : ∀ i x x', (∀ j ∈ G i, x j = x' j) → cpt i x = cpt i x'
  pos : ∀ i x v, 0 < cpt i x v
  norm : ∀ i x, ∑ v, cpt i x v = 1

namespace RatModel

variable {G : Graph ι} (M : RatModel G V)

/-- The model with the tables cast to `ℝ`. -/
def toModel : Model G V where
  cpt i x v := (M.cpt i x v : ℝ)
  local_ i x x' e := by rw [M.local_ i x x' e]
  pos i x v := by exact_mod_cast M.pos i x v
  norm i x := by exact_mod_cast M.norm i x

/-- The observational law. -/
def joint (x : ∀ j, V j) : ℚ := ∏ i, M.cpt i x (x i)

/-- The law under `do(X = x0 on X)`. -/
def doJoint (X : Finset ι) (x0 x : ∀ j, V j) : ℚ :=
  if ∀ i ∈ X, x i = x0 i then ∏ i ∈ univ \ X, M.cpt i x (x i) else 0

end RatModel

theorem marg_cast (f : (∀ j, V j) → ℚ) (S : Finset ι) (x : ∀ j, V j) :
    marg (fun z => (f z : ℝ)) S x = ((marg f S x : ℚ) : ℝ) := by
  simp [marg]

theorem cond_cast (f : (∀ j, V j) → ℚ) (S C : Finset ι) (x : ∀ j, V j) :
    cond (fun z => (f z : ℝ)) S C x = ((cond f S C x : ℚ) : ℝ) := by
  simp [cond, marg_cast]

theorem eval_cast (F : Term ι) (f : (∀ j, V j) → ℚ) (x : ∀ j, V j) :
    F.eval (fun z => (f z : ℝ)) x = ((F.eval f x : ℚ) : ℝ) := by
  simp only [Term.eval, cond_cast, Rat.cast_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [Rat.cast_list_prod, List.map_map]
  rfl

namespace RatModel

variable {G : Graph ι} (M : RatModel G V)

theorem toModel_joint : M.toModel.joint = fun z => ((M.joint z : ℚ) : ℝ) := by
  funext z; simp [Model.joint, joint, toModel]

theorem toModel_doJoint (X : Finset ι) (x0 : ∀ j, V j) :
    M.toModel.doJoint X x0 = fun z => ((M.doJoint X x0 z : ℚ) : ℝ) := by
  funext z; simp only [Model.doJoint, doJoint, toModel]; split_ifs <;> simp

/-- A rational model where the formula differs from the effect refutes
validity. -/
theorem not_valid (F : Term ι) (T Y : ι) (x : ∀ j, V j)
    (ne : F.eval M.joint x ≠ marg (M.doJoint {T} x) {Y} x) :
    ¬ Valid G V F T Y := by
  intro hv
  have e := hv M.toModel x
  rw [toModel_joint, eval_cast, Model.effect, toModel_doJoint, marg_cast] at e
  exact ne (by exact_mod_cast e)

end RatModel

/-- Refuting `ValidAll` takes one rational model on one choice of value
space sizes. -/
theorem not_validAll_of_rat {n : ℕ} {G : Graph (Fin n)} (card : Fin n → ℕ)
    (M : RatModel G fun i => Fin (card i)) (F : Term (Fin n)) (T Y : Fin n)
    (x : ∀ j, Fin (card j))
    (ne : F.eval M.joint x ≠ marg (M.doJoint {T} x) {Y} x) :
    ¬ ValidAll G F T Y := fun hv => M.not_valid F T Y x ne (hv card)

end

end IdTheory
