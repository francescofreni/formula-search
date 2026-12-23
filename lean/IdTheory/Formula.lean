import IdTheory.Mixed
import IdTheory.Models

/-!
# Formulas with nested sums and ratios

`Term` (in `Basic`) is a sum of a product of conditionals. A `Formula` is
built from conditionals by products, sums and ratios, nested in any way,
so it also covers a sum over a copy `t'` of the treatment and the ratio of
a sum to its own sum over the outcome.

A sum over `S` rebinds the variables of `S` inside its body: the value of
`sum S F` at `x` adds the values of `F` at every `z` that agrees with `x`
outside `S`. A copy of the treatment is therefore a sum over the treatment
itself, and the factors inside it read the copy.

Validity, sufficiency and necessity are stated as for `Term`, with the same
models and effects, and `eval_ofTerm` shows that the two definitions agree
on sums of products.
-/

open Finset

namespace IdTheory

/-- An expression in conditional probabilities `P(v | C)`. -/
inductive Formula (ι : Type*)
  | prob (v : ι) (C : Finset ι)
  | mul (F G : Formula ι)
  | sum (S : Finset ι) (F : Formula ι)
  | div (F G : Formula ι)

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {K : Type*} [Field K]

namespace Formula

/-- The value of a formula on the law `P`, with the free variables read
from `x`. -/
def eval (P : (∀ j, V j) → K) : Formula ι → (∀ j, V j) → K
  | .prob v C, x => cond P {v} C x
  | .mul F G, x => F.eval P x * G.eval P x
  | .sum S F, x =>
      ∑ z ∈ univ.filter (fun z : ∀ j, V j => ∀ i ∉ S, z i = x i), F.eval P z
  | .div F G, x => F.eval P x / G.eval P x

/-- The formula with its variables renamed by `r`. -/
def map {κ : Type*} [DecidableEq κ] (r : ι → κ) : Formula ι → Formula κ
  | .prob v C => .prob (r v) (C.image r)
  | .mul F G => .mul (F.map r) (G.map r)
  | .sum S F => .sum (S.image r) (F.map r)
  | .div F G => .div (F.map r) (G.map r)

/-! ## Unfolding lemmas -/

theorem eval_prob (P : (∀ j, V j) → K) (v : ι) (C : Finset ι) (x : ∀ j, V j) :
    (Formula.prob v C).eval P x = cond P {v} C x := rfl

theorem eval_mul (P : (∀ j, V j) → K) (F G : Formula ι) (x : ∀ j, V j) :
    (Formula.mul F G).eval P x = F.eval P x * G.eval P x := rfl

theorem eval_sum (P : (∀ j, V j) → K) (S : Finset ι) (F : Formula ι)
    (x : ∀ j, V j) :
    (Formula.sum S F).eval P x =
      ∑ z ∈ univ.filter (fun z : ∀ j, V j => ∀ i ∉ S, z i = x i), F.eval P z := rfl

theorem eval_div (P : (∀ j, V j) → K) (F G : Formula ι) (x : ∀ j, V j) :
    (Formula.div F G).eval P x = F.eval P x / G.eval P x := rfl

/-! ## Validity -/

/-- `F` identifies `P(y | do t)` on `G` for the value spaces `V`. -/
def Valid (G : Graph ι) (V : ι → Type*) [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] (F : Formula ι) (T Y : ι) : Prop :=
  ∀ (M : Model G V) (x : ∀ j, V j), F.eval M.joint x = M.effect T Y x

/-- `F` identifies `P(y | do t)` on `G` for every finite value space. -/
def ValidAll {n : ℕ} (G : Graph (Fin n)) (F : Formula (Fin n)) (T Y : Fin n) :
    Prop :=
  ∀ card : Fin n → ℕ, Formula.Valid G (fun i => Fin (card i)) F T Y

/-- Validity is closed under deleting edges. -/
theorem Valid.anti {G H : Graph ι} (h : G.Sub H) {F : Formula ι} {T Y : ι}
    (hv : Formula.Valid H V F T Y) : Formula.Valid G V F T Y :=
  fun M x => hv (M.lift h) x

/-- Invalidity is closed under adding edges. -/
theorem not_valid_mono {G H : Graph ι} (h : G.Sub H) {F : Formula ι} {T Y : ι}
    (hv : ¬ Formula.Valid G V F T Y) : ¬ Formula.Valid H V F T Y :=
  fun hH => hv (hH.anti h)

/-! ## Models with rational tables -/

theorem eval_cast (F : Formula ι) (f : (∀ j, V j) → ℚ) (x : ∀ j, V j) :
    F.eval (fun z => (f z : ℝ)) x = ((F.eval f x : ℚ) : ℝ) := by
  induction F generalizing x with
  | prob v C => exact cond_cast f {v} C x
  | mul F G hF hG => simp only [eval_mul, hF, hG, Rat.cast_mul]
  | sum S F hF => simp only [eval_sum, hF, Rat.cast_sum]
  | div F G hF hG => simp only [eval_div, hF, hG, Rat.cast_div]

/-- A rational model where the formula differs from the effect refutes
validity. -/
theorem not_valid_of_rat {G : Graph ι} (M : RatModel G V) (F : Formula ι)
    (T Y : ι) (x : ∀ j, V j)
    (ne : F.eval M.joint x ≠ marg (M.doJoint {T} x) {Y} x) :
    ¬ Formula.Valid G V F T Y := by
  intro hv
  have e := hv M.toModel x
  rw [RatModel.toModel_joint, eval_cast, Model.effect, RatModel.toModel_doJoint,
    marg_cast] at e
  exact ne (by exact_mod_cast e)

/-- Refuting `ValidAll` takes one rational model on one choice of value
space sizes. -/
theorem not_validAll_of_rat {n : ℕ} {G : Graph (Fin n)} (card : Fin n → ℕ)
    (M : RatModel G fun i => Fin (card i)) (F : Formula (Fin n)) (T Y : Fin n)
    (x : ∀ j, Fin (card j))
    (ne : F.eval M.joint x ≠ marg (M.doJoint {T} x) {Y} x) :
    ¬ Formula.ValidAll G F T Y :=
  fun hv => not_valid_of_rat M F T Y x ne (hv card)

/-! ## The statements proved for a shape -/

/-- **Sufficiency.** Assuming the do-calculus, on every DAG of any size and
for every binding of distinct nodes, the criterion implies that the bound
formula identifies `P(y | do t)`. -/
def Sufficient {k : ℕ} (F : Formula (Fin (k + 2))) (c : Crit (k + 2)) : Prop :=
  DoCalculusAll → ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
    ∀ r : Fin (k + 2) → Fin n, Function.Injective r → c.Holds G r →
      Formula.ValidAll G (F.map r) (r 0) (r 1)

/-- **Necessity.** On every DAG of any size and for every binding of
distinct nodes, if the bound formula identifies `P(y | do t)` then the
criterion holds. -/
def Necessary {k : ℕ} (F : Formula (Fin (k + 2))) (c : Crit (k + 2)) : Prop :=
  ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
    ∀ r : Fin (k + 2) → Fin n, Function.Injective r →
      Formula.ValidAll G (F.map r) (r 0) (r 1) → c.Holds G r

/-! ## ADMGs -/

/-- `F` identifies `P(y | do t)` on the ADMG `G`: on its hidden-variable
DAG, for every finite value space. -/
def ValidMixed {n : ℕ} (G : MixedGraph n) (F : Formula (Fin n)) (T Y : Fin n) :
    Prop :=
  Formula.ValidAll G.hidden (F.map (Fin.castAdd (2 ^ n)))
    (Fin.castAdd (2 ^ n) T) (Fin.castAdd (2 ^ n) Y)

theorem map_map {a b c : ℕ} (f : Fin a → Fin b) (g : Fin b → Fin c)
    (F : Formula (Fin a)) : (F.map f).map g = F.map (g ∘ f) := by
  induction F with
  | prob v C => simp [Formula.map, Finset.image_image]
  | mul F G hF hG => simp [Formula.map, hF, hG]
  | sum S F hF => simp [Formula.map, Finset.image_image, hF]
  | div F G hF hG => simp [Formula.map, hF, hG]

/-- **Sufficiency on ADMGs.** -/
def SufficientMixed {k : ℕ} (F : Formula (Fin (k + 2))) (c : Crit (k + 2)) :
    Prop :=
  DoCalculusAll → ∀ (n : ℕ) (G : MixedGraph n), G.Acyclic →
    ∀ r : Fin (k + 2) → Fin n, Function.Injective r → c.HoldsMixed G r →
      Formula.ValidMixed G (F.map r) (r 0) (r 1)

/-- **Necessity on ADMGs.** -/
def NecessaryMixed {k : ℕ} (F : Formula (Fin (k + 2))) (c : Crit (k + 2)) :
    Prop :=
  ∀ (n : ℕ) (G : MixedGraph n), G.Acyclic →
    ∀ r : Fin (k + 2) → Fin n, Function.Injective r →
      Formula.ValidMixed G (F.map r) (r 0) (r 1) → c.HoldsMixed G r

/-- Sufficiency on every DAG gives sufficiency on every ADMG. -/
theorem Sufficient.mixed {k : ℕ} {F : Formula (Fin (k + 2))}
    {c : Crit (k + 2)} (h : Formula.Sufficient F c) :
    Formula.SufficientMixed F c := by
  intro hdo n G hG r hr hc
  have hv := h hdo (n + 2 ^ n) G.hidden (MixedGraph.acyclic_hidden hG)
    (Fin.castAdd (2 ^ n) ∘ r) ((Fin.castAdd_injective _ _).comp hr) hc
  unfold Formula.ValidMixed
  rw [map_map]
  exact hv

/-- Necessity on every DAG gives necessity on every ADMG. -/
theorem Necessary.mixed {k : ℕ} {F : Formula (Fin (k + 2))}
    {c : Crit (k + 2)} (h : Formula.Necessary F c) :
    Formula.NecessaryMixed F c := by
  intro n G hG r hr hv
  unfold Formula.ValidMixed at hv
  rw [map_map] at hv
  exact h (n + 2 ^ n) G.hidden (MixedGraph.acyclic_hidden hG)
    (Fin.castAdd (2 ^ n) ∘ r) ((Fin.castAdd_injective _ _).comp hr) hv

/-! ## Agreement with `Term` -/

/-- The product of a nonempty list of conditionals. -/
def ofFactors (f : ι × Finset ι) : List (ι × Finset ι) → Formula ι
  | [] => .prob f.1 f.2
  | g :: rest => .mul (.prob f.1 f.2) (ofFactors g rest)

theorem eval_ofFactors (P : (∀ j, V j) → K) (f : ι × Finset ι)
    (rest : List (ι × Finset ι)) (x : ∀ j, V j) :
    (ofFactors f rest).eval P x =
      ((f :: rest).map fun g => cond P {g.1} g.2 x).prod := by
  induction rest generalizing f with
  | nil => simp [ofFactors, eval_prob]
  | cons g rest ih =>
      rw [ofFactors, eval_mul, eval_prob, ih g]
      simp

/-- A sum of a product of conditionals has the same value as a `Term` and
as a `Formula`. -/
theorem eval_ofTerm (P : (∀ j, V j) → K) (S : Finset ι) (f : ι × Finset ι)
    (rest : List (ι × Finset ι)) (x : ∀ j, V j) :
    (Formula.sum S (ofFactors f rest)).eval P x =
      ({ summed := S, factors := f :: rest } : Term ι).eval P x := by
  simp only [eval_sum, Term.eval, eval_ofFactors]

end Formula

end

end IdTheory
