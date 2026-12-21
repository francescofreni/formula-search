import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Causal models with latent variables

Variables are indexed by a finite type `ι`; variable `i` takes values in
the finite type `V i`. A graph is given by parent sets. A causal model on a
graph has one conditional table per variable, which reads only the
variable's parents. The observational law is the product of the tables;
intervening on a set `X` replaces the tables of `X` by point masses
(truncated factorization).

A formula of the shapes studied here is a sum, over some observed
variables, of a product of observational conditionals `P(v | C_v)`. The
formula is *valid* on a graph when it equals `P(y | do t)` for every
strictly positive model on the graph.
-/

open Finset

namespace IdTheory

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {K : Type*} [Field K]

/-- A graph on `ι`, given by the parent set of each variable. -/
abbrev Graph (ι : Type*) := ι → Finset ι

/-- `G ≤ H` when every edge of `G` is an edge of `H`. -/
def Graph.Sub (G H : Graph ι) : Prop := ∀ i, G i ⊆ H i

/-- A strictly positive causal model on `G`. -/
structure Model (G : Graph ι) (V : ι → Type*) [∀ i, Fintype (V i)] where
  /-- The conditional table of variable `i`, as a function of all values. -/
  cpt : ∀ i, (∀ j, V j) → V i → ℝ
  /-- Each table reads only the parents of its variable. -/
  local_ : ∀ i x x', (∀ j ∈ G i, x j = x' j) → cpt i x = cpt i x'
  pos : ∀ i x v, 0 < cpt i x v
  norm : ∀ i x, ∑ v, cpt i x v = 1

/-- A model on a subgraph is a model on the graph. -/
def Model.lift {G H : Graph ι} (h : G.Sub H) (M : Model G V) : Model H V where
  cpt := M.cpt
  local_ i x x' e := M.local_ i x x' fun j hj => e j (h i hj)
  pos := M.pos
  norm := M.norm

/-- The observational law: the product of the tables. -/
def Model.joint {G : Graph ι} (M : Model G V) (x : ∀ j, V j) : ℝ :=
  ∏ i, M.cpt i x (x i)

/-- The law under `do(X = x0 on X)` (truncated factorization). -/
def Model.doJoint {G : Graph ι} (M : Model G V) (X : Finset ι) (x0 : ∀ j, V j)
    (x : ∀ j, V j) : ℝ :=
  if ∀ i ∈ X, x i = x0 i then ∏ i ∈ univ \ X, M.cpt i x (x i) else 0

/-- The margin of `f` on the variables `S`, evaluated at the values `x`
has there. -/
def marg (f : (∀ j, V j) → K) (S : Finset ι) (x : ∀ j, V j) : K :=
  ∑ x' ∈ univ.filter (fun x' : ∀ j, V j => ∀ i ∈ S, x' i = x i), f x'

/-- The conditional `f(S | C)` at the values of `x`. -/
def cond (f : (∀ j, V j) → K) (S C : Finset ι) (x : ∀ j, V j) : K :=
  marg f (S ∪ C) x / marg f C x

/-- A formula `∑_{summed} ∏ P(v | C_v)`. -/
structure Term (ι : Type*) where
  summed : Finset ι
  factors : List (ι × Finset ι)

/-- The value of a formula on the law `P`, with the free variables read
from `x`. -/
def Term.eval (F : Term ι) (P : (∀ j, V j) → K) (x : ∀ j, V j) : K :=
  ∑ z ∈ univ.filter (fun z : ∀ j, V j => ∀ i ∉ F.summed, z i = x i),
    (F.factors.map fun f => cond P {f.1} f.2 z).prod

/-- `P(y | do t)` with `t` and `y` read from `x`. -/
def Model.effect {G : Graph ι} (M : Model G V) (T Y : ι)
    (x : ∀ j, V j) : ℝ :=
  marg (M.doJoint {T} x) {Y} x

/-- `F` identifies `P(y | do t)` on `G` for the value spaces `V`. -/
def Valid (G : Graph ι) (V : ι → Type*) [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] (F : Term ι) (T Y : ι) : Prop :=
  ∀ (M : Model G V) (x : ∀ j, V j), F.eval M.joint x = M.effect T Y x

/-- The formula with its variables renamed by `r`. -/
def Term.map {κ : Type*} [DecidableEq κ] (r : ι → κ) (F : Term ι) : Term κ where
  summed := F.summed.image r
  factors := F.factors.map fun p => (r p.1, p.2.image r)

/-- `F` identifies `P(y | do t)` on `G` for every finite value space. -/
def ValidAll {n : ℕ} (G : Graph (Fin n)) (F : Term (Fin n)) (T Y : Fin n) : Prop :=
  ∀ card : Fin n → ℕ, Valid G (fun i => Fin (card i)) F T Y

/-- **Monotonicity.** Validity is closed under deleting edges. -/
theorem Valid.anti {G H : Graph ι} (h : G.Sub H) {F : Term ι} {T Y : ι}
    (hv : Valid H V F T Y) : Valid G V F T Y := fun M x => hv (M.lift h) x

/-- Invalidity is closed under adding edges. -/
theorem not_valid_mono {G H : Graph ι} (h : G.Sub H) {F : Term ι} {T Y : ι}
    (hv : ¬ Valid G V F T Y) : ¬ Valid H V F T Y := fun hH => hv (hH.anti h)

end

end IdTheory
