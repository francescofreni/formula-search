import IdTheory.Basic

/-!
# d-separation and the do-calculus

d-separation is decided by moralization: `X` and `Y` are d-separated by `Z`
in a DAG exactly when they are separated by `Z` in the moral graph of the
ancestral set of `X ∪ Y ∪ Z` (Lauritzen, Dawid, Larsen and Leimer, 1990).

The do-calculus (Pearl, 1995, Theorem 3) and the global Markov property
(the case of Rule 1 with no intervention) are not proved here. They enter
the soundness theorems as the hypothesis `DoCalculus`, whose fields state
the three rules for the models of this file, so every theorem that uses
them says so in its statement.
-/

open Finset

namespace IdTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One step of the closure under parents. -/
def addParents (G : Graph ι) (A : Finset ι) : Finset ι :=
  A ∪ univ.filter fun j => ∃ i ∈ A, j ∈ G i

/-- The ancestors of `S`, including `S`. -/
def ancestors (G : Graph ι) (S : Finset ι) : Finset ι :=
  (addParents G)^[Fintype.card ι] S

/-- Adjacency in the moral graph of `G` restricted to `A`. -/
def moralAdj (G : Graph ι) (A : Finset ι) (i j : ι) : Prop :=
  i ∈ A ∧ j ∈ A ∧ (j ∈ G i ∨ i ∈ G j ∨ ∃ c ∈ A, i ∈ G c ∧ j ∈ G c)

instance (G : Graph ι) (A : Finset ι) (i j : ι) : Decidable (moralAdj G A i j) := by
  unfold moralAdj; infer_instance

/-- One step of reachability in the moral graph, avoiding `Z`. -/
def addNeighbours (G : Graph ι) (A Z R : Finset ι) : Finset ι :=
  R ∪ univ.filter fun j => j ∉ Z ∧ ∃ i ∈ R, moralAdj G A i j

/-- No node of `Y` is reached from `X` in the moral graph of the ancestral
set of `X ∪ Y ∪ Z` by a path avoiding `Z` (sets overlapping `Z` are reduced
by `Z` first). -/
def DSepDir (G : Graph ι) (X Y Z : Finset ι) : Prop :=
  let A := ancestors G (X ∪ Y ∪ Z)
  Disjoint ((addNeighbours G A Z)^[Fintype.card ι] (X \ Z)) (Y \ Z)

instance (G : Graph ι) (X Y Z : Finset ι) : Decidable (DSepDir G X Y Z) := by
  unfold DSepDir; infer_instance

/-- `X` and `Y` are d-separated by `Z` in `G`. Reachability in the moral
graph is symmetric, so the two directions agree; both are required so that
symmetry holds by definition. An empty side is separated. -/
def DSep (G : Graph ι) (X Y Z : Finset ι) : Prop :=
  DSepDir G X Y Z ∧ DSepDir G Y X Z

instance (G : Graph ι) (X Y Z : Finset ι) : Decidable (DSep G X Y Z) := by
  unfold DSep; infer_instance

theorem DSep.symm {G : Graph ι} {X Y Z : Finset ι} (h : DSep G X Y Z) : DSep G Y X Z :=
  ⟨h.2, h.1⟩

/-- Remove the edges into `X`. -/
def bar (G : Graph ι) (X : Finset ι) : Graph ι := fun i => if i ∈ X then ∅ else G i

/-- Remove the edges out of `X`. -/
def under (G : Graph ι) (X : Finset ι) : Graph ι := fun i => G i \ X

/-- `G` is acyclic: some ranking puts every parent before its child. -/
def Acyclic (G : Graph ι) : Prop := ∃ r : ι → ℕ, ∀ i, ∀ j ∈ G i, r j < r i

variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- The rules of the do-calculus (Pearl, 1995, Theorem 3) for strictly
positive models on acyclic graphs over the value spaces `V`. In each rule
`X` is intervened at the values of `x0`, the conditionals are evaluated at
`z`, which agrees with `x0` on `X`, and `X Y Z W` are pairwise disjoint.
Rule 1 with `X = ∅` is the global Markov property. -/
structure DoCalculus (ι : Type*) [Fintype ι] [DecidableEq ι] (V : ι → Type*)
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] : Prop where
  rule1 : ∀ (G : Graph ι), Acyclic G → ∀ (M : Model G V) (X Y Z W : Finset ι)
    (x0 z : ∀ j, V j), (∀ i ∈ X, z i = x0 i) →
    Disjoint X Y → Disjoint X Z → Disjoint X W → Disjoint Y Z → Disjoint Y W →
    Disjoint Z W → DSep (bar G X) Y Z (X ∪ W) →
    cond (M.doJoint X x0) Y (Z ∪ W) z = cond (M.doJoint X x0) Y W z
  rule2 : ∀ (G : Graph ι), Acyclic G → ∀ (M : Model G V) (X Y Z W : Finset ι)
    (x0 z : ∀ j, V j), (∀ i ∈ X, z i = x0 i) →
    Disjoint X Y → Disjoint X Z → Disjoint X W → Disjoint Y Z → Disjoint Y W →
    Disjoint Z W → DSep (under (bar G X) Z) Y Z (X ∪ W) →
    cond (M.doJoint X x0) Y (Z ∪ W) z = cond (M.doJoint (X ∪ Z) z) Y W z
  rule3 : ∀ (G : Graph ι), Acyclic G → ∀ (M : Model G V) (X Y Z W : Finset ι)
    (x0 z : ∀ j, V j), (∀ i ∈ X, z i = x0 i) →
    Disjoint X Y → Disjoint X Z → Disjoint X W → Disjoint Y Z → Disjoint Y W →
    Disjoint Z W →
    DSep (bar (bar G X) (Z \ ancestors (bar G X) W)) Y Z (X ∪ W) →
    cond (M.doJoint (X ∪ Z) z) Y W z = cond (M.doJoint X x0) Y W z

/-- The do-calculus for every graph on `Fin n`, every `n`, and every finite
value space. -/
def DoCalculusAll : Prop :=
  ∀ (n : ℕ) (card : Fin n → ℕ), DoCalculus (Fin n) fun i => Fin (card i)

end IdTheory
