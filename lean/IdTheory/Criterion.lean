import IdTheory.DoCalculus

/-!
# Graphical criteria over roles

A formula shape is a formula over `k + 2` roles (`0 = T`, `1 = Y`, then the
`k` summed variables). A *binding* `r : Fin k → ι` places the roles on the nodes
of a graph. A criterion is a Boolean combination of atoms about the bound
nodes:

* `dsep m X Z S`: `X` and `Z` are d-separated by `S` in the mutilated graph
  `m`, which removes the edges into the nodes of `m.bar` and then the edges
  out of the nodes of `m.under`;
* `anc m u v`: `u` is an ancestor of `v` (or equal to it) in `m`.

The criterion reads only these facts, so it applies to a graph of any size,
as back-door adjustment does.
-/

open Finset

namespace IdTheory

/-- A mutilation: cut the edges into `bar`, then the edges out of `under`. -/
structure Mut (k : ℕ) where
  bar : List (Fin k)
  under : List (Fin k)
  deriving DecidableEq, Repr

/-- A criterion over `k` roles. -/
inductive Crit (k : ℕ)
  | tt
  | ff
  | dsep (m : Mut k) (X Z S : List (Fin k))
  | anc (m : Mut k) (u v : Fin k)
  | and (p q : Crit k)
  | or (p q : Crit k)
  | not (p : Crit k)
  deriving DecidableEq, Repr

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- The nodes of a list of roles. -/
def roleSet (r : Fin k → ι) (L : List (Fin k)) : Finset ι := (L.map r).toFinset

/-- The mutilated graph. -/
def Mut.graph (m : Mut k) (G : Graph ι) (r : Fin k → ι) : Graph ι :=
  IdTheory.under (IdTheory.bar G (roleSet r m.bar)) (roleSet r m.under)

/-- The criterion holds on `G` under the binding `r`. -/
def Crit.Holds (G : Graph ι) (r : Fin k → ι) : Crit k → Prop
  | .tt => True
  | .ff => False
  | .dsep m X Z S => DSep (m.graph G r) (roleSet r X) (roleSet r Z) (roleSet r S)
  | .anc m u v => r u ∈ ancestors (m.graph G r) {r v}
  | .and p q => p.Holds G r ∧ q.Holds G r
  | .or p q => p.Holds G r ∨ q.Holds G r
  | .not p => ¬ p.Holds G r

instance Crit.decHolds (G : Graph ι) (r : Fin k → ι) : ∀ c : Crit k, Decidable (c.Holds G r)
  | .tt => isTrue trivial
  | .ff => isFalse id
  | .dsep m X Z S => by unfold Crit.Holds; infer_instance
  | .anc m u v => by unfold Crit.Holds; infer_instance
  | .and p q => by
      unfold Crit.Holds
      haveI := Crit.decHolds G r p; haveI := Crit.decHolds G r q; infer_instance
  | .or p q => by
      unfold Crit.Holds
      haveI := Crit.decHolds G r p; haveI := Crit.decHolds G r q; infer_instance
  | .not p => by
      unfold Crit.Holds
      haveI := Crit.decHolds G r p; infer_instance

/-! ## Simplification lemmas -/

@[simp] theorem roleSet_nil (r : Fin k → ι) : roleSet r [] = ∅ := by simp [roleSet]

@[simp] theorem roleSet_cons (r : Fin k → ι) (a : Fin k) (L : List (Fin k)) :
    roleSet r (a :: L) = insert (r a) (roleSet r L) := by simp [roleSet]

@[simp] theorem bar_empty (G : Graph ι) : bar G ∅ = G := by funext i; simp [bar]

@[simp] theorem under_empty (G : Graph ι) : under G ∅ = G := by funext i; simp [under]

@[simp] theorem ancestors_empty (G : Graph ι) : ancestors G ∅ = ∅ := by
  unfold ancestors
  exact Function.iterate_fixed (by simp [addParents]) _

/-! ## The statements proved for a shape -/

/-- **Sufficiency.** Assuming the do-calculus, on every DAG of any size and
for every binding of distinct nodes, the criterion implies that the bound
formula identifies `P(y | do t)`. -/
def Sufficient (F : Term (Fin (k + 2))) (c : Crit (k + 2)) : Prop :=
  DoCalculusAll → ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
    ∀ r : Fin (k + 2) → Fin n, Function.Injective r → c.Holds G r →
      ValidAll G (F.map r) (r 0) (r 1)

/-- **Necessity.** On every DAG of any size and for every binding of
distinct nodes, if the bound formula identifies `P(y | do t)` then the
criterion holds. -/
def Necessary (F : Term (Fin (k + 2))) (c : Crit (k + 2)) : Prop :=
  ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
    ∀ r : Fin (k + 2) → Fin n, Function.Injective r →
      ValidAll G (F.map r) (r 0) (r 1) → c.Holds G r

end IdTheory
