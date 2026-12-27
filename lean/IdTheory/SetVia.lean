import IdTheory.SetCancel

/-!
# Steps to a simpler formula

A formula can take the value of a simpler one, for example because the
treatment leaves the outcome factor, or because the variables of one set
play two different roles. Then it is valid exactly when the simpler formula
is, on its own binding. `GraphCond.via` states such a step: a part `S` of
one summed role, possibly empty, is a further role; the criterion `W` holds;
and the condition of the simpler formula holds, each of whose roles is a
union of the roles at hand.
-/

open Finset

namespace IdTheory

/-- The binding of the simpler formula: the treatment, the outcome, and the
unions `U j` of roles. -/
def regroup {ι : Type*} [DecidableEq ι] {k l : ℕ} (U : Fin l → List (Fin k))
    (R : Fin k → Finset ι) : Fin l → Finset ι :=
  fun j => roleUnion R (U j)

/-- Some part `S` of role `i` satisfies `W`, whose last role is `S`, and
the condition `c` holds for the regrouped roles. -/
def GraphCond.via {k l : ℕ} (i : Fin k) (W : Crit (k + 1 + 2))
    (U : Fin (l + 2) → List (Fin (k + 1 + 2))) (c : GraphCond (l + 2)) :
    GraphCond (k + 2) :=
  fun n G R => ∃ S ⊆ R i.succ.succ,
    W.HoldsSets G (isolateSet R i S) ∧ c n G (regroup U (isolateSet R i S))

/-- The same step with a part `S` of role `i` and a part `S'` of role `j`
as the two last roles of `W`. -/
def GraphCond.viaTwo {k l : ℕ} (i j : Fin k) (W : Crit (k + 1 + 1 + 2))
    (U : Fin (l + 2) → List (Fin (k + 1 + 1 + 2))) (c : GraphCond (l + 2)) :
    GraphCond (k + 2) :=
  fun n G R => ∃ S ⊆ R i.succ.succ, ∃ S' ⊆ isolateSet R i S j.castSucc.succ.succ,
    let R' := isolateSet (isolateSet R i S) j.castSucc S'
    W.HoldsSets G R' ∧ c n G (regroup U R')

/-- The same step without a further role. -/
def GraphCond.viaWhole {k l : ℕ} (W : Crit (k + 2))
    (U : Fin (l + 2) → List (Fin (k + 2))) (c : GraphCond (l + 2)) :
    GraphCond (k + 2) :=
  fun n G R => W.HoldsSets G R ∧ c n G (regroup U R)

end IdTheory
