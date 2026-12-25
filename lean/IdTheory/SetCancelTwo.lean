import IdTheory.SetCancel

/-!
# A cancelling factor that reads parts of two roles

`GraphCond.cancel` for a treatment factor that depends on a part `S` of one
summed role and a part `S'` of another. Both are further roles, and the
outcome factor has to lose the variables of both.
-/

open Finset

namespace IdTheory

/-- `Cancels` with two shared roles, the last two of the binding. -/
inductive CancelsTwo {k : ℕ} (L : Crit (k + 1 + 1 + 2))
    (D₁ D₂ : Fin (k + 1 + 1) → Crit (k + 1 + 1 + 2 + 1))
    (E₁ E₂ : GraphCond (k + 2)) (n : ℕ) (G : Graph (Fin n)) :
    Bool → (Fin (k + 1 + 1 + 2) → Finset (Fin n)) → Prop
  | done (b : Bool) (R : Fin (k + 1 + 1 + 2) → Finset (Fin n)) :
      R (Fin.last (k + 1 + 2)) = ∅ → R (Fin.last (k + 2)).castSucc = ∅ →
      (bif b then E₁ else E₂) n G (fun i => R i.castSucc.castSucc) →
      CancelsTwo L D₁ D₂ E₁ E₂ n G b R
  | treatment (R : Fin (k + 1 + 1 + 2) → Finset (Fin n)) :
      L.HoldsSets G R → CancelsTwo L D₁ D₂ E₁ E₂ n G false R →
      CancelsTwo L D₁ D₂ E₁ E₂ n G true R
  | step (b : Bool) (R : Fin (k + 1 + 1 + 2) → Finset (Fin n))
      (i : Fin (k + 1 + 1)) (v : Fin n) :
      v ∈ R i.succ.succ →
      ((bif b then D₁ else D₂) i).HoldsSets G (isolateRole R i v) →
      CancelsTwo L D₁ D₂ E₁ E₂ n G b (remove R i v) →
      CancelsTwo L D₁ D₂ E₁ E₂ n G b R

/-- Parts `S` of role `i` and `S'` of role `j` satisfy `W`, whose last two
roles they are, and the outcome factor loses the variables of both. -/
def GraphCond.cancelTwo {k : ℕ} (i j : Fin k) (W : Crit (k + 1 + 1 + 2))
    (L : Crit (k + 1 + 1 + 2))
    (D₁ D₂ : Fin (k + 1 + 1) → Crit (k + 1 + 1 + 2 + 1))
    (E₁ E₂ : GraphCond (k + 2)) : GraphCond (k + 2) :=
  fun n G R => ∃ S ⊆ R i.succ.succ, ∃ S' ⊆ isolateSet R i S j.castSucc.succ.succ,
    W.HoldsSets G (isolateSet (isolateSet R i S) j.castSucc S') ∧
      CancelsTwo L D₁ D₂ E₁ E₂ n G true
        (isolateSet (isolateSet R i S) j.castSucc S')

end IdTheory
